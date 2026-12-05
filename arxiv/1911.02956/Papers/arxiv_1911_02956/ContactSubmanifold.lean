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

public import Papers.arxiv_1911_02956.IndefiniteSasakian
public import Papers.arxiv_1911_02956.NullCurvature

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Contact Coisotropic Null Submanifolds and Contact Screen Conformality

Formalizes in Lean with standard axioms the contact coisotropic null submanifold geometry of
Section 2 (lines 134–153) and the projection identities and Definition 3.4 of Section 3
(lines 195–221, 236–238) of Samuel Ssekajja, *On contact screen conformal null submanifolds*
(`arXiv:1911.02956v1`):

- Calin's non-nullity property (`ζ_not_mem_radicalSubspace`): whenever `ζ` is tangent to `M`,
  `g(ζ, ζ) = 1`, so `ζ` never belongs to `Rad TM`.
- `ContactCoisotropicRigging`: a coisotropic `r`-null rigging `(M, g, S(TM), {ξ_i, N_i})` in an
  indefinite almost contact metric manifold `(N, φ̄, ζ, η, ḡ)` whose screen `S(TM)` contains `ζ`,
  `φ̄(Rad TM)`, and `φ̄(ltr(TM))`.
- Smooth fields `ζ`, `U_i = -φ̄ N_i`, `V_i = -φ̄ ξ_i`, dual `1`-forms `η`, `u_i`, `v_i`,
  distributions `D_0`, `D'`, `D`, decompositions `S(TM) = (φ̄(Rad TM) ⊕ φ̄(ltr(TM))) ⊥ D_0 ⊥ ℝζ`
  and `TM = (D ⊕ D') ⊥ ℝζ`, nondegeneracy and `φ̄`-invariance of `D_0`, projections `projS` and
  `projPBar`, and the `(1, 1)`-tensor `φ` (`φ̄ X = φ X + ∑_i u_i(X) N_i` and `φ = φ̄ ∘ S`).
- Indefinite Sasakian submanifold equations (Eqs. (2.19)–(2.22)) and Definition 3.4
  (`IsContactScreenConformalWith`, `IsContactScreenConformal`, expanded form,
  `nullSecondFundForm_ξ_U_eq_zero`, and `conformalFactorDiffEqLHS`).

## Main declarations

- `Papers.arxiv_1911_02956.ζ_not_mem_radicalSubspace`
- `Papers.arxiv_1911_02956.ContactCoisotropicRigging`
- `Papers.arxiv_1911_02956.ContactCoisotropicRigging.ζ`, `η`, `U`, `V`, `oneFormU`, `oneFormV`
- `Papers.arxiv_1911_02956.ContactCoisotropicRigging.distPhiRad`, `distD'`, `distD0`, `distD`,
  `nondegenerate_restrict_distD0`, `φ_mem_distD0`, `projS`, `φ`, `ambient_φ_eq`, `projPBar`
- `ContactCoisotropicRigging.nullSecondFundForm_U_eq_screenSecondFundForm_V`,
  `ContactCoisotropicRigging.nullSecondFundForm_V_comm`,
  `ContactCoisotropicRigging.inducedConnection_U`, `ContactCoisotropicRigging.inducedConnection_V`,
  `ContactCoisotropicRigging.nullSecondFundForm_ζ`,
  `ContactCoisotropicRigging.screenSecondFundForm_ζ`
- `Papers.arxiv_1911_02956.ContactCoisotropicRigging.screenSecondFundForm_projPBar`,
  `nullSecondFundForm_projPBar`, `IsContactScreenConformalWith`, `IsContactScreenConformal`,
  `isContactScreenConformalWith_iff_expanded`, `nullSecondFundForm_ξ_U_eq_zero`,
  `conformalFactorDiffEqLHS`

## Source correspondence

- `main.tex`, Section 2, lines 134–153 (Eqs. (2.16)–(2.22)).
- `main.tex`, Section 3, lines 195–221 (Eqs. (3.3)–(3.6), Definition 3.4) and lines 236–238
  (Eq. (3.8)).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Calin's Non-Nullity Property and `ContactCoisotropicRigging` -/

section Structure

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
/-- **Calin's non-nullity property**: if `u ∈ T_x M` pushes forward to `ζ_{f(x)}` in an indefinite
almost contact metric manifold `(N, S)`, then `g(u, u) = 1` and `u ∉ Rad T_x M`. -/
theorem ζ_not_mem_radicalSubspace
    (S : IndefiniteAlmostContactMetricStructure J N) (f : C^∞⟮I, M; J, N⟯)
    {x : M} {u : TangentSpace I x} (hu : mfderiv I J f x u = S.ζ (f x)) :
    inducedMetricCLM S.metric f x u u = 1 ∧ u ∉ radicalSubspace S.metric f x := by
  have h1 : inducedMetricCLM S.metric f x u u = 1 := by
    rw [inducedMetricCLM_apply, hu, S.metric_ζ_ζ]
  exact ⟨h1, fun hrad ↦ zero_ne_one ((hrad u).symm.trans h1)⟩

/-- A **contact coisotropic `r`-null rigging** of a smooth immersion `f : M → N` into an indefinite
almost contact metric manifold `(N, S)`: a `CoisotropicNullRigging` whose screen distribution
`S(TM)` contains `ζ`, `φ̄(Rad TM)`, and `φ̄(ltr(TM))`. -/
structure ContactCoisotropicRigging
    (S : IndefiniteAlmostContactMetricStructure J N) (r : ℕ) extends
    CoisotropicNullRigging (I := I) (M := M) S.metric r where
  /-- The characteristic vector field `ζ` is tangent to `M` and lies in `S(TM)`. -/
  ζ_mem_screenImage : ∀ x : M,
    S.ζ (f x) ∈ (screen x).map (mfderiv I J f x).toLinearMap
  /-- `φ̄(Rad TM)` is a subbundle of `S(TM)`. -/
  φ_ξ_mem_screenImage : ∀ (i : Fin r) (x : M),
    S.φ (f x) (mfderiv I J f x (ξ i x)) ∈ (screen x).map (mfderiv I J f x).toLinearMap
  /-- `φ̄(ltr(TM))` is a subbundle of `S(TM)`. -/
  φ_N_mem_screenImage : ∀ (i : Fin r) (x : M),
    S.φ (f x) (N i x) ∈ (screen x).map (mfderiv I J f x).toLinearMap

end Structure

namespace ContactCoisotropicRigging

/-! ### 2. Characteristic Field `ζ`, Contact Form `η`, Null Screen Fields `U_i, V_i`, and Forms -/

section Algebraic

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsNormableSpaceTangentMContact (x : M) :
    IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

local instance instIsNormableSpaceTangentNContact (y : N) :
    IsNormableSpace ℝ (TangentSpace J y) :=
  instIsNormableSpaceTangentSpace J y

variable {S : IndefiniteAlmostContactMetricStructure J N} {r : ℕ}
  (C : ContactCoisotropicRigging (I := I) (M := M) S r)

private lemma tangentialProj_mem_screen_and_mfderiv {x : M} {w : TangentSpace J (C.f x)}
    (hw : w ∈ (C.screen x).map (mfderiv I J C.f x).toLinearMap) :
    C.tangentialProj x w ∈ C.screen x ∧ mfderiv I J C.f x (C.tangentialProj x w) = w := by
  obtain ⟨u, hu, rfl⟩ := hw
  change C.tangentialProj x (mfderiv I J C.f x u) ∈ C.screen x ∧
    mfderiv I J C.f x (C.tangentialProj x (mfderiv I J C.f x u)) = mfderiv I J C.f x u
  rw [C.tangentialProj_mfderiv]
  exact ⟨hu, rfl⟩

/-- The characteristic vector field `ζ` on `M` induced from `S.ζ`. -/
def ζ (x : M) : TangentSpace I x := C.tangentialProj x (S.ζ (C.f x))

theorem ζ_def (x : M) : C.ζ x = C.tangentialProj x (S.ζ (C.f x)) := by rfl

@[simp, grind =] theorem mfderiv_ζ (x : M) : mfderiv I J C.f x (C.ζ x) = S.ζ (C.f x) :=
  (C.tangentialProj_mem_screen_and_mfderiv (C.ζ_mem_screenImage x)).2

theorem ζ_mem_screen (x : M) : C.ζ x ∈ C.screen x :=
  (C.tangentialProj_mem_screen_and_mfderiv (C.ζ_mem_screenImage x)).1

@[simp, grind =] theorem screenProj_ζ (x : M) : C.screenProj x (C.ζ x) = C.ζ x :=
  (C.screenProj_eq_self_iff x (C.ζ x)).mpr (C.ζ_mem_screen x)

@[simp, grind =] theorem oneFormTheta_ζ (i : Fin r) (x : M) : C.oneFormTheta i x (C.ζ x) = 0 :=
  C.oneFormTheta_eq_zero_of_mem_screen i (C.ζ_mem_screen x)

@[simp, grind =] theorem η_N (i : Fin r) (x : M) : S.η (C.f x) (C.N i x) = 0 := by
  rw [← S.metric_ζ_left, ← C.mfderiv_ζ, C.ortho_screen_N i x (C.ζ x) (C.ζ_mem_screen x)]

@[simp, grind =] theorem η_mfderiv_ξ (i : Fin r) (x : M) :
    S.η (C.f x) (mfderiv I J C.f x (C.ξ i x)) = 0 := by
  rw [← S.metric_ζ_left, ← C.mfderiv_ζ]
  exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right (C.ζ x) (C.ξ_mem_radicalSubspace i x)

theorem inducedMetric_ζ_right (x : M) (u : TangentSpace I x) :
    inducedMetricCLM S.metric C.f x u (C.ζ x) = S.η (C.f x) (mfderiv I J C.f x u) := by
  rw [inducedMetricCLM_apply, C.mfderiv_ζ, S.metric_ζ_right]

theorem inducedMetric_ζ_left (x : M) (u : TangentSpace I x) :
    inducedMetricCLM S.metric C.f x (C.ζ x) u = S.η (C.f x) (mfderiv I J C.f x u) := by
  rw [inducedMetricCLM_apply, C.mfderiv_ζ, S.metric_ζ_left]

@[simp, grind =] theorem inducedMetric_ζ_ζ (x : M) :
    inducedMetricCLM S.metric C.f x (C.ζ x) (C.ζ x) = 1 := by
  rw [C.inducedMetric_ζ_right, C.mfderiv_ζ, S.η_ζ]

/-- The induced contact `1`-form `η = f^* η̄` on `M`. -/
def η (x : M) : TangentSpace I x →L[ℝ] ℝ := (S.ηCLM (C.f x)).comp (mfderiv I J C.f x)

theorem η_def (x : M) : C.η x = (S.ηCLM (C.f x)).comp (mfderiv I J C.f x) := by rfl

@[grind =] theorem η_apply (x : M) (u : TangentSpace I x) :
    C.η x u = S.η (C.f x) (mfderiv I J C.f x u) := by simp [η_def]

theorem η_eq_inducedMetric_ζ_left (x : M) (u : TangentSpace I x) :
    C.η x u = inducedMetricCLM S.metric C.f x (C.ζ x) u := by
  rw [C.η_apply, C.inducedMetric_ζ_left]

theorem η_eq_inducedMetric_ζ_right (x : M) (u : TangentSpace I x) :
    C.η x u = inducedMetricCLM S.metric C.f x u (C.ζ x) := by
  rw [C.η_apply, C.inducedMetric_ζ_right]

@[simp, grind =] theorem η_ζ (x : M) : C.η x (C.ζ x) = 1 := by rw [C.η_apply, C.mfderiv_ζ, S.η_ζ]

@[simp, grind =] theorem η_ξ (i : Fin r) (x : M) : C.η x (C.ξ i x) = 0 := by
  rw [C.η_apply, C.η_mfderiv_ξ]

@[simp, grind =] theorem η_screenProj (x : M) (u : TangentSpace I x) :
    C.η x (C.screenProj x u) = C.η x u := by
  rw [C.η_eq_inducedMetric_ζ_right, C.inducedMetricCLM_screenProj_left,
    ← C.η_eq_inducedMetric_ζ_right]

/-- Screen null vector field `U_i = -φ̄(N_i)`. -/
def U (i : Fin r) (x : M) : TangentSpace I x := -C.tangentialProj x (S.φ (C.f x) (C.N i x))

/-- Screen null vector field `V_i = -φ̄(df ξ_i)`. -/
def V (i : Fin r) (x : M) : TangentSpace I x :=
  -C.tangentialProj x (S.φ (C.f x) (mfderiv I J C.f x (C.ξ i x)))

theorem U_def (i : Fin r) (x : M) : C.U i x = -C.tangentialProj x (S.φ (C.f x) (C.N i x)) := by rfl

theorem V_def (i : Fin r) (x : M) :
    C.V i x = -C.tangentialProj x (S.φ (C.f x) (mfderiv I J C.f x (C.ξ i x))) := by rfl

@[simp, grind =] theorem mfderiv_U (i : Fin r) (x : M) :
    mfderiv I J C.f x (C.U i x) = -S.φ (C.f x) (C.N i x) := by
  rw [U_def, map_neg, (C.tangentialProj_mem_screen_and_mfderiv (C.φ_N_mem_screenImage i x)).2]

@[simp, grind =] theorem mfderiv_V (i : Fin r) (x : M) :
    mfderiv I J C.f x (C.V i x) = -S.φ (C.f x) (mfderiv I J C.f x (C.ξ i x)) := by
  rw [V_def, map_neg, (C.tangentialProj_mem_screen_and_mfderiv (C.φ_ξ_mem_screenImage i x)).2]

@[grind =] theorem φ_mfderiv_U (i : Fin r) (x : M) :
    S.φ (C.f x) (mfderiv I J C.f x (C.U i x)) = C.N i x := by
  rw [C.mfderiv_U, map_neg, S.φ_apply_φ, C.η_N, zero_smul, add_zero, neg_neg]

@[grind =] theorem φ_mfderiv_V (i : Fin r) (x : M) :
    S.φ (C.f x) (mfderiv I J C.f x (C.V i x)) = mfderiv I J C.f x (C.ξ i x) := by
  rw [C.mfderiv_V, map_neg, S.φ_apply_φ, C.η_mfderiv_ξ, zero_smul, add_zero, neg_neg]

theorem U_mem_screen (i : Fin r) (x : M) : C.U i x ∈ C.screen x := by
  rw [U_def]
  exact Submodule.neg_mem _ (C.tangentialProj_mem_screen_and_mfderiv (C.φ_N_mem_screenImage i x)).1

theorem V_mem_screen (i : Fin r) (x : M) : C.V i x ∈ C.screen x := by
  rw [V_def]
  exact Submodule.neg_mem _ (C.tangentialProj_mem_screen_and_mfderiv (C.φ_ξ_mem_screenImage i x)).1

@[simp, grind =] theorem screenProj_U (i : Fin r) (x : M) : C.screenProj x (C.U i x) = C.U i x :=
  (C.screenProj_eq_self_iff x (C.U i x)).mpr (C.U_mem_screen i x)

@[simp, grind =] theorem screenProj_V (i : Fin r) (x : M) : C.screenProj x (C.V i x) = C.V i x :=
  (C.screenProj_eq_self_iff x (C.V i x)).mpr (C.V_mem_screen i x)

@[simp, grind =] theorem oneFormTheta_U (i j : Fin r) (x : M) : C.oneFormTheta i x (C.U j x) = 0 :=
  C.oneFormTheta_eq_zero_of_mem_screen i (C.U_mem_screen j x)

@[simp, grind =] theorem oneFormTheta_V (i j : Fin r) (x : M) : C.oneFormTheta i x (C.V j x) = 0 :=
  C.oneFormTheta_eq_zero_of_mem_screen i (C.V_mem_screen j x)

@[simp, grind =] theorem η_U (i : Fin r) (x : M) : C.η x (C.U i x) = 0 := by
  rw [C.η_apply, C.mfderiv_U, map_neg, S.η_φ, neg_zero]

@[simp, grind =] theorem η_V (i : Fin r) (x : M) : C.η x (C.V i x) = 0 := by
  rw [C.η_apply, C.mfderiv_V, map_neg, S.η_φ, neg_zero]

@[simp, grind =] theorem inducedMetric_U_U (i j : Fin r) (x : M) :
    inducedMetricCLM S.metric C.f x (C.U i x) (C.U j x) = 0 := by
  rw [inducedMetricCLM_apply, C.mfderiv_U, C.mfderiv_U, map_neg, map_neg, neg_apply, neg_neg,
    S.metric_φ_φ', C.metric_N_N, C.η_N, zero_mul, sub_self]

@[simp, grind =] theorem inducedMetric_V_V (i j : Fin r) (x : M) :
    inducedMetricCLM S.metric C.f x (C.V i x) (C.V j x) = 0 := by
  rw [inducedMetricCLM_apply, C.mfderiv_V, C.mfderiv_V, map_neg, map_neg, neg_apply, neg_neg,
    S.metric_φ_φ', C.η_mfderiv_ξ, zero_mul, sub_zero]
  exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (C.ξ_mem_radicalSubspace i x) (C.ξ j x)

@[simp, grind =] theorem inducedMetric_U_V (i j : Fin r) (x : M) :
    inducedMetricCLM S.metric C.f x (C.U i x) (C.V j x) = if i = j then 1 else 0 := by
  rw [inducedMetricCLM_apply, C.mfderiv_U, C.mfderiv_V, map_neg, map_neg, neg_apply, neg_neg,
    S.metric_φ_φ', C.metric_N_ξ, C.η_N, zero_mul, sub_zero]
  simp [eq_comm]

@[simp, grind =] theorem inducedMetric_V_U (i j : Fin r) (x : M) :
    inducedMetricCLM S.metric C.f x (C.V i x) (C.U j x) = if i = j then 1 else 0 := by
  rw [inducedMetricCLM_comm, C.inducedMetric_U_V]; simp [eq_comm]

theorem linearIndependent_U (x : M) : LinearIndependent ℝ (C.U · x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hpair : inducedMetricCLM S.metric C.f x (∑ i, c i • C.U i x) (C.V j x) = 0 := by
    rw [hc, map_zero, zero_apply]
  simpa [map_sum, map_smul, smul_apply, smul_eq_mul, C.inducedMetric_U_V] using hpair

theorem linearIndependent_V (x : M) : LinearIndependent ℝ (C.V · x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hpair : inducedMetricCLM S.metric C.f x (∑ i, c i • C.V i x) (C.U j x) = 0 := by
    rw [hc, map_zero, zero_apply]
  simpa [map_sum, map_smul, smul_apply, smul_eq_mul, C.inducedMetric_V_U] using hpair

/-- Dual `1`-form `u_i(X) = g(X, V_i)`. -/
def oneFormU (i : Fin r) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (inducedMetricCLM S.metric C.f x).flip (C.V i x)

/-- Dual `1`-form `v_i(X) = g(X, U_i)`. -/
def oneFormV (i : Fin r) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (inducedMetricCLM S.metric C.f x).flip (C.U i x)

theorem oneFormU_def (i : Fin r) (x : M) :
    C.oneFormU i x = (inducedMetricCLM S.metric C.f x).flip (C.V i x) := by rfl

theorem oneFormV_def (i : Fin r) (x : M) :
    C.oneFormV i x = (inducedMetricCLM S.metric C.f x).flip (C.U i x) := by rfl

@[grind =] theorem oneFormU_apply (i : Fin r) (x : M) (u : TangentSpace I x) :
    C.oneFormU i x u = inducedMetricCLM S.metric C.f x u (C.V i x) := by rw [oneFormU_def]; rfl

@[grind =] theorem oneFormV_apply (i : Fin r) (x : M) (u : TangentSpace I x) :
    C.oneFormV i x u = inducedMetricCLM S.metric C.f x u (C.U i x) := by rw [oneFormV_def]; rfl

@[simp, grind =] theorem oneFormU_U (i j : Fin r) (x : M) :
    C.oneFormU i x (C.U j x) = if i = j then 1 else 0 := by
  rw [C.oneFormU_apply, C.inducedMetric_U_V]; simp [eq_comm]

@[simp, grind =] theorem oneFormU_V (i j : Fin r) (x : M) : C.oneFormU i x (C.V j x) = 0 := by
  rw [C.oneFormU_apply, C.inducedMetric_V_V]

@[simp, grind =] theorem oneFormU_ζ (i : Fin r) (x : M) : C.oneFormU i x (C.ζ x) = 0 := by
  rw [C.oneFormU_apply, ← C.η_eq_inducedMetric_ζ_left, C.η_V]

@[simp, grind =] theorem oneFormU_ξ (i j : Fin r) (x : M) : C.oneFormU i x (C.ξ j x) = 0 := by
  rw [C.oneFormU_apply]
  exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (C.ξ_mem_radicalSubspace j x) _

@[simp, grind =] theorem oneFormU_screenProj (i : Fin r) (x : M) (u : TangentSpace I x) :
    C.oneFormU i x (C.screenProj x u) = C.oneFormU i x u := by
  rw [C.oneFormU_apply, C.inducedMetricCLM_screenProj_left, ← C.oneFormU_apply]

@[simp, grind =] theorem oneFormV_V (i j : Fin r) (x : M) :
    C.oneFormV i x (C.V j x) = if i = j then 1 else 0 := by
  rw [C.oneFormV_apply, C.inducedMetric_V_U]; simp [eq_comm]

@[simp, grind =] theorem oneFormV_U (i j : Fin r) (x : M) : C.oneFormV i x (C.U j x) = 0 := by
  rw [C.oneFormV_apply, C.inducedMetric_U_U]

@[simp, grind =] theorem oneFormV_ζ (i : Fin r) (x : M) : C.oneFormV i x (C.ζ x) = 0 := by
  rw [C.oneFormV_apply, ← C.η_eq_inducedMetric_ζ_left, C.η_U]

@[simp, grind =] theorem oneFormV_ξ (i j : Fin r) (x : M) : C.oneFormV i x (C.ξ j x) = 0 := by
  rw [C.oneFormV_apply]
  exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (C.ξ_mem_radicalSubspace j x) _

@[simp, grind =] theorem oneFormV_screenProj (i : Fin r) (x : M) (u : TangentSpace I x) :
    C.oneFormV i x (C.screenProj x u) = C.oneFormV i x u := by
  rw [C.oneFormV_apply, C.inducedMetricCLM_screenProj_left, ← C.oneFormV_apply]

/-! ### 3. Contact Distributions `D_0, D', D` and Projections `projS`, `φ`, `projPBar` -/

/-- Screen subdistribution `φ̄(Rad TM) = Span{V_1, …, V_r} ≤ S(TM)`. -/
def distPhiRad (x : M) : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ (Set.range (C.V · x))

/-- Screen subdistribution `D' = φ̄(ltr(TM)) = Span{U_1, …, U_r} ≤ S(TM)`. -/
def distD' (x : M) : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ (Set.range (C.U · x))

/-- Nondegenerate `φ̄`-invariant screen subdistribution `D_0`, orthogonal inside `S(TM)` to
`(φ̄(Rad TM) ⊕ φ̄(ltr(TM))) ⊥ ℝζ`. -/
def distD0 (x : M) : Submodule ℝ (TangentSpace I x) :=
  C.screen x ⊓ (inducedMetricCLM S.metric C.f x).toBilinForm.orthogonal
    (C.distPhiRad x ⊔ C.distD' x ⊔ (ℝ ∙ C.ζ x))

/-- Contact `φ̄`-invariant distribution `D = Rad TM ⊥ φ̄(Rad TM) ⊥ D_0`. -/
def distD (x : M) : Submodule ℝ (TangentSpace I x) :=
  radicalSubspace S.metric C.f x ⊔ C.distPhiRad x ⊔ C.distD0 x

theorem distPhiRad_def (x : M) : C.distPhiRad x = Submodule.span ℝ (Set.range (C.V · x)) := by rfl

theorem distD'_def (x : M) : C.distD' x = Submodule.span ℝ (Set.range (C.U · x)) := by rfl

theorem distD0_def (x : M) :
    C.distD0 x = C.screen x ⊓ (inducedMetricCLM S.metric C.f x).toBilinForm.orthogonal
      (C.distPhiRad x ⊔ C.distD' x ⊔ (ℝ ∙ C.ζ x)) := by rfl

theorem distD_def (x : M) :
    C.distD x = radicalSubspace S.metric C.f x ⊔ C.distPhiRad x ⊔ C.distD0 x := by rfl

theorem distPhiRad_le_screen (x : M) : C.distPhiRad x ≤ C.screen x :=
  Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ C.V_mem_screen i x

theorem distD'_le_screen (x : M) : C.distD' x ≤ C.screen x :=
  Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ C.U_mem_screen i x

theorem distD0_le_screen (x : M) : C.distD0 x ≤ C.screen x := inf_le_left

theorem mem_distD0_iff (x : M) (u : TangentSpace I x) :
    u ∈ C.distD0 x ↔ u ∈ C.screen x ∧ (∀ i, C.oneFormU i x u = 0) ∧
      (∀ i, C.oneFormV i x u = 0) ∧ C.η x u = 0 := by
  refine ⟨fun ⟨hs, ho⟩ ↦ ⟨hs, ?_, ?_, ?_⟩, fun ⟨hs, hu, hv, hη⟩ ↦ ⟨hs, fun w hw ↦ ?_⟩⟩
  · intro i
    have hV : C.V i x ∈ C.distPhiRad x ⊔ C.distD' x ⊔ (ℝ ∙ C.ζ x) :=
      Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span (Set.mem_range_self i)))
    rw [C.oneFormU_apply]
    exact (inducedMetricCLM_comm S.metric C.f x (C.V i x) u).symm.trans (ho (C.V i x) hV)
  · intro i
    have hU : C.U i x ∈ C.distPhiRad x ⊔ C.distD' x ⊔ (ℝ ∙ C.ζ x) :=
      Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_range_self i)))
    rw [C.oneFormV_apply]
    exact (inducedMetricCLM_comm S.metric C.f x (C.U i x) u).symm.trans (ho (C.U i x) hU)
  · have hζ : C.ζ x ∈ C.distPhiRad x ⊔ C.distD' x ⊔ (ℝ ∙ C.ζ x) :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self (C.ζ x))
    exact (C.η_eq_inducedMetric_ζ_left x u).trans (ho (C.ζ x) hζ)
  · rcases Submodule.mem_sup.mp hw with ⟨w₁₂, hw₁₂, wζ, hwζ, rfl⟩
    rcases Submodule.mem_sup.mp hw₁₂ with ⟨wV, hwV, wU, hwU, rfl⟩
    obtain ⟨cV, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwV
    obtain ⟨cU, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwU
    obtain ⟨cζ, rfl⟩ := Submodule.mem_span_singleton.mp hwζ
    change inducedMetricCLM S.metric C.f x
      ((∑ i, cV i • C.V i x + ∑ i, cU i • C.U i x) + cζ • C.ζ x) u = 0
    rw [inducedMetricCLM_comm, map_add, map_add, map_sum, map_sum, map_smul, smul_eq_mul,
      ← C.η_eq_inducedMetric_ζ_right, hη, mul_zero, add_zero]
    simp_rw [map_smul, smul_eq_mul, ← C.oneFormU_apply, ← C.oneFormV_apply, hu, hv, mul_zero,
      Finset.sum_const_zero, add_zero]

private def projD0 (x : M) (u : TangentSpace I x) : TangentSpace I x :=
  C.screenProj x u - ∑ i, C.oneFormV i x u • C.V i x -
    ∑ i, C.oneFormU i x u • C.U i x - C.η x u • C.ζ x

private lemma projD0_mem_distD0 (x : M) (u : TangentSpace I x) : C.projD0 x u ∈ C.distD0 x := by
  rw [C.mem_distD0_iff]
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · exact Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.sub_mem _ (C.screenProj_mem_screen x u)
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (C.V_mem_screen i x)))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (C.U_mem_screen i x)))
      (Submodule.smul_mem _ _ (C.ζ_mem_screen x))
  · simp [projD0, map_sub, map_sum, map_smul]
  · simp [projD0, map_sub, map_sum, map_smul]
  · simp [projD0, map_sub, map_sum, map_smul]

/-- Screen decomposition `S(TM) = φ̄(Rad TM) ⊕ φ̄(ltr(TM)) ⊥ D_0 ⊥ ℝζ`. -/
theorem screen_eq_sup (x : M) :
    C.distPhiRad x ⊔ C.distD' x ⊔ C.distD0 x ⊔ (ℝ ∙ C.ζ x) = C.screen x := by
  refine le_antisymm ?_ fun u hu ↦ ?_
  · exact sup_le (sup_le (sup_le (C.distPhiRad_le_screen x) (C.distD'_le_screen x))
      (C.distD0_le_screen x)) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr (C.ζ_mem_screen x))
  · have hdecomp : u = ((∑ i, C.oneFormV i x u • C.V i x + ∑ i, C.oneFormU i x u • C.U i x) +
        C.projD0 x u) + C.η x u • C.ζ x := by
      dsimp only [projD0]; rw [(C.screenProj_eq_self_iff x u).mpr hu]; abel
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))))
          (Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))))))
        (Submodule.mem_sup_left (Submodule.mem_sup_right (C.projD0_mem_distD0 x u))))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

/-- The restriction of the induced metric `g` to `D_0` is nondegenerate. -/
theorem nondegenerate_restrict_distD0 (x : M) :
    ((inducedMetricCLM S.metric C.f x).toBilinForm.restrict (C.distD0 x)).Nondegenerate := by
  have hleft : ∀ u : C.distD0 x,
      (∀ v : C.distD0 x, inducedMetricCLM S.metric C.f x u.1 v.1 = 0) → u = 0 := fun u hu ↦ by
    obtain ⟨hus, huU, huV, huη⟩ := (C.mem_distD0_iff x u.1).mp u.2
    have hrad : u.1 ∈ radicalSubspace S.metric C.f x := (mem_radicalSubspace_iff _ _ _ _).mpr
      fun w ↦ by
        have hw : C.screenProj x w = C.projD0 x w + ∑ i, C.oneFormV i x w • C.V i x +
            ∑ i, C.oneFormU i x w • C.U i x + C.η x w • C.ζ x := by dsimp only [projD0]; abel
        rw [← C.inducedMetricCLM_screenProj_right x u.1 w, hw, map_add, map_add, map_add,
          hu ⟨C.projD0 x w, C.projD0_mem_distD0 x w⟩, zero_add, map_sum, map_sum, map_smul,
          smul_eq_mul, ← C.η_eq_inducedMetric_ζ_right, huη, mul_zero, add_zero]
        simp_rw [map_smul, smul_eq_mul, ← C.oneFormU_apply, ← C.oneFormV_apply, huU, huV, mul_zero,
          Finset.sum_const_zero, add_zero]
    have hbot : u.1 ∈ radicalSubspace S.metric C.f x ⊓ C.screen x := ⟨hrad, hus⟩
    rw [(C.isCompl_screen x).inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  refine ⟨fun u hu ↦ hleft u fun v ↦ hu v, fun v hv ↦ hleft v fun u ↦ ?_⟩
  rw [inducedMetricCLM_comm]; exact hv u

/-- Projection `projS` of `TM` onto `D` along `D' ⊕ ℝζ`. -/
def projS (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.id ℝ (TangentSpace I x) -
    ∑ i, (C.oneFormU i x).smulRight (C.U i x) - (C.η x).smulRight (C.ζ x)

theorem projS_def (x : M) :
    C.projS x = ContinuousLinearMap.id ℝ (TangentSpace I x) -
      ∑ i, (C.oneFormU i x).smulRight (C.U i x) - (C.η x).smulRight (C.ζ x) := by rfl

@[grind =] theorem projS_apply (x : M) (u : TangentSpace I x) :
    C.projS x u = u - ∑ i, C.oneFormU i x u • C.U i x - C.η x u • C.ζ x := by simp [projS_def]

theorem projS_mem_distD (x : M) (u : TangentSpace I x) : C.projS x u ∈ C.distD x := by
  have heq : C.projS x u = (C.radProj x u + ∑ i, C.oneFormV i x u • C.V i x) + C.projD0 x u := by
    rw [C.projS_apply]; dsimp only [projD0]; rw [C.screenProj_apply, C.radProj_apply]; abel
  rw [heq, distD_def]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.add_mem _
      (Submodule.mem_sup_left (C.radProj_mem_radicalSubspace x u))
      (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))))
    (Submodule.mem_sup_right (C.projD0_mem_distD0 x u))

theorem mem_distD_iff (x : M) (u : TangentSpace I x) :
    u ∈ C.distD x ↔ (∀ i, C.oneFormU i x u = 0) ∧ C.η x u = 0 := by
  refine ⟨fun hu ↦ ?_, fun ⟨hu, hη⟩ ↦ ?_⟩
  · rcases Submodule.mem_sup.mp hu with ⟨u₁₂, hu₁₂, u₀, hu₀, rfl⟩
    rcases Submodule.mem_sup.mp hu₁₂ with ⟨ur, hur, uV, huV, rfl⟩
    obtain ⟨cV, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huV
    obtain ⟨-, hu₀U, -, hu₀η⟩ := (C.mem_distD0_iff x u₀).mp hu₀
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hur0 : C.oneFormU i x ur = 0 := by
        rw [C.oneFormU_apply]; exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left hur _
      simp [map_add, map_sum, map_smul, hur0, hu₀U i]
    · have hurη : C.η x ur = 0 := by
        rw [C.η_eq_inducedMetric_ζ_right]
        exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left hur (C.ζ x)
      simp [map_add, map_sum, map_smul, hurη, hu₀η]
  · have hself : C.projS x u = u := by simp [C.projS_apply, hu, hη]
    exact hself ▸ C.projS_mem_distD x u

theorem projS_eq_self_iff (x : M) (u : TangentSpace I x) :
    C.projS x u = u ↔ u ∈ C.distD x := by
  refine ⟨fun h ↦ h ▸ C.projS_mem_distD x u, fun hu ↦ ?_⟩
  obtain ⟨huU, huη⟩ := (C.mem_distD_iff x u).mp hu
  simp [C.projS_apply, huU, huη]

theorem projS_eq_self_of_mem_distD {x : M} {u : TangentSpace I x} (hu : u ∈ C.distD x) :
    C.projS x u = u := (C.projS_eq_self_iff x u).mpr hu

@[simp, grind =] theorem projS_idem (x : M) (u : TangentSpace I x) :
    C.projS x (C.projS x u) = C.projS x u := (C.projS_eq_self_iff x _).mpr (C.projS_mem_distD x u)

@[simp, grind =] theorem projS_U (i : Fin r) (x : M) : C.projS x (C.U i x) = 0 := by
  simp [C.projS_apply]

@[simp, grind =] theorem projS_ζ (x : M) : C.projS x (C.ζ x) = 0 := by simp [C.projS_apply]

@[simp, grind =] theorem projS_V (i : Fin r) (x : M) : C.projS x (C.V i x) = C.V i x := by
  simp [C.projS_apply]

@[simp, grind =] theorem projS_ξ (i : Fin r) (x : M) : C.projS x (C.ξ i x) = C.ξ i x := by
  simp [C.projS_apply]

/-- The induced `(1, 1)`-tensor field `φ` on `M` satisfying `φ̄ X = φ X + ∑_i u_i(X) N_i`. -/
def φ (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (C.tangentialProj x).comp ((S.φCLM (C.f x)).comp (mfderiv I J C.f x))

theorem φ_def (x : M) :
    C.φ x = (C.tangentialProj x).comp ((S.φCLM (C.f x)).comp (mfderiv I J C.f x)) := by rfl

@[grind =] theorem φ_apply (x : M) (u : TangentSpace I x) :
    C.φ x u = C.tangentialProj x (S.φ (C.f x) (mfderiv I J C.f x u)) := by rw [φ_def]; rfl

/-- Ambient decomposition `φ̄(df u) = df(φ u) + ∑_i u_i(u) N_i`. -/
theorem ambient_φ_eq (x : M) (u : TangentSpace I x) :
    S.φ (C.f x) (mfderiv I J C.f x u) =
      mfderiv I J C.f x (C.φ x u) + ∑ i, C.oneFormU i x u • C.N i x := by
  have h := C.eq_mfderiv_tangentialProj_add x (S.φ (C.f x) (mfderiv I J C.f x u))
  rw [← C.φ_apply] at h
  refine h.trans (congrArg (mfderiv I J C.f x (C.φ x u) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
  have hpair : S.metric (C.f x) (S.φ (C.f x) (mfderiv I J C.f x u))
      (mfderiv I J C.f x (C.ξ i x)) = C.oneFormU i x u := by
    rw [S.metric_φ_left, C.oneFormU_apply, inducedMetricCLM_apply, C.mfderiv_V, map_neg]
  rw [hpair]

/-- Compatibility `df(φ u) = φ̄(df(projS u))` relating `φ` to `φ̄ ∘ projS`. -/
theorem mfderiv_φ_eq_φ_projS (x : M) (u : TangentSpace I x) :
    mfderiv I J C.f x (C.φ x u) = S.φ (C.f x) (mfderiv I J C.f x (C.projS x u)) := by
  have hmf : mfderiv I J C.f x (C.projS x u) =
      mfderiv I J C.f x u - ∑ i, C.oneFormU i x u • mfderiv I J C.f x (C.U i x) -
        C.η x u • S.ζ (C.f x) := by
    rw [C.projS_apply, map_sub, map_sub, map_sum, map_smul, C.mfderiv_ζ]; simp_rw [map_smul]
  rw [hmf, map_sub, map_sub, map_smul, S.φ_ζ, smul_zero, sub_zero, map_sum]
  simp_rw [map_smul, C.φ_mfderiv_U]
  rw [C.ambient_φ_eq, add_sub_cancel_right]

@[simp, grind =] theorem η_φ (x : M) (u : TangentSpace I x) : C.η x (C.φ x u) = 0 := by
  rw [C.η_apply, C.mfderiv_φ_eq_φ_projS, S.η_φ]

@[simp, grind =] theorem φ_ζ (x : M) : C.φ x (C.ζ x) = 0 := by
  rw [C.φ_apply, C.mfderiv_ζ, S.φ_ζ, map_zero]

@[simp, grind =] theorem φ_U (i : Fin r) (x : M) : C.φ x (C.U i x) = 0 := by
  rw [C.φ_apply, C.φ_mfderiv_U, C.tangentialProj_N]

@[simp, grind =] theorem φ_ξ (i : Fin r) (x : M) : C.φ x (C.ξ i x) = -C.V i x := by
  rw [C.φ_apply, C.V_def, neg_neg]

@[simp, grind =] theorem φ_V (i : Fin r) (x : M) : C.φ x (C.V i x) = C.ξ i x := by
  rw [C.φ_apply, C.φ_mfderiv_V, C.tangentialProj_mfderiv]

@[simp, grind =] theorem oneFormTheta_φ (i : Fin r) (x : M) (u : TangentSpace I x) :
    C.oneFormTheta i x (C.φ x u) = C.oneFormV i x u := by
  have h := congrArg (fun w ↦ S.metric (C.f x) w (C.N i x)) (C.ambient_φ_eq x u)
  simp only [map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply,
    C.metric_N_N, smul_zero, Finset.sum_const_zero, add_zero] at h
  rw [C.oneFormTheta_apply, ← h, S.metric_φ_left, C.oneFormV_apply, inducedMetricCLM_apply,
    C.mfderiv_U, map_neg]

@[simp, grind =] theorem oneFormU_φ (i : Fin r) (x : M) (u : TangentSpace I x) :
    C.oneFormU i x (C.φ x u) = 0 := by
  rw [C.oneFormU_apply, inducedMetricCLM_apply, C.mfderiv_φ_eq_φ_projS, C.mfderiv_V, map_neg,
    S.metric_φ_φ', C.η_mfderiv_ξ, mul_zero, sub_zero, neg_eq_zero]
  exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right _ (C.ξ_mem_radicalSubspace i x)

@[simp, grind =] theorem oneFormV_φ (i : Fin r) (x : M) (u : TangentSpace I x) :
    C.oneFormV i x (C.φ x u) = -C.oneFormTheta i x u := by
  rw [C.oneFormV_apply, inducedMetricCLM_apply, C.mfderiv_φ_eq_φ_projS, C.mfderiv_U, map_neg,
    S.metric_φ_φ', C.η_N, mul_zero, sub_zero, ← C.oneFormTheta_apply, C.projS_apply, map_sub,
    map_sub, map_sum, map_smul, C.oneFormTheta_ζ, smul_zero, sub_zero]
  simp [C.oneFormTheta_U]

/-- `D_0` is an almost complex distribution with respect to `φ̄` (`φ u ∈ D_0`, `df(φ u) = φ̄(df u)`,
and `φ(φ u) = -u`). -/
theorem φ_mem_distD0 {x : M} {u : TangentSpace I x} (hu : u ∈ C.distD0 x) :
    C.φ x u ∈ C.distD0 x ∧ mfderiv I J C.f x (C.φ x u) = S.φ (C.f x) (mfderiv I J C.f x u) ∧
      C.φ x (C.φ x u) = -u := by
  obtain ⟨hus, huU, huV, huη⟩ := (C.mem_distD0_iff x u).mp hu
  have hmf : mfderiv I J C.f x (C.φ x u) = S.φ (C.f x) (mfderiv I J C.f x u) := by
    rw [C.ambient_φ_eq]; simp [huU]
  have hmem : C.φ x u ∈ C.distD0 x := by
    rw [C.mem_distD0_iff]
    refine ⟨(C.mem_screen_iff_oneFormTheta_eq_zero x _).mpr fun i ↦ by rw [C.oneFormTheta_φ, huV i],
      fun i ↦ C.oneFormU_φ i x u,
      fun i ↦ by rw [C.oneFormV_φ, C.oneFormTheta_eq_zero_of_mem_screen i hus, neg_zero],
      C.η_φ x u⟩
  have hsq : C.φ x (C.φ x u) = -u := by
    apply C.isImmersion.mfderiv_injective (by simp) x
    have hmf2 : mfderiv I J C.f x (C.φ x (C.φ x u)) = S.φ (C.f x) (mfderiv I J C.f x (C.φ x u)) :=
      by rw [C.ambient_φ_eq]; simp
    rw [hmf2, hmf, S.φ_apply_φ, ← C.η_apply, huη, zero_smul, add_zero, map_neg]
  exact ⟨hmem, hmf, hsq⟩

/-- Projection `projPBar` onto `D ⊕ D' = ker η` along `ℝζ`. -/
def projPBar (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.id ℝ (TangentSpace I x) - (C.η x).smulRight (C.ζ x)

theorem projPBar_def (x : M) :
    C.projPBar x = ContinuousLinearMap.id ℝ (TangentSpace I x) - (C.η x).smulRight (C.ζ x) := by
  rfl

@[grind =] theorem projPBar_apply (x : M) (u : TangentSpace I x) :
    C.projPBar x u = u - C.η x u • C.ζ x := by simp [projPBar_def]

theorem eq_projPBar_add_η_smul_ζ (x : M) (u : TangentSpace I x) :
    u = C.projPBar x u + C.η x u • C.ζ x := by rw [C.projPBar_apply, sub_add_cancel]

theorem projPBar_mem_distD_sup_distD' (x : M) (u : TangentSpace I x) :
    C.projPBar x u ∈ C.distD x ⊔ C.distD' x := by
  have heq : C.projPBar x u = C.projS x u + ∑ i, C.oneFormU i x u • C.U i x := by
    rw [C.projPBar_apply, C.projS_apply]; abel
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (C.projS_mem_distD x u))
    (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))

theorem mem_distD_sup_distD'_iff_η_eq_zero (x : M) (u : TangentSpace I x) :
    u ∈ C.distD x ⊔ C.distD' x ↔ C.η x u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hη ↦ ?_⟩
  · rcases Submodule.mem_sup.mp hu with ⟨uD, huD, uD', huD', rfl⟩
    obtain ⟨cU, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huD'
    have hDη := ((C.mem_distD_iff x uD).mp huD).2
    simp [map_add, map_sum, map_smul, hDη]
  · have hself : C.projPBar x u = u := by simp [C.projPBar_apply, hη]
    exact hself ▸ C.projPBar_mem_distD_sup_distD' x u

/-- Direct-sum decomposition `TM = (D ⊕ D') ⊥ ℝζ` and disjointness `D ∩ D' = {0}`. -/
theorem isCompl_distD_sup_distD'_ζ (x : M) :
    Disjoint (C.distD x) (C.distD' x) ∧ IsCompl (C.distD x ⊔ C.distD' x) (ℝ ∙ C.ζ x) := by
  refine ⟨Submodule.disjoint_def.mpr fun u huD huD' ↦ ?_,
    IsCompl.of_eq ?_ (Submodule.eq_top_iff'.mpr fun u ↦ ?_)⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huD'
    have huU := ((C.mem_distD_iff x _).mp huD).1
    have hc (j : Fin r) : c j = 0 := by simpa [map_sum, map_smul] using huU j
    simp [hc]
  · rw [eq_bot_iff]; intro u ⟨hu1, hu2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu2
    have h0 := (C.mem_distD_sup_distD'_iff_η_eq_zero x (c • C.ζ x)).mp hu1
    rw [map_smul, C.η_ζ, smul_eq_mul, mul_one] at h0; simp [h0]
  · rw [C.eq_projPBar_add_η_smul_ζ x u]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (C.projPBar_mem_distD_sup_distD' x u))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

@[simp, grind =] theorem η_projPBar (x : M) (u : TangentSpace I x) :
    C.η x (C.projPBar x u) = 0 :=
  (C.mem_distD_sup_distD'_iff_η_eq_zero x _).mp (C.projPBar_mem_distD_sup_distD' x u)

@[simp, grind =] theorem projPBar_idem (x : M) (u : TangentSpace I x) :
    C.projPBar x (C.projPBar x u) = C.projPBar x u := by
  rw [C.projPBar_apply, C.η_projPBar, zero_smul, sub_zero]

@[simp, grind =] theorem projPBar_ζ (x : M) : C.projPBar x (C.ζ x) = 0 := by simp [C.projPBar_apply]

@[simp, grind =] theorem projPBar_ξ (i : Fin r) (x : M) : C.projPBar x (C.ξ i x) = C.ξ i x := by
  simp [C.projPBar_apply]

@[simp, grind =] theorem projPBar_U (i : Fin r) (x : M) : C.projPBar x (C.U i x) = C.U i x := by
  simp [C.projPBar_apply]

@[simp, grind =] theorem projPBar_V (i : Fin r) (x : M) : C.projPBar x (C.V i x) = C.V i x := by
  simp [C.projPBar_apply]

theorem screenProj_projPBar (x : M) (u : TangentSpace I x) :
    C.screenProj x (C.projPBar x u) = C.projPBar x (C.screenProj x u) := by
  rw [C.projPBar_apply, C.projPBar_apply, map_sub, map_smul, C.screenProj_ζ, C.η_screenProj]

/-- Contact locally screen conformal rigging with explicit smooth conformal factors `φ_i`:
`h^*_i(P̃ u, P̃(P v)) = φ_i h^l_i(P̃ u, P̃ v)` for all `i, x, u, v`. -/
def IsContactScreenConformalWith (φ : Fin r → M → ℝ) : Prop :=
  (∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
    ∀ (i : Fin r) (x : M) (u v : TangentSpace I x),
      C.screenSecondFundForm i x (C.projPBar x u) (C.projPBar x (C.screenProj x v)) =
        φ i x * C.nullSecondFundForm i x (C.projPBar x u) (C.projPBar x v)

/-- `M` is contact locally screen conformal if there exist smooth functions `φ_i` satisfying
`IsContactScreenConformalWith φ`. -/
def IsContactScreenConformal : Prop := ∃ φ, C.IsContactScreenConformalWith φ

theorem isContactScreenConformalWith_def (φ : Fin r → M → ℝ) :
    C.IsContactScreenConformalWith φ ↔
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
        ∀ (i : Fin r) (x : M) (u v : TangentSpace I x),
          C.screenSecondFundForm i x (C.projPBar x u) (C.projPBar x (C.screenProj x v)) =
            φ i x * C.nullSecondFundForm i x (C.projPBar x u) (C.projPBar x v) := by rfl

@[simp, grind =] theorem isContactScreenConformalWith_iff (φ : Fin r → M → ℝ) :
    C.IsContactScreenConformalWith φ ↔
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
        ∀ (i : Fin r) (x : M) (u v : TangentSpace I x),
          C.screenSecondFundForm i x (C.projPBar x u) (C.projPBar x (C.screenProj x v)) =
            φ i x * C.nullSecondFundForm i x (C.projPBar x u) (C.projPBar x v) := Iff.rfl

theorem isContactScreenConformal_def :
    C.IsContactScreenConformal ↔ ∃ φ, C.IsContactScreenConformalWith φ := by rfl

@[simp, grind =] theorem isContactScreenConformal_iff :
    C.IsContactScreenConformal ↔ ∃ φ, C.IsContactScreenConformalWith φ := Iff.rfl

/-- Left-hand side of the conformal-factor differential equation:
`(ξ_j φ_i) h^l_i(V_i, U_i) - ∑_k (φ_k τ_{ik}(ξ_j) + φ_i τ_{ki}(ξ_j)) h^l_k(V_i, U_i)`. -/
def conformalFactorDiffEqLHS (φ : Fin r → M → ℝ) (i j : Fin r) (x : M) : ℝ :=
  mvfderiv I (φ i) x (C.ξ j x) * C.nullSecondFundForm i x (C.V i x) (C.U i x) -
    ∑ k, (φ k x * C.transversalForm i k x (C.ξ j x) +
      φ i x * C.transversalForm k i x (C.ξ j x)) *
      C.nullSecondFundForm k x (C.V i x) (C.U i x)

theorem conformalFactorDiffEqLHS_def (φ : Fin r → M → ℝ) (i j : Fin r) (x : M) :
    C.conformalFactorDiffEqLHS φ i j x =
      mvfderiv I (φ i) x (C.ξ j x) * C.nullSecondFundForm i x (C.V i x) (C.U i x) -
        ∑ k, (φ k x * C.transversalForm i k x (C.ξ j x) +
          φ i x * C.transversalForm k i x (C.ξ j x)) *
          C.nullSecondFundForm k x (C.V i x) (C.U i x) := by rfl

end Algebraic

/-! ### 4. Smoothness and Indefinite Sasakian Submanifold Identities -/

section SmoothAndSasakian

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsNormableSpaceTangentMSas (x : M) :
    IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

local instance instIsNormableSpaceTangentNSas (y : N) :
    IsNormableSpace ℝ (TangentSpace J y) :=
  instIsNormableSpaceTangentSpace J y

variable {S : IndefiniteAlmostContactMetricStructure J N} {r : ℕ}
  (C : ContactCoisotropicRigging (I := I) (M := M) S r)

local instance instContMDiffVectorBundlePullbackSas :
    ContMDiffVectorBundle ∞ EN (PullbackAmbientTangent (I := I) (J := J) C.f) I := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I C.f

omit [FiniteDimensional ℝ EM] in
private lemma contMDiff_pullback_ζ :
    ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) C.f) x
        (S.ζ (C.f x))) := fun x ↦ by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact (Bundle.Pullback.contMDiffAt_iff C.f (C.f.contMDiff x)).mpr
    ⟨contMDiffAt_id, (S.contMDiff_ζ (C.f x)).comp x (C.f.contMDiff x)⟩

omit [FiniteDimensional ℝ EM] in
private lemma contMDiffOn_pullback_φ_apply {U : Set M} (hU : IsOpen U)
    {s : Π y : M, PullbackAmbientTangent (I := I) (J := J) C.f y}
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) C.f) y (s y)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) C.f) y
        (S.φ (C.f y) (s y))) U := fun x hx ↦ by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have hlift := (Bundle.Pullback.contMDiff_lift (F := EN) (E := TangentSpace J) C.f
    C.f.contMDiff).comp_contMDiffOn hs
  have hφ : ContMDiffOn I (J.prod 𝓘(ℝ, EN →L[ℝ] EN)) ∞
      (fun y ↦ TotalSpace.mk' (EN →L[ℝ] EN)
        (E := fun z : N ↦ TangentSpace J z →L[ℝ] TangentSpace J z) (C.f y) (S.φCLM (C.f y))) U :=
    (S.contMDiff_φ.comp C.f.contMDiff).contMDiffOn
  have happly := (hφ.clm_bundle_apply hlift x hx).contMDiffAt (hU.mem_nhds hx)
  exact ((Bundle.Pullback.contMDiffAt_iff C.f (C.f.contMDiff x)).mpr
    ⟨contMDiffAt_id, happly⟩).contMDiffWithinAt

omit [FiniteDimensional ℝ EM] in
private lemma contMDiff_pullback_φ_apply
    {s : Π y : M, PullbackAmbientTangent (I := I) (J := J) C.f y}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) C.f) y (s y))) :
    ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) C.f) y
        (S.φ (C.f y) (s y))) := by
  rw [← contMDiffOn_univ]; exact C.contMDiffOn_pullback_φ_apply isOpen_univ hs.contMDiffOn

private lemma contMDiffOn_localFrame (x₀ : M) (j : Fin (Module.finrank ℝ EM)) :
    CMDiff[(trivializationAt EM (TangentSpace I : M → Type _) x₀).baseSet] ∞
      (T% ((trivializationAt EM (TangentSpace I : M → Type _) x₀).localFrame
        (Module.finBasis ℝ EM) j)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact (trivializationAt EM (TangentSpace I : M → Type _) x₀).contMDiffOn_localFrame_baseSet
    (I := I) ∞ (Module.finBasis ℝ EM) j

private lemma contMDiff_covector_of_metric_right
    {Φ : Π y : M, TangentSpace I y →L[ℝ] ℝ} {W : Π y : M, TangentSpace I y}
    (hW : CMDiff ∞ (T% W))
    (hΦ : ∀ y u, Φ y u = inducedMetricCLM S.metric C.f y u (W y)) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (Φ x)) :=
  contMDiff_covector_of_localFrame fun x₀ j ↦
    (contMDiffOn_metric_pullback le_rfl S.metric C.f
      (contMDiffOn_pushforward_section le_rfl C.f
        (trivializationAt EM (TangentSpace I : M → Type _) x₀).open_baseSet
        (contMDiffOn_localFrame x₀ j))
      (contMDiff_pushforward_section le_rfl C.f hW).contMDiffOn).congr fun y _ ↦ hΦ y _

theorem contMDiff_ζ : CMDiff ∞ (T% C.ζ) :=
  C.contMDiff_tangentialProj_apply le_rfl C.contMDiff_pullback_ζ

theorem mdifferentiableAt_ζ (x : M) : MDiffAt (T% C.ζ) x :=
  (C.contMDiff_ζ x).mdifferentiableAt (by simp)

theorem contMDiff_η :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (C.η x)) :=
  C.contMDiff_covector_of_metric_right C.contMDiff_ζ C.η_eq_inducedMetric_ζ_right

theorem mdifferentiableAt_η_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ C.η y (Y y)) x := by
  rw [show (fun y ↦ C.η y (Y y)) = fun y ↦ inducedMetricCLM S.metric C.f y (C.ζ y) (Y y) from
    funext fun y ↦ C.η_eq_inducedMetric_ζ_left y (Y y)]
  exact mdifferentiableAt_inducedMetricCLM_apply S.metric C.f (C.mdifferentiableAt_ζ x) hY

theorem contMDiff_U (i : Fin r) : CMDiff ∞ (T% (C.U i)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact (C.contMDiff_tangentialProj_apply le_rfl
    (C.contMDiff_pullback_φ_apply (C.contMDiff_N i))).neg_section

theorem contMDiff_V (i : Fin r) : CMDiff ∞ (T% (C.V i)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact (C.contMDiff_tangentialProj_apply le_rfl
    (C.contMDiff_pullback_φ_apply
      (contMDiff_pushforward_section le_rfl C.f (C.contMDiff_ξ i)))).neg_section

theorem mdifferentiableAt_U (i : Fin r) (x : M) : MDiffAt (T% (C.U i)) x :=
  (C.contMDiff_U i x).mdifferentiableAt (by simp)

theorem mdifferentiableAt_V (i : Fin r) (x : M) : MDiffAt (T% (C.V i)) x :=
  (C.contMDiff_V i x).mdifferentiableAt (by simp)

theorem contMDiff_oneFormU (i : Fin r) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (C.oneFormU i x)) :=
  C.contMDiff_covector_of_metric_right (C.contMDiff_V i) (C.oneFormU_apply i)

theorem contMDiff_oneFormV (i : Fin r) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (C.oneFormV i x)) :=
  C.contMDiff_covector_of_metric_right (C.contMDiff_U i) (C.oneFormV_apply i)

private lemma contMDiffOn_η_smul_ζ {U : Set M} (hU : IsOpen U) {X : Π y : M, TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) :
    CMDiff[U] ∞ (T% (fun y ↦ C.η y (X y) • C.ζ y)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact ((contMDiffOn_metric_pullback le_rfl S.metric C.f C.contMDiff_pullback_ζ.contMDiffOn
    (contMDiffOn_pushforward_section le_rfl C.f hU hX)).congr
    (fun y _ ↦ by rw [C.η_apply, ← S.metric_ζ_left])).smul_section C.contMDiff_ζ.contMDiffOn

theorem contMDiff_projS :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (C.projS x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine contMDiff_endomorphism_of_localFrame fun x₀ j ↦ ?_
  have hX := contMDiffOn_localFrame (I := I) x₀ j
  have hopen := (trivializationAt EM (TangentSpace I : M → Type _) x₀).open_baseSet
  have hsum : CMDiff[_] ∞ (T% (fun y ↦ ∑ i, C.oneFormU i y
      ((trivializationAt EM (TangentSpace I) x₀).localFrame (Module.finBasis ℝ EM) j y) •
        C.U i y)) :=
    ContMDiffOn.sum_section fun i _ ↦
      (((contMDiffOn_metric_pullback le_rfl S.metric C.f
        (contMDiffOn_pushforward_section le_rfl C.f hopen hX)
        (contMDiff_pushforward_section le_rfl C.f (C.contMDiff_V i)).contMDiffOn).congr
        fun y _ ↦ C.oneFormU_apply i y _).smul_section (C.contMDiff_U i).contMDiffOn)
  exact ((hX.sub_section hsum).sub_section (C.contMDiffOn_η_smul_ζ hopen hX)).congr
    fun y _ ↦ by simp [C.projS_apply]

theorem contMDiff_φ :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (C.φ x)) :=
  contMDiff_endomorphism_of_localFrame fun x₀ j ↦
    (C.contMDiffOn_tangentialProj_apply le_rfl
      (trivializationAt EM (TangentSpace I : M → Type _) x₀).open_baseSet
      (C.contMDiffOn_pullback_φ_apply
        (trivializationAt EM (TangentSpace I : M → Type _) x₀).open_baseSet
        (contMDiffOn_pushforward_section le_rfl C.f
          (trivializationAt EM (TangentSpace I : M → Type _) x₀).open_baseSet
          (contMDiffOn_localFrame x₀ j)))).congr fun y _ ↦
      congrArg (TotalSpace.mk' EM y) (C.φ_apply y _).symm

theorem contMDiff_projPBar :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (C.projPBar x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact contMDiff_endomorphism_of_localFrame fun x₀ j ↦
    ((contMDiffOn_localFrame x₀ j).sub_section
      (C.contMDiffOn_η_smul_ζ (trivializationAt EM (TangentSpace I : M → Type _) x₀).open_baseSet
        (contMDiffOn_localFrame x₀ j))).congr fun y _ ↦ by simp [C.projPBar_apply]

theorem mdifferentiableAt_projPBar_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% (fun y ↦ C.projPBar y (Y y))) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact ((C.contMDiff_projPBar x).mdifferentiableAt (by simp)).clm_bundle_apply hY

omit [FiniteDimensional ℝ EM] in
private lemma covBar_neg {s : Π y : M, PullbackAmbientTangent C.f y} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y (s y)) x)
    (u : TangentSpace I x) :
    C.covBar (-s) x u = -C.covBar s x u := by
  let cNeg : M → ℝ := fun _ ↦ -1
  have hsmul : (-s : Π y : M, PullbackAmbientTangent C.f y) = cNeg • s :=
    funext fun _ ↦ (neg_one_smul ℝ _).symm
  rw [hsmul, C.covBar.isCovariantDerivativeOnUniv.leibniz hs mdifferentiableAt_const trivial]
  simp [mvfderiv_const]

omit [FiniteDimensional ℝ EM] in
private lemma covBar_ζ_eq (hSas : S.IsIndefiniteSasakian) (x : M) (u : TangentSpace I x) :
    C.covBar (fun y ↦ (S.ζ (C.f y) : PullbackAmbientTangent C.f y)) x u =
      -S.φ (C.f x) (mfderiv I J C.f x u) := by
  rw [C.covBar_def, ← S.cov_def]
  exact (CovariantDerivative.pullback_comp_apply S.cov C.f
    (C.f.contMDiff.mdifferentiable (by simp) x) (S.mdifferentiableAt_ζ (C.f x)) u).trans
    (hSas.covDeriv_ζ (C.f x) (mfderiv I J C.f x u))

omit [FiniteDimensional ℝ EM] in
private lemma covBar_φ_apply (hSas : S.IsIndefiniteSasakian)
    {s : Π y : M, PullbackAmbientTangent C.f y} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y (s y)) x)
    (u : TangentSpace I x) :
    C.covBar (fun y ↦ (S.φ (C.f y) (s y) : PullbackAmbientTangent C.f y)) x u =
      S.φ (C.f x) (C.covBar s x u) +
        S.metric (C.f x) (mfderiv I J C.f x u) (s x) • S.ζ (C.f x) -
        S.η (C.f x) (s x) • mfderiv I J C.f x u := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt EN (TangentSpace J) (C.f x)
  let b := Module.finBasis ℝ EN
  have hx : C.f x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (C.f x)
  have hfx : MDifferentiableAt I J C.f x := C.f.contMDiff.mdifferentiable (by simp) x
  let c : Fin (Module.finrank ℝ EN) → M → ℝ :=
    fun i y ↦ b.coord i (e.continuousLinearMapAt ℝ (C.f y) (s y))
  have hg : MDifferentiableAt I 𝓘(ℝ, EN) (fun y ↦ e.continuousLinearMapAt ℝ (C.f y) (s y)) x :=
    ((mdifferentiableAt_section (IB := I) (F := EN) (s := s)).mp hs).congr_of_eventuallyEq
      (Filter.eventually_of_mem
        (C.f.contMDiff.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx))
        fun y hy ↦ e.continuousLinearMapAt_apply_of_mem ℝ hy (s y))
  have hc (i) : MDiffAt (c i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hg
  let fr : Fin (Module.finrank ℝ EN) → Π y : M, PullbackAmbientTangent C.f y :=
    fun i y ↦ e.localFrame b i (C.f y)
  let φfr : Fin (Module.finrank ℝ EN) → Π y : M, PullbackAmbientTangent C.f y :=
    fun i y ↦ S.φ (C.f y) (e.localFrame b i (C.f y))
  have hfrN (i) : MDiffAt (T% (e.localFrame b i)) (C.f x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hx)
  have hφfrN (i) : MDiffAt (T% (fun z ↦ S.φ z (e.localFrame b i z))) (C.f x) :=
    S.mdifferentiableAt_φ_apply (hfrN i)
  have hfr (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y (fr i y)) x :=
    (mdifferentiableAt_section (IB := I) (F := EN) (s := fr i)).mpr
      (((mdifferentiableAt_section (IB := J) (F := EN)
        (s := e.localFrame b i)).mp (hfrN i)).comp x hfx)
  have hφfr (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y (φfr i y)) x :=
    (mdifferentiableAt_section (IB := I) (F := EN) (s := φfr i)).mpr
      (((mdifferentiableAt_section (IB := J) (F := EN)
        (s := fun z ↦ S.φ z (e.localFrame b i z))).mp (hφfrN i)).comp x hfx)
  have heq_s : ∀ᶠ y in 𝓝 x, s y = (∑ i, c i • fr i) y := by
    filter_upwards [C.f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx)] with y hy
    simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (s y : TangentSpace J _)
  let sφ : Π y : M, PullbackAmbientTangent C.f y := fun y ↦ S.φ (C.f y) (s y)
  have heq_sφ : ∀ᶠ y in 𝓝 x, sφ y = (∑ i, c i • φfr i) y := by
    filter_upwards [C.f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx)] with y hy
    have hsy : (s y : TangentSpace J (C.f y)) = ∑ i, c i y • e.localFrame b i (C.f y) :=
      b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (s y : TangentSpace J _)
    simp only [Finset.sum_apply]
    change @Eq (TangentSpace J (C.f y)) (S.φ (C.f y) (s y : TangentSpace J (C.f y)))
      (∑ i, c i y • S.φ (C.f y) (e.localFrame b i (C.f y)))
    rw [hsy, map_sum]; simp [map_smul]
  have hsum_s : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y ((∑ i, c i • fr i) y)) x := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ c i • fr i) (s := Finset.univ) fun i _ ↦ (hc i).smul_section (hfr i)
  have hsum_sφ : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y ((∑ i, c i • φfr i) y)) x := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ c i • φfr i) (s := Finset.univ) fun i _ ↦ (hc i).smul_section (hφfr i)
  have hsφ : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y (sφ y)) x :=
    hsum_sφ.congr_of_eventuallyEq (heq_sφ.mono fun y hy ↦ congrArg (TotalSpace.mk' EN y) hy)
  let u_fr (i) : TangentSpace J (C.f x) := C.covBar (fr i) x u
  let u_φfr (i) : TangentSpace J (C.f x) := C.covBar (φfr i) x u
  have hcov_s : @Eq (TangentSpace J (C.f x)) (C.covBar s x u)
      (∑ i, (c i x • u_fr i + mvfderiv I (c i) x u • e.localFrame b i (C.f x))) := by
    have hpull : C.covBar s x u =
        ∑ i, (c i x • C.covBar (fr i) x u + mvfderiv I (c i) x u • fr i x) := by
      rw [C.covBar.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs hsum_s
          Filter.univ_mem heq_s,
        TauCeti.Manifold.covariantDerivative_sum C.covBar.isCovariantDerivativeOnUniv
          (Set.mem_univ x) (fun i _ ↦ (hc i).smul_section (hfr i))]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [C.covBar.isCovariantDerivativeOnUniv.leibniz (hfr i) (hc i)]; rfl
    exact hpull
  have hcov_sφ : @Eq (TangentSpace J (C.f x)) (C.covBar sφ x u)
      (∑ i, (c i x • u_φfr i +
        mvfderiv I (c i) x u • S.φ (C.f x) (e.localFrame b i (C.f x)))) := by
    have hpull : C.covBar sφ x u =
        ∑ i, (c i x • C.covBar (φfr i) x u + mvfderiv I (c i) x u • φfr i x) := by
      rw [C.covBar.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsφ hsum_sφ
          Filter.univ_mem heq_sφ,
        TauCeti.Manifold.covariantDerivative_sum C.covBar.isCovariantDerivativeOnUniv
          (Set.mem_univ x) (fun i _ ↦ (hc i).smul_section (hφfr i))]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [C.covBar.isCovariantDerivativeOnUniv.leibniz (hφfr i) (hc i)]; rfl
    exact hpull
  have hfr_eq (i) : u_φfr i = S.φ (C.f x) (u_fr i) +
      S.metric (C.f x) (mfderiv I J C.f x u) (e.localFrame b i (C.f x)) • S.ζ (C.f x) -
      S.η (C.f x) (e.localFrame b i (C.f x)) • mfderiv I J C.f x u := by
    have hp1 : u_φfr i = S.cov (fun z ↦ S.φ z (e.localFrame b i z)) (C.f x) (mfderiv I J C.f x u) :=
      by dsimp only [u_φfr]; rw [C.covBar_def, ← S.cov_def]
         exact CovariantDerivative.pullback_comp_apply S.cov C.f hfx (hφfrN i) u
    have hp2 : u_fr i = S.cov (e.localFrame b i) (C.f x) (mfderiv I J C.f x u) := by
      dsimp only [u_fr]; rw [C.covBar_def, ← S.cov_def]
      exact CovariantDerivative.pullback_comp_apply S.cov C.f hfx (hfrN i) u
    rw [hp1, hp2, hSas.cov_φ_apply (hfrN i) (mfderiv I J C.f x u)]
  have hsx : (s x : TangentSpace J (C.f x)) = ∑ i, c i x • e.localFrame b i (C.f x) :=
    b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hx (s x : TangentSpace J _)
  change @Eq (TangentSpace J (C.f x)) (C.covBar sφ x u)
    (S.φ (C.f x) (C.covBar s x u : TangentSpace J (C.f x)) +
      S.metric (C.f x) (mfderiv I J C.f x u) (s x : TangentSpace J (C.f x)) • S.ζ (C.f x) -
      S.η (C.f x) (s x : TangentSpace J (C.f x)) • mfderiv I J C.f x u)
  rw [hcov_sφ, hcov_s, hsx, map_sum, map_sum, map_sum, Finset.sum_smul, Finset.sum_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfr_eq i, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_smul, mul_smul]
  module

omit [FiniteDimensional ℝ EM] in
private lemma ambient_covBar_U_eq (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M)
    (u : TangentSpace I x) :
    @Eq (TangentSpace J (C.f x))
      (C.covBar (fun y ↦ (mfderiv I J C.f y (C.U i y) : PullbackAmbientTangent C.f y)) x u)
      (mfderiv I J C.f x
        (C.φ x (C.nullShapeOp i x u) + ∑ j, C.transversalForm i j x u • C.U j x -
          C.oneFormTheta i x u • C.ζ x) +
        ∑ j, C.screenSecondFundForm i x u (C.V j x) • C.N j x) := by
  let sU : Π y : M, PullbackAmbientTangent C.f y := fun y ↦ mfderiv I J C.f y (C.U i y)
  let sφN : Π y : M, PullbackAmbientTangent C.f y := fun y ↦ S.φ (C.f y) (C.N i y)
  have heq : sU = -sφN := funext fun y ↦ C.mfderiv_U i y
  have hsN : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y (C.N i y)) x :=
    (C.contMDiff_N i x).mdifferentiableAt (by simp)
  have hsφN : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y (sφN y)) x :=
    ((C.contMDiff_pullback_φ_apply (C.contMDiff_N i)) x).mdifferentiableAt (by simp)
  have hneg : @Eq (TangentSpace J (C.f x)) (C.covBar sU x u)
      (-(C.covBar sφN x u : TangentSpace J (C.f x))) := by
    rw [heq, C.covBar_neg hsφN u]
  rw [hneg, C.covBar_φ_apply hSas hsN u, C.weingarten_eq i x u, C.η_N, zero_smul, sub_zero,
    ← C.oneFormTheta_apply, ← C.mfderiv_ζ, map_add, map_neg, C.ambient_φ_eq, map_sum]
  have h1 (j : Fin r) :
      S.φ (C.f x) (C.transversalForm i j x u • C.N j x) =
        -(C.transversalForm i j x u • mfderiv I J C.f x (C.U j x)) := by
    rw [map_smul, C.mfderiv_U, smul_neg, neg_neg]
  have h2 (j : Fin r) :
      C.oneFormU j x (C.nullShapeOp i x u) = C.screenSecondFundForm i x u (C.V j x) := by
    rw [C.oneFormU_apply, C.screenSecondFundForm_apply]
  simp_rw [h1, h2, Finset.sum_neg_distrib]
  rw [map_sub, map_add, map_sum, map_smul]; simp_rw [map_smul]; abel

/-- Relation `h^l_j(u, U_i) = h^*_i(u, V_j)` (Eq. (2.19)). -/
theorem nullSecondFundForm_U_eq_screenSecondFundForm_V (hSas : S.IsIndefiniteSasakian)
    (i j : Fin r) (x : M) (u : TangentSpace I x) :
    C.nullSecondFundForm j x u (C.U i x) = C.screenSecondFundForm i x u (C.V j x) := by
  have h1 := C.gauss_eq (C.mdifferentiableAt_U i x) u
  have h2 := C.ambient_covBar_U_eq hSas i x u
  have hpair := congrArg (fun w ↦ S.metric (C.f x) w (mfderiv I J C.f x (C.ξ j x)))
    (h1.symm.trans h2)
  have htan (w : TangentSpace I x) :
      S.metric (C.f x) (mfderiv I J C.f x w) (mfderiv I J C.f x (C.ξ j x)) = 0 :=
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right w (C.ξ_mem_radicalSubspace j x)
  simp only [map_add, add_apply, htan, zero_add, map_sum, FunLike.coe_sum, Finset.sum_apply,
    map_smul, smul_apply, smul_eq_mul, C.metric_N_ξ] at hpair
  simpa using hpair

omit [FiniteDimensional ℝ EM] in
/-- Induced covariant derivative `∇_u U_i = φ(A_{N_i} u) + ∑_j τ_{ij}(u) U_j - θ_i(u) ζ`
(Eq. (2.20)). -/
theorem inducedConnection_U (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M)
    (u : TangentSpace I x) :
    C.inducedConnection (C.U i) x u =
      C.φ x (C.nullShapeOp i x u) + ∑ j, C.transversalForm i j x u • C.U j x -
        C.oneFormTheta i x u • C.ζ x := by
  have h := congrArg (C.tangentialProj x) (C.ambient_covBar_U_eq hSas i x u)
  rw [← C.inducedConnection_def, map_add, C.tangentialProj_mfderiv, map_sum] at h
  simpa [map_smul, C.tangentialProj_N] using h

omit [FiniteDimensional ℝ EM] in
private lemma ambient_covBar_V_eq (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M)
    (u : TangentSpace I x) :
    @Eq (TangentSpace J (C.f x))
      (C.covBar (fun y ↦ (mfderiv I J C.f y (C.V i y) : PullbackAmbientTangent C.f y)) x u)
      (mfderiv I J C.f x
        (C.φ x (C.screenShapeOp i x u) - ∑ j, C.transversalForm j i x u • C.V j x +
          ∑ j, C.nullSecondFundForm j x u (C.ξ i x) • C.U j x) +
        ∑ j, C.nullSecondFundForm i x u (C.V j x) • C.N j x) := by
  let sV : Π y : M, PullbackAmbientTangent C.f y := fun y ↦ mfderiv I J C.f y (C.V i y)
  let sξ : Π y : M, PullbackAmbientTangent C.f y := fun y ↦ mfderiv I J C.f y (C.ξ i y)
  let sφξ : Π y : M, PullbackAmbientTangent C.f y := fun y ↦ S.φ (C.f y) (sξ y)
  have heq : sV = -sφξ := funext fun y ↦ C.mfderiv_V i y
  have hsξ : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y (sξ y)) x :=
    (pushforward_coord_data C.f ((C.contMDiff_ξ i x).mdifferentiableAt (by simp))).2.2
  have hsφξ : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent C.f) y (sφξ y)) x :=
    ((C.contMDiff_pullback_φ_apply
      (contMDiff_pushforward_section le_rfl C.f (C.contMDiff_ξ i))) x).mdifferentiableAt (by simp)
  have hgξ : S.metric (C.f x) (mfderiv I J C.f x u) (sξ x) = 0 :=
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right u (C.ξ_mem_radicalSubspace i x)
  have hpos : @Eq (TangentSpace J (C.f x)) (C.covBar sφξ x u)
      (S.φ (C.f x) (C.covBar sξ x u)) := by
    have h := C.covBar_φ_apply hSas hsξ u
    rw [hgξ, zero_smul, add_zero, C.η_mfderiv_ξ, zero_smul, sub_zero] at h
    exact h
  have hneg : @Eq (TangentSpace J (C.f x)) (C.covBar sV x u)
      (-S.φ (C.f x) (C.covBar sξ x u)) := by
    have h1 : @Eq (TangentSpace J (C.f x)) (C.covBar sV x u)
        (@Neg.neg (TangentSpace J (C.f x)) _ (C.covBar sφξ x u)) := by
      rw [heq, C.covBar_neg hsφξ u]; rfl
    exact h1.trans (congrArg (@Neg.neg (TangentSpace J (C.f x)) _) hpos)
  rw [hneg, C.gauss_eq ((C.contMDiff_ξ i x).mdifferentiableAt (by simp)) u,
    C.radical_weingarten_eq i x u, map_add, map_sub, map_neg, map_add, map_sub, map_neg,
    C.ambient_φ_eq, map_sum, map_sum, map_sum]
  have h1 (j : Fin r) :
      S.φ (C.f x) (mfderiv I J C.f x (C.transversalForm j i x u • C.ξ j x)) =
        -(C.transversalForm j i x u • mfderiv I J C.f x (C.V j x)) := by
    rw [map_smul, map_smul, C.mfderiv_V, smul_neg, neg_neg]
  have h2 (j : Fin r) :
      S.φ (C.f x) (C.nullSecondFundForm j x u (C.ξ i x) • C.N j x) =
        -(C.nullSecondFundForm j x u (C.ξ i x) • mfderiv I J C.f x (C.U j x)) := by
    rw [map_smul, C.mfderiv_U, smul_neg, neg_neg]
  have h3 (j : Fin r) :
      C.oneFormU j x (C.screenShapeOp i x u) = C.nullSecondFundForm i x u (C.V j x) := by
    rw [C.oneFormU_apply]; exact C.metric_screenShapeOp_of_mem_screen i u (C.V_mem_screen j x)
  simp_rw [h1, h2, h3, Finset.sum_neg_distrib]
  rw [map_sub, map_sum, map_sum]; simp_rw [map_smul]; abel

/-- Symmetry `h^l_j(u, V_i) = h^l_i(u, V_j)` (Eq. (2.19)). -/
theorem nullSecondFundForm_V_comm (hSas : S.IsIndefiniteSasakian) (i j : Fin r) (x : M)
    (u : TangentSpace I x) :
    C.nullSecondFundForm j x u (C.V i x) = C.nullSecondFundForm i x u (C.V j x) := by
  have h1 := C.gauss_eq (C.mdifferentiableAt_V i x) u
  have h2 := C.ambient_covBar_V_eq hSas i x u
  have hpair := congrArg (fun w ↦ S.metric (C.f x) w (mfderiv I J C.f x (C.ξ j x)))
    (h1.symm.trans h2)
  have htan (w : TangentSpace I x) :
      S.metric (C.f x) (mfderiv I J C.f x w) (mfderiv I J C.f x (C.ξ j x)) = 0 :=
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right w (C.ξ_mem_radicalSubspace j x)
  simp only [map_add, add_apply, htan, zero_add, map_sum, FunLike.coe_sum, Finset.sum_apply,
    map_smul, smul_apply, smul_eq_mul, C.metric_N_ξ] at hpair
  simpa using hpair

/-- Full radical-`V` vanishing `h^l_k(ξ_j, V_l) = 0` for all `k, j, l`. -/
theorem nullSecondFundForm_ξ_V_all_eq_zero (hSas : S.IsIndefiniteSasakian) (k j l : Fin r)
    (x : M) : C.nullSecondFundForm k x (C.ξ j x) (C.V l x) = 0 := by
  have hskew (a b c : Fin r) :
      C.nullSecondFundForm a x (C.ξ b x) (C.V c x) +
        C.nullSecondFundForm b x (C.ξ a x) (C.V c x) = 0 := by
    rw [C.nullSecondFundForm_comm a x (C.ξ b x), C.nullSecondFundForm_comm b x (C.ξ a x)]
    exact C.nullSecondFundForm_ξ_add_eq_zero b a x (C.V c x)
  have h1 := hskew k j l
  have h2 := C.nullSecondFundForm_V_comm hSas l j x (C.ξ k x)
  have h3 := hskew l k j
  have h4 := C.nullSecondFundForm_V_comm hSas j k x (C.ξ l x)
  have h5 := hskew j l k
  have h6 := C.nullSecondFundForm_V_comm hSas k l x (C.ξ j x)
  linarith

/-- Diagonal radical-`V` vanishing `h^l_k(ξ_i, V_i) = 0`. -/
theorem nullSecondFundForm_ξ_V_eq_zero (hSas : S.IsIndefiniteSasakian) (k i : Fin r) (x : M) :
    C.nullSecondFundForm k x (C.ξ i x) (C.V i x) = 0 :=
  C.nullSecondFundForm_ξ_V_all_eq_zero hSas k i i x

omit [FiniteDimensional ℝ EM] in
/-- Induced covariant derivative `∇_u V_i = φ(A^*_{ξ_i} u) - ∑_j τ_{ji}(u) V_j +
∑_j h^l_j(u, ξ_i) U_j` (Eq. (2.21)). -/
theorem inducedConnection_V (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M)
    (u : TangentSpace I x) :
    C.inducedConnection (C.V i) x u =
      C.φ x (C.screenShapeOp i x u) - ∑ j, C.transversalForm j i x u • C.V j x +
        ∑ j, C.nullSecondFundForm j x u (C.ξ i x) • C.U j x := by
  have h := congrArg (C.tangentialProj x) (C.ambient_covBar_V_eq hSas i x u)
  rw [← C.inducedConnection_def, map_add, C.tangentialProj_mfderiv, map_sum] at h
  simpa [map_smul, C.tangentialProj_N] using h

omit [FiniteDimensional ℝ EM] in
/-- Contraction `η(∇_{ξ_j} U_l) = -δ_{lj}` (Eq. (3.16)). -/
theorem η_inducedConnection_U_ξ (hSas : S.IsIndefiniteSasakian) (l j : Fin r) (x : M) :
    C.η x (C.inducedConnection (C.U l) x (C.ξ j x)) = -if l = j then 1 else 0 := by
  rw [C.inducedConnection_U hSas l x (C.ξ j x)]
  simp only [map_sub, map_add, map_sum, map_smul, C.η_φ, C.η_U, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, add_zero, C.oneFormTheta_ξ, C.η_ζ, mul_one, zero_sub]

omit [FiniteDimensional ℝ EM] in
/-- Contraction `η(∇_{ξ_j} V_l) = 0` (Eq. (3.17)). -/
theorem η_inducedConnection_V_ξ (hSas : S.IsIndefiniteSasakian) (l j : Fin r) (x : M) :
    C.η x (C.inducedConnection (C.V l) x (C.ξ j x)) = 0 := by
  rw [C.inducedConnection_V hSas l x (C.ξ j x)]
  simp [map_sub, map_add, map_sum, map_smul]

omit [FiniteDimensional ℝ EM] in
/-- Induced covariant derivative `∇_u ζ = -φ u` on `M`. -/
theorem inducedConnection_ζ (hSas : S.IsIndefiniteSasakian) (x : M) (u : TangentSpace I x) :
    C.inducedConnection C.ζ x u = -C.φ x u := by
  have heq : (fun y ↦ (mfderiv I J C.f y (C.ζ y) : PullbackAmbientTangent C.f y)) =
      fun y ↦ S.ζ (C.f y) := funext C.mfderiv_ζ
  rw [C.inducedConnection_def, heq, C.covBar_ζ_eq hSas x u, map_neg, C.φ_apply]

/-- Null second fundamental form along `ζ`: `h^l_i(u, ζ) = -u_i(u)` (Eq. (2.22)). -/
theorem nullSecondFundForm_ζ (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M)
    (u : TangentSpace I x) :
    C.nullSecondFundForm i x u (C.ζ x) = -C.oneFormU i x u := by
  have heq : (fun y ↦ (mfderiv I J C.f y (C.ζ y) : PullbackAmbientTangent C.f y)) =
      fun y ↦ S.ζ (C.f y) := funext C.mfderiv_ζ
  rw [C.nullSecondFundForm_eq_metric_covBar i (C.mdifferentiableAt_ζ x) u, heq,
    C.covBar_ζ_eq hSas x u, map_neg, neg_apply, S.metric_φ_left, neg_neg, C.oneFormU_apply,
    inducedMetricCLM_apply, C.mfderiv_V, map_neg, neg_neg]

/-- Symmetric form `h^l_i(ζ, u) = -u_i(u)`. -/
theorem nullSecondFundForm_ζ_left (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M)
    (u : TangentSpace I x) :
    C.nullSecondFundForm i x (C.ζ x) u = -C.oneFormU i x u := by
  rw [C.nullSecondFundForm_comm, C.nullSecondFundForm_ζ hSas]

/-- Vanishing `h^l_i(ζ, ζ) = 0`. -/
theorem nullSecondFundForm_ζ_ζ (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M) :
    C.nullSecondFundForm i x (C.ζ x) (C.ζ x) = 0 := by
  rw [C.nullSecondFundForm_ζ hSas, C.oneFormU_ζ, neg_zero]

/-- Screen second fundamental form along `ζ`: `h^*_i(u, ζ) = -v_i(u)` (Eq. (2.22)). -/
theorem screenSecondFundForm_ζ (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M)
    (u : TangentSpace I x) :
    C.screenSecondFundForm i x u (C.ζ x) = -C.oneFormV i x u := by
  rw [← C.oneFormTheta_inducedConnection_of_mem_screen i (C.mdifferentiableAt_ζ x)
      (Filter.Eventually.of_forall C.ζ_mem_screen) u,
    C.inducedConnection_ζ hSas x u, map_neg, C.oneFormTheta_φ]

/-- Vanishing `h^*_i(ζ, ζ) = 0`. -/
theorem screenSecondFundForm_ζ_ζ (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M) :
    C.screenSecondFundForm i x (C.ζ x) (C.ζ x) = 0 := by
  rw [C.screenSecondFundForm_ζ hSas, C.oneFormV_ζ, neg_zero]

/-- Evaluation `h^*_i(ζ, V_j) = -δ_{ij}`. -/
theorem screenSecondFundForm_ζ_V (hSas : S.IsIndefiniteSasakian) (i j : Fin r) (x : M) :
    C.screenSecondFundForm i x (C.ζ x) (C.V j x) = -if i = j then 1 else 0 := by
  rw [← C.nullSecondFundForm_U_eq_screenSecondFundForm_V hSas, C.nullSecondFundForm_ζ_left hSas,
    C.oneFormU_U]
  simp [eq_comm]

omit [FiniteDimensional ℝ EM] in
/-- Covariant derivative `(∇_u η)(Y) = u(η Y) - η(∇_u Y) = ḡ(df u, φ̄(df Y_x))`. -/
theorem mvfderiv_η_sub_inducedConnection (hSas : S.IsIndefiniteSasakian)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ C.η y (Y y)) x u - C.η x (C.inducedConnection Y x u) =
      S.metric (C.f x) (mfderiv I J C.f x u) (S.φ (C.f x) (mfderiv I J C.f x (Y x))) := by
  have heq : (fun y ↦ C.η y (Y y)) =
      fun y ↦ S.metric (C.f y) (S.ζ (C.f y)) (mfderiv I J C.f y (Y y)) :=
    funext fun y ↦ by rw [C.η_apply, ← S.metric_ζ_left]
  have hm := mvfderiv_metric_pullback_eq S.metric C.f
    ((C.contMDiff_pullback_ζ x).mdifferentiableAt (by simp))
    (pushforward_coord_data C.f hY).2.2 u
  rw [heq, hm, ← C.covBar_def, C.covBar_ζ_eq hSas x u, C.gauss_eq hY u]
  simp only [map_neg, neg_apply, S.metric_φ_left, neg_neg, map_add, map_sum, map_smul,
    S.metric_ζ_left, C.η_N, smul_zero, Finset.sum_const_zero, add_zero, ← C.η_apply]
  ring

omit [FiniteDimensional ℝ EM] in
/-- Null shape-operator contraction `θ_i(A_{N_k} u) = -g(∇_u U_k, U_i)`. -/
theorem oneFormTheta_nullShapeOp_eq_neg_inducedMetric_U (hSas : S.IsIndefiniteSasakian)
    (i k : Fin r) (x : M) (u : TangentSpace I x) :
    C.oneFormTheta i x (C.nullShapeOp k x u) =
      -inducedMetricCLM S.metric C.f x (C.inducedConnection (C.U k) x u) (C.U i x) := by
  rw [← C.oneFormV_apply, C.inducedConnection_U hSas k x u, map_sub, map_add, C.oneFormV_φ,
    map_sum, map_smul, C.oneFormV_ζ, smul_zero, sub_zero]
  simp [C.oneFormV_U]

/-! ### 5. Projections onto `D ⊕ D'` and Expanded Contact Screen Conformality -/

/-- Projection identity `h^*_i(P̃ u, P̃(P v)) = h^*_i(u, v) - η(v) h^*_i(u, ζ) - η(u) h^*_i(ζ, v)`
(Eq. (3.3)). -/
theorem screenSecondFundForm_projPBar (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M)
    (u v : TangentSpace I x) :
    C.screenSecondFundForm i x (C.projPBar x u) (C.projPBar x (C.screenProj x v)) =
      C.screenSecondFundForm i x u v - C.η x v * C.screenSecondFundForm i x u (C.ζ x) -
        C.η x u * C.screenSecondFundForm i x (C.ζ x) v := by
  rw [C.projPBar_apply, C.projPBar_apply, C.η_screenProj]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    C.screenSecondFundForm_screenProj_right, C.screenSecondFundForm_ζ_ζ hSas, mul_zero, sub_zero]
  ring

/-- Projection identity `h^l_i(P̃ u, P̃ v) = h^l_i(u, v) - η(v) h^l_i(u, ζ) - η(u) h^l_i(ζ, v)`
(Eq. (3.4)). -/
theorem nullSecondFundForm_projPBar (hSas : S.IsIndefiniteSasakian) (i : Fin r) (x : M)
    (u v : TangentSpace I x) :
    C.nullSecondFundForm i x (C.projPBar x u) (C.projPBar x v) =
      C.nullSecondFundForm i x u v - C.η x v * C.nullSecondFundForm i x u (C.ζ x) -
        C.η x u * C.nullSecondFundForm i x (C.ζ x) v := by
  rw [C.projPBar_apply, C.projPBar_apply]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    C.nullSecondFundForm_ζ_ζ hSas, mul_zero, sub_zero]
  ring

/-- Expanded characterization of contact screen conformality on an indefinite Sasakian manifold
(Eq. (3.6)). -/
theorem isContactScreenConformalWith_iff_expanded (hSas : S.IsIndefiniteSasakian)
    (φ : Fin r → M → ℝ) :
    C.IsContactScreenConformalWith φ ↔
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) ∧
        ∀ (i : Fin r) (x : M) (u v : TangentSpace I x),
          C.screenSecondFundForm i x u (C.screenProj x v) =
            φ i x * (C.nullSecondFundForm i x u v + C.oneFormU i x u * C.η x v +
              C.oneFormU i x v * C.η x u) -
            C.oneFormV i x u * C.η x v + C.screenSecondFundForm i x (C.ζ x) v * C.η x u := by
  rw [C.isContactScreenConformalWith_def]
  refine and_congr_right' (forall_congr' fun i ↦ forall_congr' fun x ↦
    forall_congr' fun u ↦ forall_congr' fun v ↦ ?_)
  rw [C.screenSecondFundForm_projPBar hSas, C.nullSecondFundForm_projPBar hSas,
    C.screenSecondFundForm_ζ hSas, C.nullSecondFundForm_ζ hSas, C.nullSecondFundForm_ζ_left hSas,
    C.screenSecondFundForm_screenProj_right]
  constructor <;> intro h <;> linarith

/-- Under `IsContactScreenConformalWith φ` on an indefinite Sasakian manifold,
`h^l_k(ξ_j, U_l) = 0` for all `k, j, l`. -/
theorem nullSecondFundForm_ξ_U_eq_zero (hSas : S.IsIndefiniteSasakian) {φ : Fin r → M → ℝ}
    (hC : C.IsContactScreenConformalWith φ) (k j l : Fin r) (x : M) :
    C.nullSecondFundForm k x (C.ξ j x) (C.U l x) = 0 := by
  rw [C.nullSecondFundForm_U_eq_screenSecondFundForm_V hSas l k x (C.ξ j x)]
  have hconf := hC.2 l x (C.ξ j x) (C.V k x)
  rw [C.projPBar_ξ, C.screenProj_V, C.projPBar_V,
    C.nullSecondFundForm_ξ_V_all_eq_zero hSas l j k x, mul_zero] at hconf
  exact hconf

end SmoothAndSasakian

end ContactCoisotropicRigging

end Papers.arxiv_1911_02956

end
