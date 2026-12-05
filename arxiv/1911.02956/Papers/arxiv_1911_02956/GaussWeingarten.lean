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

public import Papers.arxiv_1911_02956.NullSubmanifold
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Gauss–Weingarten Equations and Induced Connections of Coisotropic Null Submanifolds

Formalizes in Lean with standard axioms the induced connection `∇`, screen connection `∇^*`, second
fundamental forms `h^l_i` and `h^*_i`, shape operators `A_{N_i}` and `A^*_{ξ_i}`, transversal
connection `1`-forms `τ_{ij}`, non-metricity of `∇`, metricity of `∇^*`, and shape-operator
symmetry and orthogonality relations for any coisotropic `r`-null rigging `CoisotropicNullRigging`.

All connection and tensor objects are constructed as genuine `CovariantDerivative` instances and
continuous multilinear bundle morphisms from `gBar.leviCivitaConnection.pullback I R.f` without
uninterpreted fields or auxiliary hypotheses.

## Main declarations

- `Papers.arxiv_1911_02956.CoisotropicNullRigging.covBar`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.tangentialProj`
- `Papers.arxiv_1911_02956.CoisotropicNullRigging.inducedConnection`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.nullSecondFundForm`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.nullShapeOp`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.transversalForm`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.gauss_eq`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.weingarten_eq`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.nullSecondFundForm_comm`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.nullSecondFundForm_indep_of_screen`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.torsion_inducedConnection_eq_zero`
- `Papers.arxiv_1911_02956.CoisotropicNullRigging.screenConnection`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.screenSecondFundForm`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.screenShapeOp`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.screen_gauss_eq`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.radical_weingarten_eq`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.deriv_inducedMetric_eq`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.mvfderiv_inducedMetric_screenConnection`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.metric_screenShapeOp_eq`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.oneFormTheta_nullShapeOp_add_eq_zero`

## Source correspondence

- `main.tex`, Section 2, lines 86–104: Gauss–Weingarten equations (2.1)–(2.4), non-metricity (2.5),
  metricity of `∇^*`, and shape-operator relations (2.6)–(2.7).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Immersion Pullback Regularity and Tangential Projection -/

section ImmersionRegularity

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ EN] in
private lemma exists_contMDiffAt_leftInverse_pushforward {f : C^∞⟮I, M; J, N⟯}
    (hf : Manifold.IsImmersion I J ∞ f) (x₀ : M) :
    let eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
    let eN := trivializationAt EN (TangentSpace J : N → Type _) (f x₀)
    ∃ L : M → EN →L[ℝ] EM, ContMDiffAt I 𝓘(ℝ, EN →L[ℝ] EM) ∞ L x₀ ∧
      ∀ᶠ y in 𝓝 x₀, ∀ u : TangentSpace I y,
        eM.continuousLinearMapAt ℝ y u =
          L y (eN.continuousLinearMapAt ℝ (f y) (mfderiv I J f y u)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ EN ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I f
  set eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
  set eN := trivializationAt EN (TangentSpace J : N → Type _) (f x₀)
  have hxM : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hxN : f x₀ ∈ eN.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x₀)
  let U : Set M := eM.baseSet ∩ (eN.pullback f).baseSet
  have hU_nhds : U ∈ 𝓝 x₀ :=
    Filter.inter_mem (eM.open_baseSet.mem_nhds hxM) ((eN.pullback f).open_baseSet.mem_nhds hxN)
  let bM := Module.finBasis ℝ EM
  let A : M → EM →L[ℝ] EN := fun y ↦
    ∑ a, ((ContinuousLinearMap.proj a).comp bM.equivFunL.toContinuousLinearMap).smulRight
      (eN.continuousLinearMapAt ℝ (f y) (mfderiv I J f y (eM.localFrame bM a y)))
  have hA_on : ContMDiffOn I 𝓘(ℝ, EM →L[ℝ] EN) ∞ A U := by
    refine contMDiffOn_finsetSum fun a _ ↦ ?_
    have hpush := (contMDiffOn_pushforward_section le_rfl f eM.open_baseSet
      (eM.contMDiffOn_localFrame_baseSet ∞ bM a)).mono (inter_subset_left : U ⊆ eM.baseSet)
    have hcoord : ContMDiffOn I 𝓘(ℝ, EN) ∞
        (fun y ↦ eN.continuousLinearMapAt ℝ (f y) (mfderiv I J f y (eM.localFrame bM a y))) U :=
      (((eN.pullback f).contMDiffOn_iff (IB := I) (n := ∞) (s := U)
        (fun y hy ↦ (eN.pullback f).mem_source.mpr hy.2)).mp hpush).2.congr
        fun y hy ↦ eN.continuousLinearMapAt_apply_of_mem ℝ hy.2 _
    exact (ContinuousLinearMap.smulRightL ℝ EM EN
      ((ContinuousLinearMap.proj a).comp bM.equivFunL.toContinuousLinearMap)).contMDiff
      |>.comp_contMDiffOn hcoord
  have hA_apply {y : M} (hy : y ∈ eM.baseSet) (u : TangentSpace I y) :
      A y (eM.continuousLinearMapAt ℝ y u) =
        eN.continuousLinearMapAt ℝ (f y) (mfderiv I J f y u) := by
    dsimp only [A]
    rw [FunLike.coe_sum, Finset.sum_apply]
    conv_rhs =>
      rw [← eM.symmL_continuousLinearMapAt (R := ℝ) hy u,
        ← bM.sum_equivFun (eM.continuousLinearMapAt ℝ y u), map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [eM.localFrame_apply_of_mem_baseSet bM hy, TauCeti.Manifold.basisAt_apply bM hy]
  have hAx₀_inj : Function.Injective (A x₀) := fun v₁ v₂ hv ↦ by
    let u₁ : TangentSpace I x₀ := eM.symmL ℝ x₀ v₁
    let u₂ : TangentSpace I x₀ := eM.symmL ℝ x₀ v₂
    have hu₁ : eM.continuousLinearMapAt ℝ x₀ u₁ = v₁ := eM.continuousLinearMapAt_symmL hxM v₁
    have hu₂ : eM.continuousLinearMapAt ℝ x₀ u₂ = v₂ := eM.continuousLinearMapAt_symmL hxM v₂
    rw [← hu₁, ← hu₂, hA_apply hxM, hA_apply hxM, ← eN.coe_continuousLinearEquivAt_eq hxN] at hv
    have hmf := (eN.continuousLinearEquivAt ℝ (f x₀) hxN).injective hv
    have hu := hf.mfderiv_injective (by simp) x₀ hmf
    rw [← hu₁, ← hu₂, hu]
  obtain ⟨L, hL, hLA⟩ := (hA_on.contMDiffAt hU_nhds).exists_contMDiffAt_leftInverse
    (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hAx₀_inj)
  refine ⟨L, hL, ?_⟩
  filter_upwards [eM.open_baseSet.mem_nhds hxM, hLA] with y hyM hyL u
  rw [← hA_apply hyM u, hyL]

omit [FiniteDimensional ℝ EN] in
private lemma contMDiffAt_of_pushforward {n : ℕ∞ω} (hn : n ≤ ∞) {f : C^∞⟮I, M; J, N⟯}
    (hf : Manifold.IsImmersion I J ∞ f) {W : Π y : M, TangentSpace I y} {x₀ : M}
    (hW : ContMDiffAt I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) f) y
        (mfderiv I J f y (W y))) x₀) :
    ContMDiffAt I I.tangent n (T% W) x₀ := by
  have : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) (by simpa using hn)
  have : IsManifold J (n + 1) N := IsManifold.of_le (n := ∞) (by simpa using hn)
  have : ContMDiffVectorBundle n EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle n EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let fₙ : C^n⟮I, M; J, N⟯ := ⟨f, f.contMDiff.of_le hn⟩
  have : ContMDiffVectorBundle n EN (PullbackAmbientTangent (I := I) (J := J) f) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I fₙ
  set eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
  set eN := trivializationAt EN (TangentSpace J : N → Type _) (f x₀)
  have hxM : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hxN : x₀ ∈ (eN.pullback f).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x₀)
  obtain ⟨L, hL, hLA⟩ := exists_contMDiffAt_leftInverse_pushforward hf x₀
  have hcoordN : ContMDiffAt I 𝓘(ℝ, EN) n
      (fun y ↦ eN.continuousLinearMapAt ℝ (f y) (mfderiv I J f y (W y))) x₀ :=
    (((eN.pullback f).contMDiffAt_iff (IB := I)
      ((eN.pullback f).mem_source.mpr hxN)).mp hW).2.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((eN.pullback f).open_baseSet.mem_nhds hxN) fun y hy ↦
        eN.continuousLinearMapAt_apply_of_mem ℝ hy _)
  have hcoordM : ContMDiffAt I 𝓘(ℝ, EM) n (fun y ↦ eM.continuousLinearMapAt ℝ y (W y)) x₀ :=
    ((hL.of_le hn).clm_apply hcoordN).congr_of_eventuallyEq
      (hLA.mono fun y hy ↦ hy (W y))
  exact (eM.contMDiffAt_iff (IB := I) (eM.mem_source.mpr hxM)).mpr ⟨contMDiffAt_id,
    hcoordM.congr_of_eventuallyEq (Filter.eventually_of_mem (eM.open_baseSet.mem_nhds hxM)
      fun y hy ↦ (eM.continuousLinearMapAt_apply_of_mem ℝ hy (W y)).symm)⟩

omit [FiniteDimensional ℝ EN] in
private lemma mdifferentiableAt_of_pushforward {f : C^∞⟮I, M; J, N⟯}
    (hf : Manifold.IsImmersion I J ∞ f) {W : Π y : M, TangentSpace I y} {x₀ : M}
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) f) y
        (mfderiv I J f y (W y))) x₀) :
    MDiffAt (T% W) x₀ := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let f₁ : C^1⟮I, M; J, N⟯ := ⟨f, f.contMDiff.of_le (by simp)⟩
  have : ContMDiffVectorBundle 1 EN (PullbackAmbientTangent (I := I) (J := J) f) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I f₁
  set eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
  set eN := trivializationAt EN (TangentSpace J : N → Type _) (f x₀)
  have hxM : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hxN : x₀ ∈ (eN.pullback f).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x₀)
  obtain ⟨L, hL, hLA⟩ := exists_contMDiffAt_leftInverse_pushforward hf x₀
  let sW : Π y : M, PullbackAmbientTangent (I := I) (J := J) f y :=
    fun y ↦ mfderiv I J f y (W y)
  have hcoordN : MDifferentiableAt I 𝓘(ℝ, EN)
      (fun y ↦ eN.continuousLinearMapAt ℝ (f y) (mfderiv I J f y (W y))) x₀ :=
    ((mdifferentiableAt_section I sW).mp hW).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((eN.pullback f).open_baseSet.mem_nhds hxN) fun y hy ↦
        eN.continuousLinearMapAt_apply_of_mem ℝ hy _)
  have hcoordM : MDifferentiableAt I 𝓘(ℝ, EM) (fun y ↦ eM.continuousLinearMapAt ℝ y (W y)) x₀ :=
    ((hL.mdifferentiableAt (by simp)).clm_apply hcoordN).congr_of_eventuallyEq
      (hLA.mono fun y hy ↦ hy (W y))
  exact (mdifferentiableAt_section I W).mpr
    (hcoordM.congr_of_eventuallyEq (Filter.eventually_of_mem (eM.open_baseSet.mem_nhds hxM)
      fun y hy ↦ (eM.continuousLinearMapAt_apply_of_mem ℝ hy (W y)).symm))

end ImmersionRegularity

namespace CoisotropicNullRigging

section GaussWeingarten

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsNormableSpaceTangentMGW (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x
local instance instIsNormableSpaceTangentNGW (y : N) : IsNormableSpace ℝ (TangentSpace J y) :=
  instIsNormableSpaceTangentSpace J y

variable {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {r : ℕ}
  (R : CoisotropicNullRigging (I := I) (M := M) gBar r)

/-- Pullback of the ambient Levi-Civita connection `∇̄` along `R.f`. -/
def covBar : CovariantDerivative I EN (PullbackAmbientTangent (I := I) (J := J) R.f) :=
  gBar.leviCivitaConnection.pullback I R.f

omit [FiniteDimensional ℝ EM] in
theorem covBar_def : R.covBar = gBar.leviCivitaConnection.pullback I R.f := by rfl

local instance instContMDiffVectorBundlePullbackGW :
    ContMDiffVectorBundle ∞ EN (PullbackAmbientTangent (I := I) (J := J) R.f) I := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I R.f

instance instContMDiffCovariantDerivativeCovBar : ContMDiffCovariantDerivative R.covBar ∞ :=
  contMDiffCovariantDerivative_pullback_leviCivita gBar R.f

private def ambientSplitLinear (x : M) :
    (TangentSpace I x × (Fin r → ℝ)) →ₗ[ℝ] TangentSpace J (R.f x) :=
  (mfderiv I J R.f x).toLinearMap.comp (LinearMap.fst ℝ _ _) +
    (Fintype.linearCombination ℝ fun i ↦ R.N i x).comp (LinearMap.snd ℝ _ _)

omit [FiniteDimensional ℝ EM] in
private lemma bijective_ambientSplitLinear (x : M) :
    Function.Bijective (R.ambientSplitLinear x) := by
  have hinj : Function.Injective (R.ambientSplitLinear x) := fun ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h ↦ by
    have hsub : mfderiv I J R.f x (u₁ - u₂) = ∑ i, (c₂ i - c₁ i) • R.N i x := by
      dsimp only [ambientSplitLinear, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, ContinuousLinearMap.coe_coe,
        Fintype.linearCombination_apply] at h
      calc mfderiv I J R.f x (u₁ - u₂)
          = (mfderiv I J R.f x u₁ + ∑ i, c₁ i • R.N i x) -
              (mfderiv I J R.f x u₂ + ∑ i, c₂ i • R.N i x) +
              ∑ i, (c₂ i - c₁ i) • R.N i x := by
            simp only [map_sub, sub_smul, Finset.sum_sub_distrib]; abel
        _ = ∑ i, (c₂ i - c₁ i) • R.N i x := by rw [h, sub_self, zero_add]
    have hmem : mfderiv I J R.f x (u₁ - u₂) ∈ tangentImage R.f x ⊓ R.transversalSubspace x :=
      ⟨⟨u₁ - u₂, rfl⟩, by
        rw [hsub, transversalSubspace_def]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩
    rw [(R.isCompl_tangentImage_transversalSubspace x).inf_eq_bot, Submodule.mem_bot] at hmem
    have hu : u₁ = u₂ := sub_eq_zero.mp
      (R.isImmersion.mfderiv_injective (by simp) x (hmem.trans (map_zero _).symm))
    have hc : c₁ = c₂ := by
      ext i; exact (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (R.linearIndependent_N x)
        (c₂ - c₁) (hsub.symm.trans hmem) i)).symm
    exact Prod.ext hu hc
  refine ⟨hinj, ?_⟩
  intro w
  obtain ⟨u, hu⟩ := R.sub_sum_N_mem_tangentImage x w
  refine ⟨(u, fun i ↦ gBar (R.f x) w (mfderiv I J R.f x (R.ξ i x))), ?_⟩
  dsimp only [ambientSplitLinear, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, ContinuousLinearMap.coe_coe, Fintype.linearCombination_apply]
  change mfderiv I J R.f x u + ∑ i, gBar (R.f x) w (mfderiv I J R.f x (R.ξ i x)) • R.N i x = w
  have hu' : mfderiv I J R.f x u =
      w - ∑ i, gBar (R.f x) w (mfderiv I J R.f x (R.ξ i x)) • R.N i x := hu
  rw [hu', sub_add_cancel]

/-- Continuous linear projection `π_{TM}(x) : T_{f(x)} N →L[ℝ] T_x M` along `ltr(T_x M)` followed
by the inverse of `df_x` on `df_x(T_x M)`. -/
def tangentialProj (x : M) : TangentSpace J (R.f x) →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap ((LinearMap.fst ℝ (TangentSpace I x) (Fin r → ℝ)).comp
    (LinearEquiv.ofBijective (R.ambientSplitLinear x)
      (R.bijective_ambientSplitLinear x)).symm.toLinearMap)

omit [FiniteDimensional ℝ EM] in
/-- `tangentialProj` is a left inverse to `mfderiv I J R.f x`. -/
@[simp, grind =] theorem tangentialProj_mfderiv (x : M) (u : TangentSpace I x) :
    R.tangentialProj x (mfderiv I J R.f x u) = u := by
  let e := LinearEquiv.ofBijective (R.ambientSplitLinear x) (R.bijective_ambientSplitLinear x)
  have he : e (u, 0) = mfderiv I J R.f x u := by
    simp [e, ambientSplitLinear, Fintype.linearCombination_apply]
  change (e.symm (mfderiv I J R.f x u)).1 = u
  rw [← he, e.symm_apply_apply]

omit [FiniteDimensional ℝ EM] in
/-- `tangentialProj` annihilates every transversal basis vector `N_i(x)`. -/
@[simp, grind =] theorem tangentialProj_N (i : Fin r) (x : M) :
    R.tangentialProj x (R.N i x) = 0 := by
  classical
  let e := LinearEquiv.ofBijective (R.ambientSplitLinear x) (R.bijective_ambientSplitLinear x)
  have he : e (0, Pi.single i 1) = R.N i x := by
    simp [e, ambientSplitLinear, Fintype.linearCombination_apply]
  change (e.symm (R.N i x)).1 = 0
  rw [← he, e.symm_apply_apply]

omit [FiniteDimensional ℝ EM] in
/-- Pushing `tangentialProj x w` forward by `df_x` subtracts the transversal component of `w`. -/
theorem mfderiv_tangentialProj_eq (x : M) (w : TangentSpace J (R.f x)) :
    mfderiv I J R.f x (R.tangentialProj x w) =
      w - ∑ i, gBar (R.f x) w (mfderiv I J R.f x (R.ξ i x)) • R.N i x := by
  obtain ⟨u, hu⟩ := R.sub_sum_N_mem_tangentImage x w
  have hu' : mfderiv I J R.f x u =
      w - ∑ i, gBar (R.f x) w (mfderiv I J R.f x (R.ξ i x)) • R.N i x := hu
  have hw : w = mfderiv I J R.f x u +
      ∑ i, gBar (R.f x) w (mfderiv I J R.f x (R.ξ i x)) • R.N i x := by
    rw [hu', sub_add_cancel]
  conv_lhs => rw [hw, map_add, R.tangentialProj_mfderiv, map_sum]
  simp [map_smul, R.tangentialProj_N, hu']

omit [FiniteDimensional ℝ EM] in
/-- Ambient vector decomposition `w = df_x(tangentialProj_x w) + ∑ i, ḡ(w, df_x ξ_i) N_i`. -/
theorem eq_mfderiv_tangentialProj_add (x : M) (w : TangentSpace J (R.f x)) :
    w = mfderiv I J R.f x (R.tangentialProj x w) +
      ∑ i, gBar (R.f x) w (mfderiv I J R.f x (R.ξ i x)) • R.N i x := by
  rw [R.mfderiv_tangentialProj_eq, sub_add_cancel]

/-- Applying `tangentialProj` to a `C^n` (`n ≤ ∞`) pullback section on an open set `U` produces a
`C^n` tangent vector field on `U`. -/
theorem contMDiffOn_tangentialProj_apply {n : ℕ∞ω} (hn : n ≤ ∞) {U : Set M} (hU : IsOpen U)
    {s : Π y : M, PullbackAmbientTangent (I := I) (J := J) R.f y}
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) R.f) y (s y)) U) :
    CMDiff[U] n (T% (fun y ↦ R.tangentialProj y (s y))) := fun x₀ hx₀ ↦ by
  have : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) (by simpa using hn)
  have : ContMDiffVectorBundle n EN (PullbackAmbientTangent (I := I) (J := J) R.f) I :=
    ContMDiffVectorBundle.of_le hn
  let sN (i : Fin r) : Π y : M, PullbackAmbientTangent (I := I) (J := J) R.f y := R.N i
  let sTerm (i : Fin r) : Π y : M, PullbackAmbientTangent (I := I) (J := J) R.f y :=
    fun y ↦ gBar (R.f y) (s y) (mfderiv I J R.f y (R.ξ i y)) • sN i y
  let sSum : Π y : M, PullbackAmbientTangent (I := I) (J := J) R.f y :=
    fun y ↦ ∑ i, sTerm i y
  have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) R.f) y (sSum y))
      U :=
    ContMDiffOn.sum_section (t := sTerm) fun i _ ↦
      (contMDiffOn_metric_pullback hn gBar R.f hs
        ((contMDiff_pushforward_section hn R.f ((R.contMDiff_ξ i).of_le hn)).contMDiffOn))
        |>.smul_section (s := sN i) (((R.contMDiff_N i).of_le hn).contMDiffOn)
  have hpush : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) R.f) y
        (mfderiv I J R.f y (R.tangentialProj y (s y)))) U :=
    (hs.sub_section hsum).congr fun y _ ↦
      congrArg (TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) R.f) y)
        (R.mfderiv_tangentialProj_eq y (s y))
  exact (contMDiffAt_of_pushforward hn R.isImmersion
    ((hpush x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀))).contMDiffWithinAt

/-- Applying `tangentialProj` to a globally `C^n` (`n ≤ ∞`) pullback section yields a `C^n`
vector field on `M`. -/
theorem contMDiff_tangentialProj_apply {n : ℕ∞ω} (hn : n ≤ ∞)
    {s : Π y : M, PullbackAmbientTangent (I := I) (J := J) R.f y}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) R.f) y (s y))) :
    CMDiff n (T% (fun y ↦ R.tangentialProj y (s y))) := by
  rw [← contMDiffOn_univ]
  exact R.contMDiffOn_tangentialProj_apply hn isOpen_univ hs.contMDiffOn

/-- Applying `tangentialProj` to a pullback section differentiable at `x₀` yields a vector field
differentiable at `x₀`. -/
theorem mdifferentiableAt_tangentialProj_apply
    {s : Π y : M, PullbackAmbientTangent (I := I) (J := J) R.f y} {x₀ : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) R.f) y (s y)) x₀) :
    MDiffAt (T% (fun y ↦ R.tangentialProj y (s y))) x₀ := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EN (PullbackAmbientTangent (I := I) (J := J) R.f) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let sN (i : Fin r) : Π y : M, PullbackAmbientTangent (I := I) (J := J) R.f y := R.N i
  let sTerm (i : Fin r) : Π y : M, PullbackAmbientTangent (I := I) (J := J) R.f y :=
    fun y ↦ gBar (R.f y) (s y) (mfderiv I J R.f y (R.ξ i y)) • sN i y
  let sSum : Π y : M, PullbackAmbientTangent (I := I) (J := J) R.f y :=
    fun y ↦ ∑ i, sTerm i y
  have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) R.f) y (sSum y))
      x₀ :=
    MDifferentiableAt.sum_section (s := Finset.univ) (t := sTerm) fun i _ ↦
      (mdifferentiableAt_metric_pullback gBar R.f hs
        (pushforward_coord_data R.f ((R.contMDiff_ξ i x₀).mdifferentiableAt (by simp))).2.2)
        |>.smul_section (s := sN i) ((R.contMDiff_N i x₀).mdifferentiableAt (by simp))
  have hpush : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) R.f) y
        (mfderiv I J R.f y (R.tangentialProj y (s y)))) x₀ :=
    (mdifferentiableAt_sub_section hs hsum).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦
        congrArg (TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) R.f) y)
          (R.mfderiv_tangentialProj_eq y (s y)))
  exact mdifferentiableAt_of_pushforward R.isImmersion hpush

/-! ### 2. Induced Connection, Null Second Fundamental Form, and Gauss–Weingarten Equations -/

private def inducedConnectionFun (Y : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (R.tangentialProj x).comp
    (R.covBar (fun y ↦ (mfderiv I J R.f y (Y y) : PullbackAmbientTangent R.f y)) x)

omit [FiniteDimensional ℝ EM] in
private lemma isCovariantDerivativeOn_inducedConnectionFun :
    IsCovariantDerivativeOn EM (R.inducedConnectionFun) Set.univ where
  add {Y Z x} hY hZ _ := by
    let sY : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y (Y y)
    let sZ : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y (Z y)
    let sYZ : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y ((Y + Z) y)
    have hdY : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y (sY y)) x :=
      (pushforward_coord_data R.f hY).2.2
    have hdZ : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y (sZ y)) x :=
      (pushforward_coord_data R.f hZ).2.2
    have hadd : sYZ = sY + sZ := funext fun y ↦ map_add (mfderiv I J R.f y) (Y y) (Z y)
    ext u
    have hcov : (R.covBar sYZ x u : TangentSpace J (R.f x)) =
        (R.covBar sY x u : TangentSpace J (R.f x)) +
          (R.covBar sZ x u : TangentSpace J (R.f x)) := by
      rw [hadd, R.covBar.isCovariantDerivativeOnUniv.add hdY hdZ trivial]; rfl
    exact (congrArg (R.tangentialProj x) hcov).trans (map_add _ _ _)
  leibniz {Y φ x} hY hφ _ := by
    let sY : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y (Y y)
    let sφY : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y ((φ • Y) y)
    have hdY : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y (sY y)) x :=
      (pushforward_coord_data R.f hY).2.2
    have hsmul : sφY = φ • sY := funext fun y ↦ map_smul (mfderiv I J R.f y) (φ y) (Y y)
    ext u
    let vφY : TangentSpace J (R.f x) := R.covBar sφY x u
    let vY : TangentSpace J (R.f x) := R.covBar sY x u
    have hcov : vφY = φ x • vY + mvfderiv I φ x u • mfderiv I J R.f x (Y x) := by
      dsimp only [vφY, vY]
      rw [hsmul, R.covBar.isCovariantDerivativeOnUniv.leibniz hdY hφ trivial]; rfl
    change R.tangentialProj x vφY =
      φ x • R.tangentialProj x vY + mvfderiv I φ x u • Y x
    rw [hcov, map_add, map_smul, map_smul, R.tangentialProj_mfderiv]

/-- The **induced linear connection** `∇` on `TM` determined by the Gauss decomposition
`∇̄_X (df Y) = df(∇_X Y) + ∑_i h^l_i(X, Y) N_i`. -/
def inducedConnection : CovariantDerivative I EM (TangentSpace I : M → Type _) where
  toFun := R.inducedConnectionFun
  isCovariantDerivativeOnUniv := R.isCovariantDerivativeOn_inducedConnectionFun

omit [FiniteDimensional ℝ EM] in
theorem inducedConnection_def (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    R.inducedConnection Y x u =
      R.tangentialProj x (R.covBar (fun y ↦ mfderiv I J R.f y (Y y)) x u) := by rfl

instance instContMDiffCovariantDerivativeInducedConnection :
    ContMDiffCovariantDerivative R.inducedConnection ∞ := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine ⟨⟨fun {Y} hY ↦ contMDiffOn_univ.mpr fun x₀ ↦ ?_⟩⟩
  let eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let bM := Module.finBasis ℝ EM
  let sY : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y (Y y)
  have hdY : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) (∞ + 1)
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y (sY y)) Set.univ := by
    simpa using contMDiffOn_pushforward_section le_rfl R.f isOpen_univ (by simpa using hY)
  have hcovY := (ContMDiffCovariantDerivative.contMDiff (cov := R.covBar)).contMDiff hdY
  have hhom := TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (n := ∞)
    (b := bM) (e := eM) (e' := eM) (f := id) (u := eM.baseSet) contMDiffOn_id
    (fun y hy ↦ ⟨hy, hy⟩) (A := fun y ↦ R.inducedConnection Y y) fun j ↦
      R.contMDiffOn_tangentialProj_apply le_rfl eM.open_baseSet
        ((hcovY.mono (Set.subset_univ _)).clm_bundle_apply
          (eM.contMDiffOn_localFrame_baseSet (I := I) ∞ bM j))
  exact hhom.contMDiffAt (eM.open_baseSet.mem_nhds hx₀)

/-- The **local null second fundamental form** `h^l_i(u, v) = -ḡ(df_x v, ∇̄_u(df ξ_i))`, equal to
`ḡ(∇̄_u(df Y), df_x ξ_i)` for any vector field `Y` differentiable at `x` with `Y x = v`. -/
@[expose] def nullSecondFundForm (i : Fin r) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  -(((gBar (R.f x)).comp (mfderiv I J R.f x)).flip.comp
    (R.covBar (fun y ↦ mfderiv I J R.f y (R.ξ i y)) x))

omit [FiniteDimensional ℝ EM] in
theorem nullSecondFundForm_def (i : Fin r) (x : M) (u v : TangentSpace I x) :
    R.nullSecondFundForm i x u v =
      -gBar (R.f x) (mfderiv I J R.f x v) (R.covBar (fun y ↦ mfderiv I J R.f y (R.ξ i y)) x u) :=
  rfl

omit [FiniteDimensional ℝ EM] in
@[grind =] theorem nullSecondFundForm_apply (i : Fin r) (x : M) (u v : TangentSpace I x) :
    R.nullSecondFundForm i x u v =
      -gBar (R.f x) (mfderiv I J R.f x v) (R.covBar (fun y ↦ mfderiv I J R.f y (R.ξ i y)) x u) :=
  rfl

omit [FiniteDimensional ℝ EM] in
/-- **Screen-independence of the local null second fundamental form**: `h^l_i` depends only on the
immersion `f` and radical frame `ξ`, and is independent of the choice of screen `S(TM)` and `N`. -/
theorem nullSecondFundForm_indep_of_screen
    (R₁ R₂ : CoisotropicNullRigging (I := I) (M := M) gBar r)
    (hf : R₁.f = R₂.f) (hξ : R₁.ξ = R₂.ξ) :
    R₁.nullSecondFundForm = R₂.nullSecondFundForm := by
  cases R₁; cases R₂; dsimp only at hf hξ; subst hf; subst hξ; rfl

/-- Smoothness (`C^∞`) of the local null second fundamental form `nullSecondFundForm i`. -/
theorem contMDiff_nullSecondFundForm (i : Fin r) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (R.nullSecondFundForm i x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine contMDiff_bilin_of_localFrame fun x₀ a b ↦ ?_
  let eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
  let bM := Module.finBasis ℝ EM
  let sξ : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y (R.ξ i y)
  have hξ_push : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) (∞ + 1)
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y (sξ y)) Set.univ := by
    simpa using contMDiffOn_pushforward_section le_rfl R.f isOpen_univ (R.contMDiff_ξ i).contMDiffOn
  have hcovξ := ((ContMDiffCovariantDerivative.contMDiff (cov := R.covBar)).contMDiff
    hξ_push).mono (Set.subset_univ eM.baseSet)
  exact (contMDiffOn_metric_pullback le_rfl gBar R.f
    (contMDiffOn_pushforward_section le_rfl R.f eM.open_baseSet
      (eM.contMDiffOn_localFrame_baseSet ∞ bM b))
    (hcovξ.clm_bundle_apply (eM.contMDiffOn_localFrame_baseSet ∞ bM a))).neg

/-- Differentiability of `y ↦ h^l_i(Y y, Z y)` for differentiable vector fields `Y, Z`. -/
theorem mdifferentiableAt_nullSecondFundForm_apply (i : Fin r) {Y Z : Π y : M, TangentSpace I y}
    {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ R.nullSecondFundForm i y (Y y) (Z y)) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have h1 := ((R.contMDiff_nullSecondFundForm i x).mdifferentiableAt (by simp)).clm_bundle_apply hY
  have h2 := h1.clm_bundle_apply hZ
  rw [mdifferentiableAt_totalSpace] at h2
  exact h2.2

omit [FiniteDimensional ℝ EM] in
/-- Characterization `h^l_i(u, Y_x) = ḡ(∇̄_u(df Y), df_x(ξ_i))` for `Y` differentiable at `x`. -/
theorem nullSecondFundForm_eq_metric_covBar (i : Fin r) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    R.nullSecondFundForm i x u (Y x) =
      gBar (R.f x) (R.covBar (fun y ↦ mfderiv I J R.f y (Y y)) x u)
        (mfderiv I J R.f x (R.ξ i x)) := by
  have h0 : (fun y ↦ gBar (R.f y) (mfderiv I J R.f y (Y y)) (mfderiv I J R.f y (R.ξ i y))) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦
    inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right (Y y) (R.ξ_mem_radicalSubspace i y)
  have hm := mvfderiv_metric_pullback_eq gBar R.f (pushforward_coord_data R.f hY).2.2
    (pushforward_coord_data R.f ((R.contMDiff_ξ i x).mdifferentiableAt (by simp))).2.2 u
  rw [h0, mvfderiv_const, zero_apply, ← covBar_def] at hm
  rw [nullSecondFundForm_apply]; linarith

omit [FiniteDimensional ℝ EM] in
/-- **Gauss formula** (`∇̄_u (df Y) = df_x(∇_u Y) + ∑_i h^l_i(u, Y_x) N_i(x)`). -/
theorem gauss_eq {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    R.covBar (fun y ↦ mfderiv I J R.f y (Y y)) x u =
      mfderiv I J R.f x (R.inducedConnection Y x u) +
        ∑ i, R.nullSecondFundForm i x u (Y x) • R.N i x := by
  have h := R.eq_mfderiv_tangentialProj_add x (R.covBar (fun y ↦ mfderiv I J R.f y (Y y)) x u)
  rw [← inducedConnection_def] at h
  refine h.trans (congrArg (mfderiv I J R.f x (R.inducedConnection Y x u) + ·)
    (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [← R.nullSecondFundForm_eq_metric_covBar i hY u]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
private lemma isTorsionFree_leviCivitaConnection :
    gBar.leviCivitaConnection.IsTorsionFree := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  exact (gBar.leviCivitaConnection.isTorsionFree_iff_torsion_eq_zero).mpr
    gBar.isLeviCivitaConnection_leviCivitaConnection.torsion

/-- **Symmetry of the local null second fundamental form**: `h^l_i(u, v) = h^l_i(v, u)`. -/
theorem nullSecondFundForm_comm (i : Fin r) (x : M) (u v : TangentSpace I x) :
    R.nullSecondFundForm i x u v = R.nullSecondFundForm i x v u := by
  let X : Π y : M, TangentSpace I y := FiberBundle.extend EM u
  let Y : Π y : M, TangentSpace I y := FiberBundle.extend EM v
  have hX : MDiffAt (T% X) x := FiberBundle.mdifferentiableAt_extend I EM u
  have hY : MDiffAt (T% Y) x := FiberBundle.mdifferentiableAt_extend I EM v
  have hXx : X x = u := FiberBundle.extend_apply_self EM u
  have hYx : Y x = v := FiberBundle.extend_apply_self EM v
  let sX : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y (X y)
  let sY : Π y : M, PullbackAmbientTangent R.f y := fun y ↦ mfderiv I J R.f y (Y y)
  let w₁ : TangentSpace J (R.f x) := R.covBar sY x (X x)
  let w₂ : TangentSpace J (R.f x) := R.covBar sX x (Y x)
  have hsub : w₁ - w₂ = mfderiv I J R.f x (mlieBracket I X Y x) := by
    dsimp only [w₁, w₂]; rw [covBar_def]
    exact pullback_mfderiv_sub_eq_mlieBracket (isTorsionFree_leviCivitaConnection (gBar := gBar))
      R.f hX hY
  have h0 : gBar (R.f x) (w₁ - w₂) (mfderiv I J R.f x (R.ξ i x)) = 0 := by
    rw [hsub]
    exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right _ (R.ξ_mem_radicalSubspace i x)
  rw [map_sub, sub_apply, sub_eq_zero] at h0
  rw [← hXx, ← hYx, R.nullSecondFundForm_eq_metric_covBar i hY (X x),
    R.nullSecondFundForm_eq_metric_covBar i hX (Y x)]
  exact h0

/-- **Torsion-freeness of the induced connection `∇`**: `∇_X Y - ∇_Y X = [X, Y]`. -/
theorem inducedConnection_sub_eq_mlieBracket {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    R.inducedConnection Y x (X x) - R.inducedConnection X x (Y x) = mlieBracket I X Y x := by
  apply R.isImmersion.mfderiv_injective (by simp) x
  have hg1 := R.gauss_eq hY (X x)
  have hg2 := R.gauss_eq hX (Y x)
  have htor := pullback_mfderiv_sub_eq_mlieBracket
    (isTorsionFree_leviCivitaConnection (gBar := gBar)) R.f hX hY
  rw [← covBar_def, hg1, hg2] at htor
  have hsymm : ∑ i, R.nullSecondFundForm i x (X x) (Y x) • R.N i x =
      ∑ i, R.nullSecondFundForm i x (Y x) (X x) • R.N i x :=
    Finset.sum_congr rfl fun i _ ↦ by rw [R.nullSecondFundForm_comm]
  rw [map_sub]
  calc mfderiv I J R.f x (R.inducedConnection Y x (X x)) -
        mfderiv I J R.f x (R.inducedConnection X x (Y x))
      = (mfderiv I J R.f x (R.inducedConnection Y x (X x)) +
          ∑ i, R.nullSecondFundForm i x (X x) (Y x) • R.N i x) -
        (mfderiv I J R.f x (R.inducedConnection X x (Y x)) +
          ∑ i, R.nullSecondFundForm i x (Y x) (X x) • R.N i x) := by rw [hsymm]; abel
    _ = mfderiv I J R.f x (mlieBracket I X Y x) := htor

/-- The torsion tensor of `R.inducedConnection` vanishes identically. -/
theorem torsion_inducedConnection_eq_zero : R.inducedConnection.torsion = 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact R.inducedConnection.torsion_eq_zero_iff.mpr fun hX hY ↦
    R.inducedConnection_sub_eq_mlieBracket hX hY

omit [FiniteDimensional ℝ EM] in
/-- Skew-symmetry `h^l_j(u, ξ_i) + h^l_i(u, ξ_j) = 0` on radical basis vectors. -/
theorem nullSecondFundForm_ξ_add_eq_zero (i j : Fin r) (x : M) (u : TangentSpace I x) :
    R.nullSecondFundForm j x u (R.ξ i x) + R.nullSecondFundForm i x u (R.ξ j x) = 0 := by
  let w : TangentSpace J (R.f x) :=
    R.covBar (fun y ↦ (mfderiv I J R.f y (R.ξ i y) : PullbackAmbientTangent R.f y)) x u
  rw [R.nullSecondFundForm_eq_metric_covBar j
      ((R.contMDiff_ξ i x).mdifferentiableAt (by simp)) u, nullSecondFundForm_apply]
  change gBar (R.f x) w (mfderiv I J R.f x (R.ξ j x)) +
    -gBar (R.f x) (mfderiv I J R.f x (R.ξ j x)) w = 0
  rw [gBar.apply_comm (R.f x) w]
  ring

omit [FiniteDimensional ℝ EM] in
@[simp, grind =] theorem nullSecondFundForm_ξ_self (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.nullSecondFundForm i x u (R.ξ i x) = 0 := by
  have h := R.nullSecondFundForm_ξ_add_eq_zero i i x u; linarith

@[simp, grind =] theorem nullSecondFundForm_self_ξ (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.nullSecondFundForm i x (R.ξ i x) u = 0 := by
  rw [R.nullSecondFundForm_comm, R.nullSecondFundForm_ξ_self]

/-- The **null shape operator** `A_{N_i}(x) : T_x M →L[ℝ] T_x M` defined by `-π_{TM}(∇̄_u N_i)`. -/
def nullShapeOp (i : Fin r) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(R.tangentialProj x).comp (R.covBar (R.N i) x)

omit [FiniteDimensional ℝ EM] in
theorem nullShapeOp_def (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.nullShapeOp i x u = -R.tangentialProj x (R.covBar (R.N i) x u) := by rfl

/-- The **transversal connection `1`-form** `τ_{ij}(u) = ḡ(∇̄_u N_i, df_x(ξ_j))`. -/
@[expose] def transversalForm (i j : Fin r) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  ((gBar (R.f x)).flip (mfderiv I J R.f x (R.ξ j x))).comp (R.covBar (R.N i) x)

omit [FiniteDimensional ℝ EM] in
theorem transversalForm_def (i j : Fin r) (x : M) (u : TangentSpace I x) :
    R.transversalForm i j x u = gBar (R.f x) (R.covBar (R.N i) x u) (mfderiv I J R.f x (R.ξ j x)) :=
  rfl

omit [FiniteDimensional ℝ EM] in
@[simp, grind =] theorem transversalForm_apply (i j : Fin r) (x : M) (u : TangentSpace I x) :
    R.transversalForm i j x u = gBar (R.f x) (R.covBar (R.N i) x u) (mfderiv I J R.f x (R.ξ j x)) :=
  rfl

omit [FiniteDimensional ℝ EM] in
/-- **Weingarten formula** (`∇̄_u N_i = -df_x(A_{N_i} u) + ∑_j τ_{ij}(u) N_j(x)`). -/
theorem weingarten_eq (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.covBar (R.N i) x u =
      -mfderiv I J R.f x (R.nullShapeOp i x u) + ∑ j, R.transversalForm i j x u • R.N j x := by
  have h := R.eq_mfderiv_tangentialProj_add x (R.covBar (R.N i) x u)
  rw [nullShapeOp_def, map_neg, neg_neg]
  exact h

private lemma contMDiffOn_covBar_N (i : Fin r) (x₀ : M) :
    ContMDiffOn I (I.prod 𝓘(ℝ, EM →L[ℝ] EN)) ∞
      (fun y ↦ TotalSpace.mk' (EM →L[ℝ] EN)
        (E := fun z ↦ TangentSpace I z →L[ℝ] PullbackAmbientTangent R.f z) y (R.covBar (R.N i) y))
      (trivializationAt EM (TangentSpace I : M → Type _) x₀).baseSet := by
  let sN : Π y : M, PullbackAmbientTangent R.f y := R.N i
  have hN : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) (∞ + 1)
      (fun y ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent R.f) y (sN y)) Set.univ := by
    simpa using (R.contMDiff_N i).contMDiffOn
  exact ((ContMDiffCovariantDerivative.contMDiff (cov := R.covBar)).contMDiff hN).mono
    (Set.subset_univ _)

/-- Smoothness (`C^∞`) of the null shape operator `nullShapeOp i`. -/
theorem contMDiff_nullShapeOp (i : Fin r) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (R.nullShapeOp i x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine contMDiff_endomorphism_of_localFrame fun x₀ a ↦ ?_
  exact ((R.contMDiffOn_tangentialProj_apply le_rfl
    (trivializationAt EM (TangentSpace I) x₀).open_baseSet
    ((R.contMDiffOn_covBar_N i x₀).clm_bundle_apply
      ((trivializationAt EM (TangentSpace I) x₀).contMDiffOn_localFrame_baseSet ∞
        (Module.finBasis ℝ EM) a))).neg_section).congr fun y _ ↦ by simp [nullShapeOp_def]

/-- Smoothness (`C^∞`) of the transversal connection `1`-form `transversalForm i j`. -/
theorem contMDiff_transversalForm (i j : Fin r) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (R.transversalForm i j x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact contMDiff_covector_of_localFrame fun x₀ a ↦
    contMDiffOn_metric_pullback le_rfl gBar R.f
      ((R.contMDiffOn_covBar_N i x₀).clm_bundle_apply
        ((trivializationAt EM (TangentSpace I) x₀).contMDiffOn_localFrame_baseSet ∞
          (Module.finBasis ℝ EM) a))
      (contMDiff_pushforward_section le_rfl R.f (R.contMDiff_ξ j)).contMDiffOn

theorem mdifferentiableAt_nullShapeOp_apply (i : Fin r) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% (fun y ↦ R.nullShapeOp i y (Y y))) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact ((R.contMDiff_nullShapeOp i x).mdifferentiableAt (by simp)).clm_bundle_apply hY

theorem mdifferentiableAt_transversalForm_apply (i j : Fin r) {Y : Π y : M, TangentSpace I y}
    {x : M} (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ R.transversalForm i j y (Y y)) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have h := ((R.contMDiff_transversalForm i j x).mdifferentiableAt (by simp)).clm_bundle_apply hY
  rw [mdifferentiableAt_totalSpace] at h
  exact h.2

/-! ### 3. Screen Connection, Screen Second Fundamental Form, and Metric/Shape Identities -/

omit [FiniteDimensional ℝ EM] in
/-- Pairing `∇_u ξ_i` with `θ_j` gives `-τ_{ji}(u)`. -/
theorem oneFormTheta_inducedConnection_ξ (i j : Fin r) (x : M) (u : TangentSpace I x) :
    R.oneFormTheta j x (R.inducedConnection (R.ξ i) x u) = -R.transversalForm j i x u := by
  have hc : (fun y ↦ gBar (R.f y) (mfderiv I J R.f y (R.ξ i y)) (R.N j y)) =
      fun _ ↦ (if i = j then (1 : ℝ) else 0) := funext fun y ↦ R.metric_ξ_N i j y
  have hm := mvfderiv_metric_pullback_eq gBar R.f
    (pushforward_coord_data R.f ((R.contMDiff_ξ i x).mdifferentiableAt (by simp))).2.2
    ((R.contMDiff_N j x).mdifferentiableAt (by simp)) u
  rw [hc, mvfderiv_const, zero_apply, ← covBar_def,
    R.gauss_eq ((R.contMDiff_ξ i x).mdifferentiableAt (by simp)) u] at hm
  simp only [map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply,
    R.metric_N_N, smul_zero, Finset.sum_const_zero, add_zero] at hm
  rw [oneFormTheta_apply, transversalForm_apply, gBar.apply_comm (R.f x) (R.covBar (R.N j) x u)]
  linarith

/-- The **screen shape operator** `A^*_{ξ_i}(x) = -P_x(∇_· ξ_i) : T_x M →L[ℝ] T_x M`. -/
def screenShapeOp (i : Fin r) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(R.screenProj x).comp (R.inducedConnection (R.ξ i) x)

omit [FiniteDimensional ℝ EM] in
theorem screenShapeOp_def (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.screenShapeOp i x u = -R.screenProj x (R.inducedConnection (R.ξ i) x u) := by rfl

omit [FiniteDimensional ℝ EM] in
/-- `A^*_{ξ_i}(x) u` always belongs to `S(T_x M)`. -/
theorem screenShapeOp_mem_screen (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.screenShapeOp i x u ∈ R.screen x := by
  rw [screenShapeOp_def]; exact Submodule.neg_mem _ (R.screenProj_mem_screen x _)

omit [FiniteDimensional ℝ EM] in
/-- `θ_j(A^*_{ξ_i} u) = ḡ(df_x(A^*_{ξ_i} u), N_j(x)) = 0`. -/
@[simp, grind =] theorem oneFormTheta_screenShapeOp (i j : Fin r) (x : M) (u : TangentSpace I x) :
    R.oneFormTheta j x (R.screenShapeOp i x u) = 0 :=
  R.oneFormTheta_eq_zero_of_mem_screen j (R.screenShapeOp_mem_screen i x u)

omit [FiniteDimensional ℝ EM] in
/-- **Radical Weingarten formula** (`∇_u ξ_i = -A^*_{ξ_i} u - ∑_j τ_{ji}(u) ξ_j(x)`). -/
theorem radical_weingarten_eq (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.inducedConnection (R.ξ i) x u =
      -R.screenShapeOp i x u - ∑ j, R.transversalForm j i x u • R.ξ j x := by
  have h := R.eq_screenProj_add_sum_oneFormTheta x (R.inducedConnection (R.ξ i) x u)
  rw [screenShapeOp_def, neg_neg]
  refine h.trans ?_
  simp_rw [R.oneFormTheta_inducedConnection_ξ, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Smoothness (`C^∞`) of the screen shape operator `screenShapeOp i`. -/
theorem contMDiff_screenShapeOp (i : Fin r) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (R.screenShapeOp i x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine contMDiff_endomorphism_of_localFrame fun x₀ a ↦ ?_
  let eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
  have hξ : CMDiff[Set.univ] (∞ + 1) (T% (R.ξ i)) := by simpa using (R.contMDiff_ξ i).contMDiffOn
  have hcovξ := ((ContMDiffCovariantDerivative.contMDiff (cov := R.inducedConnection)).contMDiff
    hξ).mono (Set.subset_univ eM.baseSet)
  exact ((R.contMDiff_screenProj.contMDiffOn.clm_bundle_apply
    (hcovξ.clm_bundle_apply (eM.contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ EM) a)))
    |>.neg_section).congr fun y _ ↦ by simp [eM, screenShapeOp_def]

theorem mdifferentiableAt_screenShapeOp_apply (i : Fin r) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% (fun y ↦ R.screenShapeOp i y (Y y))) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact ((R.contMDiff_screenShapeOp i x).mdifferentiableAt (by simp)).clm_bundle_apply hY

/-- The **screen second fundamental form** `h^*_i(u, v) = g(A_{N_i} u, v)`
(`= g(A_{N_i} u, P_x v)`). -/
@[expose] def screenSecondFundForm (i : Fin r) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (inducedMetricCLM gBar R.f x).comp (R.nullShapeOp i x)

omit [FiniteDimensional ℝ EM] in
theorem screenSecondFundForm_def (i : Fin r) (x : M) (u v : TangentSpace I x) :
    R.screenSecondFundForm i x u v = inducedMetricCLM gBar R.f x (R.nullShapeOp i x u) v := rfl

omit [FiniteDimensional ℝ EM] in
/-- Shape-operator metric identity `h^*_i(u, v) = g(A_{N_i} u, v)`. -/
@[grind =] theorem screenSecondFundForm_apply (i : Fin r) (x : M) (u v : TangentSpace I x) :
    R.screenSecondFundForm i x u v = inducedMetricCLM gBar R.f x (R.nullShapeOp i x u) v := rfl

omit [FiniteDimensional ℝ EM] in
/-- `h^*_i(u, P_x v) = h^*_i(u, v)` since `v - P_x v ∈ Rad T_x M`. -/
@[simp, grind =] theorem screenSecondFundForm_screenProj_right (i : Fin r) (x : M)
    (u v : TangentSpace I x) :
    R.screenSecondFundForm i x u (R.screenProj x v) = R.screenSecondFundForm i x u v := by
  rw [screenSecondFundForm_apply, R.inducedMetricCLM_screenProj_right, ← screenSecondFundForm_apply]

omit [FiniteDimensional ℝ EM] in
/-- `h^*_i(u, ξ_j) = 0` since `ξ_j ∈ Rad T_x M`. -/
@[simp, grind =] theorem screenSecondFundForm_ξ_right (i j : Fin r) (x : M)
    (u : TangentSpace I x) : R.screenSecondFundForm i x u (R.ξ j x) = 0 :=
  inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right _ (R.ξ_mem_radicalSubspace j x)

/-- Smoothness (`C^∞`) of `screenSecondFundForm i`. -/
theorem contMDiff_screenSecondFundForm (i : Fin r) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (R.screenSecondFundForm i x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine contMDiff_bilin_of_localFrame fun x₀ a b ↦ ?_
  let eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
  let bM := Module.finBasis ℝ EM
  exact contMDiffOn_metric_pullback le_rfl gBar R.f
    (contMDiffOn_pushforward_section le_rfl R.f eM.open_baseSet
      (R.contMDiff_nullShapeOp i |>.contMDiffOn.clm_bundle_apply
        (eM.contMDiffOn_localFrame_baseSet ∞ bM a)))
    (contMDiffOn_pushforward_section le_rfl R.f eM.open_baseSet
      (eM.contMDiffOn_localFrame_baseSet ∞ bM b))

theorem mdifferentiableAt_screenSecondFundForm_apply (i : Fin r) {Y Z : Π y : M, TangentSpace I y}
    {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ R.screenSecondFundForm i y (Y y) (Z y)) x :=
  mdifferentiableAt_inducedMetricCLM_apply gBar R.f (R.mdifferentiableAt_nullShapeOp_apply i hY) hZ

omit [FiniteDimensional ℝ EM] in
/-- For any vector field `Z` differentiable at `x` with `Z =ᶠ[𝓝 x] P Z` (e.g. `Z = P Y`),
`θ_i(∇_u Z) = h^*_i(u, Z x)`. -/
theorem oneFormTheta_inducedConnection_of_mem_screen (i : Fin r) {Z : Π y : M, TangentSpace I y}
    {x : M} (hZ : MDiffAt (T% Z) x) (hZS : ∀ᶠ y in 𝓝 x, Z y ∈ R.screen y)
    (u : TangentSpace I x) :
    R.oneFormTheta i x (R.inducedConnection Z x u) = R.screenSecondFundForm i x u (Z x) := by
  have hθev : (fun y ↦ gBar (R.f y) (mfderiv I J R.f y (Z y)) (R.N i y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    hZS.mono fun y hy ↦ R.oneFormTheta_eq_zero_of_mem_screen i hy
  have hm := mvfderiv_metric_pullback_eq gBar R.f (pushforward_coord_data R.f hZ).2.2
    ((R.contMDiff_N i x).mdifferentiableAt (by simp)) u
  rw [hθev.mvfderiv_eq, mvfderiv_const, zero_apply, ← covBar_def, R.gauss_eq hZ u,
    R.weingarten_eq i x u] at hm
  have hZN (j : Fin r) : gBar (R.f x) (mfderiv I J R.f x (Z x)) (R.N j x) = 0 :=
    R.oneFormTheta_eq_zero_of_mem_screen j hZS.self_of_nhds
  simp only [map_add, add_apply, map_neg, map_sum, FunLike.coe_sum, Finset.sum_apply,
    map_smul, smul_apply, R.metric_N_N, hZN, smul_zero, Finset.sum_const_zero, add_zero] at hm
  rw [oneFormTheta_apply, screenSecondFundForm_apply, inducedMetricCLM_apply,
    gBar.apply_comm (R.f x) (mfderiv I J R.f x (R.nullShapeOp i x u))]
  linarith

private def screenConnectionFun (Y : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (R.screenProj x).comp (R.inducedConnection (fun y ↦ R.screenProj y (Y y)) x) +
    (R.radProj x).comp (R.inducedConnection (fun y ↦ R.radProj y (Y y)) x)

omit [FiniteDimensional ℝ EN] in
private lemma mdifferentiableAt_radProj_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% (fun y ↦ R.radProj y (Y y))) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine (mdifferentiableAt_sub_section hY
    (R.mdifferentiableAt_screenProj_apply hY)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun y ↦ by simp [screenProj_def]

private lemma isCovariantDerivativeOn_screenConnectionFun :
    IsCovariantDerivativeOn EM R.screenConnectionFun Set.univ where
  add {Y Z x} hY hZ _ := by
    have hp : (fun y ↦ R.screenProj y ((Y + Z) y)) =
        (fun y ↦ R.screenProj y (Y y)) + (fun y ↦ R.screenProj y (Z y)) := by
      funext y; simp [map_add]
    have hq : (fun y ↦ R.radProj y ((Y + Z) y)) =
        (fun y ↦ R.radProj y (Y y)) + (fun y ↦ R.radProj y (Z y)) := by
      funext y; simp [map_add]
    dsimp only [screenConnectionFun]
    rw [hp, hq,
      R.inducedConnection.isCovariantDerivativeOnUniv.add
        (R.mdifferentiableAt_screenProj_apply hY) (R.mdifferentiableAt_screenProj_apply hZ) trivial,
      R.inducedConnection.isCovariantDerivativeOnUniv.add
        (R.mdifferentiableAt_radProj_apply hY) (R.mdifferentiableAt_radProj_apply hZ) trivial]
    ext u; simp; abel
  leibniz {Y φ x} hY hφ _ := by
    have hp : (fun y ↦ R.screenProj y ((φ • Y) y)) = φ • fun y ↦ R.screenProj y (Y y) := by
      funext y; simp [map_smul]
    have hq : (fun y ↦ R.radProj y ((φ • Y) y)) = φ • fun y ↦ R.radProj y (Y y) := by
      funext y; simp [map_smul]
    have hrad_idem (w : TangentSpace I x) : R.radProj x (R.radProj x w) = R.radProj x w := by
      have h0 : R.screenProj x (R.radProj x w) = 0 :=
        (R.mem_radicalSubspace_iff_screenProj_eq_zero x _).mp (R.radProj_mem_radicalSubspace x w)
      rw [screenProj_def, sub_apply, id_apply, sub_eq_zero] at h0; exact h0.symm
    dsimp only [screenConnectionFun]
    rw [hp, hq,
      R.inducedConnection.isCovariantDerivativeOnUniv.leibniz
        (R.mdifferentiableAt_screenProj_apply hY) hφ trivial,
      R.inducedConnection.isCovariantDerivativeOnUniv.leibniz
        (R.mdifferentiableAt_radProj_apply hY) hφ trivial]
    ext u
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smulRight_apply, map_add,
      map_smul, R.screenProj_idem, hrad_idem]
    have hsum : R.screenProj x (Y x) + R.radProj x (Y x) = Y x := by simp [screenProj_def]
    calc φ x • R.screenProj x (R.inducedConnection (fun y ↦ R.screenProj y (Y y)) x u) +
            mvfderiv I φ x u • R.screenProj x (Y x) +
            (φ x • R.radProj x (R.inducedConnection (fun y ↦ R.radProj y (Y y)) x u) +
              mvfderiv I φ x u • R.radProj x (Y x))
        = φ x • (R.screenProj x (R.inducedConnection (fun y ↦ R.screenProj y (Y y)) x u) +
            R.radProj x (R.inducedConnection (fun y ↦ R.radProj y (Y y)) x u)) +
            mvfderiv I φ x u • (R.screenProj x (Y x) + R.radProj x (Y x)) := by module
      _ = φ x • (R.screenProj x (R.inducedConnection (fun y ↦ R.screenProj y (Y y)) x u) +
            R.radProj x (R.inducedConnection (fun y ↦ R.radProj y (Y y)) x u)) +
            mvfderiv I φ x u • Y x := by rw [hsum]

/-- The **screen connection** `∇^*` (`P ∘ ∇` on `Γ(S(TM))`, extended to a bundled connection on
`TM = S(TM) ⊕ Rad TM` via `P(∇(P Y)) + (I - P)(∇((I - P) Y))`). -/
def screenConnection : CovariantDerivative I EM (TangentSpace I : M → Type _) where
  toFun := R.screenConnectionFun
  isCovariantDerivativeOnUniv := R.isCovariantDerivativeOn_screenConnectionFun

theorem screenConnection_def (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    R.screenConnection Y x u =
      R.screenProj x (R.inducedConnection (fun y ↦ R.screenProj y (Y y)) x u) +
        R.radProj x (R.inducedConnection (fun y ↦ R.radProj y (Y y)) x u) := by rfl

/-- On any vector field `Z` tangent to `S(TM)` near `x`, `∇^*_u Z = P_x(∇_u Z) ∈ S(T_x M)`. -/
theorem screenConnection_apply_of_mem_screen {Z : Π y : M, TangentSpace I y} {x : M}
    (hZ : MDiffAt (T% Z) x) (hZS : ∀ᶠ y in 𝓝 x, Z y ∈ R.screen y) (u : TangentSpace I x) :
    R.screenConnection Z x u = R.screenProj x (R.inducedConnection Z x u) := by
  have hp : (fun y ↦ R.screenProj y (Z y)) =ᶠ[𝓝 x] Z :=
    hZS.mono fun y hy ↦ (R.screenProj_eq_self_iff y (Z y)).mpr hy
  have hq : (fun y ↦ R.radProj y (Z y)) =ᶠ[𝓝 x] (0 : Π y : M, TangentSpace I y) :=
    hp.mono fun y (hy : R.screenProj y (Z y) = Z y) ↦ by
      change R.radProj y (Z y) = 0
      have hsub : R.radProj y (Z y) = Z y - R.screenProj y (Z y) := by simp [screenProj_def]
      rw [hsub, hy, sub_self]
  have hzero_mdiff : MDiffAt (T% (0 : Π y : M, TangentSpace I y)) x :=
    mdifferentiableAt_zeroSection ..
  rw [screenConnection_def,
    R.inducedConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (R.mdifferentiableAt_screenProj_apply hZ) hZ Filter.univ_mem hp,
    R.inducedConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (R.mdifferentiableAt_radProj_apply hZ) hzero_mdiff Filter.univ_mem hq,
    R.inducedConnection.zero, Pi.zero_apply, zero_apply, map_zero, add_zero]

/-- On any projected screen vector field `P Y`, `∇^*_u (P Y) = P_x(∇_u (P Y))`. -/
@[simp] theorem screenConnection_screenProj_apply (Y : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) :
    R.screenConnection (fun y ↦ R.screenProj y (Y y)) x u =
      R.screenProj x (R.inducedConnection (fun y ↦ R.screenProj y (Y y)) x u) := by
  have hp : (fun y ↦ R.screenProj y (R.screenProj y (Y y))) = fun y ↦ R.screenProj y (Y y) :=
    funext fun y ↦ R.screenProj_idem y (Y y)
  have hq : (fun y ↦ R.radProj y (R.screenProj y (Y y))) =
      (0 : Π y : M, TangentSpace I y) := funext fun y ↦ by
    change R.radProj y (R.screenProj y (Y y)) = 0
    have hsub : R.radProj y (R.screenProj y (Y y)) =
        R.screenProj y (Y y) - R.screenProj y (R.screenProj y (Y y)) := by simp [screenProj_def]
    rw [hsub, R.screenProj_idem, sub_self]
  rw [screenConnection_def, hp, hq, R.inducedConnection.zero, Pi.zero_apply, zero_apply, map_zero,
    add_zero]

/-- `∇^*_u (P Y)` lies in the screen subspace `S(T_x M)`. -/
theorem screenConnection_screenProj_mem_screen (Y : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) :
    R.screenConnection (fun y ↦ R.screenProj y (Y y)) x u ∈ R.screen x := by
  rw [R.screenConnection_screenProj_apply]; exact R.screenProj_mem_screen x _

/-- Projection `P_x(∇^*_u Y) = P_x(∇_u (P Y)) = ∇^*_u (P Y)` for any vector field `Y`. -/
@[simp] theorem screenProj_screenConnection_apply (Y : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) :
    R.screenProj x (R.screenConnection Y x u) =
      R.screenConnection (fun y ↦ R.screenProj y (Y y)) x u := by
  have hrad0 (w : TangentSpace I x) : R.screenProj x (R.radProj x w) = 0 :=
    (R.mem_radicalSubspace_iff_screenProj_eq_zero x _).mp (R.radProj_mem_radicalSubspace x w)
  rw [screenConnection_def, map_add, R.screenProj_idem, hrad0, add_zero,
    R.screenConnection_screenProj_apply]

instance instContMDiffCovariantDerivativeScreenConnection :
    ContMDiffCovariantDerivative R.screenConnection ∞ := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine ⟨⟨fun {Y} hY ↦ contMDiffOn_univ.mpr fun x₀ ↦ ?_⟩⟩
  let eM := trivializationAt EM (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let bM := Module.finBasis ℝ EM
  have hY_glob : CMDiff ∞ (T% Y) := contMDiffOn_univ.mp (by simpa using hY)
  have hpY : CMDiff[Set.univ] (∞ + 1) (T% (fun y ↦ R.screenProj y (Y y))) := by
    simpa using (R.contMDiff_screenProj_apply le_rfl hY_glob).contMDiffOn
  have hqY : CMDiff[Set.univ] (∞ + 1) (T% (fun y ↦ R.radProj y (Y y))) := by
    have hsub : CMDiff[Set.univ] ∞ (T% (fun y ↦ R.radProj y (Y y))) :=
      ((hY_glob.sub_section (R.contMDiff_screenProj_apply le_rfl hY_glob)).contMDiffOn).congr
        fun y _ ↦ by simp [screenProj_def]
    simpa using hsub
  have hcovP := ((ContMDiffCovariantDerivative.contMDiff (cov := R.inducedConnection)).contMDiff
    hpY).mono (Set.subset_univ eM.baseSet)
  have hcovQ := ((ContMDiffCovariantDerivative.contMDiff (cov := R.inducedConnection)).contMDiff
    hqY).mono (Set.subset_univ eM.baseSet)
  have hrad_smooth : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (R.radProj x)) := by
    refine contMDiff_endomorphism_of_localFrame fun z j ↦ ?_
    let ez := trivializationAt EM (TangentSpace I : M → Type _) z
    have hX := ez.contMDiffOn_localFrame_baseSet (I := I) ∞ bM j
    exact (hX.sub_section (R.contMDiff_screenProj.contMDiffOn.clm_bundle_apply hX)).congr
      fun y _ ↦ by simp [ez, bM, screenProj_def]
  have hhom := TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (n := ∞)
    (b := bM) (e := eM) (e' := eM) (f := id) (u := eM.baseSet) contMDiffOn_id
    (fun y hy ↦ ⟨hy, hy⟩) (A := fun y ↦ R.screenConnection Y y) fun j ↦ by
      have hXj := eM.contMDiffOn_localFrame_baseSet (I := I) ∞ bM j
      exact ((R.contMDiff_screenProj.contMDiffOn.clm_bundle_apply (hcovP.clm_bundle_apply hXj))
        |>.add_section (hrad_smooth.contMDiffOn.clm_bundle_apply
          (hcovQ.clm_bundle_apply hXj))).congr fun y _ ↦ by simp [screenConnection_def]
  exact hhom.contMDiffAt (eM.open_baseSet.mem_nhds hx₀)

/-- **Screen Gauss formula** (`∇_u (P Y) = ∇^*_u (P Y) + ∑_i h^*_i(u, P_x(Y_x)) ξ_i(x)`). -/
theorem screen_gauss_eq {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    R.inducedConnection (fun y ↦ R.screenProj y (Y y)) x u =
      R.screenConnection (fun y ↦ R.screenProj y (Y y)) x u +
        ∑ i, R.screenSecondFundForm i x u (R.screenProj x (Y x)) • R.ξ i x := by
  have h := R.eq_screenProj_add_sum_oneFormTheta x
    (R.inducedConnection (fun y ↦ R.screenProj y (Y y)) x u)
  rw [← R.screenConnection_screenProj_apply] at h
  refine h.trans (congrArg (R.screenConnection (fun y ↦ R.screenProj y (Y y)) x u + ·)
    (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [R.oneFormTheta_inducedConnection_of_mem_screen i (R.mdifferentiableAt_screenProj_apply hY)
    (Filter.Eventually.of_forall fun y ↦ R.screenProj_mem_screen y (Y y)) u]

/-- **Screen Gauss formula for sections tangent to `S(TM)` near `x`**. -/
theorem screen_gauss_eq_of_mem_screen {Z : Π y : M, TangentSpace I y} {x : M}
    (hZ : MDiffAt (T% Z) x) (hZS : ∀ᶠ y in 𝓝 x, Z y ∈ R.screen y) (u : TangentSpace I x) :
    R.inducedConnection Z x u =
      R.screenConnection Z x u + ∑ i, R.screenSecondFundForm i x u (Z x) • R.ξ i x := by
  have h := R.eq_screenProj_add_sum_oneFormTheta x (R.inducedConnection Z x u)
  rw [← R.screenConnection_apply_of_mem_screen hZ hZS u] at h
  refine h.trans (congrArg (R.screenConnection Z x u + ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [R.oneFormTheta_inducedConnection_of_mem_screen i hZ hZS u]

omit [FiniteDimensional ℝ EM] in
/-- **Non-metricity of the induced connection `∇`** (product-rule form):
`u(g(Y, Z)) = g(∇_u Y, Z_x) + g(Y_x, ∇_u Z) + ∑_i (h^l_i(u, Y_x) θ_i(Z_x) +
  h^l_i(u, Z_x) θ_i(Y_x))`. -/
theorem mvfderiv_inducedMetric_eq_inducedConnection {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ inducedMetricCLM gBar R.f y (Y y) (Z y)) x u =
      inducedMetricCLM gBar R.f x (R.inducedConnection Y x u) (Z x) +
        inducedMetricCLM gBar R.f x (Y x) (R.inducedConnection Z x u) +
        ∑ i, (R.nullSecondFundForm i x u (Y x) * R.oneFormTheta i x (Z x) +
          R.nullSecondFundForm i x u (Z x) * R.oneFormTheta i x (Y x)) := by
  have hm := mvfderiv_metric_pullback_eq gBar R.f (pushforward_coord_data R.f hY).2.2
    (pushforward_coord_data R.f hZ).2.2 u
  rw [← covBar_def, R.gauss_eq hY u, R.gauss_eq hZ u] at hm
  have hN_Z (i : Fin r) : gBar (R.f x) (R.N i x) (mfderiv I J R.f x (Z x)) =
      R.oneFormTheta i x (Z x) := by rw [gBar.apply_comm]; rfl
  simp only [map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply,
    smul_eq_mul, hN_Z, ← oneFormTheta_apply] at hm
  simp only [inducedMetricCLM_apply]
  rw [hm, Finset.sum_add_distrib]; ring

/-- Non-metricity tensor `(∇_u g)(v, w) = ∑_i (h^l_i(u, v) θ_i(w) + h^l_i(u, w) θ_i(v))`. -/
theorem deriv_inducedMetric_eq (x : M) (u v w : TangentSpace I x) :
    R.inducedConnection.derivBilinearTensor (inducedMetricCLM gBar R.f) x v w u =
      ∑ i, (R.nullSecondFundForm i x u v * R.oneFormTheta i x w +
        R.nullSecondFundForm i x u w * R.oneFormTheta i x v) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [R.inducedConnection.derivBilinearTensor_apply_eq_extend
      (fun _ _ hσ hτ ↦ mdifferentiableAt_inducedMetricCLM_apply gBar R.f hσ hτ),
    R.mvfderiv_inducedMetric_eq_inducedConnection (FiberBundle.mdifferentiableAt_extend I EM v)
      (FiberBundle.mdifferentiableAt_extend I EM w) u,
    FiberBundle.extend_apply_self, FiberBundle.extend_apply_self]
  ring

/-- **Metricity of the screen connection `∇^*`**:
`u(g(Y, Z)) = g(∇^*_u Y, Z_x) + g(Y_x, ∇^*_u Z)` for all vector fields `Y, Z` differentiable at `x`
(and in particular for sections of `S(TM)`). -/
theorem mvfderiv_inducedMetric_screenConnection {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ inducedMetricCLM gBar R.f y (Y y) (Z y)) x u =
      inducedMetricCLM gBar R.f x (R.screenConnection Y x u) (Z x) +
        inducedMetricCLM gBar R.f x (Y x) (R.screenConnection Z x u) := by
  have hYZ : (fun y ↦ inducedMetricCLM gBar R.f y (Y y) (Z y)) =
      fun y ↦ inducedMetricCLM gBar R.f y (R.screenProj y (Y y)) (R.screenProj y (Z y)) :=
    funext fun y ↦ by rw [R.inducedMetricCLM_screenProj_left, R.inducedMetricCLM_screenProj_right]
  rw [hYZ, R.mvfderiv_inducedMetric_eq_inducedConnection
    (R.mdifferentiableAt_screenProj_apply hY) (R.mdifferentiableAt_screenProj_apply hZ) u]
  simp only [R.oneFormTheta_screenProj, mul_zero, add_zero, Finset.sum_const_zero]
  rw [← R.inducedMetricCLM_screenProj_left x (R.inducedConnection _ x u),
    ← R.inducedMetricCLM_screenProj_right x (R.screenProj x (Y x)) (R.inducedConnection _ x u),
    ← R.screenConnection_screenProj_apply, ← R.screenConnection_screenProj_apply,
    ← R.screenProj_screenConnection_apply Y, ← R.screenProj_screenConnection_apply Z,
    R.inducedMetricCLM_screenProj_left, R.inducedMetricCLM_screenProj_right,
    R.inducedMetricCLM_screenProj_left, R.inducedMetricCLM_screenProj_right]

/-- `∇^* g = 0` on `TM` (hence on `S(TM)`). -/
theorem derivBilinearTensor_screenConnection_inducedMetric (x : M) :
    R.screenConnection.derivBilinearTensor (inducedMetricCLM gBar R.f) x = 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (R.screenConnection.derivBilinearTensor_eq_zero_iff
    (fun _ _ _ hσ hτ ↦ mdifferentiableAt_inducedMetricCLM_apply gBar R.f hσ hτ)).mpr
    (fun {_ _ _} hσ hτ u ↦ R.mvfderiv_inducedMetric_screenConnection hσ hτ u) x

omit [FiniteDimensional ℝ EM] in
/-- Screen shape-operator metric relation
`g(A^*_{ξ_i} u, v) = h^l_i(u, v) + ∑_j h^l_j(u, ξ_i) θ_j(v)`. -/
theorem metric_screenShapeOp_eq (i : Fin r) (x : M) (u v : TangentSpace I x) :
    inducedMetricCLM gBar R.f x (R.screenShapeOp i x u) v =
      R.nullSecondFundForm i x u v +
        ∑ j, R.nullSecondFundForm j x u (R.ξ i x) * R.oneFormTheta j x v := by
  have hw := R.radical_weingarten_eq i x u
  have hpair : inducedMetricCLM gBar R.f x (R.inducedConnection (R.ξ i) x u) v =
      -inducedMetricCLM gBar R.f x (R.screenShapeOp i x u) v := by
    rw [hw, map_sub, map_neg, sub_apply, neg_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
    have h0 (j : Fin r) :
        inducedMetricCLM gBar R.f x (R.transversalForm j i x u • R.ξ j x) v = 0 := by
      rw [map_smul, smul_apply,
        inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (R.ξ_mem_radicalSubspace j x) v,
        smul_zero]
    simp_rw [h0]; simp
  have hg := R.gauss_eq ((R.contMDiff_ξ i x).mdifferentiableAt (by simp)) u
  let w : TangentSpace J (R.f x) :=
    R.covBar (fun y ↦ (mfderiv I J R.f y (R.ξ i y) : PullbackAmbientTangent R.f y)) x u
  have hbar : gBar (R.f x) w (mfderiv I J R.f x v) = -R.nullSecondFundForm i x u v := by
    rw [nullSecondFundForm_apply]
    change gBar (R.f x) w (mfderiv I J R.f x v) = - -gBar (R.f x) (mfderiv I J R.f x v) w
    rw [gBar.apply_comm (R.f x) w, neg_neg]
  dsimp only [w] at hbar
  rw [hg] at hbar
  have hN_v (j : Fin r) : gBar (R.f x) (R.N j x) (mfderiv I J R.f x v) = R.oneFormTheta j x v := by
    rw [gBar.apply_comm]; rfl
  simp only [map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply,
    smul_eq_mul, hN_v] at hbar
  change inducedMetricCLM gBar R.f x (R.inducedConnection (R.ξ i) x u) v +
    ∑ j, R.nullSecondFundForm j x u (R.ξ i x) * R.oneFormTheta j x v =
    -R.nullSecondFundForm i x u v at hbar
  rw [hpair] at hbar; linarith

omit [FiniteDimensional ℝ EM] in
/-- On `S(T_x M)`, `g(A^*_{ξ_i} u, v) = h^l_i(u, v)` (`θ_j(v) = 0`), so `A^*_{ξ_i}` is `g`-self-
adjoint on `S(T_x M)`. -/
theorem metric_screenShapeOp_of_mem_screen (i : Fin r) {x : M} (u : TangentSpace I x)
    {v : TangentSpace I x} (hv : v ∈ R.screen x) :
    inducedMetricCLM gBar R.f x (R.screenShapeOp i x u) v = R.nullSecondFundForm i x u v := by
  rw [R.metric_screenShapeOp_eq]
  simp [R.oneFormTheta_eq_zero_of_mem_screen _ hv]

omit [FiniteDimensional ℝ EM] in
/-- Null shape-operator skew-orthogonality `θ_j(A_{N_i} u) + θ_i(A_{N_j} u) = 0`. -/
theorem oneFormTheta_nullShapeOp_add_eq_zero (i j : Fin r) (x : M) (u : TangentSpace I x) :
    R.oneFormTheta j x (R.nullShapeOp i x u) + R.oneFormTheta i x (R.nullShapeOp j x u) = 0 := by
  have hc : (fun y ↦ gBar (R.f y) (R.N i y) (R.N j y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ R.metric_N_N i j y
  have hm := mvfderiv_metric_pullback_eq gBar R.f
    ((R.contMDiff_N i x).mdifferentiableAt (by simp))
    ((R.contMDiff_N j x).mdifferentiableAt (by simp)) u
  rw [hc, mvfderiv_const, zero_apply, ← covBar_def, R.weingarten_eq i x u,
    R.weingarten_eq j x u] at hm
  have hNi_df (w : TangentSpace I x) :
      gBar (R.f x) (R.N i x) (mfderiv I J R.f x w) = R.oneFormTheta i x w := by
    rw [gBar.apply_comm]; rfl
  simp only [map_add, add_apply, map_neg, neg_apply, map_sum, FunLike.coe_sum, Finset.sum_apply,
    map_smul, smul_apply, R.metric_N_N, smul_zero, Finset.sum_const_zero, add_zero, hNi_df,
    ← oneFormTheta_apply] at hm
  linarith

omit [FiniteDimensional ℝ EM] in
@[simp, grind =] theorem oneFormTheta_nullShapeOp_self (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.oneFormTheta i x (R.nullShapeOp i x u) = 0 := by
  have h := R.oneFormTheta_nullShapeOp_add_eq_zero i i x u; linarith

end GaussWeingarten

end CoisotropicNullRigging

end Papers.arxiv_1911_02956

end
