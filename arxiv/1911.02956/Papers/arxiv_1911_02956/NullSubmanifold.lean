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

public import PaperLib.Geometry.Riemannian.PullbackConnection
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Degenerate and Coisotropic Null Submanifolds of Semi-Riemannian Manifolds

Formalizes in Lean with standard axioms the semi-Riemannian null-submanifold foundations and
smooth rigging projections for a smooth immersion `f : M → N` into a semi-Riemannian manifold
`(N, ḡ)` equipped with a smooth symmetric nondegenerate metric
`ḡ : ContMDiffNondegenerateMetric`:

- Smoothness, metric compatibility along `f`, and torsion-freeness along `f` of the pullback of
  the ambient Levi-Civita connection `ḡ.leviCivitaConnection.pullback I f`.
- The induced symmetric bilinear form `g = f^* ḡ`, tangent image `df_x(T_x M)`, normal subspace
  `T_x M^⊥`, and radical subspace `Rad T_x M`, together with `df_x(Rad T_x M) = T_x M ∩ T_x M^⊥`,
  dimension bounds, null submanifolds, constant-rank radical distributions, and the four-class
  Duggal–Bejancu taxonomy (proper `r`-null, coisotropic, isotropic, and totally null).
- Coisotropic `r`-null submanifolds `(M, g, S(TM))` equipped with a screen distribution `S(TM)`
  and quasi-orthonormal null rigging `{ξ_i, N_i}`, internal direct-sum decompositions
  `T_x M = Rad T_x M ⊥ S(T_x M)` and `T_{f(x)} N = df_x(T_x M) ⊕ ltr(T_x M)`, smoothness of the
  screen distribution `S(TM)`, nondegeneracy of the screen metric, and closed-form smooth
  projections `θ_i` (`oneFormTheta`) and `P` (`screenProj`).

Because an open neighborhood `U ⊆ M` of a smooth manifold `(M, I)` is itself an open smooth
manifold `(U, I)`, formulating `CoisotropicNullRigging` on `(M, I)` simultaneously covers global
and local coordinate-neighborhood quasi-orthonormal frames without partial-domain junk values.

## Main declarations

- `Papers.arxiv_1911_02956.contMDiffCovariantDerivative_pullback_leviCivita`,
  `Papers.arxiv_1911_02956.mvfderiv_metric_pullback_eq`,
  `Papers.arxiv_1911_02956.pullback_mfderiv_sub_eq_mlieBracket`
- `Papers.arxiv_1911_02956.inducedMetricCLM`, `Papers.arxiv_1911_02956.inducedMetric`,
  `Papers.arxiv_1911_02956.tangentImage`, `Papers.arxiv_1911_02956.normalSubspace`,
  `Papers.arxiv_1911_02956.radicalSubspace`,
  `Papers.arxiv_1911_02956.finrank_le_of_isImmersion`,
  `Papers.arxiv_1911_02956.map_radicalSubspace_eq_inf`,
  `Papers.arxiv_1911_02956.finrank_radicalSubspace_le_min`
- `Papers.arxiv_1911_02956.IsNullSubmanifold`,
  `Papers.arxiv_1911_02956.HasConstantRadicalRank`,
  `Papers.arxiv_1911_02956.IsProperRNullSubmanifold`,
  `Papers.arxiv_1911_02956.IsCoisotropicNullSubmanifold`,
  `Papers.arxiv_1911_02956.IsIsotropicNullSubmanifold`,
  `Papers.arxiv_1911_02956.IsTotallyNullSubmanifold`,
  `Papers.arxiv_1911_02956.duggal_bejancu_four_class_classification`
- `Papers.arxiv_1911_02956.CoisotropicNullRigging`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.oneFormTheta`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.screenProj`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.nondegenerate_restrict_screen`,
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.isContMDiffDistribution_screen`

## Source correspondence

- `main.tex`, Section 2, lines 59–87: degenerate induced metric, normal bundle `TM^⊥`, radical
  distribution `Rad TM = TM ∩ TM^⊥`, screen distribution `S(TM)`, null transversal bundle `ltr(TM)`,
  four-class null submanifold classification, and coisotropic quasi-orthonormal rigging `{ξ_i, N_i}`
  with projections `P` and `θ_i`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Pullback Levi-Civita Regularity, Metric Compatibility, and Torsion-Freeness -/

section PullbackLeviCivita

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- Smoothness (`C^∞`) of the pullback of the Levi-Civita connection of a smooth nondegenerate
semi-Riemannian metric along any bundled smooth map `f : C^∞⟮I, M; J, N⟯`. -/
theorem contMDiffCovariantDerivative_pullback_leviCivita
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) :
    ContMDiffCovariantDerivative (gBar.leviCivitaConnection.pullback I f) ∞ := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact CovariantDerivative.contMDiffCovariantDerivative_pullback_of_trivializationAt
    gBar.leviCivitaConnection f f.contMDiff fun y ↦
      ⟨fun {_} hs ↦ gBar.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn
        le_rfl (trivializationAt EN (TangentSpace J) y).open_baseSet hs⟩

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
private lemma mdifferentiableAt_lift_pullback {f : C^∞⟮I, M; J, N⟯}
    {s : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s y)) x) :
    MDifferentiableAt I (J.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := TangentSpace J) (f y) (s y)) x := by
  have hlift : ContMDiffAt (I.prod 𝓘(ℝ, EN)) (J.prod 𝓘(ℝ, EN)) ∞ (Pullback.lift f)
      (TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) x (s x)) :=
    Bundle.Pullback.contMDiffAt_lift f (f.contMDiff x)
  exact (hlift.mdifferentiableAt (by simp)).comp x hs
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Differentiability of the ambient metric pairing of two differentiable pullback sections. -/
theorem mdifferentiableAt_metric_pullback
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)
    {s₁ s₂ : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y} {x : M}
    (hs₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)) x)
    (hs₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y)) x) :
    MDiffAt (fun y ↦ gBar (f y) (s₁ y) (s₂ y)) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let ψ : ∀ y : M, TangentSpace J (f y) →L[ℝ] TangentSpace J (f y) →L[ℝ]
      (Bundle.Trivial N ℝ) (f y) := fun y ↦ gBar (f y)
  have hg : MDifferentiableAt I (J.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ)
        (E := fun z : N ↦ TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] (Bundle.Trivial N ℝ) z)
        (f y) (ψ y)) x :=
    (gBar.contMDiff.mdifferentiable (by simp) (f x)).comp x
      (f.contMDiff.mdifferentiable (by simp) x)
  have h := (hg.clm_bundle_apply (mdifferentiableAt_lift_pullback hs₁)).clm_bundle_apply
    (mdifferentiableAt_lift_pullback hs₂)
  rw [mdifferentiableAt_totalSpace] at h
  exact h.2
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Local `C^n` (`n ≤ ∞`) regularity of the ambient metric pairing of two pullback sections. -/
theorem contMDiffOn_metric_pullback {n : ℕ∞ω} (hn : n ≤ ∞)
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) {U : Set M}
    {s₁ s₂ : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y}
    (hs₁ : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)) U)
    (hs₂ : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y)) U) :
    ContMDiffOn I 𝓘(ℝ) n (fun y ↦ gBar (f y) (s₁ y) (s₂ y)) U := by
  have hn1 : n + 1 ≤ ∞ := by simpa using hn
  have : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) hn1
  have : IsManifold J (n + 1) N := IsManifold.of_le (n := ∞) hn1
  have : ContMDiffVectorBundle n EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have hlift := Bundle.Pullback.contMDiff_lift (F := EN) (E := TangentSpace J) f
    (f.contMDiff.of_le hn)
  have hl₁ : ContMDiffOn I (J.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := TangentSpace J) (f y) (s₁ y)) U := hlift.comp_contMDiffOn hs₁
  have hl₂ : ContMDiffOn I (J.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := TangentSpace J) (f y) (s₂ y)) U := hlift.comp_contMDiffOn hs₂
  let ψ : ∀ y : M, TangentSpace J (f y) →L[ℝ] TangentSpace J (f y) →L[ℝ]
      (Bundle.Trivial N ℝ) (f y) := fun y ↦ gBar (f y)
  have hg : ContMDiffOn I (J.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ)
        (E := fun z : N ↦ TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] (Bundle.Trivial N ℝ) z)
        (f y) (ψ y)) U :=
    ((gBar.contMDiff.comp f.contMDiff).of_le hn).contMDiffOn (s := U)
  have h := (hg.clm_bundle_apply hl₁).clm_bundle_apply hl₂
  intro y hy
  exact (contMDiffWithinAt_totalSpace_iff.mp (h y hy)).2
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Global `C^n` (`n ≤ ∞`) regularity of the ambient metric pairing of two pullback sections. -/
theorem contMDiff_metric_pullback {n : ℕ∞ω} (hn : n ≤ ∞)
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)
    {s₁ s₂ : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y}
    (hs₁ : ContMDiff I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)))
    (hs₂ : ContMDiff I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y))) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ gBar (f y) (s₁ y) (s₂ y)) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_metric_pullback hn gBar f hs₁.contMDiffOn hs₂.contMDiffOn
omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
/-- **Metric compatibility along `f`**: the pullback of the ambient Levi-Civita connection
differentiates ambient metric pairings of any differentiable sections along `f` by the Leibniz
rule. -/
theorem mvfderiv_metric_pullback_eq
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)
    {s₁ s₂ : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y} {x : M}
    (hs₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)) x)
    (hs₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y)) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ gBar (f y) (s₁ y) (s₂ y)) x u =
      gBar (f x) ((gBar.leviCivitaConnection.pullback I f) s₁ x u) (s₂ x) +
        gBar (f x) (s₁ x) ((gBar.leviCivitaConnection.pullback I f) s₂ x u) := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt EN (TangentSpace J) (f x)
  let b := Module.finBasis ℝ EN
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x)
  have hfx : MDifferentiableAt I J f x := f.contMDiff.mdifferentiable (by simp) x
  let c₁ : Fin (Module.finrank ℝ EN) → M → ℝ :=
    fun i y ↦ b.coord i (e.continuousLinearMapAt ℝ (f y) (s₁ y))
  let c₂ : Fin (Module.finrank ℝ EN) → M → ℝ :=
    fun j y ↦ b.coord j (e.continuousLinearMapAt ℝ (f y) (s₂ y))
  have hg₁ : MDifferentiableAt I 𝓘(ℝ, EN) (fun y ↦ e.continuousLinearMapAt ℝ (f y) (s₁ y)) x := by
    refine ((mdifferentiableAt_section (IB := I) (F := EN) (s := s₁)).mp hs₁).congr_of_eventuallyEq
      ?_
    filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (s₁ y)
  have hg₂ : MDifferentiableAt I 𝓘(ℝ, EN) (fun y ↦ e.continuousLinearMapAt ℝ (f y) (s₂ y)) x := by
    refine ((mdifferentiableAt_section (IB := I) (F := EN) (s := s₂)).mp hs₂).congr_of_eventuallyEq
      ?_
    filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (s₂ y)
  have hc₁ (i) : MDiffAt (c₁ i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hg₁
  have hc₂ (j) : MDiffAt (c₂ j) x :=
    (LinearMap.toContinuousLinearMap (b.coord j)).mdifferentiableAt.comp x hg₂
  let fr : Fin (Module.finrank ℝ EN) → Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun i y ↦ e.localFrame b i (f y)
  have hfrN (i) : MDiffAt (T% (e.localFrame b i)) (f x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hx)
  have hfr (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y (fr i y))
      x := by
    rw [mdifferentiableAt_section (IB := I) (F := EN) (s := fr i)]
    exact ((mdifferentiableAt_section (IB := J) (F := EN)
      (s := e.localFrame b i)).mp (hfrN i)).comp x hfx
  have heq₁ : ∀ᶠ y in 𝓝 x, s₁ y = (∑ i, c₁ i • fr i) y := by
    filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx)] with y hy
    simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (s₁ y : TangentSpace J _)
  have heq₂ : ∀ᶠ y in 𝓝 x, s₂ y = (∑ j, c₂ j • fr j) y := by
    filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx)] with y hy
    simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (s₂ y : TangentSpace J _)
  let covP := gBar.leviCivitaConnection.pullback I f
  let u₁ (i) : TangentSpace J (f x) := covP (fr i) x u
  let u₂ (j) : TangentSpace J (f x) := covP (fr j) x u
  have hcov₁ : (covP s₁ x u : TangentSpace J (f x)) =
      ∑ i, (c₁ i x • u₁ i + mvfderiv I (c₁ i) x u • e.localFrame b i (f x)) := by
    have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          ((∑ i, c₁ i • fr i) y)) x := by
      simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
        (t := fun i ↦ c₁ i • fr i) (s := Finset.univ) fun i _ ↦ (hc₁ i).smul_section (hfr i)
    have hpull : covP s₁ x u =
        ∑ i, (c₁ i x • covP (fr i) x u + mvfderiv I (c₁ i) x u • fr i x) := by
      rw [covP.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs₁ hsum Filter.univ_mem heq₁,
        TauCeti.Manifold.covariantDerivative_sum covP.isCovariantDerivativeOnUniv (Set.mem_univ x)
          (fun i _ ↦ (hc₁ i).smul_section (hfr i))]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [covP.isCovariantDerivativeOnUniv.leibniz (hfr i) (hc₁ i)]
      rfl
    exact hpull
  have hcov₂ : (covP s₂ x u : TangentSpace J (f x)) =
      ∑ j, (c₂ j x • u₂ j + mvfderiv I (c₂ j) x u • e.localFrame b j (f x)) := by
    have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          ((∑ j, c₂ j • fr j) y)) x := by
      simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
        (t := fun j ↦ c₂ j • fr j) (s := Finset.univ) fun j _ ↦ (hc₂ j).smul_section (hfr j)
    have hpull : covP s₂ x u =
        ∑ j, (c₂ j x • covP (fr j) x u + mvfderiv I (c₂ j) x u • fr j x) := by
      rw [covP.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs₂ hsum Filter.univ_mem heq₂,
        TauCeti.Manifold.covariantDerivative_sum covP.isCovariantDerivativeOnUniv (Set.mem_univ x)
          (fun j _ ↦ (hc₂ j).smul_section (hfr j))]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covP.isCovariantDerivativeOnUniv.leibniz (hfr j) (hc₂ j)]
      rfl
    exact hpull
  let gijN (i j : Fin (Module.finrank ℝ EN)) : N → ℝ :=
    fun z ↦ gBar z (e.localFrame b i z) (e.localFrame b j z)
  let gij (i j : Fin (Module.finrank ℝ EN)) : M → ℝ := gijN i j ∘ f
  have hgij_diff (i j) : MDiffAt (gij i j) x :=
    (gBar.mdifferentiableAt_apply (hfrN i) (hfrN j)).comp x hfx
  have hgij_der (i j) : mvfderiv I (gij i j) x u =
      gBar (f x) (u₁ i) (e.localFrame b j (f x)) +
        gBar (f x) (e.localFrame b i (f x)) (u₂ j) := by
    rw [mvfderiv_comp_apply x (gBar.mdifferentiableAt_apply (hfrN i) (hfrN j)) hfx u,
      gBar.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        (hfrN i) (hfrN j) (mfderiv I J f x u)]
    have hp₁ : u₁ i = gBar.leviCivitaConnection (e.localFrame b i) (f x) (mfderiv I J f x u) :=
      CovariantDerivative.pullback_comp_apply gBar.leviCivitaConnection f hfx (hfrN i) u
    have hp₂ : u₂ j = gBar.leviCivitaConnection (e.localFrame b j) (f x) (mfderiv I J f x u) :=
      CovariantDerivative.pullback_comp_apply gBar.leviCivitaConnection f hfx (hfrN j) u
    rw [hp₁, hp₂]
  have hfun : (fun y ↦ gBar (f y) (s₁ y) (s₂ y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, c₁ i y * (c₂ j y * gij i j y) := by
    filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx)] with y hy
    have hs₁y : (s₁ y : TangentSpace J (f y)) = ∑ i, c₁ i y • e.localFrame b i (f y) :=
      b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (s₁ y : TangentSpace J _)
    have hs₂y : (s₂ y : TangentSpace J (f y)) = ∑ j, c₂ j y • e.localFrame b j (f y) :=
      b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (s₂ y : TangentSpace J _)
    change gBar (f y) (s₁ y : TangentSpace J (f y)) (s₂ y : TangentSpace J (f y)) = _
    rw [hs₁y, hs₂y, map_sum (gBar (f y)), FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have hlhs : mvfderiv I (fun y ↦ gBar (f y) (s₁ y) (s₂ y)) x u =
      ∑ i, ∑ j, (mvfderiv I (c₁ i) x u * (c₂ j x * gij i j x) +
        c₁ i x * (mvfderiv I (c₂ j) x u * gij i j x + c₂ j x * mvfderiv I (gij i j) x u)) := by
    rw [hfun.mvfderiv_eq]
    have hinner_diff (i j) : MDiffAt (fun y ↦ c₂ j y * gij i j y) x := (hc₂ j).mul (hgij_diff i j)
    have hout_diff (i) : MDiffAt (fun y ↦ ∑ j, c₂ j y * gij i j y) x := by
      simpa [Finset.sum_fn] using MDifferentiableAt.sum (t := Finset.univ)
        (f := fun j y ↦ c₂ j y * gij i j y) fun j _ ↦ hinner_diff i j
    have hrew : (fun y ↦ ∑ i, ∑ j, c₁ i y * (c₂ j y * gij i j y)) =
        fun y ↦ ∑ i, c₁ i y * ∑ j, c₂ j y * gij i j y :=
      funext fun y ↦ Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hrew, TauCeti.mvfderiv_fun_sum (u := Finset.univ)
      (f := fun i y ↦ c₁ i y * ∑ j, c₂ j y * gij i j y) (fun i _ ↦ (hc₁ i).mul (hout_diff i))]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mvfderiv_fun_mul (hc₁ i) (hout_diff i)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [TauCeti.mvfderiv_fun_sum (u := Finset.univ)
      (f := fun j y ↦ c₂ j y * gij i j y) (fun j _ ↦ hinner_diff i j)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hmul1 : c₁ i x * ∑ j, mvfderiv I (fun y ↦ c₂ j y * gij i j y) x u =
        ∑ j, c₁ i x * mvfderiv I (fun y ↦ c₂ j y * gij i j y) x u := Finset.mul_sum _ _ _
    have hmul2 : (∑ j, c₂ j x * gij i j x) * mvfderiv I (c₁ i) x u =
        ∑ j, mvfderiv I (c₁ i) x u * (c₂ j x * gij i j x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hmul1, hmul2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mvfderiv_fun_mul (hc₂ j) (hgij_diff i j)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hs₁x : (s₁ x : TangentSpace J (f x)) = ∑ i, c₁ i x • e.localFrame b i (f x) :=
    b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hx (s₁ x : TangentSpace J _)
  have hs₂x : (s₂ x : TangentSpace J (f x)) = ∑ j, c₂ j x • e.localFrame b j (f x) :=
    b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hx (s₂ x : TangentSpace J _)
  have hrhs1 : gBar (f x) (covP s₁ x u : TangentSpace J (f x)) (s₂ x : TangentSpace J (f x)) =
      ∑ i, ∑ j, (c₁ i x * (c₂ j x * gBar (f x) (u₁ i) (e.localFrame b j (f x))) +
        mvfderiv I (c₁ i) x u * (c₂ j x * gij i j x)) := by
    rw [hcov₁, hs₂x, map_sum (gBar (f x)), FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, add_apply, map_smul, map_smul, smul_apply, smul_apply, map_sum, map_sum,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  have hrhs2 : gBar (f x) (s₁ x : TangentSpace J (f x)) (covP s₂ x u : TangentSpace J (f x)) =
      ∑ i, ∑ j, (c₁ i x * (c₂ j x * gBar (f x) (e.localFrame b i (f x)) (u₂ j)) +
        c₁ i x * (mvfderiv I (c₂ j) x u * gij i j x)) := by
    rw [hs₁x, hcov₂, map_sum (gBar (f x)), FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add]
    rfl
  change mvfderiv I (fun y ↦ gBar (f y) (s₁ y) (s₂ y)) x u =
    gBar (f x) (covP s₁ x u : TangentSpace J (f x)) (s₂ x : TangentSpace J (f x)) +
      gBar (f x) (s₁ x : TangentSpace J (f x)) (covP s₂ x u : TangentSpace J (f x))
  rw [hlhs, hrhs1, hrhs2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hgij_der i j]; ring
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Local `C^n` (`n ≤ ∞`) regularity of the pushforward `y ↦ df_y(W_y)` on an open set `U`. -/
theorem contMDiffOn_pushforward_section {n : ℕ∞ω} (hn : n ≤ ∞) (f : C^∞⟮I, M; J, N⟯)
    {U : Set M} (hU : IsOpen U) {W : Π y : M, TangentSpace I y} (hW : CMDiff[U] n (T% W)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (mfderiv I J f y (W y))) U := fun y hy ↦ by
  have htan := ((f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).of_le hn).comp_contMDiffOn hW
  exact ((Bundle.Pullback.contMDiffAt_iff f (f.contMDiff.of_le hn y)).mpr
    ⟨contMDiffAt_id, (htan y hy).contMDiffAt (hU.mem_nhds hy)⟩).contMDiffWithinAt
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Global `C^n` (`n ≤ ∞`) regularity of the pushforward `y ↦ df_y(W_y)`. -/
theorem contMDiff_pushforward_section {n : ℕ∞ω} (hn : n ≤ ∞) (f : C^∞⟮I, M; J, N⟯)
    {W : Π y : M, TangentSpace I y} (hW : CMDiff n (T% W)) :
    ContMDiff I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (mfderiv I J f y (W y))) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_pushforward_section hn f isOpen_univ hW.contMDiffOn
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Coordinate and pullback-bundle differentiability of `y ↦ df_y(W_y)` for `W` differentiable at
`x`. -/
theorem pushforward_coord_data (f : C^∞⟮I, M; J, N⟯) {x : M}
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) :
    let eN := trivializationAt EN (TangentSpace J) (f x)
    let ψ : M → EN := extChartAt J (f x) ∘ f
    let s : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
      fun y ↦ mfderiv I J f y (W y)
    (∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I y,
      eN.continuousLinearMapAt ℝ (f y) (mfderiv I J f y w) = mvfderiv I ψ y w) ∧
    MDifferentiableAt I 𝓘(ℝ, EN) (fun y ↦ mvfderiv I ψ y (W y)) x ∧
    MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun y ↦ TotalSpace.mk' EN y (s y)) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  set eN := trivializationAt EN (TangentSpace J) (f x)
  have hchart : f x ∈ (chartAt HN (f x)).source := mem_chart_source HN (f x)
  have hbase : f x ∈ eN.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x)
  let ψ : M → EN := extChartAt J (f x) ∘ f
  have hf2 : ContMDiffAt I J 2 f x := (f.contMDiff x).of_le (by simp)
  have hψ : ContMDiffAt I 𝓘(ℝ, EN) 2 ψ x :=
    (contMDiffAt_extChartAt' (I := J) (n := 2) hchart).comp x hf2
  have heq : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I y,
      eN.continuousLinearMapAt ℝ (f y) (mfderiv I J f y w) = mvfderiv I ψ y w := by
    filter_upwards [hf2.continuousAt.preimage_mem_nhds ((chartAt HN (f x)).open_source.mem_nhds
      hchart), hf2.eventually_mdifferentiableAt (by norm_num)] with y hyc hyd w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hyc]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hyc) hyd w).symm
  have hψW : MDifferentiableAt I 𝓘(ℝ, EN) (fun y ↦ mvfderiv I ψ y (W y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply hψ (by simp) hW
  let s : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J f y (W y)
  have hs : MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun y ↦ TotalSpace.mk' EN y (s y)) x := by
    rw [mdifferentiableAt_section]
    refine hψW.congr_of_eventuallyEq ?_
    filter_upwards [heq, hf2.continuousAt.preimage_mem_nhds (eN.open_baseSet.mem_nhds hbase)]
      with y hy hyb
    change (eN ⟨f y, mfderiv I J f y (W y)⟩).2 = mvfderiv I ψ y (W y)
    rw [← eN.continuousLinearMapAt_apply_of_mem ℝ hyb, hy (W y)]
  exact ⟨heq, hψW, hs⟩
/-- **Torsion-freeness along `f`**: for any torsion-free tangent-bundle connection `cov` on `N` and
differentiable vector fields `X, Y` on `M`, the antisymmetrized pullback covariant derivative of
their pushforwards along `f` equals the pushforward of their Lie bracket `df_x([X, Y]_x)`. -/
theorem pullback_mfderiv_sub_eq_mlieBracket
    {cov : CovariantDerivative J EN (TangentSpace J : N → Type _)} (ht : cov.IsTorsionFree)
    (f : C^∞⟮I, M; J, N⟯) {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.pullback I f (fun y ↦ (mfderiv I J f y (Y y) :
        ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x (X x) -
      cov.pullback I f (fun y ↦ (mfderiv I J f y (X y) :
        ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x (Y x) =
      mfderiv I J f x (mlieBracket I X Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  set eN := trivializationAt EN (TangentSpace J) (f x)
  have hchart : f x ∈ (chartAt HN (f x)).source := mem_chart_source HN (f x)
  have hext : f x ∈ (extChartAt J (f x)).source := mem_extChartAt_source (f x)
  have hbase : f x ∈ eN.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x)
  have hfx : MDifferentiableAt I J f x := f.contMDiff.mdifferentiable (by simp) x
  let ψ : M → EN := extChartAt J (f x) ∘ f
  have hψ : ContMDiffAt I 𝓘(ℝ, EN) 2 ψ x :=
    (contMDiffAt_extChartAt' (I := J) (n := 2) hchart).comp x ((f.contMDiff x).of_le (by simp))
  let sX : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J f y (X y)
  let sY : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J f y (Y y)
  obtain ⟨heqX, -, hsX⟩ := pushforward_coord_data f hX
  obtain ⟨heqY, -, hsY⟩ := pushforward_coord_data f hY
  have hevX : (fun y ↦ eN.continuousLinearMapAt ℝ (f y) (sX y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I ψ y (X y) := heqX.mono fun y hy ↦ hy (X y)
  have hevY : (fun y ↦ eN.continuousLinearMapAt ℝ (f y) (sY y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I ψ y (Y y) := heqY.mono fun y hy ↦ hy (Y y)
  let v₁ : TangentSpace J (f x) := cov.pullback I f sY x (X x)
  let v₂ : TangentSpace J (f x) := cov.pullback I f sX x (Y x)
  change v₁ - v₂ = mfderiv I J f x (mlieBracket I X Y x)
  apply (eN.continuousLinearEquivAt ℝ (f x) hbase).injective
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hbase, map_sub]
  rw [show v₁ = cov.pullback I f sY x (X x) from rfl,
    show v₂ = cov.pullback I f sX x (Y x) from rfl,
    CovariantDerivative.continuousLinearMapAt_pullback_tangentSpace_apply cov f eN hbase hfx hsY,
    CovariantDerivative.continuousLinearMapAt_pullback_tangentSpace_apply cov f eN hbase hfx hsX,
    hevY.mvfderiv_eq, hevX.mvfderiv_eq, heqX.self_of_nhds (mlieBracket I X Y x),
    mvfderiv_mlieBracket hψ (by simp) hX hY,
    TauCeti.Manifold.christoffelMap_comm ht (Module.finBasis ℝ EN) (f x) hext]
  abel

end PullbackLeviCivita

/-! ### 2. Induced Metric, Radical Distribution, and Duggal–Bejancu 4-Class Taxonomy -/

section InducedMetricRegularity

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsNormableSpaceTangentM (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

local instance instIsNormableSpaceTangentN (y : N) : IsNormableSpace ℝ (TangentSpace J y) :=
  instIsNormableSpaceTangentSpace J y

/-- Local-frame smoothness criterion for `C^∞` covector fields on `M`. -/
theorem contMDiff_covector_of_localFrame {Φ : Π y : M, TangentSpace I y →L[ℝ] ℝ}
    (hΦ : ∀ x₀ : M, ∀ j : Fin (Module.finrank ℝ EM),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ Φ y ((trivializationAt EM (TangentSpace I) x₀).localFrame
          (Module.finBasis ℝ EM) j y))
        (trivializationAt EM (TangentSpace I) x₀).baseSet) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (Φ y)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let e := trivializationAt EM (TangentSpace I : M → Type _) x₀
  let eR := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀
  have heR : ∀ (z y : M) (v : Bundle.Trivial M ℝ y),
      (trivializationAt ℝ (Bundle.Trivial M ℝ) z ⟨y, v⟩).2 = v := fun z y v ↦ by
    simp [Bundle.Trivial.eq_trivialization]
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hhom := TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (n := ∞)
    (e := e) (e' := eR) (Module.finBasis ℝ EM) (f := id) (u := e.baseSet) contMDiffOn_id
    (fun y hy ↦ ⟨hy, by simp [eR, Bundle.Trivial.eq_trivialization]⟩)
    (A := fun y : M ↦ (Φ y : TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y))
    fun j y hy ↦ contMDiffWithinAt_totalSpace_iff.mpr
      ⟨contMDiffWithinAt_id, by simpa only [id, heR] using hΦ x₀ j y hy⟩
  exact hhom.contMDiffAt (e.open_baseSet.mem_nhds hx₀)

/-- Local-frame smoothness criterion for `C^∞` tangent bilinear forms on `M`. -/
theorem contMDiff_bilin_of_localFrame
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ∀ x₀ : M, ∀ i j : Fin (Module.finrank ℝ EM),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ B y
          ((trivializationAt EM (TangentSpace I) x₀).localFrame (Module.finBasis ℝ EM) i y)
          ((trivializationAt EM (TangentSpace I) x₀).localFrame (Module.finBasis ℝ EM) j y))
        (trivializationAt EM (TangentSpace I) x₀).baseSet) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let e := trivializationAt EM (TangentSpace I : M → Type _) x₀
  let eR := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀
  have heR : ∀ (z y : M) (v : Bundle.Trivial M ℝ y),
      (trivializationAt ℝ (Bundle.Trivial M ℝ) z ⟨y, v⟩).2 = v := fun z y v ↦ by
    simp [Bundle.Trivial.eq_trivialization]
  let V' : M → Type _ := fun z : M ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z
  let e' := trivializationAt (EM →L[ℝ] ℝ) V' x₀
  have hx₀ : x₀ ∈ e.baseSet ∩ e'.baseSet :=
    ⟨FiberBundle.mem_baseSet_trivializationAt' x₀,
      FiberBundle.mem_baseSet_trivializationAt (EM →L[ℝ] ℝ) V' x₀⟩
  let b := Module.finBasis ℝ EM
  have hi (i : Fin (Module.finrank ℝ EM)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (EM →L[ℝ] ℝ) (E := V') y (B y (e.localFrame b i y)))
        (e.baseSet ∩ e'.baseSet) :=
    (TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (n := ∞)
      (e := e) (e' := eR) b (f := id) (u := e.baseSet) contMDiffOn_id
      (fun y hy ↦ ⟨hy, by simp [eR, Bundle.Trivial.eq_trivialization]⟩)
      (A := fun y : M ↦ (B y (e.localFrame b i y) : V' y))
      fun j y hy ↦ contMDiffWithinAt_totalSpace_iff.mpr
        ⟨contMDiffWithinAt_id, by simpa only [id, heR] using hB x₀ i j y hy⟩).mono
      inter_subset_left
  have hhom := TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (n := ∞)
    (e := e) (e' := e') b (f := id) (u := e.baseSet ∩ e'.baseSet) contMDiffOn_id
    (fun _ hy ↦ hy) (A := fun y : M ↦ (B y : TangentSpace I y →L[ℝ] V' y)) hi
  exact hhom.contMDiffAt ((e.open_baseSet.inter e'.open_baseSet).mem_nhds hx₀)

/-- Local-frame smoothness criterion for `C^∞` tangent endomorphism fields on `M`. -/
theorem contMDiff_endomorphism_of_localFrame
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    (hA : ∀ x₀ : M, ∀ j : Fin (Module.finrank ℝ EM),
      CMDiff[(trivializationAt EM (TangentSpace I) x₀).baseSet] ∞
        (T% (fun y ↦ A y ((trivializationAt EM (TangentSpace I) x₀).localFrame
          (Module.finBasis ℝ EM) j y)))) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun y ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let e := trivializationAt EM (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hhom := TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (n := ∞)
    (e := e) (e' := e) (Module.finBasis ℝ EM) (f := id) (u := e.baseSet) contMDiffOn_id
    (fun _ hy ↦ ⟨hy, hy⟩) (A := A) (hA x₀)
  exact hhom.contMDiffAt (e.open_baseSet.mem_nhds hx₀)

/-- The **induced metric** `g_x = (f^* ḡ)_x` on `T_x M` as a continuous bilinear form, pulling back
the ambient nondegenerate semi-Riemannian metric `ḡ` along `df_x`. When `M` is a null submanifold,
`inducedMetricCLM gBar f x` is degenerate on `T_x M`. -/
@[expose] def inducedMetricCLM (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (gBar (f x)).bilinearComp (mfderiv I J f x) (mfderiv I J f x)

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
/-- Unfolding formula for `inducedMetricCLM`. -/
theorem inducedMetricCLM_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) :
    inducedMetricCLM gBar f x = (gBar (f x)).bilinearComp (mfderiv I J f x) (mfderiv I J f x) := rfl
omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
/-- Pointwise evaluation of the induced metric `g_x(u, v) = ḡ_{f(x)}(df_x u, df_x v)`. -/
theorem inducedMetricCLM_apply (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) (u v : TangentSpace I x) :
    inducedMetricCLM gBar f x u v = gBar (f x) (mfderiv I J f x u) (mfderiv I J f x v) := rfl
omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
/-- The induced bilinear form `g = f^* ḡ` is symmetric in every tangent fiber. -/
theorem inducedMetricCLM_comm (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) (u v : TangentSpace I x) :
    inducedMetricCLM gBar f x u v = inducedMetricCLM gBar f x v u :=
  gBar.apply_comm (f x) (mfderiv I J f x u) (mfderiv I J f x v)
omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
/-- Algebraic `LinearMap.BilinForm.IsSymm` witness for `inducedMetricCLM`. -/
theorem isSymm_inducedMetricCLM (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) : (inducedMetricCLM gBar f x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ inducedMetricCLM_comm gBar f x u v⟩
omit [FiniteDimensional ℝ EN] in
/-- Smoothness (`C^∞`) of `inducedMetricCLM gBar f` as a section of bilinear forms on `TM`. -/
theorem contMDiff_inducedMetricCLM (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (inducedMetricCLM gBar f x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine contMDiff_bilin_of_localFrame fun x₀ i j ↦ ?_
  let e := trivializationAt EM (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis ℝ EM
  exact contMDiffOn_metric_pullback le_rfl gBar f
    (contMDiffOn_pushforward_section le_rfl f e.open_baseSet
      (e.contMDiffOn_localFrame_baseSet ∞ b i))
    (contMDiffOn_pushforward_section le_rfl f e.open_baseSet
      (e.contMDiffOn_localFrame_baseSet ∞ b j))
/-- Bundled `C^∞` section of continuous bilinear forms representing `g = f^* ḡ`. -/
@[expose] def inducedMetric (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) :
    Cₛ^∞⟮I; EM →L[ℝ] EM →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯ :=
  ⟨inducedMetricCLM gBar f, contMDiff_inducedMetricCLM gBar f⟩
omit [FiniteDimensional ℝ EN] in
/-- Unfolding formula for `inducedMetric`. -/
theorem inducedMetric_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) :
    inducedMetric gBar f = ⟨inducedMetricCLM gBar f, contMDiff_inducedMetricCLM gBar f⟩ := rfl
omit [FiniteDimensional ℝ EN] in
/-- Pointwise evaluation of the bundled `inducedMetric`. -/
@[simp, grind =] theorem inducedMetric_apply (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) (u v : TangentSpace I x) :
    inducedMetric gBar f x u v = gBar (f x) (mfderiv I J f x u) (mfderiv I J f x v) := rfl
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Pairing two differentiable vector fields with `inducedMetricCLM` yields a differentiable scalar
function. -/
theorem mdifferentiableAt_inducedMetricCLM_apply
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ inducedMetricCLM gBar f y (Y y) (Z y)) x :=
  mdifferentiableAt_metric_pullback gBar f (pushforward_coord_data f hY).2.2
    (pushforward_coord_data f hZ).2.2

end InducedMetricRegularity

section Taxonomy

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]

/-- The **tangent image** `df_x(T_x M) ≤ T_{f(x)} N` of `f` at `x`. -/
@[expose] def tangentImage (f : C^∞⟮I, M; J, N⟯) (x : M) : Submodule ℝ (TangentSpace J (f x)) :=
  LinearMap.range (mfderiv I J f x).toLinearMap
/-- Unfolding formula for `tangentImage`. -/
theorem tangentImage_def (f : C^∞⟮I, M; J, N⟯) (x : M) :
    tangentImage f x = LinearMap.range (mfderiv I J f x).toLinearMap := rfl
/-- Membership in `tangentImage f x`. -/
@[simp, grind =] theorem mem_tangentImage_iff (f : C^∞⟮I, M; J, N⟯) (x : M)
    (w : TangentSpace J (f x)) :
    w ∈ tangentImage f x ↔ ∃ u : TangentSpace I x, mfderiv I J f x u = w := Iff.rfl
/-- For a smooth immersion `f`, `df_x(T_x M)` has dimension `finrank ℝ EM`. -/
theorem finrank_tangentImage_eq {f : C^∞⟮I, M; J, N⟯} (hf : Manifold.IsImmersion I J ∞ f)
    (x : M) : Module.finrank ℝ (tangentImage f x) = Module.finrank ℝ EM :=
  LinearMap.finrank_range_of_inj (hf.mfderiv_injective (by simp) x)
/-- At any point of a smooth immersion `f : M → N`, `dim M ≤ dim N`. -/
theorem finrank_le_of_isImmersion [FiniteDimensional ℝ EN] {f : C^∞⟮I, M; J, N⟯}
    (hf : Manifold.IsImmersion I J ∞ f) (x : M) :
    Module.finrank ℝ EM ≤ Module.finrank ℝ EN :=
  LinearMap.finrank_le_finrank_of_injective (hf.mfderiv_injective (by simp) x)

variable [IsManifold J ∞ N]

/-- The **normal subspace** `T_x M^⊥ = {w ∈ T_{f(x)} N | ∀ v ∈ df_x(T_x M), ḡ(v, w) = 0}` with
respect to the ambient semi-Riemannian metric `ḡ`. -/
@[expose] def normalSubspace (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) : Submodule ℝ (TangentSpace J (f x)) :=
  (gBar (f x)).toBilinForm.orthogonal (tangentImage f x)
/-- Unfolding formula for `normalSubspace`. -/
theorem normalSubspace_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) :
    normalSubspace gBar f x = (gBar (f x)).toBilinForm.orthogonal (tangentImage f x) := rfl
/-- Membership characterization of `normalSubspace gBar f x` in terms of `mfderiv I J f x`. -/
@[simp, grind =] theorem mem_normalSubspace_iff
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) (x : M)
    (w : TangentSpace J (f x)) :
    w ∈ normalSubspace gBar f x ↔
      ∀ u : TangentSpace I x, gBar (f x) (mfderiv I J f x u) w = 0 := by
  simp only [normalSubspace, LinearMap.BilinForm.mem_orthogonal_iff, mem_tangentImage_iff]
  exact ⟨fun hw u ↦ hw _ ⟨u, rfl⟩, fun hw _ ⟨u, hu⟩ ↦ hu ▸ hw u⟩
/-- Symmetric form of membership in `normalSubspace gBar f x`. -/
theorem mem_normalSubspace_iff' (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) (w : TangentSpace J (f x)) :
    w ∈ normalSubspace gBar f x ↔
      ∀ u : TangentSpace I x, gBar (f x) w (mfderiv I J f x u) = 0 := by
  simp_rw [mem_normalSubspace_iff, gBar.apply_comm (f x) w]
/-- For a smooth immersion `f`, `dim (T_x M^⊥) = finrank ℝ EN - finrank ℝ EM`. -/
theorem finrank_normalSubspace_eq [FiniteDimensional ℝ EN]
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    {f : C^∞⟮I, M; J, N⟯} (hf : Manifold.IsImmersion I J ∞ f) (x : M) :
    Module.finrank ℝ (normalSubspace gBar f x) = Module.finrank ℝ EN - Module.finrank ℝ EM := by
  rw [normalSubspace, LinearMap.BilinForm.finrank_orthogonal (gBar.nondegenerate (f x)),
    finrank_tangentImage_eq hf x]; rfl
/-- The **radical (null) subspace** `Rad T_x M = {u ∈ T_x M | ∀ v ∈ T_x M, g_x(u, v) = 0}` of the
induced bilinear form `g_x = (f^* ḡ)_x`. -/
@[expose] def radicalSubspace (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) : Submodule ℝ (TangentSpace I x) where
  carrier := {u | ∀ v : TangentSpace I x, inducedMetricCLM gBar f x u v = 0}
  add_mem' {u₁ u₂} hu₁ hu₂ v := by simp [hu₁ v, hu₂ v]
  zero_mem' v := by simp
  smul_mem' c u hu v := by simp [hu v]
/-- Unfolding formula for the carrier of `radicalSubspace`. -/
theorem radicalSubspace_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) :
    (radicalSubspace gBar f x : Set (TangentSpace I x)) =
      {u | ∀ v : TangentSpace I x, inducedMetricCLM gBar f x u v = 0} := rfl
/-- Membership characterization of `radicalSubspace`. -/
@[simp, grind =] theorem mem_radicalSubspace_iff
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) (x : M)
    (u : TangentSpace I x) :
    u ∈ radicalSubspace gBar f x ↔
      ∀ v : TangentSpace I x, inducedMetricCLM gBar f x u v = 0 := Iff.rfl
/-- Pairing with an element of `radicalSubspace` on the left vanishes. -/
theorem inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {x : M}
    {u : TangentSpace I x} (hu : u ∈ radicalSubspace gBar f x) (v : TangentSpace I x) :
    inducedMetricCLM gBar f x u v = 0 := hu v
/-- Pairing with an element of `radicalSubspace` on the right vanishes. -/
theorem inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {x : M}
    (u : TangentSpace I x) {v : TangentSpace I x} (hv : v ∈ radicalSubspace gBar f x) :
    inducedMetricCLM gBar f x u v = 0 := by rw [inducedMetricCLM_comm, hv u]
/-- **Radical-intersection identity** (`df_x(Rad T_x M) = df_x(T_x M) ∩ T_x M^⊥`): the pushforward
of the radical subspace equals the intersection of the tangent image and the normal subspace. -/
theorem map_radicalSubspace_eq_inf (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) :
    (radicalSubspace gBar f x).map (mfderiv I J f x).toLinearMap =
      tangentImage f x ⊓ normalSubspace gBar f x := by
  ext w
  simp only [Submodule.mem_map, mem_radicalSubspace_iff, inducedMetricCLM_apply,
    ContinuousLinearMap.coe_coe, Submodule.mem_inf, mem_tangentImage_iff, mem_normalSubspace_iff']
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨⟨u, h⟩, h ▸ hu⟩, fun ⟨⟨u, h⟩, hw⟩ ↦ ⟨u, h ▸ hw, h⟩⟩
/-- For a smooth immersion `f`, `dim Rad T_x M = dim (df_x(T_x M) ∩ T_x M^⊥)`. -/
theorem finrank_radicalSubspace_eq_finrank_inf
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) {f : C^∞⟮I, M; J, N⟯}
    (hf : Manifold.IsImmersion I J ∞ f) (x : M) :
    Module.finrank ℝ (radicalSubspace gBar f x) =
      Module.finrank ℝ ↥(tangentImage f x ⊓ normalSubspace gBar f x) := by
  rw [← map_radicalSubspace_eq_inf gBar f x]
  exact ((Submodule.equivMapOfInjective _ (hf.mfderiv_injective (by simp) x) _).finrank_eq)
/-- **Radical dimension bound**: for a smooth immersion `f : M → N` of an `m`-manifold into an
`(m + n)`-manifold, `dim Rad T_x M ≤ min m n`. -/
theorem finrank_radicalSubspace_le_min [FiniteDimensional ℝ EN]
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) {f : C^∞⟮I, M; J, N⟯}
    (hf : Manifold.IsImmersion I J ∞ f) (x : M) :
    Module.finrank ℝ (radicalSubspace gBar f x) ≤
      min (Module.finrank ℝ EM) (Module.finrank ℝ EN - Module.finrank ℝ EM) := by
  rw [finrank_radicalSubspace_eq_finrank_inf gBar hf x, le_min_iff]
  exact ⟨(Submodule.finrank_mono inf_le_left).trans_eq (finrank_tangentImage_eq hf x),
    (Submodule.finrank_mono inf_le_right).trans_eq (finrank_normalSubspace_eq gBar hf x)⟩
/-- A smooth immersion `f : M → N` of positive dimension and codimension into `(N, ḡ)` is a
**null (lightlike) submanifold** if `Rad T_x M` is nontrivial at every point `x : M`. -/
@[expose] def IsNullSubmanifold (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) : Prop :=
  Manifold.IsImmersion I J ∞ f ∧ 1 ≤ Module.finrank ℝ EM ∧
    1 ≤ Module.finrank ℝ EN - Module.finrank ℝ EM ∧ ∀ x : M, Nontrivial (radicalSubspace gBar f x)
/-- Unfolding formula for `IsNullSubmanifold`. -/
theorem isNullSubmanifold_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) :
    IsNullSubmanifold gBar f = (Manifold.IsImmersion I J ∞ f ∧ 1 ≤ Module.finrank ℝ EM ∧
      1 ≤ Module.finrank ℝ EN - Module.finrank ℝ EM ∧
      ∀ x : M, Nontrivial (radicalSubspace gBar f x)) := rfl
/-- Characterization of `IsNullSubmanifold`. -/
@[simp, grind =] theorem isNullSubmanifold_iff
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) :
    IsNullSubmanifold gBar f ↔ Manifold.IsImmersion I J ∞ f ∧ 1 ≤ Module.finrank ℝ EM ∧
      1 ≤ Module.finrank ℝ EN - Module.finrank ℝ EM ∧
      ∀ x : M, Nontrivial (radicalSubspace gBar f x) := Iff.rfl

variable [IsManifold I ∞ M]

/-- The radical distribution `x ↦ Rad T_x M` has **constant radical rank `r`** if it is a smooth
(`C^∞`) tangent distribution of constant rank `r` on `M`. -/
@[expose] def HasConstantRadicalRank (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) : Prop :=
  (∀ x : M, Module.finrank ℝ (radicalSubspace gBar f x) = r) ∧
    TauCeti.IsContMDiffDistribution I ∞ r (radicalSubspace gBar f)
/-- Unfolding formula for `HasConstantRadicalRank`. -/
theorem hasConstantRadicalRank_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    HasConstantRadicalRank gBar f r =
      ((∀ x : M, Module.finrank ℝ (radicalSubspace gBar f x) = r) ∧
        TauCeti.IsContMDiffDistribution I ∞ r (radicalSubspace gBar f)) := rfl
/-- Characterization of `HasConstantRadicalRank`. -/
@[simp, grind =] theorem hasConstantRadicalRank_iff
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    HasConstantRadicalRank gBar f r ↔
      (∀ x : M, Module.finrank ℝ (radicalSubspace gBar f x) = r) ∧
        TauCeti.IsContMDiffDistribution I ∞ r (radicalSubspace gBar f) := Iff.rfl
/-- **Class 1 (Proper `r`-null submanifold)**: `1 ≤ r < min m n` (`m = dim M`, `n = dim N - m`)
with smooth radical distribution of rank `r`. -/
@[expose] def IsProperRNullSubmanifold (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) : Prop :=
  Manifold.IsImmersion I J ∞ f ∧ 1 ≤ Module.finrank ℝ EM ∧
    1 ≤ Module.finrank ℝ EN - Module.finrank ℝ EM ∧
    Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
    HasConstantRadicalRank gBar f r ∧ 1 ≤ r ∧
    r < min (Module.finrank ℝ EM) (Module.finrank ℝ EN - Module.finrank ℝ EM)
/-- Unfolding formula for `IsProperRNullSubmanifold`. -/
theorem isProperRNullSubmanifold_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    IsProperRNullSubmanifold gBar f r = (Manifold.IsImmersion I J ∞ f ∧ 1 ≤ Module.finrank ℝ EM ∧
      1 ≤ Module.finrank ℝ EN - Module.finrank ℝ EM ∧
      Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
      HasConstantRadicalRank gBar f r ∧ 1 ≤ r ∧
      r < min (Module.finrank ℝ EM) (Module.finrank ℝ EN - Module.finrank ℝ EM)) := rfl
/-- Characterization of `IsProperRNullSubmanifold`. -/
@[simp, grind =] theorem isProperRNullSubmanifold_iff
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    IsProperRNullSubmanifold gBar f r ↔ Manifold.IsImmersion I J ∞ f ∧ 1 ≤ Module.finrank ℝ EM ∧
      1 ≤ Module.finrank ℝ EN - Module.finrank ℝ EM ∧
      Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
      HasConstantRadicalRank gBar f r ∧ 1 ≤ r ∧
      r < min (Module.finrank ℝ EM) (Module.finrank ℝ EN - Module.finrank ℝ EM) := Iff.rfl
/-- **Class 2 (Coisotropic null submanifold)**: `1 ≤ r = n < m`, so `TM^⊥ ⊆ TM`. -/
@[expose] def IsCoisotropicNullSubmanifold (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) : Prop :=
  Manifold.IsImmersion I J ∞ f ∧ 1 ≤ r ∧ r = Module.finrank ℝ EN - Module.finrank ℝ EM ∧
    r < Module.finrank ℝ EM ∧
    Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
    HasConstantRadicalRank gBar f r
/-- Unfolding formula for `IsCoisotropicNullSubmanifold`. -/
theorem isCoisotropicNullSubmanifold_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    IsCoisotropicNullSubmanifold gBar f r = (Manifold.IsImmersion I J ∞ f ∧ 1 ≤ r ∧
      r = Module.finrank ℝ EN - Module.finrank ℝ EM ∧ r < Module.finrank ℝ EM ∧
      Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
      HasConstantRadicalRank gBar f r) := rfl
/-- Characterization of `IsCoisotropicNullSubmanifold`. -/
@[simp, grind =] theorem isCoisotropicNullSubmanifold_iff
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    IsCoisotropicNullSubmanifold gBar f r ↔ Manifold.IsImmersion I J ∞ f ∧ 1 ≤ r ∧
      r = Module.finrank ℝ EN - Module.finrank ℝ EM ∧ r < Module.finrank ℝ EM ∧
      Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
      HasConstantRadicalRank gBar f r := Iff.rfl
/-- **Class 3 (Isotropic null submanifold)**: `1 ≤ r = m < n`, so `Rad TM = TM`. -/
@[expose] def IsIsotropicNullSubmanifold (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) : Prop :=
  Manifold.IsImmersion I J ∞ f ∧ 1 ≤ r ∧ r = Module.finrank ℝ EM ∧
    r < Module.finrank ℝ EN - Module.finrank ℝ EM ∧
    Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
    HasConstantRadicalRank gBar f r
/-- Unfolding formula for `IsIsotropicNullSubmanifold`. -/
theorem isIsotropicNullSubmanifold_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    IsIsotropicNullSubmanifold gBar f r = (Manifold.IsImmersion I J ∞ f ∧ 1 ≤ r ∧
      r = Module.finrank ℝ EM ∧ r < Module.finrank ℝ EN - Module.finrank ℝ EM ∧
      Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
      HasConstantRadicalRank gBar f r) := rfl
/-- Characterization of `IsIsotropicNullSubmanifold`. -/
@[simp, grind =] theorem isIsotropicNullSubmanifold_iff
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    IsIsotropicNullSubmanifold gBar f r ↔ Manifold.IsImmersion I J ∞ f ∧ 1 ≤ r ∧
      r = Module.finrank ℝ EM ∧ r < Module.finrank ℝ EN - Module.finrank ℝ EM ∧
      Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
      HasConstantRadicalRank gBar f r := Iff.rfl
/-- **Class 4 (Totally null submanifold)**: `1 ≤ r = m = n`, `Rad TM = TM = TM^⊥`. -/
@[expose] def IsTotallyNullSubmanifold (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) : Prop :=
  Manifold.IsImmersion I J ∞ f ∧ 1 ≤ r ∧ r = Module.finrank ℝ EM ∧
    r = Module.finrank ℝ EN - Module.finrank ℝ EM ∧
    Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
    HasConstantRadicalRank gBar f r
/-- Unfolding formula for `IsTotallyNullSubmanifold`. -/
theorem isTotallyNullSubmanifold_def (gBar : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    IsTotallyNullSubmanifold gBar f r = (Manifold.IsImmersion I J ∞ f ∧ 1 ≤ r ∧
      r = Module.finrank ℝ EM ∧ r = Module.finrank ℝ EN - Module.finrank ℝ EM ∧
      Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
      HasConstantRadicalRank gBar f r) := rfl
/-- Characterization of `IsTotallyNullSubmanifold`. -/
@[simp, grind =] theorem isTotallyNullSubmanifold_iff
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) (r : ℕ) :
    IsTotallyNullSubmanifold gBar f r ↔ Manifold.IsImmersion I J ∞ f ∧ 1 ≤ r ∧
      r = Module.finrank ℝ EM ∧ r = Module.finrank ℝ EN - Module.finrank ℝ EM ∧
      Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) = Module.finrank ℝ EN ∧
      HasConstantRadicalRank gBar f r := Iff.rfl

variable [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN]

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
private lemma nontrivial_radicalSubspace_of_rank
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (hr : 1 ≤ r) (h : HasConstantRadicalRank gBar f r) (x : M) :
    Nontrivial (radicalSubspace gBar f x) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have h0 := h.1 x; rw [Module.finrank_zero_of_subsingleton] at h0; omega
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Every proper `r`-null submanifold is a null submanifold. -/
theorem IsProperRNullSubmanifold.isNullSubmanifold
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsProperRNullSubmanifold gBar f r) : IsNullSubmanifold gBar f :=
  ⟨h.1, h.2.1, h.2.2.1, nontrivial_radicalSubspace_of_rank h.2.2.2.2.2.1 h.2.2.2.2.1⟩
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Every coisotropic `r`-null submanifold is a null submanifold. -/
theorem IsCoisotropicNullSubmanifold.isNullSubmanifold
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsCoisotropicNullSubmanifold gBar f r) : IsNullSubmanifold gBar f :=
  ⟨h.1, by have := h.2.1; have := h.2.2.2.1; omega,
    by have := h.2.1; have := h.2.2.1; omega,
    nontrivial_radicalSubspace_of_rank h.2.1 h.2.2.2.2.2⟩
omit [FiniteDimensional ℝ EM] in
/-- On a coisotropic null submanifold, `df_x(Rad T_x M) = T_x M^⊥` (`S(TM^⊥) = {0}`). -/
theorem IsCoisotropicNullSubmanifold.map_radicalSubspace_eq_normalSubspace
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsCoisotropicNullSubmanifold gBar f r) (x : M) :
    (radicalSubspace gBar f x).map (mfderiv I J f x).toLinearMap = normalSubspace gBar f x := by
  rw [map_radicalSubspace_eq_inf]
  refine Submodule.eq_of_le_of_finrank_eq inf_le_right ?_
  rw [← finrank_radicalSubspace_eq_finrank_inf gBar h.1 x, h.2.2.2.2.2.1 x,
    finrank_normalSubspace_eq gBar h.1 x, h.2.2.1]
omit [FiniteDimensional ℝ EM] in
/-- On a coisotropic null submanifold, `T_x M^⊥ ≤ df_x(T_x M)`. -/
theorem IsCoisotropicNullSubmanifold.normalSubspace_le_tangentImage
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsCoisotropicNullSubmanifold gBar f r) (x : M) :
    normalSubspace gBar f x ≤ tangentImage f x := by
  rw [← h.map_radicalSubspace_eq_normalSubspace x, map_radicalSubspace_eq_inf]; exact inf_le_left
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Every isotropic `r`-null submanifold is a null submanifold. -/
theorem IsIsotropicNullSubmanifold.isNullSubmanifold
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsIsotropicNullSubmanifold gBar f r) : IsNullSubmanifold gBar f :=
  ⟨h.1, by have := h.2.1; have := h.2.2.1; omega,
    by have := h.2.1; have := h.2.2.2.1; omega,
    nontrivial_radicalSubspace_of_rank h.2.1 h.2.2.2.2.2⟩
omit [FiniteDimensional ℝ EN] in
/-- On an isotropic null submanifold, `Rad T_x M = ⊤` (`S(TM) = {0}`). -/
theorem IsIsotropicNullSubmanifold.radicalSubspace_eq_top
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsIsotropicNullSubmanifold gBar f r) (x : M) : radicalSubspace gBar f x = ⊤ :=
  Submodule.eq_top_of_finrank_eq ((h.2.2.2.2.2.1 x).trans h.2.2.1)
omit [FiniteDimensional ℝ EN] in
/-- On an isotropic null submanifold, `df_x(T_x M) ≤ T_x M^⊥` and the induced metric vanishes. -/
theorem IsIsotropicNullSubmanifold.tangentImage_le_normalSubspace
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsIsotropicNullSubmanifold gBar f r) (x : M) :
    tangentImage f x ≤ normalSubspace gBar f x := by
  have hmap := map_radicalSubspace_eq_inf gBar f x
  rw [h.radicalSubspace_eq_top x, Submodule.map_top, ← tangentImage_def] at hmap
  exact hmap.le.trans inf_le_right
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Every totally null submanifold is a null submanifold. -/
theorem IsTotallyNullSubmanifold.isNullSubmanifold
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsTotallyNullSubmanifold gBar f r) : IsNullSubmanifold gBar f :=
  ⟨h.1, by have := h.2.1; have := h.2.2.1; omega,
    by have := h.2.1; have := h.2.2.2.1; omega,
    nontrivial_radicalSubspace_of_rank h.2.1 h.2.2.2.2.2⟩
omit [FiniteDimensional ℝ EN] in
/-- On a totally null submanifold, `Rad T_x M = ⊤` (`S(TM) = {0}`). -/
theorem IsTotallyNullSubmanifold.radicalSubspace_eq_top
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsTotallyNullSubmanifold gBar f r) (x : M) : radicalSubspace gBar f x = ⊤ :=
  Submodule.eq_top_of_finrank_eq ((h.2.2.2.2.2.1 x).trans h.2.2.1)
/-- On a totally null submanifold, `T_x M^⊥ = df_x(T_x M)` (`S(TM) = S(TM^⊥) = {0}`). -/
theorem IsTotallyNullSubmanifold.normalSubspace_eq_tangentImage
    {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯} {r : ℕ}
    (h : IsTotallyNullSubmanifold gBar f r) (x : M) :
    normalSubspace gBar f x = tangentImage f x := by
  have hmap := map_radicalSubspace_eq_inf gBar f x
  rw [h.radicalSubspace_eq_top x, Submodule.map_top, ← tangentImage_def] at hmap
  refine (Submodule.eq_of_le_of_finrank_eq (hmap.le.trans inf_le_right) ?_).symm
  have hr1 := h.2.2.1; have hr2 := h.2.2.2.1
  rw [finrank_tangentImage_eq h.1 x, finrank_normalSubspace_eq gBar h.1 x]; omega
omit [FiniteDimensional ℝ EM] in
/-- **Exhaustiveness of the Duggal–Bejancu four-class taxonomy**: every nonempty constant-rank
`r`-null submanifold (`r ≥ 1`, `m ≥ 1`, `n ≥ 1`) falls into one of the four classes: proper
`r`-null, coisotropic, isotropic, or totally null. -/
theorem duggal_bejancu_four_class_classification [Nonempty M]
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) {f : C^∞⟮I, M; J, N⟯}
    (hf : Manifold.IsImmersion I J ∞ f) (hm : 1 ≤ Module.finrank ℝ EM)
    (hn : 1 ≤ Module.finrank ℝ EN - Module.finrank ℝ EM) {r : ℕ} (hr : 1 ≤ r)
    (hrad : HasConstantRadicalRank gBar f r) :
    IsProperRNullSubmanifold gBar f r ∨ IsCoisotropicNullSubmanifold gBar f r ∨
      IsIsotropicNullSubmanifold gBar f r ∨ IsTotallyNullSubmanifold gBar f r := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hsum : Module.finrank ℝ EM + (Module.finrank ℝ EN - Module.finrank ℝ EM) =
      Module.finrank ℝ EN := Nat.add_sub_of_le (finrank_le_of_isImmersion hf x₀)
  have hr_le : r ≤ min (Module.finrank ℝ EM) (Module.finrank ℝ EN - Module.finrank ℝ EM) :=
    hrad.1 x₀ ▸ finrank_radicalSubspace_le_min gBar hf x₀
  rcases lt_or_eq_of_le hr_le with hlt | rfl
  · exact Or.inl ⟨hf, hm, hn, hsum, hrad, hr, hlt⟩
  · rcases lt_trichotomy (Module.finrank ℝ EM) (Module.finrank ℝ EN - Module.finrank ℝ EM) with
      hmn | hmn | hmn
    · exact Or.inr (Or.inr (Or.inl ⟨hf, hr, min_eq_left hmn.le, by omega, hsum, hrad⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hf, hr, by omega, by omega, hsum, hrad⟩))
    · exact Or.inr (Or.inl ⟨hf, hr, min_eq_right hmn.le, by omega, hsum, hrad⟩)

end Taxonomy

/-! ### 3. Coisotropic Null Rigging and Smooth Projections -/

/-- Pullback of the ambient tangent bundle `TangentSpace J` along a bundled smooth map `f`. -/
abbrev PullbackAmbientTangent {EM HM M EN HN N : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    (f : C^∞⟮I, M; J, N⟯) : M → Type _ :=
  (f : M → N) *ᵖ (TangentSpace J : N → Type _)

section CoisotropicNullRigging

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

local instance instIsNormableSpaceTangentMRig (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x
local instance instIsNormableSpaceTangentNRig (y : N) : IsNormableSpace ℝ (TangentSpace J y) :=
  instIsNormableSpaceTangentSpace J y

/-- A **coisotropic `r`-null rigging** `(M, g, S(TM), {ξ_i, N_i})` of a smooth immersion
`f : M → N` into `(N, ḡ)`: `1 ≤ r < dim M`, `dim N = dim M + r`, `TM = Rad TM ⊕ S(TM)`, `{ξ_i}` is
a smooth frame of `Rad TM`, and `{N_i}` is a smooth null transversal frame satisfying
`ḡ(df ξ_i, N_j) = δ_{ij}`, `ḡ(N_i, N_j) = 0`, and `ḡ(df u, N_i) = 0` for `u ∈ S(T_x M)`. -/
structure CoisotropicNullRigging
    (gBar : ContMDiffNondegenerateMetric (I := J) (M := N)) (r : ℕ) where
  /-- Positive radical rank `1 ≤ r`. -/
  hr : 1 ≤ r
  /-- Nonempty screen condition `r < dim M`. -/
  hr_lt : r < Module.finrank ℝ EM
  /-- Coisotropic codimension relation `dim N = dim M + r`. -/
  hdim : Module.finrank ℝ EN = Module.finrank ℝ EM + r
  /-- Underlying `C^∞` map `f : M → N` of the submanifold. -/
  f : C^∞⟮I, M; J, N⟯
  /-- Smooth immersion property of `f`. -/
  isImmersion : Manifold.IsImmersion I J ∞ f
  /-- Complementary screen subbundle `S(T_x M) ≤ T_x M`. -/
  screen : Π x : M, Submodule ℝ (TangentSpace I x)
  /-- Quasi-orthonormal radical frame `{ξ_i}` on `M`. -/
  ξ : Fin r → Π x : M, TangentSpace I x
  /-- Smoothness (`C^∞`) of each radical frame vector field `ξ_i`. -/
  contMDiff_ξ : ∀ i, CMDiff ∞ (T% (ξ i))
  /-- Quasi-orthonormal null transversal frame `{N_i}` along `f`. -/
  N : Fin r → Π x : M, TangentSpace J (f x)
  /-- Smoothness (`C^∞`) of each null transversal section `N_i` in the pullback bundle. -/
  contMDiff_N : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
    (fun x ↦ TotalSpace.mk' EN (E := PullbackAmbientTangent (I := I) (J := J) f) x (N i x))
  /-- `{ξ_i(x)}` spans `Rad T_x M` at every point `x : M`. -/
  span_ξ : ∀ x, Submodule.span ℝ (Set.range (ξ · x)) = radicalSubspace gBar f x
  /-- Direct-sum decomposition `T_x M = Rad T_x M ⊕ S(T_x M)`. -/
  isCompl_screen : ∀ x, IsCompl (radicalSubspace gBar f x) (screen x)
  /-- Biorthogonality `ḡ(df_x(ξ_i(x)), N_j(x)) = δ_{ij}`. -/
  metric_ξ_N : ∀ i j x, gBar (f x) (mfderiv I J f x (ξ i x)) (N j x) = if i = j then 1 else 0
  /-- Nullity and mutual orthogonality `ḡ(N_i(x), N_j(x)) = 0` of the transversal frame. -/
  metric_N_N : ∀ i j x, gBar (f x) (N i x) (N j x) = 0
  /-- Orthogonality `ḡ(df_x u, N_i(x)) = 0` between `S(T_x M)` and `{N_i(x)}`. -/
  ortho_screen_N : ∀ i x, ∀ u ∈ screen x, gBar (f x) (mfderiv I J f x u) (N i x) = 0

namespace CoisotropicNullRigging

variable {gBar : ContMDiffNondegenerateMetric (I := J) (M := N)} {r : ℕ}
  (R : CoisotropicNullRigging (I := I) (M := M) gBar r)

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Every vector `ξ_i(x)` belongs to `Rad T_x M`. -/
theorem ξ_mem_radicalSubspace (i : Fin r) (x : M) : R.ξ i x ∈ radicalSubspace gBar R.f x :=
  R.span_ξ x ▸ Submodule.subset_span (Set.mem_range_self i)
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Symmetry-flipped biorthogonality `ḡ(N_j(x), df_x(ξ_i(x))) = δ_{ij}`. -/
theorem metric_N_ξ (j i : Fin r) (x : M) :
    gBar (R.f x) (R.N j x) (mfderiv I J R.f x (R.ξ i x)) = if i = j then 1 else 0 := by
  rw [gBar.apply_comm]; exact R.metric_ξ_N i j x
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- The radical frame vectors `{ξ_i(x)}` are linearly independent at every point `x : M`. -/
theorem linearIndependent_ξ (x : M) : LinearIndependent ℝ (R.ξ · x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hpair : gBar (R.f x) (mfderiv I J R.f x (∑ i, c i • R.ξ i x)) (R.N j x) = 0 := by
    rw [hc, map_zero, map_zero]; rfl
  simpa [map_sum, map_smul, smul_apply, smul_eq_mul, R.metric_ξ_N] using hpair
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- The null transversal vectors `{N_i(x)}` are linearly independent in `T_{f(x)} N`. -/
theorem linearIndependent_N (x : M) : LinearIndependent ℝ (fun i ↦ R.N i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hpair : gBar (R.f x) (mfderiv I J R.f x (R.ξ i x)) (∑ j, c j • R.N j x) = 0 := by
    rw [hc, map_zero]
  simpa [map_sum, map_smul, smul_eq_mul, R.metric_ξ_N] using hpair
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `{ξ_i(x)}` forms a `Basis (Fin r) ℝ (Rad T_x M)`. -/
def radicalBasis (x : M) : Module.Basis (Fin r) ℝ (radicalSubspace gBar R.f x) :=
  (Module.Basis.span (linearIndependent_ξ R x)).map (LinearEquiv.ofEq _ _ (R.span_ξ x))
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Coercion of `radicalBasis` recovers `R.ξ i x`. -/
@[simp, grind =] theorem coe_radicalBasis (x : M) (i : Fin r) :
    (R.radicalBasis x i : TangentSpace I x) = R.ξ i x := by simp [radicalBasis]
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `{ξ_i}` is a global `C^∞` distribution frame of `Rad TM`. -/
theorem isDistributionFrameOn_ξ :
    TauCeti.IsDistributionFrameOn I ∞ (radicalSubspace gBar R.f) R.ξ Set.univ :=
  ⟨fun i ↦ (R.contMDiff_ξ i).contMDiffOn, fun _ ↦ R.linearIndependent_ξ _, fun _ ↦ R.span_ξ _⟩
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `Rad TM` is a `C^∞` distribution of constant rank `r`. -/
theorem hasConstantRadicalRank : HasConstantRadicalRank gBar R.f r :=
  ⟨fun x ↦ by rw [← R.span_ξ x, finrank_span_eq_card (R.linearIndependent_ξ x), Fintype.card_fin],
    R.isDistributionFrameOn_ξ.isContMDiffDistribution⟩
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Every `CoisotropicNullRigging` structure defines a coisotropic `r`-null submanifold. -/
theorem isCoisotropicNullSubmanifold : IsCoisotropicNullSubmanifold gBar R.f r :=
  ⟨R.isImmersion, R.hr, by have := R.hdim; omega, R.hr_lt, by have := R.hdim; omega,
    R.hasConstantRadicalRank⟩
omit [FiniteDimensional ℝ EN] in
/-- At every point `x : M`, `dim S(T_x M) = dim M - r`. -/
theorem finrank_screen_eq (x : M) : Module.finrank ℝ (R.screen x) = Module.finrank ℝ EM - r := by
  have h := Submodule.finrank_add_eq_of_isCompl (R.isCompl_screen x)
  rw [R.hasConstantRadicalRank.1 x,
    show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ EM from rfl] at h; omega
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- The **null transversal subspace** `ltr(T_x M) = Span{N_1(x), …, N_r(x)} ≤ T_{f(x)} N`. -/
@[expose] def transversalSubspace (x : M) : Submodule ℝ (TangentSpace J (R.f x)) :=
  Submodule.span ℝ (Set.range fun i ↦ R.N i x)
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Unfolding formula for `transversalSubspace`. -/
theorem transversalSubspace_def (x : M) :
    R.transversalSubspace x = Submodule.span ℝ (Set.range fun i ↦ R.N i x) := rfl
omit [FiniteDimensional ℝ EM] in
/-- Ambient tangent-space decomposition `T_{f(x)} N = df_x(T_x M) ⊕ ltr(T_x M)`. -/
theorem isCompl_tangentImage_transversalSubspace (x : M) :
    IsCompl (tangentImage R.f x) (R.transversalSubspace x) := by
  have hdisj : Disjoint (tangentImage R.f x) (R.transversalSubspace x) := by
    rw [Submodule.disjoint_def]; intro w ⟨u, hu⟩ htr; subst hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp htr
    have hci (i : Fin r) : c i = 0 := by
      have h1 : gBar (R.f x) (mfderiv I J R.f x u) (mfderiv I J R.f x (R.ξ i x)) = 0 :=
        inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right u (ξ_mem_radicalSubspace R i x)
      change ∑ j, c j • R.N j x = mfderiv I J R.f x u at hc
      rw [← hc, map_sum, FunLike.coe_sum, Finset.sum_apply] at h1
      simp_rw [map_smul, smul_apply, smul_eq_mul, R.metric_N_ξ] at h1; simpa using h1
    rw [← hc]; simp [hci]
  refine IsCompl.of_eq hdisj.eq_bot (Submodule.eq_top_of_finrank_eq ?_)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (tangentImage R.f x)
    (R.transversalSubspace x)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_tangentImage_eq R.isImmersion x,
    transversalSubspace, finrank_span_eq_card (R.linearIndependent_N x), Fintype.card_fin] at hsup
  exact hsup.trans (by change _ = Module.finrank ℝ EN; exact R.hdim.symm)
omit [FiniteDimensional ℝ EM] in
/-- Subtracting `∑ i, ḡ(w, df_x(ξ_i(x))) N_i(x)` projects any ambient vector `w ∈ T_{f(x)} N`
along `ltr(T_x M)` onto `df_x(T_x M)`. -/
theorem sub_sum_N_mem_tangentImage (x : M) (w : TangentSpace J (R.f x)) :
    w - ∑ i, gBar (R.f x) w (mfderiv I J R.f x (R.ξ i x)) • R.N i x ∈ tangentImage R.f x := by
  have htop : w ∈ tangentImage R.f x ⊔ R.transversalSubspace x := by
    rw [(R.isCompl_tangentImage_transversalSubspace x).sup_eq_top]; exact Submodule.mem_top
  obtain ⟨wt, ⟨u, rfl⟩, wn, hwn, rfl⟩ := Submodule.mem_sup.mp htop
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwn
  have hci (i : Fin r) :
      gBar (R.f x) (mfderiv I J R.f x u + ∑ j, c j • R.N j x)
        (mfderiv I J R.f x (R.ξ i x)) = c i := by
    have h0 : gBar (R.f x) (mfderiv I J R.f x u) (mfderiv I J R.f x (R.ξ i x)) = 0 :=
      inducedMetricCLM_eq_zero_of_mem_radicalSubspace_right u (ξ_mem_radicalSubspace R i x)
    change gBar (R.f x) (mfderiv I J R.f x u + ∑ j, c j • R.N j x)
      (mfderiv I J R.f x (R.ξ i x)) = c i
    rw [map_add, add_apply, h0, zero_add, map_sum, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [map_smul, smul_apply, smul_eq_mul, R.metric_N_ξ]; simp
  dsimp only [ContinuousLinearMap.coe_coe]; simp_rw [hci]; rw [add_sub_cancel_right]; exact ⟨u, rfl⟩
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- The smooth `1`-form `θ_i(u) = ḡ(df_x u, N_i(x))` dual to `ξ_i` with kernel `S(T_x M)`. -/
@[expose] def oneFormTheta (i : Fin r) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  ((gBar (R.f x)).flip (R.N i x)).comp (mfderiv I J R.f x)
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Unfolding formula for `oneFormTheta`. -/
theorem oneFormTheta_def (i : Fin r) (x : M) :
    R.oneFormTheta i x = ((gBar (R.f x)).flip (R.N i x)).comp (mfderiv I J R.f x) := rfl
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Pointwise evaluation `θ_i(u) = ḡ(df_x u, N_i(x))`. -/
theorem oneFormTheta_apply (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.oneFormTheta i x u = gBar (R.f x) (mfderiv I J R.f x u) (R.N i x) := rfl
omit [FiniteDimensional ℝ EN] in
/-- Smoothness (`C^∞`) of the `1`-form `oneFormTheta i`. -/
theorem contMDiff_oneFormTheta (i : Fin r) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (R.oneFormTheta i x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine contMDiff_covector_of_localFrame fun x₀ j ↦ ?_
  let e := trivializationAt EM (TangentSpace I : M → Type _) x₀
  exact contMDiffOn_metric_pullback le_rfl gBar R.f
    (contMDiffOn_pushforward_section le_rfl R.f e.open_baseSet
      (e.contMDiffOn_localFrame_baseSet (I := I) ∞ (Module.finBasis ℝ EM) j))
    (R.contMDiff_N i).contMDiffOn
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Evaluating `oneFormTheta i` on a differentiable vector field is differentiable. -/
theorem mdifferentiableAt_oneFormTheta_apply (i : Fin r) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ R.oneFormTheta i y (Y y)) x :=
  mdifferentiableAt_metric_pullback gBar R.f (pushforward_coord_data R.f hY).2.2
    ((R.contMDiff_N i x).mdifferentiableAt (by simp))
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Duality `θ_i(ξ_j) = δ_{ij}`. -/
@[simp, grind =] theorem oneFormTheta_ξ (i j : Fin r) (x : M) :
    R.oneFormTheta i x (R.ξ j x) = if i = j then 1 else 0 := by
  rw [oneFormTheta_apply, R.metric_ξ_N]; simp [eq_comm]
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `θ_i` vanishes on `S(T_x M)`. -/
theorem oneFormTheta_eq_zero_of_mem_screen (i : Fin r) {x : M} {u : TangentSpace I x}
    (hu : u ∈ R.screen x) : R.oneFormTheta i x u = 0 := R.ortho_screen_N i x u hu
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- The radical projection `radProj_x(u) = ∑ i, θ_i(u) ξ_i(x)` onto `Rad T_x M` along `S(T_x M)`. -/
@[expose] def radProj (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ∑ i, (R.oneFormTheta i x).smulRight (R.ξ i x)
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Unfolding formula for `radProj`. -/
theorem radProj_def (x : M) : R.radProj x = ∑ i, (R.oneFormTheta i x).smulRight (R.ξ i x) := rfl
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Pointwise evaluation of `radProj`. -/
@[simp, grind =] theorem radProj_apply (x : M) (u : TangentSpace I x) :
    R.radProj x u = ∑ i, R.oneFormTheta i x u • R.ξ i x := by simp [radProj]
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- **Screen projection** `P_x(u) = u - ∑ i, θ_i(u) ξ_i(x)` onto `S(T_x M)` along `Rad T_x M`. -/
@[expose] def screenProj (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.id ℝ (TangentSpace I x) - R.radProj x
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Unfolding formula for `screenProj`. -/
theorem screenProj_def (x : M) :
    R.screenProj x = ContinuousLinearMap.id ℝ (TangentSpace I x) - R.radProj x := rfl
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Pointwise evaluation `P_x(u) = u - ∑ i, θ_i(u) ξ_i(x)`. -/
theorem screenProj_apply (x : M) (u : TangentSpace I x) :
    R.screenProj x u = u - ∑ i, R.oneFormTheta i x u • R.ξ i x := by simp [screenProj]
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Direct-sum decomposition `u = P_x(u) + ∑ i, θ_i(u) ξ_i(x)`. -/
theorem eq_screenProj_add_sum_oneFormTheta (x : M) (u : TangentSpace I x) :
    u = R.screenProj x u + ∑ i, R.oneFormTheta i x u • R.ξ i x := by
  rw [screenProj_apply, sub_add_cancel]
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `radProj x u` lies in `Rad T_x M`. -/
theorem radProj_mem_radicalSubspace (x : M) (u : TangentSpace I x) :
    R.radProj x u ∈ radicalSubspace gBar R.f x := by
  rw [radProj_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (ξ_mem_radicalSubspace R i x)
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `P_x(u)` lies in the screen subspace `S(T_x M)`. -/
theorem screenProj_mem_screen (x : M) (u : TangentSpace I x) : R.screenProj x u ∈ R.screen x := by
  have htop : u ∈ radicalSubspace gBar R.f x ⊔ R.screen x := by
    rw [(R.isCompl_screen x).sup_eq_top]; exact Submodule.mem_top
  obtain ⟨ur, hur, us, hus, rfl⟩ := Submodule.mem_sup.mp htop
  rw [← R.span_ξ x] at hur
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hur
  have hθ (i : Fin r) : R.oneFormTheta i x (∑ j, c j • R.ξ j x + us) = c i := by
    rw [map_add, oneFormTheta_eq_zero_of_mem_screen R i hus, add_zero, map_sum]
    simp_rw [map_smul, smul_eq_mul, R.oneFormTheta_ξ]; simp
  rw [screenProj_apply]; simp_rw [hθ]; rwa [add_sub_cancel_left]
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- A tangent vector belongs to `S(T_x M)` if and only if it is annihilated by every `θ_i`. -/
theorem mem_screen_iff_oneFormTheta_eq_zero (x : M) (u : TangentSpace I x) :
    u ∈ R.screen x ↔ ∀ i, R.oneFormTheta i x u = 0 := by
  refine ⟨fun hu i ↦ oneFormTheta_eq_zero_of_mem_screen R i hu, fun h ↦ ?_⟩
  have heq : R.screenProj x u = u := by simp [screenProj_apply, h]
  exact heq ▸ R.screenProj_mem_screen x u
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `P_x(u) = u` if and only if `u ∈ S(T_x M)`. -/
theorem screenProj_eq_self_iff (x : M) (u : TangentSpace I x) :
    R.screenProj x u = u ↔ u ∈ R.screen x :=
  ⟨fun h ↦ h ▸ R.screenProj_mem_screen x u, fun hu ↦ by
    simp [screenProj_apply, (R.mem_screen_iff_oneFormTheta_eq_zero x u).mp hu]⟩
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- A tangent vector belongs to `Rad T_x M` if and only if `P_x(u) = 0`. -/
theorem mem_radicalSubspace_iff_screenProj_eq_zero (x : M) (u : TangentSpace I x) :
    u ∈ radicalSubspace gBar R.f x ↔ R.screenProj x u = 0 := by
  refine ⟨fun hu ↦ ?_, fun h0 ↦ ?_⟩
  · have hmem : R.screenProj x u ∈ radicalSubspace gBar R.f x ⊓ R.screen x :=
      ⟨by rw [screenProj_def]; exact Submodule.sub_mem _ hu (R.radProj_mem_radicalSubspace x u),
        R.screenProj_mem_screen x u⟩
    rwa [(R.isCompl_screen x).inf_eq_bot, Submodule.mem_bot] at hmem
  · rw [R.eq_screenProj_add_sum_oneFormTheta x u, h0, zero_add, ← radProj_apply]
    exact R.radProj_mem_radicalSubspace x u
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Idempotence `P_x(P_x(u)) = P_x(u)`. -/
@[simp, grind =] theorem screenProj_idem (x : M) (u : TangentSpace I x) :
    R.screenProj x (R.screenProj x u) = R.screenProj x u :=
  (R.screenProj_eq_self_iff x _).mpr (R.screenProj_mem_screen x u)
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `P_x(ξ_i(x)) = 0`. -/
@[simp, grind =] theorem screenProj_ξ (i : Fin r) (x : M) : R.screenProj x (R.ξ i x) = 0 :=
  (R.mem_radicalSubspace_iff_screenProj_eq_zero x _).mp (ξ_mem_radicalSubspace R i x)
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `θ_i(P_x(u)) = 0`. -/
@[simp, grind =] theorem oneFormTheta_screenProj (i : Fin r) (x : M) (u : TangentSpace I x) :
    R.oneFormTheta i x (R.screenProj x u) = 0 :=
  oneFormTheta_eq_zero_of_mem_screen R i (R.screenProj_mem_screen x u)
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `g(P_x u, v) = g(u, v)` since `u - P_x u ∈ Rad T_x M`. -/
@[simp, grind =] theorem inducedMetricCLM_screenProj_left (x : M) (u v : TangentSpace I x) :
    inducedMetricCLM gBar R.f x (R.screenProj x u) v = inducedMetricCLM gBar R.f x u v := by
  have h0 : inducedMetricCLM gBar R.f x (u - R.screenProj x u) v = 0 := by
    rw [show u - R.screenProj x u = R.radProj x u by simp [screenProj_def]]
    exact inducedMetricCLM_eq_zero_of_mem_radicalSubspace_left (R.radProj_mem_radicalSubspace x u) v
  rw [map_sub, sub_apply, sub_eq_zero] at h0; exact h0.symm
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- `g(u, P_x v) = g(u, v)` since `v - P_x v ∈ Rad T_x M`. -/
@[simp, grind =] theorem inducedMetricCLM_screenProj_right (x : M) (u v : TangentSpace I x) :
    inducedMetricCLM gBar R.f x u (R.screenProj x v) = inducedMetricCLM gBar R.f x u v := by
  rw [inducedMetricCLM_comm, R.inducedMetricCLM_screenProj_left, inducedMetricCLM_comm]
omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- The restriction of the induced metric `g` to `S(T_x M)` is nondegenerate. -/
theorem nondegenerate_restrict_screen (x : M) :
    ((inducedMetricCLM gBar R.f x).toBilinForm.restrict (R.screen x)).Nondegenerate := by
  have hleft : ∀ u : R.screen x,
      (∀ v : R.screen x, inducedMetricCLM gBar R.f x u.1 v.1 = 0) → u = 0 := fun u hu ↦ by
    have hrad : u.1 ∈ radicalSubspace gBar R.f x := mem_radicalSubspace_iff gBar R.f x u.1 |>.mpr
      fun w ↦ (R.inducedMetricCLM_screenProj_right x u.1 w).symm.trans
        (hu ⟨R.screenProj x w, R.screenProj_mem_screen x w⟩)
    have hbot : u.1 ∈ radicalSubspace gBar R.f x ⊓ R.screen x := ⟨hrad, u.2⟩
    rw [(R.isCompl_screen x).inf_eq_bot, Submodule.mem_bot] at hbot; exact Subtype.ext hbot
  refine ⟨fun u hu ↦ hleft u fun v ↦ hu v, fun v hv ↦ hleft v fun u ↦ ?_⟩
  rw [inducedMetricCLM_comm]; exact hv u
omit [FiniteDimensional ℝ EN] in
/-- Smoothness (`C^∞`) of the screen projection `screenProj` as a section of `Hom(TM, TM)`. -/
theorem contMDiff_screenProj :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (R.screenProj x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine contMDiff_endomorphism_of_localFrame fun x₀ j ↦ ?_
  let e := trivializationAt EM (TangentSpace I : M → Type _) x₀
  have hX := e.contMDiffOn_localFrame_baseSet (I := I) ∞ (Module.finBasis ℝ EM) j
  have hsum : CMDiff[e.baseSet] ∞
      (T% (fun y ↦ ∑ i, R.oneFormTheta i y (e.localFrame (Module.finBasis ℝ EM) j y) • R.ξ i y)) :=
    ContMDiffOn.sum_section fun i _ ↦
      ((contMDiffOn_metric_pullback le_rfl gBar R.f
        (contMDiffOn_pushforward_section le_rfl R.f e.open_baseSet hX)
        (R.contMDiff_N i).contMDiffOn).smul_section (R.contMDiff_ξ i).contMDiffOn)
  exact (hX.sub_section hsum).congr fun y _ ↦ by dsimp only [e]; simp [screenProj_apply]
omit [FiniteDimensional ℝ EN] in
/-- Projecting a `C^n` (`n ≤ ∞`) vector field onto `S(TM)` produces a `C^n` vector field. -/
theorem contMDiff_screenProj_apply {n : ℕ∞ω} (hn : n ≤ ∞) {Y : Π y : M, TangentSpace I y}
    (hY : CMDiff n (T% Y)) : CMDiff n (T% (fun y ↦ R.screenProj y (Y y))) := by
  have : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) (by simpa using hn)
  have : ContMDiffVectorBundle n EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact (R.contMDiff_screenProj.of_le hn).clm_bundle_apply hY
omit [FiniteDimensional ℝ EN] in
/-- Projecting a vector field differentiable at `x` onto `S(TM)` is differentiable at `x`. -/
theorem mdifferentiableAt_screenProj_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% (fun y ↦ R.screenProj y (Y y))) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact (R.contMDiff_screenProj.mdifferentiable (by simp) x).clm_bundle_apply hY
omit [FiniteDimensional ℝ EN] in
/-- **Smoothness of the screen distribution**: `S(TM)` is a `C^∞` tangent distribution on `M` of
constant rank `dim M - r`. -/
theorem isContMDiffDistribution_screen :
    TauCeti.IsContMDiffDistribution I ∞ (Module.finrank ℝ EM - r) R.screen := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine TauCeti.IsContMDiffDistribution.of_mem_nhds fun x₀ ↦ ?_
  let e := trivializationAt EM (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let k := Module.finrank ℝ EM - r
  let bS : Module.Basis (Fin k) ℝ (R.screen x₀) :=
    (Module.finBasis ℝ (R.screen x₀)).reindex (finCongr (finrank_screen_eq R x₀))
  let Y₀ : Fin k → Π y : M, TangentSpace I y :=
    fun a y ↦ e.symm y (e.continuousLinearMapAt ℝ x₀ (bS a : TangentSpace I x₀))
  let V : Fin k → Π y : M, TangentSpace I y := fun a y ↦ R.screenProj y (Y₀ a y)
  have hV (a : Fin k) : CMDiff[e.baseSet] ∞ (T% (V a)) :=
    R.contMDiff_screenProj.contMDiffOn.clm_bundle_apply
      (TauCeti.Manifold.contMDiffOn_symm_baseSet (e := e) _)
  have hVx₀ (a : Fin k) : V a x₀ = (bS a : TangentSpace I x₀) := by
    dsimp only [V, Y₀]; rw [← e.symmL_apply (R := ℝ) hx₀, e.symmL_continuousLinearMapAt hx₀,
      (R.screenProj_eq_self_iff x₀ _).mpr (bS a).2]
  have hV_coord_cont (a : Fin k) :
      ContinuousAt (fun y ↦ e.continuousLinearMapAt ℝ y (V a y)) x₀ :=
    (((e.contMDiffOn_section_baseSet_iff.mp (hV a)).continuousOn).continuousAt
      (e.open_baseSet.mem_nhds hx₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx₀) fun y hy ↦
        e.continuousLinearMapAt_apply_of_mem ℝ hy (V a y))
  let A : M → (Fin k → ℝ) →L[ℝ] EM := fun y ↦
    ∑ a, (ContinuousLinearMap.proj a).smulRight (e.continuousLinearMapAt ℝ y (V a y))
  have hA_cont : ContinuousAt A x₀ :=
    tendsto_finsetSum _ fun a _ ↦
      (ContinuousLinearMap.smulRightL ℝ (Fin k → ℝ) EM
        (ContinuousLinearMap.proj a)).continuous.continuousAt.comp (hV_coord_cont a)
  have hAx₀_inj : Function.Injective (A x₀) := fun c₁ c₂ hc ↦ sub_eq_zero.mp <| by
    ext a
    refine (Fintype.linearIndependent_iff.mp
      (bS.linearIndependent.map' (R.screen x₀).subtype (R.screen x₀).ker_subtype)) (c₁ - c₂) ?_ a
    calc ∑ i, (c₁ i - c₂ i) • (bS i : TangentSpace I x₀)
        = e.symmL ℝ x₀ (A x₀ (c₁ - c₂)) := by
          dsimp only [A]; rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
            map_smul, hVx₀ i, e.symmL_continuousLinearMapAt hx₀]
      _ = 0 := by rw [map_sub, hc, sub_self, map_zero]
  obtain ⟨L, -, hL⟩ := hA_cont.exists_continuousAt_leftInverse
    (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hAx₀_inj)
  have hli_of {y : M} (hy : Function.LeftInverse (L y) (A y)) : LinearIndependent ℝ (V · y) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hAy : A y c = 0 := by
      simpa [A, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply] using
        congrArg (e.continuousLinearMapAt ℝ y) hc
    exact congrFun (hy.injective (hAy.trans (map_zero (A y)).symm))
  refine ⟨e.baseSet ∩ {y | Function.LeftInverse (L y) (A y)},
    Filter.inter_mem (e.open_baseSet.mem_nhds hx₀) hL, V,
    fun a ↦ (hV a).mono inter_subset_left, fun hy ↦ hli_of hy.2, fun {y} hy ↦ ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr fun _ ⟨a, ha⟩ ↦ ha ▸ R.screenProj_mem_screen y (Y₀ a y))
    ((finrank_span_eq_card (hli_of hy.2)).trans
      (by rw [Fintype.card_fin, finrank_screen_eq R y]))

end CoisotropicNullRigging
end CoisotropicNullRigging
end Papers.arxiv_1911_02956
