module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal, Ravi
   P Agarwal, "Some properties of geodesic $(\alpha,E)$-preinvex functions on a Riemannian
   manifold", arXiv:1905.08182, https://arxiv.org/abs/1905.08182. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1905_08182.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Function
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod

/-!
# Preservation of Geodesic $(\alpha, E)$-Preinvexity Under Composition, Suprema, and Infima

Formalization of Theorems 4.4, 4.5, and 4.6 from Section 4 of:

Absos Ali Shaikh, Chandan Kumar Mondal, and Ravi P. Agarwal, *Some properties of geodesic
$(\alpha, E)$-preinvex functions on a Riemannian manifold*, `arXiv:1905.08182v2`.

## Main declarations

* `Papers.arxiv_1905_08182.IsGeodesicAlphaEPreinvexOn.comp`: composition `φ ∘ f` with an
  increasing convex function `φ` on a convex interval containing `f '' S` preserves geodesic
  `(α, E)`-preinvexity (Theorem 4.4).
* `Papers.arxiv_1905_08182.IsGeodesicAlphaEPreinvexOn.iSup`: pointwise supremum `⨆ j, f j` of a
  nonempty pointwise bounded-above family of geodesic `(α, E)`-preinvex functions is geodesic
  `(α, E)`-preinvex (Theorem 4.5).
* `Papers.arxiv_1905_08182.isGeodesicCurveOn_prod` and
  `Papers.arxiv_1905_08182.isGeodesicCurveOnFrom_prod`: Cartesian products of geodesics are
  geodesics in the Riemannian product `M × N`.
* `Papers.arxiv_1905_08182.IsGeodesicAlphaEPreinvexOn.iInf_snd`: marginal infimum
  `p ↦ ⨅ q : S, F (p, q)` of a jointly geodesic `(α, E)`-preinvex function `F` on `S ×ˢ S`
  (with `⨅ q : S, F (p, Emap q) = ⨅ q : S, F (p, q)` and boundedness below) is geodesic
  `(α, E)`-preinvex on `S` (Theorem 4.6).

## Source correspondence

Anchored to `main.tex` (`arXiv:1905.08182v2`, Section 4):
* Theorem 4.4 (lines 233–249): `IsGeodesicAlphaEPreinvexOn.comp`.
* Theorem 4.5 (lines 250–268): `IsGeodesicAlphaEPreinvexOn.iSup`.
* Theorem 4.6 (lines 269–299): `isGeodesicCurveOn_prod`, `isGeodesicCurveOnFrom_prod`,
  `IsGeodesicAlphaEPreinvexOn.iInf_snd`.

## Formalization notes

Theorem 4.6 requires joint geodesic `(α, E)`-preinvexity on `S ×ˢ S` (rather than separate
preinvexity in each variable) and infimum invariance under `Emap` in the second variable; see
`Papers/arxiv_1905_08182/README.md` and `Papers/arxiv_1905_08182/Counterexamples.lean`.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti TauCeti.Manifold
  VectorField
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_1905_08182

/-! ### 1. Composition and pointwise supremum (Theorems 4.4 & 4.5) -/

section CompositionAndSupremum

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Theorem 4.4.** If `f` is geodesic `(α, E)`-preinvex on `S`, `Jset ⊆ ℝ` is a convex interval
containing `f '' S`, and `φ : ℝ → ℝ` is monotone increasing and convex on `Jset` (i.e., geodesic
preinvex on the interval `Jset ⊆ ℝ` with canonical Euclidean geodesics), then `φ ∘ f` is geodesic
`(α, E)`-preinvex on `S`. -/
theorem IsGeodesicAlphaEPreinvexOn.comp
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEPreinvexOn I η α Emap S f) {Jset : Set ℝ}
    (hrange : MapsTo f S Jset) {φ : ℝ → ℝ} (hφ_mono : MonotoneOn φ Jset)
    (hφ_conv : ConvexOn ℝ Jset φ) :
    IsGeodesicAlphaEPreinvexOn I η α Emap S (φ ∘ f) := by
  have hS := hf.isGeodesicAlphaEInvexSet
  rw [isGeodesicAlphaEPreinvexOn_iff_uniqueGeodesic]
  refine ⟨hS, fun x hx y hy t ht ↦ ?_⟩
  have hEx : Emap x ∈ S := hS.apply_mem hx
  have hEy : Emap y ∈ S := hS.apply_mem hy
  have hγt : hS.uniqueGeodesic hx hy t ∈ S := hS.uniqueGeodesic_mem hx hy ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsum : t + (1 - t) = 1 := add_sub_cancel t 1
  have hconv_mem : t * f (Emap x) + (1 - t) * f (Emap y) ∈ Jset := by
    simpa only [smul_eq_mul] using hφ_conv.1 (hrange hEx) (hrange hEy) ht0 ht1 hsum
  have h1 : φ (f (hS.uniqueGeodesic hx hy t)) ≤ φ (t * f (Emap x) + (1 - t) * f (Emap y)) :=
    hφ_mono (hrange hγt) hconv_mem (hf.apply_uniqueGeodesic hx hy ht)
  have h2 : φ (t * f (Emap x) + (1 - t) * f (Emap y)) ≤
      t * φ (f (Emap x)) + (1 - t) * φ (f (Emap y)) := by
    simpa only [smul_eq_mul] using hφ_conv.2 (hrange hEx) (hrange hEy) ht0 ht1 hsum
  exact h1.trans h2

/-- **Theorem 4.5.** If `{f j : M → ℝ}_{j ∈ ι}` is a nonempty family of geodesic
`(α, E)`-preinvex functions on `S` that is pointwise bounded above on `S`, then `x ↦ ⨆ j, f j x`
is geodesic `(α, E)`-preinvex on `S`. -/
theorem IsGeodesicAlphaEPreinvexOn.iSup
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M}
    {ι : Type*} [Nonempty ι] {f : ι → M → ℝ}
    (hf : ∀ j : ι, IsGeodesicAlphaEPreinvexOn I η α Emap S (f j))
    (hbdd : ∀ z ∈ S, BddAbove (range (fun j : ι ↦ f j z))) :
    IsGeodesicAlphaEPreinvexOn I η α Emap S (fun x ↦ ⨆ j : ι, f j x) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hS := (hf j₀).isGeodesicAlphaEInvexSet
  rw [isGeodesicAlphaEPreinvexOn_iff_uniqueGeodesic]
  refine ⟨hS, fun x hx y hy t ht ↦ ?_⟩
  have hEx : Emap x ∈ S := hS.apply_mem hx
  have hEy : Emap y ∈ S := hS.apply_mem hy
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine ciSup_le fun j ↦ ?_
  have hj := (hf j).apply_uniqueGeodesic hx hy ht
  have hx_le : f j (Emap x) ≤ ⨆ k : ι, f k (Emap x) := le_ciSup (hbdd (Emap x) hEx) j
  have hy_le : f j (Emap y) ≤ ⨆ k : ι, f k (Emap y) := le_ciSup (hbdd (Emap y) hEy) j
  nlinarith

end CompositionAndSupremum

/-! ### 2. Product geodesics and marginal infimum (Theorem 4.6) -/

section ProductGeodesic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

private lemma christoffelMap_leviCivita_prod (p : M × N) (v : E × F) :
    christoffelMap (Module.finBasis ℝ (E × F))
      ((leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOn
        (s := (trivializationAt (E × F) (TangentSpace (I.prod J)) p).baseSet)) p v v =
    (christoffelMap (Module.finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) p.1).baseSet)) p.1 v.1 v.1,
      christoffelMap (Module.finBasis ℝ F)
        ((leviCivitaConnection J N).isCovariantDerivativeOn
          (s := (trivializationAt F (TangentSpace J) p.2).baseSet)) p.2 v.2 v.2) := by
  have hM2 : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using ‹IsManifold I 2 M›
  have hN2 : IsManifold J (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using ‹IsManifold J 2 N›
  have hMN2 : IsManifold (I.prod J) (minSmoothness ℝ 2) (M × N) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : IsManifold (I.prod J) 2 (M × N))
  let v' : TangentSpace (I.prod J) p := v
  let w₁ : TangentSpace I p.1 := v.1
  let w₂ : TangentSpace J p.2 := v.2
  rw [← covariantDerivative_extend_eq_christoffelMap (Module.finBasis ℝ (E × F)) v' v',
    ← covariantDerivative_extend_eq_christoffelMap (Module.finBasis ℝ E) w₁ w₁,
    ← covariantDerivative_extend_eq_christoffelMap (Module.finBasis ℝ F) w₂ w₂]
  have hY1 : MDiffAt (T% (FiberBundle.extend E w₁)) p.1 :=
    FiberBundle.mdifferentiableAt_extend (I := I) (V := TangentSpace I) E w₁
  have hY2 : MDiffAt (T% (FiberBundle.extend F w₂)) p.2 :=
    FiberBundle.mdifferentiableAt_extend (I := J) (V := TangentSpace J) F w₂
  have hYprod : MDiffAt (T% (prodVectorField (FiberBundle.extend E w₁)
      (FiberBundle.extend F w₂))) p :=
    mdifferentiableAt_prodVectorField hY1 hY2
  have hYext : MDiffAt (T% (FiberBundle.extend (E × F) v')) p :=
    FiberBundle.mdifferentiableAt_extend (I := I.prod J) (V := TangentSpace (I.prod J)) (E × F) v'
  have hev : ∀ᶠ q in 𝓝 p, FiberBundle.extend (E × F) v' q =
      prodVectorField (FiberBundle.extend E w₁) (FiberBundle.extend F w₂) q := by
    filter_upwards [(chartAt (ModelProd H G) p).open_source.mem_nhds (mem_chart_source _ p)] with
      q hq
    have hq' : q.1 ∈ (chartAt H p.1).source ∧ q.2 ∈ (chartAt G p.2).source := by
      simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using hq
    have hbase : q ∈ (trivializationAt (E × F) (TangentSpace (I.prod J)) p).baseSet := hq
    have hbase1 : q.1 ∈ (trivializationAt E (TangentSpace I) p.1).baseSet := hq'.1
    have hbase2 : q.2 ∈ (trivializationAt F (TangentSpace J) p.2).baseSet := hq'.2
    apply (tangentSpaceProdEquiv q).injective
    rw [tangentSpaceProdEquiv_prodVectorField,
      extend_eq_trivializationAt_symm (I := I.prod J) v',
      extend_eq_trivializationAt_symm (I := I) w₁,
      extend_eq_trivializationAt_symm (I := J) w₂]
    dsimp only [v', w₁, w₂]
    rw [← Trivialization.symmL_apply (R := ℝ) _ hbase,
      ← Trivialization.symmL_apply (R := ℝ) _ hbase1,
      ← Trivialization.symmL_apply (R := ℝ) _ hbase2]
    exact tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := J) hq v
  have hcongr :=
    (leviCivitaConnection (I.prod J) (M × N)).isCovariantDerivativeOn.congr_of_eventuallyEq
      hYext hYprod univ_mem hev
  have hprod := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    (I := I) (J := J) hY1 hY2 v'
  rw [tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply] at hprod
  rw [hcongr]
  exact hprod

/-- The Cartesian product `t ↦ (γ₁ t, γ₂ t)` of two geodesics on `s` is a geodesic in the
Riemannian product `M × N`. -/
theorem isGeodesicCurveOn_prod {γ₁ : ℝ → M} {γ₂ : ℝ → N} {s : Set ℝ}
    (hγ₁ : IsGeodesicCurveOn I γ₁ s) (hγ₂ : IsGeodesicCurveOn J γ₂ s) :
    IsGeodesicCurveOn (I.prod J) (fun t ↦ (γ₁ t, γ₂ t)) s := by
  rw [isGeodesicCurveOn_iff_chart hγ₁.uniqueDiffOn]
  refine ⟨hγ₁.contMDiffOn.prodMk hγ₂.contMDiffOn, fun r hr ↦ ?_⟩
  have h1 := (isGeodesicCurveOn_iff_chart hγ₁.uniqueDiffOn).mp hγ₁ |>.2 r hr
  have h2 := (isGeodesicCurveOn_iff_chart hγ₂.uniqueDiffOn).mp hγ₂ |>.2 r hr
  let u₁ := extChartAt I (γ₁ r) ∘ γ₁
  let u₂ := extChartAt J (γ₂ r) ∘ γ₂
  have hu_eq : extChartAt (I.prod J) (γ₁ r, γ₂ r) ∘ (fun t ↦ (γ₁ t, γ₂ t)) =
      fun t ↦ (u₁ t, u₂ t) := rfl
  have hev1 : ∀ᶠ t in nhdsWithin r s, γ₁ t ∈ (extChartAt I (γ₁ r)).source :=
    (hγ₁.continuousOn r hr).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (γ₁ r)).mem_nhds (mem_extChartAt_source (γ₁ r)))
  have hev2 : ∀ᶠ t in nhdsWithin r s, γ₂ t ∈ (extChartAt J (γ₂ r)).source :=
    (hγ₂.continuousOn r hr).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (γ₂ r)).mem_nhds (mem_extChartAt_source (γ₂ r)))
  have hvel_ev : derivWithin (fun t ↦ (u₁ t, u₂ t)) s =ᶠ[nhdsWithin r s]
      fun t ↦ (derivWithin u₁ s t, derivWithin u₂ s t) := by
    filter_upwards [hev1, hev2, self_mem_nhdsWithin] with t ht1 ht2 hts
    have hd1 : HasDerivWithinAt u₁ (derivWithin u₁ s t) s t := by
      have ht1' : γ₁ t ∈ (chartAt H (γ₁ r)).source := by simpa using ht1
      exact (((mdifferentiableAt_extChartAt ht1').comp_mdifferentiableWithinAt t
        (hγ₁.mdifferentiableOn t hts)).differentiableWithinAt).hasDerivWithinAt
    have hd2 : HasDerivWithinAt u₂ (derivWithin u₂ s t) s t := by
      have ht2' : γ₂ t ∈ (chartAt G (γ₂ r)).source := by simpa using ht2
      exact (((mdifferentiableAt_extChartAt ht2').comp_mdifferentiableWithinAt t
        (hγ₂.mdifferentiableOn t hts)).differentiableWithinAt).hasDerivWithinAt
    exact (HasDerivWithinAt.prodMk hd1 hd2).derivWithin (hγ₁.uniqueDiffOn t hts)
  have hvel : derivWithin (fun t ↦ (u₁ t, u₂ t)) s r =
      (derivWithin u₁ s r, derivWithin u₂ s r) :=
    hvel_ev.self_of_nhdsWithin hr
  have hdd1 : HasDerivWithinAt (derivWithin u₁ s) (derivWithin (derivWithin u₁ s) s r) s r :=
    hasDerivWithinAt_derivWithin_extChartAt_comp_curve (hγ₁.contMDiffOn r hr) hγ₁.uniqueDiffOn hr
  have hdd2 : HasDerivWithinAt (derivWithin u₂ s) (derivWithin (derivWithin u₂ s) s r) s r :=
    hasDerivWithinAt_derivWithin_extChartAt_comp_curve (hγ₂.contMDiffOn r hr) hγ₂.uniqueDiffOn hr
  have hacc : derivWithin (derivWithin (fun t ↦ (u₁ t, u₂ t)) s) s r =
      (derivWithin (derivWithin u₁ s) s r, derivWithin (derivWithin u₂ s) s r) := by
    rw [hvel_ev.derivWithin_eq hvel]
    exact (HasDerivWithinAt.prodMk hdd1 hdd2).derivWithin (hγ₁.uniqueDiffOn r hr)
  rw [hu_eq, hacc, hvel, christoffelMap_leviCivita_prod]
  exact Prod.ext h1 h2

/-- The Cartesian product of two geodesics with prescribed initial data `(p₁, v₁)` and `(p₂, v₂)`
is a geodesic in `M × N` with initial data `((p₁, p₂), (v₁, v₂))`. -/
theorem isGeodesicCurveOnFrom_prod {γ₁ : ℝ → M} {γ₂ : ℝ → N} {s : Set ℝ}
    {p₁ : M} {v₁ : TangentSpace I p₁} {p₂ : N} {v₂ : TangentSpace J p₂}
    (hγ₁ : IsGeodesicCurveOnFrom I γ₁ s p₁ v₁) (hγ₂ : IsGeodesicCurveOnFrom J γ₂ s p₂ v₂) :
    IsGeodesicCurveOnFrom (I.prod J) (fun t ↦ (γ₁ t, γ₂ t)) s (p₁, p₂)
      ((tangentSpaceProdEquiv (p₁, p₂)).symm (v₁, v₂)) := by
  refine ⟨isGeodesicCurveOn_prod hγ₁.isGeodesicCurveOn hγ₂.isGeodesicCurveOn, hγ₁.zero_mem, ?_⟩
  have hb1 : γ₁ 0 = p₁ := hγ₁.base_eq
  have hb2 : γ₂ 0 = p₂ := hγ₂.base_eq
  have hv1 : curveVelocityWithin I γ₁ s 0 = v₁ := hγ₁.velocity_eq
  have hv2 : curveVelocityWithin J γ₂ s 0 = v₂ := hγ₂.velocity_eq
  subst hb1 hb2
  rw [TotalSpace.ext_iff]
  refine ⟨rfl, heq_of_eq ?_⟩
  apply (tangentSpaceProdEquiv (γ₁ 0, γ₂ 0)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hd1 := hasMFDerivWithinAt_curveVelocityWithin
    (hγ₁.isGeodesicCurveOn.mdifferentiableOn 0 hγ₁.zero_mem)
  have hd2 := hasMFDerivWithinAt_curveVelocityWithin
    (hγ₂.isGeodesicCurveOn.mdifferentiableOn 0 hγ₂.zero_mem)
  have hd := hd1.prodMk hd2
  have hmap_eq :
      ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocityWithin I γ₁ s 0)).prod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocityWithin J γ₂ s 0)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        ((tangentSpaceProdEquiv (γ₁ 0, γ₂ 0)).symm
          (curveVelocityWithin I γ₁ s 0, curveVelocityWithin J γ₂ s 0)) := by
    rw [tangentSpaceProdEquiv_symm_apply]
    refine ContinuousLinearMap.ext fun c ↦ ?_
    rfl
  have hvel := curveVelocityWithin_eq_of_hasMFDerivWithinAt
    (hmap_eq ▸ hd) (hγ₁.isGeodesicCurveOn.uniqueDiffOn 0 hγ₁.zero_mem)
  rw [hvel, ContinuousLinearEquiv.apply_symm_apply, hv1, hv2]

end ProductGeodesic

/-! ### 3. Marginal infimum theorem (Theorem 4.6) -/

section MarginalInfimum

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Theorem 4.6.** Let `S ⊆ M` be a geodesic `(α, E)`-invex set and let `F : M × M → ℝ` be
jointly geodesic `(α, E)`-preinvex on `S ×ˢ S` with respect to the product direction
`((x₁, x₂), (y₁, y₂)) ↦ (α(x₁, y₁) • η(x₁, y₁), α(x₂, y₂) • η(x₂, y₂))`, scale `1`, and map
`Prod.map Emap Emap`. If `{F (p, q) | q : S}` is bounded below for each `p ∈ S` and
`⨅ q : S, F (p, Emap q) = ⨅ q : S, F (p, q)` for all `p ∈ S`, then `f(p) = ⨅ q : S, F (p, q)` is
geodesic `(α, E)`-preinvex on `S`. -/
theorem IsGeodesicAlphaEPreinvexOn.iInf_snd
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M}
    {F : M × M → ℝ}
    (hF : IsGeodesicAlphaEPreinvexOn (I.prod I)
      (fun u v ↦ (tangentSpaceProdEquiv v).symm
        (α u.1 v.1 • η u.1 v.1, α u.2 v.2 • η u.2 v.2))
      (fun _ _ ↦ 1) (Prod.map Emap Emap) (S ×ˢ S) F)
    (hbdd : ∀ p ∈ S, BddBelow (range (fun q : S ↦ F (p, q.1))))
    (hE_inf : ∀ p ∈ S, (⨅ q : S, F (p, Emap q.1)) = ⨅ q : S, F (p, q.1))
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S) :
    IsGeodesicAlphaEPreinvexOn I η α Emap S (fun p ↦ ⨅ q : S, F (p, q.1)) := by
  have : Nonempty S := hS.nonempty.to_subtype
  rw [isGeodesicAlphaEPreinvexOn_iff_uniqueGeodesic]
  refine ⟨hS, fun p₀ hp₀ p₁ hp₁ s hs ↦ ?_⟩
  have hEp₀ : Emap p₀ ∈ S := hS.apply_mem hp₀
  have hEp₁ : Emap p₁ ∈ S := hS.apply_mem hp₁
  have hγs : hS.uniqueGeodesic hp₀ hp₁ s ∈ S := hS.uniqueGeodesic_mem hp₀ hp₁ hs
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt₀ : (⨅ q : S, F (Emap p₀, Emap q.1)) < (⨅ q : S, F (Emap p₀, q.1)) + ε := by
    rw [hE_inf (Emap p₀) hEp₀]; linarith
  have hlt₁ : (⨅ q : S, F (Emap p₁, Emap q.1)) < (⨅ q : S, F (Emap p₁, q.1)) + ε := by
    rw [hE_inf (Emap p₁) hEp₁]; linarith
  obtain ⟨q₀, hq₀⟩ := exists_lt_of_ciInf_lt hlt₀
  obtain ⟨q₁, hq₁⟩ := exists_lt_of_ciInf_lt hlt₁
  let γ := hS.uniqueGeodesic hp₀ hp₁
  let lam := hS.uniqueGeodesic q₀.2 q₁.2
  have hΓ_from : IsGeodesicCurveOnFrom (I.prod I) (fun t ↦ (γ t, lam t)) (Icc 0 1)
      (Prod.map Emap Emap (p₁, q₁.1))
      ((1 : ℝ) • (tangentSpaceProdEquiv (Prod.map Emap Emap (p₁, q₁.1))).symm
        (α (Emap p₀) (Emap p₁) • η (Emap p₀) (Emap p₁),
          α (Emap q₀.1) (Emap q₁.1) • η (Emap q₀.1) (Emap q₁.1))) := by
    rw [one_smul]
    exact isGeodesicCurveOnFrom_prod
      (hS.uniqueGeodesic_isGeodesicCurveOnFrom hp₀ hp₁)
      (hS.uniqueGeodesic_isGeodesicCurveOnFrom q₀.2 q₁.2)
  have hΓS : ∀ t ∈ Icc (0 : ℝ) 1, (γ t, lam t) ∈ S ×ˢ S := fun t ht ↦
    ⟨hS.uniqueGeodesic_mem hp₀ hp₁ ht, hS.uniqueGeodesic_mem q₀.2 q₁.2 ht⟩
  have hF_ineq := hF.2 (p₀, q₀.1) ⟨hp₀, q₀.2⟩ (p₁, q₁.1) ⟨hp₁, q₁.2⟩
    (fun t ↦ (γ t, lam t)) hΓ_from hΓS s hs
  have hinf_le : (⨅ q : S, F (γ s, q.1)) ≤ F (γ s, lam s) :=
    ciInf_le (hbdd (γ s) hγs) ⟨lam s, hS.uniqueGeodesic_mem q₀.2 q₁.2 hs⟩
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  dsimp only [Prod.map_apply] at hF_ineq
  nlinarith

end MarginalInfimum

end Papers.arxiv_1905_08182
