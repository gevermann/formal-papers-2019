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

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import Papers.arxiv_1905_08182.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Lower Level Sets, First-Order Characterization, Property (P), and Condition (C)

Formalization of Proposition 4.1, Theorem 4.2, Definition 4.1 (Property (P)), Condition (C), and
Theorem 4.3 from Section 4 of:

Absos Ali Shaikh, Chandan Kumar Mondal, and Ravi P. Agarwal, *Some properties of geodesic
$(\alpha, E)$-preinvex functions on a Riemannian manifold*, `arXiv:1905.08182v2`.

## Main declarations

* `Papers.arxiv_1905_08182.IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet_sublevel`:
  lower sections `{x ∈ S | f x ≤ lam}` of a geodesic `(α, E)`-preinvex function are geodesic
  `(α, E)`-invex sets (Proposition 4.1, under nonemptiness and `E`-invariance of the lower section).
* `Papers.arxiv_1905_08182.IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexOn`: every
  differentiable geodesic `(α, E)`-preinvex function on an open geodesic `(α, E)`-invex set is
  geodesic `(α, E)`-invex (Theorem 4.2).
* `Papers.arxiv_1905_08182.HasPropertyP`: Property (P) along a curve joining `E y` to `E x`
  (Definition 4.1).
* `Papers.arxiv_1905_08182.SatisfiesConditionC`: Condition (C) expressed via Levi–Civita
  parallel transport along `uniqueGeodesic`, together with
  `satisfiesConditionC_iff_symm_parallelTransport` and `HasPropertyP.satisfiesConditionC`.
* `Papers.arxiv_1905_08182.IsGeodesicAlphaEInvexOn.isGeodesicAlphaEPreinvexOn`: under
  Condition (C) and `Emap` fixing points along the canonical geodesics of `S`, every
  differentiable geodesic `(α, E)`-invex function is geodesic `(α, E)`-preinvex (Theorem 4.3).

## Source correspondence

Anchored to `main.tex` (`arXiv:1905.08182v2`, Section 4):
* Proposition 4.1 (lines 132–146): `IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet_sublevel`,
  `IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet_sublevel_of_apply_le`.
* Theorem 4.2 (lines 147–164): `IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexOn`.
* Definition 4.1 & Condition (C) (lines 165–203): `HasPropertyP`, `SatisfiesConditionC`,
  `satisfiesConditionC_iff_symm_parallelTransport`, `HasPropertyP.satisfiesConditionC`.
* Theorem 4.3 (lines 204–232): `IsGeodesicAlphaEInvexOn.isGeodesicAlphaEPreinvexOn`.

## Formalization notes

Proposition 4.1 requires nonemptiness and `E`-stability of the lower section (`f (Emap x) ≤ lam`
when `x ∈ S` and `f x ≤ lam`), and Theorem 4.3 requires `Emap` to fix points along the canonical
geodesics of `S`; see `Papers/arxiv_1905_08182/README.md` and
`Papers/arxiv_1905_08182/Counterexamples.lean`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1905_08182

/-! ### 1. Lower level sets and preinvex-implies-invex (Proposition 4.1 & Theorem 4.2) -/

section SublevelAndDifferential

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Proposition 4.1.** If `f` is geodesic `(α, E)`-preinvex on `S`, then every nonempty lower
section `S_λ = {x ∈ S | f x ≤ λ}` mapped into itself by `Emap` is a geodesic `(α, E)`-invex
set. -/
theorem IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet_sublevel
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEPreinvexOn I η α Emap S f) (lam : ℝ)
    (hne : {x ∈ S | f x ≤ lam}.Nonempty)
    (hE : ∀ x ∈ S, f x ≤ lam → f (Emap x) ≤ lam) :
    IsGeodesicAlphaEInvexSet I η α Emap {x ∈ S | f x ≤ lam} := by
  have hS := hf.isGeodesicAlphaEInvexSet
  refine ⟨hS.alpha_ne_zero, hne, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · refine ⟨hS.uniqueGeodesic hx.1 hy.1,
      hS.uniqueGeodesic_isGeodesicCurveOnFrom hx.1 hy.1, fun t ht ↦ ?_⟩
    refine ⟨hS.uniqueGeodesic_mem hx.1 hy.1 ht, ?_⟩
    have hfx : f (Emap x) ≤ lam := hE x hx.1 hx.2
    have hfy : f (Emap y) ≤ lam := hE y hy.1 hy.2
    have hle := hf.apply_uniqueGeodesic hx.1 hy.1 ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    nlinarith
  · intro γ₁ γ₂ hγ₁ hγ₁S hγ₂ hγ₂S
    exact (hS.uniqueGeodesic_eq hx.1 hy.1 hγ₁ (fun t ht ↦ (hγ₁S t ht).1)).trans
      (hS.uniqueGeodesic_eq hx.1 hy.1 hγ₂ (fun t ht ↦ (hγ₂S t ht).1)).symm

/-- **Proposition 4.1 (monotonicity along `Emap` form).** When `f (Emap x) ≤ f x` for all `x ∈ S`,
every nonempty lower section `{x ∈ S | f x ≤ λ}` of a geodesic `(α, E)`-preinvex function is a
geodesic `(α, E)`-invex set. -/
theorem IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet_sublevel_of_apply_le
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEPreinvexOn I η α Emap S f) (lam : ℝ)
    (hne : {x ∈ S | f x ≤ lam}.Nonempty) (hfE : ∀ x ∈ S, f (Emap x) ≤ f x) :
    IsGeodesicAlphaEInvexSet I η α Emap {x ∈ S | f x ≤ lam} :=
  hf.isGeodesicAlphaEInvexSet_sublevel lam hne (fun x hx hfx ↦ (hfE x hx).trans hfx)

/-- **Theorem 4.2.** Every differentiable geodesic `(α, E)`-preinvex function on an open geodesic
`(α, E)`-invex set `S` is geodesic `(α, E)`-invex on `S`. -/
theorem IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexOn
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hS_open : IsOpen S) (hf_diff : MDifferentiableOn I 𝓘(ℝ, ℝ) f S)
    (hf : IsGeodesicAlphaEPreinvexOn I η α Emap S f) :
    IsGeodesicAlphaEInvexOn I η α Emap S f := by
  have hS := hf.isGeodesicAlphaEInvexSet
  refine ⟨hS_open, hS, hf_diff, fun x hx y hy ↦ ?_⟩
  let γ := hS.uniqueGeodesic hx hy
  have hγ := hS.uniqueGeodesic_isGeodesicCurveOn hx hy
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hEy_mem : Emap y ∈ S := hS.apply_mem hy
  have h0eq : γ 0 = Emap y := hS.uniqueGeodesic_zero hx hy
  have hveleq : curveVelocityWithin I γ (Icc 0 1) 0 =
      α (Emap x) (Emap y) • η (Emap x) (Emap y) :=
    hS.uniqueGeodesic_velocity_zero hx hy
  have hf_at : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ 0) := by
    rw [h0eq]
    exact (hf_diff (Emap y) hEy_mem).mdifferentiableAt (hS_open.mem_nhds hEy_mem)
  have hchain : HasDerivWithinAt (f ∘ γ)
      (mvfderiv I f (Emap y) (α (Emap x) (Emap y) • η (Emap x) (Emap y))) (Icc 0 1) 0 := by
    have hc := hasDerivWithinAt_comp_curve hf_at
      (hasMFDerivWithinAt_curveVelocityWithin (hγ.mdifferentiableOn 0 h0))
    rw [h0eq] at hc
    rwa [hveleq] at hc
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hchain
  have hsub : Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 \ {0} :=
    fun t ht ↦ ⟨⟨ht.1.le, ht.2⟩, ne_of_gt ht.1⟩
  have hslope_Ioc : Tendsto (slope (f ∘ γ) 0) (nhdsWithin 0 (Ioc 0 1))
      (nhds (mvfderiv I f (Emap y) (α (Emap x) (Emap y) • η (Emap x) (Emap y)))) :=
    hslope.mono_left (nhdsWithin_mono 0 hsub)
  have hbound : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioc 0 1),
      slope (f ∘ γ) 0 t ≤ f (Emap x) - f (Emap y) := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hpre := hf.apply_uniqueGeodesic hx hy htIcc
    rw [slope_def_field, sub_zero, Function.comp_apply, Function.comp_apply, h0eq,
      div_le_iff₀ ht.1]
    linarith
  have : (nhdsWithin (0 : ℝ) (Ioc 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioc zero_ne_one])
  exact le_of_tendsto hslope_Ioc hbound

end SublevelAndDifferential

/-! ### 2. Property (P), Condition (C), and invex-implies-preinvex (Definition 4.1 & Theorem 4.3) -/

section PropertyPAndConditionC

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Property (P) (Definition 4.1).** A curve `γ : ℝ → M` joining `γ 0 = Emap y` to `γ 1 = Emap x`
possesses Property (P) with respect to `x, y` if
`(t - s) • γ'(s) = α(γ(t), γ(s)) • η(γ(t), γ(s))` for all `s, t ∈ [0, 1]`. -/
def HasPropertyP (η : (x y : M) → TangentSpace I y) (α : M → M → ℝ) (Emap : M → M)
    (x y : M) (γ : ℝ → M) : Prop :=
  γ 0 = Emap y ∧ γ 1 = Emap x ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (t - s) • curveVelocityWithin I γ (Icc 0 1) s = α (γ t) (γ s) • η (γ t) (γ s)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Unfolding identity for `HasPropertyP`. -/
theorem hasPropertyP_def (η : (x y : M) → TangentSpace I y) (α : M → M → ℝ) (Emap : M → M)
    (x y : M) (γ : ℝ → M) :
    HasPropertyP I η α Emap x y γ ↔
      γ 0 = Emap y ∧ γ 1 = Emap x ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          (t - s) • curveVelocityWithin I γ (Icc 0 1) s = α (γ t) (γ s) • η (γ t) (γ s) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma eq_tangentSpaceCast_of_heq {p q : M} (h : q = p) (v : TangentSpace I p)
    (w : TangentSpace I q) (hvw : HEq w v) :
    w = tangentSpaceCast I p q v := by
  subst h
  exact (eq_of_heq hvw).trans (eq_of_heq (TauCeti.heq_tangentSpaceCast (I := I) rfl v)).symm

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- A curve `γ` possessing Property (P) with respect to `x, y` has initial velocity
`γ'(0) = α(E(x), E(y)) • η(E(x), E(y))` (transported along `γ 0 = Emap y`). -/
theorem HasPropertyP.curveVelocityWithin_zero {η : (x y : M) → TangentSpace I y}
    {α : M → M → ℝ} {Emap : M → M} {x y : M} {γ : ℝ → M}
    (hP : HasPropertyP I η α Emap x y γ) :
    curveVelocityWithin I γ (Icc 0 1) 0 =
      tangentSpaceCast I (Emap y) (γ 0) (α (Emap x) (Emap y) • η (Emap x) (Emap y)) := by
  obtain ⟨hγ0, hγ1, hprop⟩ := hP
  have h01 := hprop 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, one_smul] at h01
  refine eq_tangentSpaceCast_of_heq hγ0 _ _ ?_
  rw [h01, hγ1, hγ0]

end PropertyPAndConditionC

section SmoothParallelTransport

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Condition (C).** A geodesic `(α, E)`-invex set `S` satisfies Condition (C) if along every
canonical geodesic `γ = hS.uniqueGeodesic hx hy` on `[0, 1]` and for every `s ∈ [0, 1]`,
1. `α(E(y), γ(s)) • η(E(y), γ(s)) = (-s) • P^s_{0, γ}[α(E(x), E(y)) • η(E(x), E(y))]`, and
2. `α(E(x), γ(s)) • η(E(x), γ(s)) = (1 - s) • P^s_{0, γ}[α(E(x), E(y)) • η(E(x), E(y))]`. -/
def SatisfiesConditionC (η : (x y : M) → TangentSpace I y) (α : M → M → ℝ)
    (Emap : M → M) (S : Set M) : Prop :=
  ∃ hS : IsGeodesicAlphaEInvexSet I η α Emap S,
    ∀ (x : M) (hx : x ∈ S) (y : M) (hy : y ∈ S) (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1),
      α (Emap y) (hS.uniqueGeodesic hx hy s) • η (Emap y) (hS.uniqueGeodesic hx hy s) =
        (-s) • geodesicParallelSection (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) zero_le_one
          (tangentSpaceCast I (Emap y) (hS.uniqueGeodesic hx hy 0)
            (α (Emap x) (Emap y) • η (Emap x) (Emap y))) s ∧
      α (Emap x) (hS.uniqueGeodesic hx hy s) • η (Emap x) (hS.uniqueGeodesic hx hy s) =
        (1 - s) • geodesicParallelSection (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) zero_le_one
          (tangentSpaceCast I (Emap y) (hS.uniqueGeodesic hx hy 0)
            (α (Emap x) (Emap y) • η (Emap x) (Emap y))) s

/-- Unfolding identity for `SatisfiesConditionC`. -/
theorem satisfiesConditionC_def (η : (x y : M) → TangentSpace I y) (α : M → M → ℝ)
    (Emap : M → M) (S : Set M) :
    SatisfiesConditionC I η α Emap S ↔
      ∃ hS : IsGeodesicAlphaEInvexSet I η α Emap S,
        ∀ (x : M) (hx : x ∈ S) (y : M) (hy : y ∈ S) (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1),
          α (Emap y) (hS.uniqueGeodesic hx hy s) • η (Emap y) (hS.uniqueGeodesic hx hy s) =
            (-s) • geodesicParallelSection (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) zero_le_one
              (tangentSpaceCast I (Emap y) (hS.uniqueGeodesic hx hy 0)
                (α (Emap x) (Emap y) • η (Emap x) (Emap y))) s ∧
          α (Emap x) (hS.uniqueGeodesic hx hy s) • η (Emap x) (hS.uniqueGeodesic hx hy s) =
            (1 - s) • geodesicParallelSection (hS.uniqueGeodesic_isGeodesicCurveOn hx hy)
              zero_le_one
              (tangentSpaceCast I (Emap y) (hS.uniqueGeodesic hx hy 0)
                (α (Emap x) (Emap y) • η (Emap x) (Emap y))) s :=
  Iff.rfl

private lemma geodesicParallelSection_apply_left
    {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace I (γ a)) :
    geodesicParallelSection hγ hab v a = v := by
  rw [geodesicParallelSection_def]
  exact (hγ.exists_parallelSection_Icc hab v).choose_spec.1

private lemma geodesicParallelSection_eq_iff_symm_transport
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1))
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : TangentSpace I (γ 0)) (w : TangentSpace I (γ s)) :
    w = geodesicParallelSection hγ zero_le_one v s ↔
      (geodesicParallelTransport
        (hγ.mono (uniqueDiffOn_Icc hs.1) (Icc_subset_Icc_right hs.2)) hs.1.le).symm w = v := by
  let hγs : IsGeodesicCurveOn I γ (Icc 0 s) :=
    hγ.mono (uniqueDiffOn_Icc hs.1) (Icc_subset_Icc_right hs.2)
  have hsec_eq : geodesicParallelSection hγ zero_le_one v s =
      geodesicParallelTransport hγs hs.1.le v := by
    rw [geodesicParallelTransport_def]
    dsimp only
    refine eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγs hs.1.le
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (geodesicParallelSection_apply_left hγ zero_le_one v) ⟨hs.1.le, le_rfl⟩
    · exact (differentiableWithinAt_sectionCoord γ _
        (((contMDiffOn_geodesicParallelSection hγ zero_le_one v) t
          (Icc_subset_Icc_right hs.2 ht)).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).mono
        (Icc_subset_Icc_right hs.2)
    · have hpar := alongCurveWithin_geodesicParallelSection hγ zero_le_one v
        (Icc_subset_Icc_right hs.2 ht)
      rw [alongCurveWithin_subset _ γ _ (Icc_subset_Icc_right hs.2)
        (uniqueDiffOn_Icc hs.1 t ht)
        (differentiableWithinAt_sectionCoord γ _
          (((contMDiffOn_geodesicParallelSection hγ zero_le_one v) t
            (Icc_subset_Icc_right hs.2 ht)).mdifferentiableWithinAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
        (((mdifferentiableAt_extChartAt
          (mem_chart_source H (γ t))).comp_mdifferentiableWithinAt t
            (hγ.mdifferentiableOn t (Icc_subset_Icc_right hs.2 ht))).differentiableWithinAt),
        hpar]
  rw [hsec_eq]
  exact ⟨fun h ↦ by rw [h, LinearIsometryEquiv.symm_apply_apply],
    fun h ↦ by rw [← h, LinearIsometryEquiv.apply_symm_apply]⟩

/-- Backward-transport form of Condition (C): for `s ∈ (0, 1]`, applying
`P^0_{s, γ} = (P^s_{0, γ})⁻¹` to `α(E(y), γ(s)) η(E(y), γ(s))` and `α(E(x), γ(s)) η(E(x), γ(s))`
yields `-s • α(E(x), E(y)) η(E(x), E(y))` and `(1 - s) • α(E(x), E(y)) η(E(x), E(y))`. -/
theorem satisfiesConditionC_iff_symm_parallelTransport
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} :
    SatisfiesConditionC I η α Emap S ↔
      ∃ hS : IsGeodesicAlphaEInvexSet I η α Emap S,
        ∀ (x : M) (hx : x ∈ S) (y : M) (hy : y ∈ S),
          α (Emap y) (Emap y) • η (Emap y) (Emap y) = 0 ∧
          ∀ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1),
            let γ := hS.uniqueGeodesic hx hy
            let hγs : IsGeodesicCurveOn I γ (Icc 0 s) :=
              (hS.uniqueGeodesic_isGeodesicCurveOn hx hy).mono
                (uniqueDiffOn_Icc hs.1) (Icc_subset_Icc_right hs.2)
            (geodesicParallelTransport hγs hs.1.le).symm
                (α (Emap y) (γ s) • η (Emap y) (γ s)) =
              tangentSpaceCast I (Emap y) (γ 0)
                ((-s) • (α (Emap x) (Emap y) • η (Emap x) (Emap y))) ∧
            (geodesicParallelTransport hγs hs.1.le).symm
                (α (Emap x) (γ s) • η (Emap x) (γ s)) =
              tangentSpaceCast I (Emap y) (γ 0)
                ((1 - s) • (α (Emap x) (Emap y) • η (Emap x) (Emap y))) := by
  constructor
  · rintro ⟨hS, hC⟩
    refine ⟨hS, fun x hx y hy ↦ ⟨?_, fun s hs ↦ ?_⟩⟩
    · have h0 := (hC x hx y hy 0 ⟨le_rfl, zero_le_one⟩).1
      rw [geodesicParallelSection_apply_left, neg_zero, zero_smul,
        hS.uniqueGeodesic_zero hx hy] at h0
      exact h0
    · dsimp only
      obtain ⟨h1, h2⟩ := hC x hx y hy s ⟨hs.1.le, hs.2⟩
      rw [← geodesicParallelSection_smul _ _ (-s) _ ⟨hs.1.le, hs.2⟩] at h1
      rw [← geodesicParallelSection_smul _ _ (1 - s) _ ⟨hs.1.le, hs.2⟩] at h2
      refine ⟨?_, ?_⟩
      · have h1' := (geodesicParallelSection_eq_iff_symm_transport
          (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) hs _ _).mp h1
        rw [h1', ← map_smul]
      · have h2' := (geodesicParallelSection_eq_iff_symm_transport
          (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) hs _ _).mp h2
        rw [h2', ← map_smul]
  · rintro ⟨hS, hC⟩
    refine ⟨hS, fun x hx y hy s hs ↦ ?_⟩
    have h0eq : hS.uniqueGeodesic hx hy 0 = Emap y := hS.uniqueGeodesic_zero hx hy
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · have hcast_id : tangentSpaceCast I (Emap y) (hS.uniqueGeodesic hx hy 0)
          (α (Emap x) (Emap y) • η (Emap x) (Emap y)) =
          α (Emap x) (hS.uniqueGeodesic hx hy 0) • η (Emap x) (hS.uniqueGeodesic hx hy 0) :=
        (eq_tangentSpaceCast_of_heq h0eq _ _ (by rw [h0eq])).symm
      rw [geodesicParallelSection_apply_left, hcast_id, neg_zero, sub_zero, zero_smul,
        one_smul, h0eq]
      exact ⟨(hC x hx y hy).1, rfl⟩
    · have hCs := (hC x hx y hy).2 s ⟨hsp, hs.2⟩
      dsimp only at hCs
      refine ⟨?_, ?_⟩
      · rw [← geodesicParallelSection_smul _ _ (-s) _ hs]
        refine (geodesicParallelSection_eq_iff_symm_transport
          (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) ⟨hsp, hs.2⟩ _ _).mpr ?_
        rw [hCs.1, map_smul]
      · rw [← geodesicParallelSection_smul _ _ (1 - s) _ hs]
        refine (geodesicParallelSection_eq_iff_symm_transport
          (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) ⟨hsp, hs.2⟩ _ _).mpr ?_
        rw [hCs.2, map_smul]

/-- If every canonical geodesic `hS.uniqueGeodesic hx hy` of a geodesic `(α, E)`-invex set `S`
possesses Property (P), then `S` satisfies Condition (C). -/
theorem HasPropertyP.satisfiesConditionC
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M}
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S)
    (hP : ∀ (x : M) (hx : x ∈ S) (y : M) (hy : y ∈ S),
      HasPropertyP I η α Emap x y (hS.uniqueGeodesic hx hy)) :
    SatisfiesConditionC I η α Emap S := by
  refine ⟨hS, fun x hx y hy s hs ↦ ?_⟩
  obtain ⟨hγ0, hγ1, hprop⟩ := hP x hx y hy
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have h0eq : hS.uniqueGeodesic hx hy 0 = Emap y := hS.uniqueGeodesic_zero hx hy
  have hvel0 : curveVelocityWithin I (hS.uniqueGeodesic hx hy) (Icc 0 1) 0 =
      tangentSpaceCast I (Emap y) (hS.uniqueGeodesic hx hy 0)
        (α (Emap x) (Emap y) • η (Emap x) (Emap y)) :=
    eq_tangentSpaceCast_of_heq h0eq _ _ (by
      rw [hS.uniqueGeodesic_velocity_zero hx hy]
      exact HEq.rfl)
  have hpar : geodesicParallelSection (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) zero_le_one
      (tangentSpaceCast I (Emap y) (hS.uniqueGeodesic hx hy 0)
        (α (Emap x) (Emap y) • η (Emap x) (Emap y))) s =
      curveVelocityWithin I (hS.uniqueGeodesic hx hy) (Icc 0 1) s := by
    rw [← hvel0]
    exact geodesicParallelSection_curveVelocityWithin
      (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) zero_le_one hs
  rw [hpar]
  refine ⟨?_, ?_⟩
  · have hAt0 := hprop s hs 0 h0
    rw [hγ0, zero_sub] at hAt0
    exact hAt0.symm
  · have hAt1 := hprop s hs 1 h1
    rw [hγ1] at hAt1
    exact hAt1.symm

/-- **Theorem 4.3.** Let `S ⊆ M` be an open geodesic `(α, E)`-invex set satisfying Condition (C),
and suppose `Emap` fixes every point along the canonical geodesics of `S` (for example, when `Emap`
is a retraction onto a geodesically invex image). If `f : S → ℝ` is differentiable and geodesic
`(α, E)`-invex on `S`, then `f` is geodesic `(α, E)`-preinvex on `S`. -/
theorem IsGeodesicAlphaEInvexOn.isGeodesicAlphaEPreinvexOn
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEInvexOn I η α Emap S f) (hC : SatisfiesConditionC I η α Emap S)
    (hE_fix : ∀ (x : M) (hx : x ∈ S) (y : M) (hy : y ∈ S) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1),
      Emap (hf.isGeodesicAlphaEInvexSet.uniqueGeodesic hx hy t) =
        hf.isGeodesicAlphaEInvexSet.uniqueGeodesic hx hy t) :
    IsGeodesicAlphaEPreinvexOn I η α Emap S f := by
  obtain ⟨hSC, hC_eq⟩ := hC
  rw [isGeodesicAlphaEPreinvexOn_iff_uniqueGeodesic]
  refine ⟨hSC, fun x hx y hy t ht ↦ ?_⟩
  set q := hSC.uniqueGeodesic hx hy t
  have hqS : q ∈ S := hSC.uniqueGeodesic_mem hx hy ht
  have hqE : Emap q = q := hE_fix x hx y hy t ht
  have h1 : mvfderiv I f q (α (Emap x) q • η (Emap x) q) ≤ f (Emap x) - f q := by
    have h1' := hf.mvfderiv_le hx hqS
    rwa [hqE] at h1'
  have h2 : mvfderiv I f q (α (Emap y) q • η (Emap y) q) ≤ f (Emap y) - f q := by
    have h2' := hf.mvfderiv_le hy hqS
    rwa [hqE] at h2'
  obtain ⟨hCy, hCx⟩ := hC_eq x hx y hy t ht
  have hcancel :
      t • (α (Emap x) q • η (Emap x) q) +
        (1 - t) • (α (Emap y) q • η (Emap y) q) = 0 := by
    dsimp only [q]
    rw [hCx, hCy, smul_smul, smul_smul, ← add_smul]
    have hcoeff : t * (1 - t) + (1 - t) * (-t) = 0 := by ring
    rw [hcoeff, zero_smul]
  have hlin :
      t * mvfderiv I f q (α (Emap x) q • η (Emap x) q) +
        (1 - t) * mvfderiv I f q (α (Emap y) q • η (Emap y) q) = 0 := by
    have hmap := congrArg (mvfderiv I f q) hcancel
    rw [map_add, ContinuousLinearMap.map_smul (mvfderiv I f q) t,
      ContinuousLinearMap.map_smul (mvfderiv I f q) (1 - t), map_zero,
      smul_eq_mul, smul_eq_mul] at hmap
    exact hmap
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hcomb : 0 ≤ t * (f (Emap x) - f q) + (1 - t) * (f (Emap y) - f q) := by
    nlinarith
  linarith

end SmoothParallelTransport

end Papers.arxiv_1905_08182
