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

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering
public import PaperLib.Geometry.Riemannian.HessianComparison
public import Papers.arxiv_1905_08182.Defs

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Nonsingular

/-!
# Example 3.1 on General Cartan–Hadamard Manifolds

Formalization of Example 3.1 from Section 3 of:

Absos Ali Shaikh, Chandan Kumar Mondal, and Ravi P. Agarwal, *Some properties of geodesic
$(\alpha, E)$-preinvex functions on a Riemannian manifold*, `arXiv:1905.08182v2`.

On any Cartan–Hadamard manifold (a complete, simply connected smooth Riemannian manifold of
nonpositive sectional curvature), we prove that `exp_p : T_p M → M` is a global normal
diffeomorphism (`IsNormalDomain I M p univ`), that squared distance `z ↦ dist x₀ z ^ 2` is
geodesically convex (`IsGeodesicConvex`), and consequently that open metric balls are geodesically
convex. We then formalize Example 3.1 on arbitrary Cartan–Hadamard manifolds together with a
sharpness result showing that an upper bound on `α` is necessary.

## Main declarations

* `Papers.arxiv_1905_08182.isNormalDomain_univ_of_cartanHadamard`: on any Cartan–Hadamard
  manifold, `univ ⊆ T_p M` is a normal domain at every point `p` and `exp_p` is surjective.
* `Papers.arxiv_1905_08182.isGeodesicConvex_dist_sq_of_cartanHadamard`: on any Cartan–Hadamard
  manifold, `z ↦ dist x₀ z ^ 2` is geodesically convex (instantiating Definition 2.1).
* `Papers.arxiv_1905_08182.mem_ball_of_isGeodesicCurveOn_cartanHadamard`: open metric balls in
  a Cartan–Hadamard manifold are geodesically convex.
* `Papers.arxiv_1905_08182.radialBallContract`, `Papers.arxiv_1905_08182.disjointBallsEta`:
  the radial contraction `E` into `B(x₀, r₁)` and direction map `η` of Example 3.1 on a
  Cartan–Hadamard manifold.
* `Papers.arxiv_1905_08182.not_isGeodesicConvex_union_ball`: the union `B(x₀, r₁) ∪ B(y₀, r₂)`
  of two disjoint open balls (`0 < r₁, r₂`, `r₁ + r₂ < dist x₀ y₀`) in a Cartan–Hadamard manifold
  is not geodesically convex (Example 3.1).
* `Papers.arxiv_1905_08182.isGeodesicAlphaEInvexSet_union_ball`: on any Cartan–Hadamard manifold,
  with `E = radialBallContract`, `η = disjointBallsEta`, and `α(p, q) ∈ (0, 1]` on `B(x₀, r₁)²`,
  the disconnected union `B(x₀, r₁) ∪ B(y₀, r₂)` is a geodesic `(α, E)`-invex set (Example 3.1).
* `Papers.arxiv_1905_08182.not_isGeodesicAlphaEInvexSet_union_ball_large_alpha`: sharpness witness
  on `ℝ` showing that without an upper bound on `α`, `B(x₀, r₁) ∪ B(y₀, r₂)` need not remain
  invariant along `γ_{E(x), E(y)}`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1905.08182v2`, Section 3):
* Example 3.1 (lines 111–129): `radialBallContract`, `disjointBallsEta`,
  `not_isGeodesicConvex_union_ball`, `isGeodesicAlphaEInvexSet_union_ball`,
  `not_isGeodesicAlphaEInvexSet_union_ball_large_alpha`.

## Formalization notes

In Example 3.1, the source definition of `E(x)` contains a bound-variable typo (`γ_{x, y}` instead
of `γ_{x₀, x}`) and is undefined at `x = x₀`, and the bifunction `α` requires an upper bound (such
as `α(p, q) ∈ (0, 1]` on `B(x₀, r₁)`) so geodesics stay in `A`; see
`Papers/arxiv-1905.08182/README.md`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1905_08182

/-! ### 1. Radial contraction and direction map for Example 3.1 -/

section DisjointBallsDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- Radial contraction `E` for Example 3.1 on a Cartan–Hadamard manifold: along the radial geodesic
from `x₀` to `x`, it sends `x` to the point at distance `r₁ / 2` from `x₀` when
`r₁ / 2 ≤ dist x₀ x`, and fixes `x` inside `Metric.ball x₀ (r₁ / 2)`. -/
def radialBallContract (x₀ : M) (r₁ : ℝ) (x : M) : M :=
  let v := riemannianLog I M x₀ univ x
  riemannianExp I M x₀ (((r₁ / 2) / max ‖v‖ (r₁ / 2)) • v)

/-- Unfolding identity for `radialBallContract`. -/
theorem radialBallContract_def (x₀ : M) (r₁ : ℝ) (x : M) :
    radialBallContract I M x₀ r₁ x =
      let v := riemannianLog I M x₀ univ x
      riemannianExp I M x₀ (((r₁ / 2) / max ‖v‖ (r₁ / 2)) • v) :=
  rfl

variable (I M) in
/-- Direction map `η` for Example 3.1 on a Cartan–Hadamard manifold: `η(p, q) = exp_q⁻¹(p)` when
`p, q` lie in the same open ball `B(x₀, r₁)` or `B(y₀, r₂)`, and `0` otherwise. -/
def disjointBallsEta (x₀ y₀ : M) (r₁ r₂ : ℝ) (p q : M) : TangentSpace I q := by
  classical
  exact if (p ∈ Metric.ball x₀ r₁ ∧ q ∈ Metric.ball x₀ r₁) ∨
      (p ∈ Metric.ball y₀ r₂ ∧ q ∈ Metric.ball y₀ r₂) then
    riemannianLog I M q univ p
  else 0

/-- Evaluation of `disjointBallsEta` when both points lie in `Metric.ball x₀ r₁`. -/
theorem disjointBallsEta_of_mem_left {x₀ y₀ : M} {r₁ r₂ : ℝ} {p q : M}
    (hp : p ∈ Metric.ball x₀ r₁) (hq : q ∈ Metric.ball x₀ r₁) :
    disjointBallsEta I M x₀ y₀ r₁ r₂ p q = riemannianLog I M q univ p := by
  classical
  rw [disjointBallsEta]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl ⟨hp, hq⟩)).elim

end DisjointBallsDefs

/-! ### 2. Global normal domains, ball convexity, and Example 3.1 on Cartan–Hadamard manifolds -/

section CartanHadamard

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]

/-- **Cartan–Hadamard global normal domain theorem.** On a complete, simply connected smooth
Riemannian manifold of nonpositive sectional curvature, `exp_p : T_p M → M` is a global
diffeomorphism: `univ ⊆ T_p M` is a normal domain at every `p : M` and `exp_p` is surjective. -/
theorem isNormalDomain_univ_of_cartanHadamard
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p : M) :
    IsNormalDomain I M p univ ∧ Surjective (riemannianExp I M p) := by
  have hdom : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  have hsmooth : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
    rw [← contMDiffOn_univ, ← hdom]
    exact contMDiffOn_riemannianExp (I := I) (M := M) p
  have hexp : ∀ v w : TangentSpace I p,
      ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ := fun v w ↦
    norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos (I := I)
      (by rw [hdom]; exact mem_univ v) (fun t _ ↦ hK (riemannianExp I M p (t • v))) w
  have hdim : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E := rfl
  let Φ := expandingDiffeomorph (J := I) hsmooth hexp hdim
  have hΦ : ∀ v, Φ v = riemannianExp I M p v := coe_expandingDiffeomorph hsmooth hexp hdim
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) univ := by
    rw [← hdom]
    exact isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos hK p
  refine ⟨⟨isOpen_univ, mem_univ 0, starConvex_univ 0, by rw [hdom], fun v _ w _ hvw ↦ ?_, hloc⟩,
    fun q ↦ ⟨Φ.symm q, by rw [← hΦ, Φ.apply_symm_apply]⟩⟩
  exact Φ.injective (show Φ v = Φ w by rw [hΦ, hΦ, hvw])

/-- On a Cartan–Hadamard manifold, `exp_p (log_p q) = q` globally for all `p, q : M`. -/
theorem riemannianExp_riemannianLog_univ_of_cartanHadamard
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p q : M) :
    riemannianExp I M p (riemannianLog I M p univ q) = q := by
  have hsurj := (isNormalDomain_univ_of_cartanHadamard hK p).2
  have hmem : q ∈ riemannianExp I M p '' univ := by
    rw [image_univ]
    exact hsurj q
  exact riemannianExp_riemannianLog hmem

/-- On a Cartan–Hadamard manifold, `dist p (exp_p v) = ‖v‖` for every `p : M` and `v : T_p M`. -/
theorem dist_riemannianExp_eq_of_cartanHadamard
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p : M) (v : TangentSpace I p) :
    dist p (riemannianExp I M p v) = ‖v‖ := by
  have hN := (isNormalDomain_univ_of_cartanHadamard hK p).1
  exact hN.dist_riemannianExp_eq (subset_univ (closedBall 0 ‖v‖))
    (mem_closedBall_zero_iff.mpr le_rfl)

/-- On a Cartan–Hadamard manifold, `‖log_p q‖ = dist p q` for all `p, q : M`. -/
theorem norm_riemannianLog_univ_eq_dist_of_cartanHadamard
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p q : M) :
    ‖riemannianLog I M p univ q‖ = dist p q := by
  rw [← dist_riemannianExp_eq_of_cartanHadamard hK p,
    riemannianExp_riemannianLog_univ_of_cartanHadamard hK p q]

/-- **Geodesic convexity of squared distance on a Cartan–Hadamard manifold.** For any base point
`x₀ : M`, `z ↦ dist x₀ z ^ 2` is geodesically convex (Definition 2.1). -/
theorem isGeodesicConvex_dist_sq_of_cartanHadamard
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (x₀ : M) :
    IsGeodesicConvex I (fun z : M ↦ dist x₀ z ^ 2) := by
  intro γ hγ t ht
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let v₀ : TangentSpace I (γ 0) := curveVelocityWithin I γ (Icc 0 1) 0
  let γ_ext : ℝ → M := maximalGeodesic I M (γ 0) v₀
  have hγ_ext_from : IsGeodesicCurveOnFrom I γ_ext univ (γ 0) v₀ :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) (γ 0) v₀
  have hγ_ext : IsGeodesicCurveOn I γ_ext univ := hγ_ext_from.isGeodesicCurveOn
  have heq : EqOn γ_ext γ (Icc 0 1) :=
    (hγ_ext.mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)).eqOn_of_curveVelocityLiftWithin_eq
      hγ isPreconnected_Icc h0 (by
        have hfrom01 := hγ_ext_from.mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _) h0
        simpa only [curveVelocityLiftWithin_apply] using hfrom01.initial_eq)
  have hcont_dist : ContinuousOn (fun s ↦ dist x₀ (γ_ext s)) (Icc 0 1) :=
    (continuous_const.dist (continuousOn_univ.mp hγ_ext.continuousOn)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_dist
  set R : ℝ := max C 0 + 1
  have hR_pos : 0 < R := by positivity
  have hmem_ball : ∀ s ∈ Icc (0 : ℝ) 1, γ_ext s ∈ Metric.ball x₀ R := fun s hs ↦ by
    rw [Metric.mem_ball, dist_comm]
    have hle : dist x₀ (γ_ext s) ≤ C := by
      have := hC s hs
      rwa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at this
    have hCmax : C ≤ max C 0 := le_max_left C 0
    linarith
  have hN := (isNormalDomain_univ_of_cartanHadamard hK x₀).1
  have hU : IsNormalDomain I M x₀ (Metric.ball 0 R) := hN.ball (subset_univ _) hR_pos
  let ψ : M → ℝ := radialPotentialOnNormalBall I M 0 x₀ R
  have hψ_eq : ∀ s ∈ Icc (0 : ℝ) 1, ψ (γ_ext s) = dist x₀ (γ_ext s) ^ 2 := fun s hs ↦ by
    dsimp only [ψ]
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU (hmem_ball s hs),
      radialDistancePotential_zero_left]
  have hψ_smooth : ContMDiffOn I 𝓘(ℝ) ∞ ψ (Metric.ball x₀ R) :=
    contMDiffOn_radialPotentialOnNormalBall hU
  have hγ_ext_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ_ext :=
    contMDiffOn_univ.mp hγ_ext.contMDiffOn_infty
  have hcont_comp : ContinuousOn (ψ ∘ γ_ext) (Icc 0 1) :=
    hψ_smooth.continuousOn.comp hγ_ext_smooth.continuous.continuousOn hmem_ball
  have hderiv2_at : ∀ s ∈ interior (Icc (0 : ℝ) 1),
      DifferentiableAt ℝ (ψ ∘ γ_ext) s ∧
      DifferentiableAt ℝ (deriv (ψ ∘ γ_ext)) s ∧
      0 ≤ deriv^[2] (ψ ∘ γ_ext) s := by
    intro s hs
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
    have hψ_at : ContMDiffAt I 𝓘(ℝ) 2 ψ (γ_ext s) :=
      (hψ_smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds (hmem_ball s hs_mem))).of_le (by simp)
    have hcomp_c2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 (ψ ∘ γ_ext) s :=
      hψ_at.comp s ((hγ_ext_smooth s).of_le (by simp))
    have hdiff1 : DifferentiableAt ℝ (ψ ∘ γ_ext) s :=
      (contMDiffAt_iff_contDiffAt.mp hcomp_c2).differentiableAt two_ne_zero
    let δ : ℝ → M := γ_ext ∘ fun u : ℝ ↦ 1 * u + s
    have hδ_geo : IsGeodesicCurveOn I δ univ :=
      hγ_ext.comp_affine 1 s uniqueDiffOn_univ (mapsTo_univ _ _)
    have hδ0 : δ 0 = γ_ext s := by simp [δ]
    have hhess_d2 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hψ_at univ_mem hδ_geo hδ0
    have hderiv_shift : deriv (ψ ∘ δ) = fun u : ℝ ↦ deriv (ψ ∘ γ_ext) (u + s) := by
      funext u
      have hfn : (ψ ∘ δ) = fun r : ℝ ↦ (ψ ∘ γ_ext) (r + s) := by
        funext r; simp [δ]
      rw [hfn, deriv_comp_add_const]
    rw [hderiv_shift] at hhess_d2
    have hcomp_sub : HasDerivAt (deriv (ψ ∘ γ_ext))
        (hessian I ψ (γ_ext s) (hδ0 ▸ curveVelocity I δ 0) (hδ0 ▸ curveVelocity I δ 0)) s := by
      have hsub_at : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := (hasDerivAt_id' s).sub_const s
      have hhess_sub : HasDerivAt (fun u : ℝ ↦ deriv (ψ ∘ γ_ext) (u + s))
          (hessian I ψ (γ_ext s) (hδ0 ▸ curveVelocity I δ 0) (hδ0 ▸ curveVelocity I δ 0))
          ((fun r : ℝ ↦ r - s) s) := by
        simpa only [sub_self] using hhess_d2
      have htr := HasDerivAt.comp (h := fun r : ℝ ↦ r - s) s hhess_sub hsub_at
      have hfun : ((fun u : ℝ ↦ deriv (ψ ∘ γ_ext) (u + s)) ∘ fun r : ℝ ↦ r - s) =
          deriv (ψ ∘ γ_ext) := by
        funext r; simp
      rw [hfun, mul_one] at htr
      exact htr
    have hhess_nonneg :
        0 ≤ hessian I ψ (γ_ext s) (hδ0 ▸ curveVelocity I δ 0) (hδ0 ▸ curveVelocity I δ 0) := by
      have hcomp_bound := hessian_radialPotentialOnNormalBall_ge hU
        (InRadialComparisonDomain.of_nonpos le_rfl hR_pos)
        (fun u _ r _ w hli ↦ hK (riemannianExp I M x₀ (r • u)) w _ hli)
        (hmem_ball s hs_mem) (hδ0 ▸ curveVelocity I δ 0)
      have hsec2 : radialDistancePotentialSecondDeriv 0 (dist x₀ (γ_ext s)) = 2 := by
        rw [radialDistancePotentialSecondDeriv_def]
        norm_num
      rw [hsec2] at hcomp_bound
      nlinarith [sq_nonneg ‖hδ0 ▸ curveVelocity I δ 0‖]
    refine ⟨hdiff1, hcomp_sub.differentiableAt, ?_⟩
    change 0 ≤ deriv (deriv (ψ ∘ γ_ext)) s
    rw [hcomp_sub.deriv]
    exact hhess_nonneg
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (ψ ∘ γ_ext) :=
    convexOn_of_deriv2_nonneg (convex_Icc 0 1) hcont_comp
      (fun s hs ↦ (hderiv2_at s hs).1.differentiableWithinAt)
      (fun s hs ↦ (hderiv2_at s hs).2.1.differentiableWithinAt)
      (fun s hs ↦ (hderiv2_at s hs).2.2)
  have hineq := hconv.2 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hlin : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
  rw [hlin] at hineq
  simp only [Function.comp_apply, smul_eq_mul] at hineq
  rw [hψ_eq t ht, hψ_eq 0 h0, hψ_eq 1 h1, heq ht, heq h0, heq h1] at hineq
  exact hineq

/-- **Geodesic convexity of open metric balls in a Cartan–Hadamard manifold.** Any geodesic
segment `γ : [0, 1] → M` whose endpoints lie in `Metric.ball x₀ r₁` stays inside
`Metric.ball x₀ r₁` for all `t ∈ [0, 1]`. -/
theorem mem_ball_of_isGeodesicCurveOn_cartanHadamard
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    {x₀ : M} {r₁ : ℝ} {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1))
    (hγ0 : γ 0 ∈ Metric.ball x₀ r₁) (hγ1 : γ 1 ∈ Metric.ball x₀ r₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t ∈ Metric.ball x₀ r₁ := by
  have hconv := isGeodesicConvex_dist_sq_of_cartanHadamard hK x₀ γ hγ t ht
  rw [Metric.mem_ball, dist_comm] at hγ0 hγ1 ⊢
  have hr₁ : 0 < r₁ := dist_nonneg.trans_lt hγ0
  have hsq0 : dist x₀ (γ 0) ^ 2 < r₁ ^ 2 := by nlinarith [dist_nonneg (x := x₀) (y := γ 0)]
  have hsq1 : dist x₀ (γ 1) ^ 2 < r₁ ^ 2 := by nlinarith [dist_nonneg (x := x₀) (y := γ 1)]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsq_lt : dist x₀ (γ t) ^ 2 < r₁ ^ 2 := by
    rcases eq_or_lt_of_le ht0 with rfl | htp
    · simpa using hsq0
    · rcases eq_or_lt_of_le ht1 with h10 | ht1p
      · have ht1eq : t = 1 := by linarith
        subst ht1eq; simpa using hsq1
      · nlinarith
  nlinarith [dist_nonneg (x := x₀) (y := γ t)]

/-- `radialBallContract I M x₀ r₁` maps every point of a Cartan–Hadamard manifold into
`Metric.ball x₀ r₁` whenever `0 < r₁`. -/
theorem radialBallContract_mem_ball
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    {x₀ : M} {r₁ : ℝ} (hr₁ : 0 < r₁) (x : M) :
    radialBallContract I M x₀ r₁ x ∈ Metric.ball x₀ r₁ := by
  rw [Metric.mem_ball, dist_comm, radialBallContract_def]
  dsimp only
  set v := riemannianLog I M x₀ univ x
  rw [dist_riemannianExp_eq_of_cartanHadamard hK x₀, norm_smul, Real.norm_eq_abs]
  have hm_pos : 0 < max ‖v‖ (r₁ / 2) := lt_of_lt_of_le (half_pos hr₁) (le_max_right _ _)
  have hratio_nonneg : 0 ≤ (r₁ / 2) / max ‖v‖ (r₁ / 2) := div_nonneg (half_pos hr₁).le hm_pos.le
  rw [abs_of_nonneg hratio_nonneg, div_mul_eq_mul_div, div_lt_iff₀ hm_pos]
  have hle : ‖v‖ ≤ max ‖v‖ (r₁ / 2) := le_max_left _ _
  nlinarith

/-- Whenever `r₁ / 2 ≤ dist x₀ x`, `radialBallContract I M x₀ r₁ x` lies on the geodesic sphere
of radius `r₁ / 2` around `x₀`. -/
theorem dist_radialBallContract_eq_half
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    {x₀ : M} {r₁ : ℝ} (hr₁ : 0 < r₁) {x : M} (hx : r₁ / 2 ≤ dist x₀ x) :
    dist x₀ (radialBallContract I M x₀ r₁ x) = r₁ / 2 := by
  rw [radialBallContract_def]
  dsimp only
  set v := riemannianLog I M x₀ univ x
  have hv_norm : ‖v‖ = dist x₀ x := norm_riemannianLog_univ_eq_dist_of_cartanHadamard hK x₀ x
  have hmax : max ‖v‖ (r₁ / 2) = ‖v‖ := max_eq_left (hv_norm ▸ hx)
  have hv_pos : 0 < ‖v‖ := (half_pos hr₁).trans_le (hv_norm ▸ hx)
  rw [dist_riemannianExp_eq_of_cartanHadamard hK x₀, hmax, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (half_pos hr₁).le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']

/-- **Example 3.1 (Non-convexity of `A = B(x₀, r₁) ∪ B(y₀, r₂)` on a Cartan–Hadamard manifold).**
Two disjoint open balls with `0 < r₁, r₂` and `r₁ + r₂ < dist x₀ y₀` fail to be geodesically
convex. -/
theorem not_isGeodesicConvex_union_ball
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    {x₀ y₀ : M} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hsep : r₁ + r₂ < dist x₀ y₀) :
    ¬ ∀ (x y : M), x ∈ Metric.ball x₀ r₁ ∪ Metric.ball y₀ r₂ →
      y ∈ Metric.ball x₀ r₁ ∪ Metric.ball y₀ r₂ →
      ∀ γ : ℝ → M, IsGeodesicCurveOn I γ (Icc 0 1) →
      γ 0 = x → γ 1 = y → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ r₁ ∪ Metric.ball y₀ r₂ := by
  intro hconv
  have hd_pos : 0 < dist x₀ y₀ := by linarith
  let v : TangentSpace I x₀ := riemannianLog I M x₀ univ y₀
  have hv_norm : ‖v‖ = dist x₀ y₀ := norm_riemannianLog_univ_eq_dist_of_cartanHadamard hK x₀ y₀
  let γ : ℝ → M := maximalGeodesic I M x₀ v
  have hγ_from : IsGeodesicCurveOnFrom I γ (Icc 0 1) x₀ v :=
    (isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) x₀ v).mono
      (uniqueDiffOn_Icc zero_lt_one) (subset_univ _) ⟨le_rfl, zero_le_one⟩
  have hγ0 : γ 0 = x₀ := hγ_from.base_eq
  have hγ1 : γ 1 = y₀ := by
    change maximalGeodesic I M x₀ v 1 = y₀
    rw [← riemannianExp_def]
    exact riemannianExp_riemannianLog_univ_of_cartanHadamard hK x₀ y₀
  have hx₀ : x₀ ∈ Metric.ball x₀ r₁ ∪ Metric.ball y₀ r₂ := Or.inl (Metric.mem_ball_self hr₁)
  have hy₀ : y₀ ∈ Metric.ball x₀ r₁ ∪ Metric.ball y₀ r₂ := Or.inr (Metric.mem_ball_self hr₂)
  set t₀ : ℝ := r₁ / dist x₀ y₀
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr₁.le hd_pos.le, (div_le_one hd_pos).mpr (by linarith)⟩
  have hdist_x₀ : dist x₀ (γ t₀) = r₁ := by
    change dist x₀ (maximalGeodesic I M x₀ v t₀) = r₁
    rw [← riemannianExp_smul, dist_riemannianExp_eq_of_cartanHadamard hK x₀, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht₀_mem.1, hv_norm, div_mul_cancel₀ _ hd_pos.ne']
  have hmem := hconv x₀ y₀ hx₀ hy₀ γ hγ_from.isGeodesicCurveOn hγ0 hγ1 t₀ ht₀_mem
  rcases hmem with h1 | h2
  · rw [Metric.mem_ball, dist_comm, hdist_x₀] at h1
    exact lt_irrefl r₁ h1
  · rw [Metric.mem_ball] at h2
    have htri := dist_triangle x₀ (γ t₀) y₀
    linarith

/-- **Example 3.1 (Geodesic `(α, E)`-invexity of `A = B(x₀, r₁) ∪ B(y₀, r₂)` on a Cartan–Hadamard
manifold).** With `E = radialBallContract I M x₀ r₁`, `η = disjointBallsEta I M x₀ y₀ r₁ r₂`, and
`α(p, q) ∈ (0, 1]` on `B(x₀, r₁)²`, the disconnected union `A = B(x₀, r₁) ∪ B(y₀, r₂)` is a
geodesic `(α, E)`-invex set. -/
theorem isGeodesicAlphaEInvexSet_union_ball
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    {x₀ y₀ : M} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {α : M → M → ℝ}
    (hα_ne : ∀ p q, α p q ≠ 0)
    (hα_unit : ∀ p ∈ Metric.ball x₀ r₁, ∀ q ∈ Metric.ball x₀ r₁, α p q ∈ Ioc (0 : ℝ) 1) :
    IsGeodesicAlphaEInvexSet I (disjointBallsEta I M x₀ y₀ r₁ r₂) α
      (radialBallContract I M x₀ r₁) (Metric.ball x₀ r₁ ∪ Metric.ball y₀ r₂) := by
  rw [isGeodesicAlphaEInvexSet_iff_riemannianExp]
  refine ⟨hα_ne, ⟨x₀, Or.inl (Metric.mem_ball_self hr₁)⟩, fun x _ y _ t ht ↦ ?_⟩
  set Ex := radialBallContract I M x₀ r₁ x
  set Ey := radialBallContract I M x₀ r₁ y
  have hEx : Ex ∈ Metric.ball x₀ r₁ := radialBallContract_mem_ball hK hr₁ x
  have hEy : Ey ∈ Metric.ball x₀ r₁ := radialBallContract_mem_ball hK hr₁ y
  rw [disjointBallsEta_of_mem_left hEx hEy, smul_smul]
  set s : ℝ := t * α Ex Ey
  have hα_in := hα_unit Ex hEx Ey hEy
  have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 hα_in.1.le, by nlinarith [ht.1, ht.2, hα_in.1, hα_in.2]⟩
  set v : TangentSpace I Ey := riemannianLog I M Ey univ Ex
  let γ : ℝ → M := maximalGeodesic I M Ey v
  have hγ_geo : IsGeodesicCurveOn I γ (Icc 0 1) :=
    (isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) Ey v).isGeodesicCurveOn.mono
      (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
  have hγ0 : γ 0 ∈ Metric.ball x₀ r₁ := by
    simpa only [γ, maximalGeodesic_zero] using hEy
  have hγ1 : γ 1 ∈ Metric.ball x₀ r₁ := by
    change maximalGeodesic I M Ey v 1 ∈ Metric.ball x₀ r₁
    rw [← riemannianExp_def, riemannianExp_riemannianLog_univ_of_cartanHadamard hK Ey Ex]
    exact hEx
  have hmem := mem_ball_of_isGeodesicCurveOn_cartanHadamard hK hγ_geo hγ0 hγ1 hs_mem
  rw [riemannianExp_smul]
  exact Or.inl hmem

end CartanHadamard

/-! ### 3. Sharpness of the upper bound on `α` in Example 3.1 -/

section Sharpness

private lemma sectionalCurvature_nonpos_real (x : ℝ)
    (u w : TangentSpace 𝓘(ℝ, ℝ) x) (hli : LinearIndependent ℝ ![u, w]) :
    (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ)) x u w ≤ 0 := by
  have hcard : Fintype.card (Fin 2) ≤ Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) x) :=
    hli.fintype_card_le_finrank
  have hrank : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) x) = 1 := Module.finrank_self ℝ
  simp [hrank] at hcard

private lemma riemannianLog_real_univ (p q : ℝ) :
    riemannianLog 𝓘(ℝ, ℝ) ℝ p univ q = (NormedSpace.fromTangentSpace p).symm (q - p) := by
  have hN :=
    (isNormalDomain_univ_of_cartanHadamard (I := 𝓘(ℝ, ℝ)) sectionalCurvature_nonpos_real p).1
  have hexp : riemannianExp 𝓘(ℝ, ℝ) ℝ p ((NormedSpace.fromTangentSpace p).symm (q - p)) = q := by
    rw [riemannianExp_model_space, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  simpa only [hexp] using hN.riemannianLog_riemannianExp
    (mem_univ ((NormedSpace.fromTangentSpace p).symm (q - p)))

/-- **Sharpness for Example 3.1.** If `α` is allowed to take large values (such as `α ≡ 4`) on
`B(x₀, r₁) × B(x₀, r₁)` in `ℝ`, the geodesic segment `γ_{E(x), E(y)}` exits `B(x₀, r₁) ∪ B(y₀, r₂)`
even when `0 < r₁, r₂ < (1 / 2) * dist x₀ y₀`. -/
theorem not_isGeodesicAlphaEInvexSet_union_ball_large_alpha :
    ¬ IsGeodesicAlphaEInvexSet 𝓘(ℝ, ℝ) (disjointBallsEta 𝓘(ℝ, ℝ) ℝ (0 : ℝ) 10 2 2)
      (fun _ _ ↦ 4) (radialBallContract 𝓘(ℝ, ℝ) ℝ (0 : ℝ) 2)
      (Metric.ball (0 : ℝ) 2 ∪ Metric.ball (10 : ℝ) 2) := by
  intro hinv
  rw [isGeodesicAlphaEInvexSet_iff_riemannianExp] at hinv
  have hx1 : (1 : ℝ) ∈ Metric.ball (0 : ℝ) 2 := by
    rw [Metric.mem_ball, Real.dist_eq]; norm_num
  have hy1 : (-1 : ℝ) ∈ Metric.ball (0 : ℝ) 2 := by
    rw [Metric.mem_ball, Real.dist_eq]; norm_num
  have h1 := hinv.2.2 1 (Or.inl hx1) (-1) (Or.inl hy1) 1 ⟨zero_le_one, le_rfl⟩
  have hEx : radialBallContract 𝓘(ℝ, ℝ) ℝ (0 : ℝ) 2 1 = 1 := by
    rw [radialBallContract_def]
    dsimp only
    rw [norm_riemannianLog_univ_eq_dist_of_cartanHadamard sectionalCurvature_nonpos_real 0 1,
      Real.dist_eq]
    norm_num [riemannianExp_riemannianLog_univ_of_cartanHadamard sectionalCurvature_nonpos_real]
  have hEy : radialBallContract 𝓘(ℝ, ℝ) ℝ (0 : ℝ) 2 (-1) = -1 := by
    rw [radialBallContract_def]
    dsimp only
    rw [norm_riemannianLog_univ_eq_dist_of_cartanHadamard sectionalCurvature_nonpos_real 0 (-1),
      Real.dist_eq]
    norm_num [riemannianExp_riemannianLog_univ_of_cartanHadamard sectionalCurvature_nonpos_real]
  rw [hEx, hEy, disjointBallsEta_of_mem_left hx1 hy1, riemannianLog_real_univ,
    riemannianExp_model_space, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply] at h1
  simp only [mem_union, Metric.mem_ball, Real.dist_eq, smul_eq_mul] at h1
  norm_num at h1

end Sharpness

end Papers.arxiv_1905_08182
