module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Alexey Glazyrin, Ryan
   Matzke, Josiah Park, Oleksandr Vlasiuk, "Energy on spheres and discreteness of minimizing
   measures", arXiv:1908.10354 (v1), https://arxiv.org/abs/1908.10354, DOI:
   https://doi.org/10.1016/j.jfa.2021.108995. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Intrinsic Spherical Laplace–Beltrami Operator and Height-Power Formula

Wraps the intrinsic Riemannian Laplace–Beltrami operator `TauCeti.Manifold.laplaceBeltrami` on the
unit round sphere `S^{d-1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`d ≥ 2`), proves
locality, scalar linearity, and local constant annihilation, and derives the exact height-power
identity `Δ_{S^{d-1}} (w ↦ ⟪w, y⟫_ℝ ^ q) x = q (q - 1) ⟪x, y⟫_ℝ ^ (q - 2) -
q (q + d - 2) ⟪x, y⟫_ℝ ^ q` on the open hemisphere `0 < ⟪x, y⟫_ℝ`, together with witnesses on
`S¹` and `S²`.

## Main declarations

* `Papers.arxiv_1908_10354.sphereLaplaceBeltrami`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_def`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_const`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_zero`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_congr_of_eventuallyEq`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_const_mul`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_eq_zero_of_constOn`.
* `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_inner_rpow`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_inner_rpow_dim_two_one`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_inner_rpow_dim_three_two`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_inner_rpow_ne_printed_eq419`.

## Source correspondence

* `arXiv:1908.10354v1` (Section 4, proof of Proposition 4.3):
  * Eqs. `(4.11)`–`(4.12)`:
    `Papers.arxiv_1908_10354.sphereLaplaceBeltrami`,
    `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_inner_rpow`.

## Formalization notes

In `arXiv:1908.10354v1` equation `(4.12)`, the coefficient of `⟪x, y⟫ ^ p` in
`Δ_{S^{d-1}}(⟪x, y⟫ ^ p)` is printed as `-p (p + d - 1)` rather than the exact spherical
Laplace–Beltrami coefficient `-p (p + d - 2)` on `S^{d-1} ⊂ ℝ^d`. We formalize the exact
identity with `-q (q + d - 2)`. See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Bundle Filter Metric Module Set Topology
open scoped ContDiff InnerProductSpace Laplacian Manifold RealInnerProductSpace

namespace Papers.arxiv_1908_10354

/-! ### Section 1: Intrinsic spherical Laplace–Beltrami wrapper and locality -/

section SphereLaplaceBeltrami

private lemma finrank_euclideanSpace_sub_one_add_one {d : ℕ} (hd : 2 ≤ d) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]; omega⟩

private lemma rpow_sub_two_mul_sq {t q : ℝ} (ht : 0 < t) : t ^ (q - 2) * t ^ 2 = t ^ q := by
  rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
  simp

private lemma traceL_smulRight_innerSL {d : ℕ} (c : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    TauCeti.traceL ((c • innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
      (innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))) = c := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  rw [TauCeti.traceL_apply]
  have hsum : ∑ i, ((c • innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
        (innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))) (b i) (b i) =
      c * ∑ i, ⟪(y : EuclideanSpace ℝ (Fin d)), b i⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hsum, b.sum_sq_inner_left (y : EuclideanSpace ℝ (Fin d)), norm_eq_of_mem_sphere y,
    one_pow, mul_one]

/-- The intrinsic Riemannian Laplace–Beltrami operator `TauCeti.Manifold.laplaceBeltrami` on the
unit round sphere `S^{d-1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`d ≥ 2`), equipped
with `TauCeti.sphereRoundMetric`. -/
noncomputable def sphereLaplaceBeltrami (d : ℕ) (hd : 2 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    finrank_euclideanSpace_sub_one_add_one hd
  TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) u x

/-- Definitional unfolding of `sphereLaplaceBeltrami` into `TauCeti.Manifold.laplaceBeltrami`
with model `𝓡 (d - 1)`. -/
theorem sphereLaplaceBeltrami_def (d : ℕ) (hd : 2 ≤ d)
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1)]
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLaplaceBeltrami d hd u x = TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) u x := by
  rw [sphereLaplaceBeltrami]

/-- The spherical Laplace–Beltrami operator vanishes on constant functions. -/
@[simp]
theorem sphereLaplaceBeltrami_const (d : ℕ) (hd : 2 ≤ d) (c : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLaplaceBeltrami d hd (fun _ ↦ c) x = 0 := by
  have := finrank_euclideanSpace_sub_one_add_one hd
  rw [sphereLaplaceBeltrami_def]; exact TauCeti.Manifold.laplaceBeltrami_const (𝓡 (d - 1)) c x

/-- The spherical Laplace–Beltrami operator vanishes on the zero function. -/
@[simp, grind =]
theorem sphereLaplaceBeltrami_zero (d : ℕ) (hd : 2 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereLaplaceBeltrami d hd 0 x = 0 :=
  sphereLaplaceBeltrami_const d hd 0 x

private lemma mdifferentiableAt_mgradient_sphere {d : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1)]
    {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ContMDiffAt (𝓡 (d - 1)) 𝓘(ℝ) 2 u x) :
    MDifferentiableAt (𝓡 (d - 1)) (𝓡 (d - 1)).tangent
      (fun y ↦ (⟨y, TauCeti.Manifold.mgradient (𝓡 (d - 1)) u y⟩ :
        TangentBundle (𝓡 (d - 1)) (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) x := by
  have : IsManifold (𝓡 (d - 1)) ((1 : ℕ∞ω) + 1) (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa only [one_add_one_eq_two] using
      (inferInstance : IsManifold (𝓡 (d - 1)) 2 (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
  exact (TauCeti.Manifold.contMDiffAt_mgradient (n := 1)
    (by simpa only [one_add_one_eq_two] using hu)).mdifferentiableAt (by simp)

/-- Locality of the spherical Laplace–Beltrami operator: if `u` is `C²` at `x` and agrees with `v`
on a neighborhood of `x`, then `sphereLaplaceBeltrami d hd u x = sphereLaplaceBeltrami d hd v x`. -/
theorem sphereLaplaceBeltrami_congr_of_eventuallyEq {d : ℕ} (hd : 2 ≤ d)
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1)]
    {u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ContMDiffAt (𝓡 (d - 1)) 𝓘(ℝ) 2 u x) (huv : u =ᶠ[𝓝 x] v) :
    sphereLaplaceBeltrami d hd u x = sphereLaplaceBeltrami d hd v x := by
  have hgu := mdifferentiableAt_mgradient_sphere hu
  have hgv := mdifferentiableAt_mgradient_sphere (hu.congr_of_eventuallyEq huv.symm)
  have hgrad_eq : ∀ᶠ y in 𝓝 x,
      TauCeti.Manifold.mgradient (𝓡 (d - 1)) u y = TauCeti.Manifold.mgradient (𝓡 (d - 1)) v y := by
    filter_upwards [huv.eventuallyEq_nhds] with y hy
    rw [TauCeti.Manifold.mgradient_def, TauCeti.Manifold.mgradient_def, hy.mvfderiv_eq]
  have hcov :=
    (CovariantDerivative.leviCivitaConnection (𝓡 (d - 1))
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hgu hgv Filter.univ_mem hgrad_eq
  rw [sphereLaplaceBeltrami_def, sphereLaplaceBeltrami_def,
    TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.laplaceBeltrami_def,
    TauCeti.Manifold.divergence_def, TauCeti.Manifold.divergence_def, hcov]

/-- Local scalar linearity of `sphereLaplaceBeltrami` at a `C²` point. -/
theorem sphereLaplaceBeltrami_const_mul {d : ℕ} (hd : 2 ≤ d)
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1)] (c : ℝ)
    {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ContMDiffAt (𝓡 (d - 1)) 𝓘(ℝ) 2 u x) :
    sphereLaplaceBeltrami d hd (fun w ↦ c * u w) x = c * sphereLaplaceBeltrami d hd u x := by
  rw [sphereLaplaceBeltrami_def, sphereLaplaceBeltrami_def,
    TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.laplaceBeltrami_def,
    show (fun w ↦ c * u w) = c • u from rfl, TauCeti.Manifold.mgradient_smul]
  exact TauCeti.Manifold.divergence_smul (𝓡 (d - 1)) c _ x (mdifferentiableAt_mgradient_sphere hu)

/-- Local annihilation of constants: if `u` is constant on an open neighborhood `U` of `x`, then
`sphereLaplaceBeltrami d hd u x = 0`, with no global regularity assumption on `u`. -/
theorem sphereLaplaceBeltrami_eq_zero_of_constOn {d : ℕ} (hd : 2 ≤ d)
    {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {c : ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hc : ∀ w ∈ U, u w = c) :
    sphereLaplaceBeltrami d hd u x = 0 := by
  have := finrank_euclideanSpace_sub_one_add_one hd
  have heq : (fun _ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ c) =ᶠ[𝓝 x] u :=
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hc).symm
  rw [← sphereLaplaceBeltrami_congr_of_eventuallyEq hd contMDiffAt_const heq,
    sphereLaplaceBeltrami_const]

end SphereLaplaceBeltrami

/-! ### Section 2: Height-power spherical Laplacian and concrete witnesses -/

section HeightPowerLaplacian

private lemma hasFDerivAt_inner_rpow {d : ℕ} (q : ℝ)
    {w y : EuclideanSpace ℝ (Fin d)} (hwy : 0 < ⟪w, y⟫_ℝ) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫_ℝ ^ q)
      ((q * ⟪w, y⟫_ℝ ^ (q - 1)) • innerSL ℝ y) w := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫_ℝ ^ q) =
      (fun t : ℝ ↦ t ^ q) ∘ innerSL ℝ y := funext fun v ↦ by simp [real_inner_comm]
  have hyw : 0 < ⟪y, w⟫_ℝ := by rwa [real_inner_comm]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * ⟪y, w⟫_ℝ ^ (q - 1)) (innerSL ℝ y w) := by
    simpa [innerSL_apply_apply] using Real.hasDerivAt_rpow_const (p := q) (Or.inl hyw.ne')
  rw [heq]
  simpa [real_inner_comm] using hd.comp_hasFDerivAt w (innerSL ℝ y).hasFDerivAt

private lemma hasFDerivAt_fderiv_inner_rpow {d : ℕ} (q : ℝ)
    {w y : EuclideanSpace ℝ (Fin d)} (hwy : 0 < ⟪w, y⟫_ℝ) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (q * ⟪v, y⟫_ℝ ^ (q - 1)) • innerSL ℝ y)
      (((q * (q - 1) * ⟪w, y⟫_ℝ ^ (q - 2)) • innerSL ℝ y).smulRight (innerSL ℝ y)) w := by
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ q * ⟪v, y⟫_ℝ ^ (q - 1))
      ((q * (q - 1) * ⟪w, y⟫_ℝ ^ (q - 2)) • innerSL ℝ y) w := by
    convert (hasFDerivAt_inner_rpow (q - 1) hwy).const_mul q using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, show q - 1 - 1 = q - 2 by ring]
    ring
  exact h1.smul_const (innerSL ℝ y)

private lemma contDiffAt_inner_rpow {d : ℕ} (q : ℝ)
    {w y : EuclideanSpace ℝ (Fin d)} (hwy : 0 < ⟪w, y⟫_ℝ) :
    ContDiffAt ℝ 2 (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫_ℝ ^ q) w := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫_ℝ) = innerSL ℝ y :=
    funext fun v ↦ (real_inner_comm v y).symm
  exact (heq ▸ (innerSL ℝ y).contDiff.contDiffAt).rpow_const_of_ne hwy.ne'

/-- **Height-power spherical Laplace–Beltrami formula.** On the unit round sphere `S^{d-1} ⊂ ℝ^d`
(`d ≥ 2`), for any real exponent `q` and points `x, y ∈ S^{d-1}` with `⟪x, y⟫_ℝ > 0`,
`Δ_{S^{d-1}} (w ↦ ⟪w, y⟫_ℝ ^ q) x = q (q - 1) ⟪x, y⟫_ℝ ^ (q - 2) - q (q + d - 2) ⟪x, y⟫_ℝ ^ q`. -/
theorem sphereLaplaceBeltrami_inner_rpow {d : ℕ} (hd : 2 ≤ d) (q : ℝ)
    {x y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hxy : 0 < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) :
    sphereLaplaceBeltrami d hd
        (fun w ↦ ⟪(w : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q) x =
      q * (q - 1) * ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2) -
        q * (q + (d : ℝ) - 2) *
          ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q := by
  have := finrank_euclideanSpace_sub_one_add_one hd
  let E := EuclideanSpace ℝ (Fin d)
  let F : E → ℝ := fun w ↦ ⟪w, (y : E)⟫_ℝ ^ q
  have hDF_ev : fderiv ℝ F =ᶠ[𝓝 (x : E)]
      fun w ↦ (q * ⟪w, (y : E)⟫_ℝ ^ (q - 1)) • innerSL ℝ (y : E) := by
    have hopen : IsOpen {w : E | 0 < ⟪w, (y : E)⟫_ℝ} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    filter_upwards [hopen.mem_nhds hxy] with w hw using (hasFDerivAt_inner_rpow q hw).fderiv
  have hD2F_x : fderiv ℝ (fderiv ℝ F) (x : E) =
      ((q * (q - 1) * ⟪(x : E), (y : E)⟫_ℝ ^ (q - 2)) • innerSL ℝ (y : E)).smulRight
        (innerSL ℝ (y : E)) := by
    rw [hDF_ev.fderiv_eq]; exact (hasFDerivAt_fderiv_inner_rpow q hxy).fderiv
  have hrad1 : fderiv ℝ F (x : E) (x : E) = q * ⟪(x : E), (y : E)⟫_ℝ ^ q := by
    rw [(hasFDerivAt_inner_rpow q hxy).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm (x : E) (y : E)]
    rw [mul_assoc, ← Real.rpow_add_one hxy.ne', sub_add_cancel]
  have hrad2 : fderiv ℝ (fderiv ℝ F) (x : E) (x : E) (x : E) =
      q * (q - 1) * ⟪(x : E), (y : E)⟫_ℝ ^ q := by
    rw [hD2F_x]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm (x : E) (y : E)]
    rw [show q * (q - 1) * ⟪(x : E), (y : E)⟫_ℝ ^ (q - 2) * ⟪(x : E), (y : E)⟫_ℝ *
          ⟪(x : E), (y : E)⟫_ℝ =
        q * (q - 1) * (⟪(x : E), (y : E)⟫_ℝ ^ (q - 2) * ⟪(x : E), (y : E)⟫_ℝ ^ 2) by ring,
      rpow_sub_two_mul_sq hxy]
  have hΔF : Δ F (x : E) = q * (q - 1) * ⟪(x : E), (y : E)⟫_ℝ ^ (q - 2) := by
    rw [TauCeti.laplacian_eq_traceL, hD2F_x]; exact traceL_smulRight_innerSL _ y
  rw [sphereLaplaceBeltrami_def]
  change TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) (F ∘ Subtype.val) x = _
  rw [TauCeti.laplaceBeltrami_comp_coe_sphere (n := d - 1) (F := F) (p := x)
      (contDiffAt_inner_rpow q hxy), hΔF, hrad2, hrad1,
    Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- Concrete `S¹ ⊂ ℝ²` witness (`d = 2, q = 1`): `Δ_{S¹}(⟪·, y⟫_ℝ ^ 1)(x) = -⟪x, y⟫_ℝ` whenever
`⟪x, y⟫_ℝ > 0`. -/
theorem sphereLaplaceBeltrami_inner_rpow_dim_two_one
    {x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hxy : 0 < ⟪(x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ) :
    sphereLaplaceBeltrami 2 le_rfl
        (fun w ↦ ⟪(w : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ ^ (1 : ℝ)) x =
      -⟪(x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
  rw [sphereLaplaceBeltrami_inner_rpow le_rfl 1 hxy]
  simp

/-- Concrete `S² ⊂ ℝ³` witness (`d = 3, q = 2`): `Δ_{S²}(⟪·, y⟫_ℝ ^ 2)(x) = 2 - 6 ⟪x, y⟫_ℝ ^ 2`
whenever `⟪x, y⟫_ℝ > 0`. -/
theorem sphereLaplaceBeltrami_inner_rpow_dim_three_two
    {x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hxy : 0 < ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :
    sphereLaplaceBeltrami 3 (Nat.le_succ 2)
        (fun w ↦ ⟪(w : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ (2 : ℝ)) x =
      2 - 6 * ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2 := by
  rw [sphereLaplaceBeltrami_inner_rpow (Nat.le_succ 2) 2 hxy, sub_self, Real.rpow_zero,
    show ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ (2 : ℝ) =
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2 by
        exact_mod_cast Real.rpow_natCast _ 2]
  norm_num

/-- **Counterexample to the shifted coefficient `-p(p + d - 1)`**: on `S¹ ⊂ ℝ²` (`d = 2`) with
`p = 1` at `x = y = e₀`, the spherical Laplace–Beltrami value is `-1`, whereas the shifted formula
`p(p - 1)⟪x, y⟫^{p - 2} - p(p + d - 1)⟪x, y⟫^p` evaluates to `-2`. -/
theorem sphereLaplaceBeltrami_inner_rpow_ne_printed_eq419 :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 2) 1, by simp⟩
    let p : ℝ := 1
    let d : ℝ := 2
    sphereLaplaceBeltrami 2 le_rfl
        (fun w ↦ ⟪(w : EuclideanSpace ℝ (Fin 2)), (e₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ ^ p) e₀ ≠
      p * (p - 1) * ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), (e₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ ^ (p - 2) -
        p * (p + d - 1) *
          ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), (e₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ ^ p := by
  intro e₀ p d
  have h1 : ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), (e₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]
  rw [sphereLaplaceBeltrami_inner_rpow_dim_two_one (by rw [h1]; exact zero_lt_one), h1]
  norm_num [p, d]

end HeightPowerLaplacian

end Papers.arxiv_1908_10354

end
