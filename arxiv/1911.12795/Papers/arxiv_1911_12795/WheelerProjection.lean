module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.RosenauBounds

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Wheeler Elliptic Projection and Optimal Energy-Norm Error Estimate

This module defines the homogeneous clamped boundary-condition predicate `IsClamped`
(Eq. (1.3)), constructs the Wheeler elliptic projection `wheelerProj` (Eq. (3.8)) on
`BrokenHsPolySpace hx s k`, and proves the optimal energy-norm projection error estimate
`exists_wheeler_energy_error_le` (Lemma 3.1, first estimate) of Danumjaya and Balaje
(`arXiv:1911.12795v1`, Section 3.2, lines 442–525).

## Main declarations

* `IsClamped`, `isClamped_iff`, `IsClamped.zero`, `IsClamped.add`, `IsClamped.sub`, `IsClamped.smul`
* `existsUnique_wheelerProj`, `wheelerProjBroken`, `wheelerProj`, `wheelerProj_def`,
  `wheelerProjBroken_galerkin_orthogonality`, `wheelerProj_galerkin_orthogonality`,
  `wheelerProj_unique`
* `broken_three_term_pairing_sq_le`, `exists_wheeler_energy_error_le`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Eq. (1.3) (lines 80–83): `IsClamped`.
  - Eq. (3.8) (lines 444–447): `existsUnique_wheelerProj`, `wheelerProjBroken`,
    `wheelerProj`, `wheelerProj_galerkin_orthogonality`, `wheelerProj_unique`.
  - Lemma 3.1, Eq. (3.10)–Eq. (3.13) (lines 453–525):
    `broken_three_term_pairing_sq_le`, `exists_wheeler_energy_error_le`.

-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Clamped Boundary Conditions (Eq. (1.3)) -/

/-- Homogeneous clamped Dirichlet and Neumann endpoint conditions Eq. (1.3) for
`u ∈ IntervalHs a b s`: `u(a) = u(b) = u'(a) = u'(b) = 0`. -/
def IsClamped {a b : ℝ} (hab : a < b) {s : ℝ} (u : IntervalHs a b s) : Prop :=
  intervalHsTrace hab 0 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
  intervalHsTrace hab 0 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 ∧
  intervalHsTrace hab 1 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
  intervalHsTrace hab 1 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0

/-- Characterization of `IsClamped`. -/
@[simp] theorem isClamped_iff {a b : ℝ} (hab : a < b) {s : ℝ} (u : IntervalHs a b s) :
    IsClamped hab u ↔
      intervalHsTrace hab 0 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      intervalHsTrace hab 0 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 ∧
      intervalHsTrace hab 1 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      intervalHsTrace hab 1 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 :=
  Iff.rfl

/-- Left Dirichlet boundary condition `u(a) = 0`. -/
theorem IsClamped.val_left {a b : ℝ} {hab : a < b} {s : ℝ} {u : IntervalHs a b s}
    (hu : IsClamped hab u) :
    intervalHsTrace hab 0 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 :=
  hu.1

/-- Right Dirichlet boundary condition `u(b) = 0`. -/
theorem IsClamped.val_right {a b : ℝ} {hab : a < b} {s : ℝ} {u : IntervalHs a b s}
    (hu : IsClamped hab u) :
    intervalHsTrace hab 0 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 :=
  hu.2.1

/-- Left Neumann boundary condition `u'(a) = 0`. -/
theorem IsClamped.deriv_left {a b : ℝ} {hab : a < b} {s : ℝ} {u : IntervalHs a b s}
    (hu : IsClamped hab u) :
    intervalHsTrace hab 1 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 :=
  hu.2.2.1

/-- Right Neumann boundary condition `u'(b) = 0`. -/
theorem IsClamped.deriv_right {a b : ℝ} {hab : a < b} {s : ℝ} {u : IntervalHs a b s}
    (hu : IsClamped hab u) :
    intervalHsTrace hab 1 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 :=
  hu.2.2.2

/-- The zero function satisfies `IsClamped`. -/
theorem IsClamped.zero {a b : ℝ} (hab : a < b) (s : ℝ) :
    IsClamped hab (0 : IntervalHs a b s) := by
  simp [isClamped_iff]

/-- Sum of two clamped functions is clamped. -/
theorem IsClamped.add {a b : ℝ} {hab : a < b} {s : ℝ} {u v : IntervalHs a b s}
    (hu : IsClamped hab u) (hv : IsClamped hab v) :
    IsClamped hab (u + v) := by
  simp only [isClamped_iff, map_add, ContinuousMap.add_apply]
  refine ⟨by rw [hu.1, hv.1, add_zero], by rw [hu.2.1, hv.2.1, add_zero],
    by rw [hu.2.2.1, hv.2.2.1, add_zero], by rw [hu.2.2.2, hv.2.2.2, add_zero]⟩

/-- Difference of two clamped functions is clamped. -/
theorem IsClamped.sub {a b : ℝ} {hab : a < b} {s : ℝ} {u v : IntervalHs a b s}
    (hu : IsClamped hab u) (hv : IsClamped hab v) :
    IsClamped hab (u - v) := by
  simp only [isClamped_iff, map_sub, ContinuousMap.sub_apply]
  refine ⟨by rw [hu.1, hv.1, sub_zero], by rw [hu.2.1, hv.2.1, sub_zero],
    by rw [hu.2.2.1, hv.2.2.1, sub_zero], by rw [hu.2.2.2, hv.2.2.2, sub_zero]⟩

/-- Scalar multiple of a clamped function is clamped. -/
theorem IsClamped.smul {a b : ℝ} {hab : a < b} {s : ℝ} (c : ℝ) {u : IntervalHs a b s}
    (hu : IsClamped hab u) :
    IsClamped hab (c • u) := by
  simp only [isClamped_iff, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  refine ⟨by rw [hu.1, mul_zero], by rw [hu.2.1, mul_zero],
    by rw [hu.2.2.1, mul_zero], by rw [hu.2.2.2, mul_zero]⟩

/-! ### 2. Wheeler Elliptic Projection (`Eq:10`) -/

/-- **Existence and uniqueness of the Wheeler elliptic projection** (`Eq:10`): whenever
`rosenauBilinear hx β σ₀ σ₁` is coercive on `BrokenHsPolySpace hx s k` (`σ₀, σ₁ > 0`, `7/2 < s`),
every `w ∈ BrokenHs hx s` admits a unique projection `W ∈ BrokenHsPolySpace hx s k` such that
`rosenauBilinear hx β σ₀ σ₁ (w - W.1) χ.1 = 0` for all `χ ∈ BrokenHsPolySpace hx s k`. -/
theorem existsUnique_wheelerProj {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ}
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    (w : BrokenHs hx s) :
    ∃! W : BrokenHsPolySpace hx s k,
      ∀ χ : BrokenHsPolySpace hx s k,
        rosenauBilinear hx β σ₀ σ₁ (w - W.1) χ.1 = 0 := by
  let A : BrokenHsPolySpace hx s k →ₗ[ℝ] Module.Dual ℝ (BrokenHsPolySpace hx s k) :=
    { toFun := fun P ↦
        { toFun := fun Q ↦ rosenauBilinear hx β σ₀ σ₁ P.1 Q.1
          map_add' := fun Q₁ Q₂ ↦ by rw [AddMemClass.coe_add, map_add]
          map_smul' := fun c Q ↦ by rw [SetLike.val_smul, map_smul, RingHom.id_apply] }
      map_add' := fun P₁ P₂ ↦ LinearMap.ext fun Q ↦ by
        change rosenauBilinear hx β σ₀ σ₁ (P₁ + P₂).1 Q.1 =
          rosenauBilinear hx β σ₀ σ₁ P₁.1 Q.1 + rosenauBilinear hx β σ₀ σ₁ P₂.1 Q.1
        rw [AddMemClass.coe_add, map_add, LinearMap.add_apply]
      map_smul' := fun c P ↦ LinearMap.ext fun Q ↦ by
        change rosenauBilinear hx β σ₀ σ₁ (c • P).1 Q.1 =
          c • rosenauBilinear hx β σ₀ σ₁ P.1 Q.1
        rw [SetLike.val_smul, map_smul, LinearMap.smul_apply] }
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have hdiag : rosenauBilinear hx β σ₀ σ₁ P.1 P.1 = 0 := LinearMap.congr_fun hP P
    have hle := hcoerc P
    rw [hdiag] at hle
    have hnn := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le P.1
    have hz : rosenauEnergyNormSq hx β σ₀ σ₁ P.1 = 0 := by linarith
    exact eq_zero_of_rosenauEnergyNormSq_eq_zero hx β hσ₀ hσ₁ hs P hz
  have hfinrank : Module.finrank ℝ (BrokenHsPolySpace hx s k) =
      Module.finrank ℝ (Module.Dual ℝ (BrokenHsPolySpace hx s k)) :=
    (Subspace.dual_finrank_eq).symm
  have hbij : Function.Bijective A :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
  let F : Module.Dual ℝ (BrokenHsPolySpace hx s k) :=
    { toFun := fun Q ↦ rosenauBilinear hx β σ₀ σ₁ w Q.1
      map_add' := fun Q₁ Q₂ ↦ by rw [AddMemClass.coe_add, map_add]
      map_smul' := fun c Q ↦ by rw [SetLike.val_smul, map_smul, RingHom.id_apply] }
  obtain ⟨P, hP⟩ := hbij.2 F
  refine ⟨P, fun χ ↦ ?_, fun W' hW' ↦ ?_⟩
  · rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact (LinearMap.congr_fun hP χ).symm
  · refine hinj (LinearMap.ext fun Q ↦ ?_)
    have h1 := hW' Q
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    exact h1.symm.trans (LinearMap.congr_fun hP Q).symm

/-- Linear Wheeler elliptic projection `BrokenHs hx s →ₗ[ℝ] BrokenHsPolySpace hx s k` associated
with a coercive `rosenauBilinear hx β σ₀ σ₁`. -/
def wheelerProjBroken {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) (k : ℕ)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1) :
    BrokenHs hx s →ₗ[ℝ] BrokenHsPolySpace hx s k where
  toFun w := (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc w).choose
  map_add' w₁ w₂ := by
    set W₁ := (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc w₁).choose
    set W₂ := (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc w₂).choose
    have h1 := (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc w₁).choose_spec.1
    have h2 := (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc w₂).choose_spec.1
    have h12 := (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc (w₁ + w₂)).choose_spec.1
    refine (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc (w₁ + w₂)).unique h12 fun χ ↦ ?_
    have hsp : w₁ + w₂ - (W₁ + W₂).1 = (w₁ - W₁.1) + (w₂ - W₂.1) := by
      change w₁ + w₂ - (W₁.1 + W₂.1) = _; abel
    rw [hsp, map_add, LinearMap.add_apply, h1 χ, h2 χ, add_zero]
  map_smul' c w := by
    rw [RingHom.id_apply]
    set W := (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc w).choose
    have h1 := (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc w).choose_spec.1
    have hc := (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc (c • w)).choose_spec.1
    refine (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc (c • w)).unique hc fun χ ↦ ?_
    have hsp : c • w - (c • W).1 = c • (w - W.1) := by
      change c • w - c • W.1 = _; rw [smul_sub]
    rw [hsp, map_smul, LinearMap.smul_apply, h1 χ, smul_zero]

/-- Galerkin orthogonality of `wheelerProjBroken`:
`B(w - wheelerProjBroken w, χ) = 0` for all `χ ∈ BrokenHsPolySpace hx s k`. -/
theorem wheelerProjBroken_galerkin_orthogonality {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) (k : ℕ)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    (w : BrokenHs hx s) (χ : BrokenHsPolySpace hx s k) :
    rosenauBilinear hx β σ₀ σ₁
      (w - (wheelerProjBroken hx β hσ₀ hσ₁ hs k hcoerc w).1) χ.1 = 0 :=
  (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc w).choose_spec.1 χ

/-- Linear Wheeler elliptic projection `IntervalHs a b s →ₗ[ℝ] BrokenHsPolySpace hx s k` (`Eq:10`),
obtained by composing `wheelerProjBroken` with the global-to-broken restriction
`brokenHsOfGlobal hx s`. -/
def wheelerProj {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) (k : ℕ)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1) :
    IntervalHs a b s →ₗ[ℝ] BrokenHsPolySpace hx s k :=
  (wheelerProjBroken hx β hσ₀ hσ₁ hs k hcoerc).comp (brokenHsOfGlobal hx s)

/-- Definitional expansion of `wheelerProj`. -/
theorem wheelerProj_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) (k : ℕ)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    (u : IntervalHs a b s) :
    wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u =
      wheelerProjBroken hx β hσ₀ hσ₁ hs k hcoerc (brokenHsOfGlobal hx s u) := by
  rw [wheelerProj, LinearMap.comp_apply]

/-- Galerkin orthogonality (`Eq:10`) of `wheelerProj`:
`B(u - wheelerProj u, χ) = 0` for all `χ ∈ BrokenHsPolySpace hx s k`. -/
theorem wheelerProj_galerkin_orthogonality {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) (k : ℕ)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    (u : IntervalHs a b s) (χ : BrokenHsPolySpace hx s k) :
    rosenauBilinear hx β σ₀ σ₁
      (brokenHsOfGlobal hx s u - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u).1) χ.1 = 0 := by
  rw [wheelerProj_def]
  exact wheelerProjBroken_galerkin_orthogonality hx β hσ₀ hσ₁ hs k hcoerc _ χ

/-- Uniqueness of the Wheeler projection: any `W ∈ BrokenHsPolySpace hx s k` satisfying `Eq:10`
coincides with `wheelerProj`. -/
theorem wheelerProj_unique {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) (k : ℕ)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    (u : IntervalHs a b s) (W : BrokenHsPolySpace hx s k)
    (hW : ∀ χ : BrokenHsPolySpace hx s k,
      rosenauBilinear hx β σ₀ σ₁ (brokenHsOfGlobal hx s u - W.1) χ.1 = 0) :
    W = wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u := by
  rw [wheelerProj_def]
  exact (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc (brokenHsOfGlobal hx s u)).unique
    hW (existsUnique_wheelerProj hx β hσ₀ hσ₁ hs hcoerc (brokenHsOfGlobal hx s u)).choose_spec.1

/-! ### 3. Three-Term Pairing Bound and Energy-Norm Projection Estimate (Lemma 3.1) -/

private lemma cs_weighted_sum_sq {M : ℕ} (f g w : Fin M → ℝ) (hw : ∀ n, 0 < w n) :
    (∑ n : Fin M, f n * g n) ^ 2 ≤
      (∑ n : Fin M, (w n)⁻¹ * (f n) ^ 2) * (∑ n : Fin M, w n * (g n) ^ 2) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun n ↦ Real.sqrt (w n)⁻¹ * f n) (fun n ↦ Real.sqrt (w n) * g n)
  have hterm : ∀ n, (Real.sqrt (w n)⁻¹ * f n) * (Real.sqrt (w n) * g n) = f n * g n := fun n ↦ by
    have hpos := hw n
    rw [show (Real.sqrt (w n)⁻¹ * f n) * (Real.sqrt (w n) * g n) =
        (Real.sqrt (w n)⁻¹ * Real.sqrt (w n)) * (f n * g n) by ring,
      ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', Real.sqrt_one, one_mul]
  have hsq1 : ∀ n, (Real.sqrt (w n)⁻¹ * f n) ^ 2 = (w n)⁻¹ * (f n) ^ 2 := fun n ↦ by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hw n).le)]
  have hsq2 : ∀ n, (Real.sqrt (w n) * g n) ^ 2 = w n * (g n) ^ 2 := fun n ↦ by
    rw [mul_pow, Real.sq_sqrt (hw n).le]
  simp_rw [hterm, hsq1, hsq2] at h1
  exact h1

private lemma meshSize_rpow_le_mul_nodeLengthScale_cubed {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {γ β : ℝ}
    (hγ : IsQuasiUniform hx γ) (hβ : 3 ≤ β) (n : Fin (N + 1)) :
    (meshSize hx) ^ β ≤ γ ^ 3 * (max (b - a) 1) ^ (β - 3) * (nodeLengthScale hx n) ^ 3 := by
  have hh := meshSize_pos hx
  have hhn := nodeLengthScale_pos hx n
  have hγ_pos := hγ.pos
  have hscale : meshSize hx ≤ γ * nodeLengthScale hx n := hγ.meshSize_le_mul_nodeLengthScale n
  have hpow3 : (meshSize hx) ^ (3 : ℕ) ≤ γ ^ 3 * (nodeLengthScale hx n) ^ 3 := by
    have h := pow_le_pow_left₀ hh.le hscale 3
    rwa [mul_pow] at h
  have hmax : meshSize hx ≤ max (b - a) 1 := (meshSize_le_sub hx).trans (le_max_left _ _)
  have hrpow : (meshSize hx) ^ (β - 3) ≤ (max (b - a) 1) ^ (β - 3) :=
    Real.rpow_le_rpow hh.le hmax (by linarith)
  have hsplit : (meshSize hx) ^ β = (meshSize hx) ^ (3 : ℕ) * (meshSize hx) ^ (β - 3) := by
    rw [← Real.rpow_natCast (meshSize hx) 3, ← Real.rpow_add hh]; congr 1; norm_num
  rw [hsplit]
  calc (meshSize hx) ^ (3 : ℕ) * (meshSize hx) ^ (β - 3)
      ≤ (γ ^ 3 * (nodeLengthScale hx n) ^ 3) * (max (b - a) 1) ^ (β - 3) :=
        mul_le_mul hpow3 hrpow (Real.rpow_nonneg hh.le _) (by positivity)
    _ = γ ^ 3 * (max (b - a) 1) ^ (β - 3) * (nodeLengthScale hx n) ^ 3 := by ring

/-- Cauchy--Schwarz bound on the mixed-order three-term interface/volume pairing
`(∑ ∫ ρ'' v'') + (∑ {ρ'''}[v]) - (∑ {ρ''}[v'])` for arbitrary `ρ ∈ BrokenHs hx s₁` with zero
value/slope jumps and `v ∈ BrokenHs hx s₂` on a `γ`-quasi-uniform mesh (`3 ≤ β`). -/
theorem broken_three_term_pairing_sq_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {γ β σ₀ σ₁ : ℝ}
    (hγ : IsQuasiUniform hx γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s₁ s₂ : ℝ}
    (ρ : BrokenHs hx s₁) (v : BrokenHs hx s₂) (hρ0 : ∀ n, nodeJump hx 0 n ρ = 0)
    (hρ1 : ∀ n, nodeJump hx 1 n ρ = 0) :
    let Kβ := γ ^ 3 * (max (b - a) 1) ^ (β - 3)
    ((∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₁⌋₊ 2 (brokenCell hx i ρ).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₂⌋₊ 2 (brokenCell hx i v).1 t) +
      (∑ n : Fin (N + 1), nodeAvg hx 3 n ρ * nodeJump hx 0 n v) -
      (∑ n : Fin (N + 1), nodeAvg hx 2 n ρ * nodeJump hx 1 n v)) ^ 2 ≤
      3 * (1 + Kβ / σ₀ + γ / σ₁) *
        (dgBiharmonicNormSq hx σ₀ σ₁ ρ +
          ∑ n : Fin (N + 1),
            ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2 +
              nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2)) *
        rosenauEnergyNormSq hx β σ₀ σ₁ v := by
  intro Kβ
  have hh := meshSize_pos hx
  have hpow : 0 < (meshSize hx) ^ β := Real.rpow_pos_of_pos hh β
  have hγ_pos := hγ.pos
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKβ_pos : 0 < Kβ := by positivity
  set S_vol := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₁⌋₊ 2 (brokenCell hx i ρ).1 t *
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₂⌋₊ 2 (brokenCell hx i v).1 t
  set S_3 := ∑ n : Fin (N + 1), nodeAvg hx 3 n ρ * nodeJump hx 0 n v
  set S_2 := ∑ n : Fin (N + 1), nodeAvg hx 2 n ρ * nodeJump hx 1 n v
  set Iρ := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₁⌋₊ 2 (brokenCell hx i ρ).1 t) ^ 2
  set Iv := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₂⌋₊ 2 (brokenCell hx i v).1 t) ^ 2
  set A3ρ := ∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2
  set A2ρ := ∑ n : Fin (N + 1), nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2
  set J0v := ∑ n : Fin (N + 1), (σ₀ / (meshSize hx) ^ β) * (nodeJump hx 0 n v) ^ 2
  set J1v := ∑ n : Fin (N + 1), (σ₁ / meshSize hx) * (nodeJump hx 1 n v) ^ 2
  set Mρ := dgBiharmonicNormSq hx σ₀ σ₁ ρ +
    ∑ n : Fin (N + 1),
      ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2)
  set Ev := rosenauEnergyNormSq hx β σ₀ σ₁ v
  have hIρ_nn : 0 ≤ Iρ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hIv_nn : 0 ≤ Iv := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hA3_nn : 0 ≤ A3ρ := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hA2_nn : 0 ≤ A2ρ := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hJ0_nn : 0 ≤ J0v := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hJ1_nn : 0 ≤ J1v := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hMρ_nn : 0 ≤ Mρ := add_nonneg (dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le ρ)
    (Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity)
  have hEv_nn : 0 ≤ Ev := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le v
  have hMρ_split : Mρ = Iρ + A3ρ + A2ρ := by
    dsimp [Mρ, Iρ, A3ρ, A2ρ]
    rw [dgBiharmonicNormSq_def]
    simp only [hρ0, hρ1, zero_pow two_ne_zero, mul_zero, add_zero, Finset.sum_const_zero,
      Finset.sum_add_distrib]
    ring
  have hEv_split : Ev = Iv + J0v + J1v := by
    dsimp [Ev, Iv, J0v, J1v]
    rw [rosenauEnergyNormSq_def, Finset.sum_add_distrib]; ring
  have hIρ_le : Iρ ≤ Mρ := by linarith
  have hA3_le : A3ρ ≤ Mρ := by linarith
  have hA2_le : A2ρ ≤ Mρ := by linarith
  have hIv_le : Iv ≤ Ev := by linarith
  have hJ0_le : J0v ≤ Ev := by linarith
  have hJ1_le : J1v ≤ Ev := by linarith
  have hSvol_sq : S_vol ^ 2 ≤ Iρ * Iv := by
    have hcell : ∀ i : Fin N,
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₁⌋₊ 2 (brokenCell hx i ρ).1 t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₂⌋₊ 2 (brokenCell hx i v).1 t) ^ 2 ≤
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₁⌋₊ 2 (brokenCell hx i ρ).1 t) ^ 2) *
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₂⌋₊ 2 (brokenCell hx i v).1 t) ^ 2) := by
      intro i
      set dρ := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₁⌋₊ 2 (brokenCell hx i ρ).1
      set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₂⌋₊ 2 (brokenCell hx i v).1
      have hcs := abs_real_inner_le_norm dρ dv
      rw [L2.inner_def] at hcs
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow] at hsq
      have hnρ : ‖dρ‖ ^ 2 = ∫ t in Ioo (x i.castSucc) (x i.succ), (dρ t) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq dρ).symm
      have hnv : ‖dv‖ ^ 2 = ∫ t in Ioo (x i.castSucc) (x i.succ), (dv t) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq dv).symm
      have hint_eq : (∫ t in Ioo (x i.castSucc) (x i.succ), dρ t * dv t) =
          ∫ t in Ioo (x i.castSucc) (x i.succ), inner ℝ (dρ t) (dv t) :=
        integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [real_inner_comm]; rfl)
      rw [← hint_eq] at hsq; rwa [← hnρ, ← hnv]
    have habs : |S_vol| ≤ ∑ i : Fin N,
        Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₁⌋₊ 2 (brokenCell hx i ρ).1 t) ^ 2) *
        Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s₂⌋₊ 2 (brokenCell hx i v).1 t) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (sq_le_sq.mp ((hcell i).trans_eq (Real.sq_sqrt (mul_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _))).symm)).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))
    have hsq := (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    rw [sq_abs] at hsq
    refine hsq.trans_eq ?_
    simp only [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), Iρ, Iv]
  have hS3_sq : S_3 ^ 2 ≤ (Kβ / σ₀) * A3ρ * J0v := by
    have hcs := cs_weighted_sum_sq (fun n ↦ nodeAvg hx 3 n ρ) (fun n ↦ nodeJump hx 0 n v)
      (fun _ ↦ σ₀ / (meshSize hx) ^ β) (fun _ ↦ div_pos hσ₀ hpow)
    have hleft : ∑ n : Fin (N + 1), (σ₀ / (meshSize hx) ^ β)⁻¹ * (nodeAvg hx 3 n ρ) ^ 2 ≤
        (Kβ / σ₀) * A3ρ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hsc := meshSize_rpow_le_mul_nodeLengthScale_cubed hx hγ hβ n
      rw [inv_div]
      calc (meshSize hx) ^ β / σ₀ * (nodeAvg hx 3 n ρ) ^ 2
          ≤ (Kβ * (nodeLengthScale hx n) ^ 3) / σ₀ * (nodeAvg hx 3 n ρ) ^ 2 := by gcongr
        _ = Kβ / σ₀ * ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2) := by ring
    exact hcs.trans (mul_le_mul_of_nonneg_right hleft hJ0_nn)
  have hS2_sq : S_2 ^ 2 ≤ (γ / σ₁) * A2ρ * J1v := by
    have hcs := cs_weighted_sum_sq (fun n ↦ nodeAvg hx 2 n ρ) (fun n ↦ nodeJump hx 1 n v)
      (fun _ ↦ σ₁ / meshSize hx) (fun _ ↦ div_pos hσ₁ hh)
    have hleft : ∑ n : Fin (N + 1), (σ₁ / meshSize hx)⁻¹ * (nodeAvg hx 2 n ρ) ^ 2 ≤
        (γ / σ₁) * A2ρ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hsc := hγ.meshSize_le_mul_nodeLengthScale n
      rw [inv_div]
      calc meshSize hx / σ₁ * (nodeAvg hx 2 n ρ) ^ 2
          ≤ (γ * nodeLengthScale hx n) / σ₁ * (nodeAvg hx 2 n ρ) ^ 2 := by gcongr
        _ = γ / σ₁ * (nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2) := by ring
    exact hcs.trans (mul_le_mul_of_nonneg_right hleft hJ1_nn)
  have h3 : (S_vol + S_3 - S_2) ^ 2 ≤ 3 * (S_vol ^ 2 + S_3 ^ 2 + S_2 ^ 2) := by
    have hid : 3 * (S_vol ^ 2 + S_3 ^ 2 + S_2 ^ 2) - (S_vol + S_3 - S_2) ^ 2 =
        (S_vol - S_3) ^ 2 + (S_vol + S_2) ^ 2 + (S_3 + S_2) ^ 2 := by ring
    have hnn : 0 ≤ (S_vol - S_3) ^ 2 + (S_vol + S_2) ^ 2 + (S_3 + S_2) ^ 2 := by positivity
    linarith only [hid, hnn]
  have hb1 : S_vol ^ 2 ≤ Mρ * Ev := hSvol_sq.trans (mul_le_mul hIρ_le hIv_le hIv_nn hMρ_nn)
  have hb2 : S_3 ^ 2 ≤ (Kβ / σ₀) * (Mρ * Ev) :=
    hS3_sq.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hA3_le (by positivity)) hJ0_le hJ0_nn
      (by positivity)).trans_eq (by ring))
  have hb3 : S_2 ^ 2 ≤ (γ / σ₁) * (Mρ * Ev) :=
    hS2_sq.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hA2_le (by positivity)) hJ1_le hJ1_nn
      (by positivity)).trans_eq (by ring))
  have hsum : 3 * (Mρ * Ev + (Kβ / σ₀) * (Mρ * Ev) + (γ / σ₁) * (Mρ * Ev)) =
      3 * (1 + Kβ / σ₀ + γ / σ₁) * Mρ * Ev := by ring
  linarith only [h3, hb1, hb2, hb3, hsum]

/-- **Lemma 3.1 (energy-norm estimate for the Wheeler projection)**: for `k ≥ 3`, `s > 7/2`,
`a < b`, `γ > 0`, `β ≥ 3`, and `σ₀, σ₁ > 0`, there exists a mesh-independent constant `C > 0`
such that for every `γ`-quasi-uniform mesh `hx`, every coercive `rosenauBilinear hx β σ₀ σ₁`, and
every clamped `u ∈ IntervalHs a b s` (`μ = min((k : ℝ) + 1, s)`),
`rosenauEnergyNormSq hx β σ₀ σ₁ (u - wheelerProj u) ≤ C * h^{2(μ - 2)} * ‖u‖_{H^s(a, b)}²`. -/
theorem exists_wheeler_energy_error_le {a b γ β σ₀ σ₁ : ℝ} {k : ℕ} (hk : 3 ≤ k)
    {s : ℝ} (hs : 7 / 2 < s) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
      ∀ (u : IntervalHs a b s), IsClamped (hx.lt_of_pos (NeZero.pos N)) u →
        rosenauEnergyNormSq hx β σ₀ σ₁
          (brokenHsOfGlobal hx s u - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u).1) ≤
          C * (meshSize hx) ^ (2 * (μ - 2)) * intervalHsNormSq u := by
  intro μ
  obtain ⟨C_int, hCint_pos, hinterp⟩ := exists_clamped_hermiteInterpolant_approx hk hs σ₀ σ₁
  set Kβ := γ ^ 3 * (max (b - a) 1) ^ (β - 3)
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKβ_pos : 0 < Kβ := by positivity
  set C_b := 3 * (1 + Kβ / σ₀ + γ / σ₁)
  refine ⟨(2 + 8 * C_b) * C_int, by positivity,
    fun {N} _ {x} hx hγ hcoerc u hu_cl ↦ ?_⟩
  obtain ⟨Iu, hρ0, hρ1, hρ_bound⟩ :=
    hinterp hx u hu_cl.val_left hu_cl.val_right hu_cl.deriv_left hu_cl.deriv_right
  set ρ : BrokenHs hx s := brokenHsOfGlobal hx s u - Iu.1
  set ξ : BrokenHsPolySpace hx s k := wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u - Iu
  have hη_split : brokenHsOfGlobal hx s u - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u).1 =
      ρ - ξ.1 := by
    dsimp [ρ, ξ]; abel
  have hB_eq : rosenauBilinear hx β σ₀ σ₁ ξ.1 ξ.1 = rosenauBilinear hx β σ₀ σ₁ ρ ξ.1 := by
    have hgal := wheelerProj_galerkin_orthogonality hx β hσ₀ hσ₁ hs k hcoerc u ξ
    rw [hη_split, map_sub, LinearMap.sub_apply] at hgal
    linarith
  have hB_simp : rosenauBilinear hx β σ₀ σ₁ ρ ξ.1 =
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i ρ).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i ξ.1).1 t) +
      (∑ n : Fin (N + 1), nodeAvg hx 3 n ρ * nodeJump hx 0 n ξ.1) -
      (∑ n : Fin (N + 1), nodeAvg hx 2 n ρ * nodeJump hx 1 n ξ.1) := by
    rw [rosenauBilinear_apply]
    simp only [hρ0, hρ1, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hbd := broken_three_term_pairing_sq_le hx hγ hβ hσ₀ hσ₁ ρ ξ.1 hρ0 hρ1
  rw [← hB_simp] at hbd
  set Mρ := dgBiharmonicNormSq hx σ₀ σ₁ ρ +
    ∑ n : Fin (N + 1),
      ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2)
  have hMρ_nn : 0 ≤ Mρ := add_nonneg (dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le ρ)
    (Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity)
  set D := rosenauEnergyNormSq hx β σ₀ σ₁ ξ.1
  have hD_nn : 0 ≤ D := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le ξ.1
  have hD_le : D ≤ 4 * C_b * Mρ := by
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · rw [← hD0]; positivity
    · have hsq_co : ((1 / 2 : ℝ) * D) ^ 2 ≤ (rosenauBilinear hx β σ₀ σ₁ ρ ξ.1) ^ 2 := by
        rw [← hB_eq]
        exact pow_le_pow_left₀ (by positivity) (hcoerc ξ) 2
      have h1 : (1 / 4 : ℝ) * D ^ 2 ≤ C_b * Mρ * D := by
        have h2 := hsq_co.trans hbd
        linarith [show ((1 / 2 : ℝ) * D) ^ 2 = (1 / 4 : ℝ) * D ^ 2 by ring]
      nlinarith
  have hρ_en_eq : rosenauEnergyNormSq hx β σ₀ σ₁ ρ = dgBiharmonicNormSq hx σ₀ σ₁ ρ := by
    rw [rosenauEnergyNormSq_def, dgBiharmonicNormSq_def]
    simp only [hρ0, hρ1, zero_pow two_ne_zero, mul_zero, add_zero, Finset.sum_const_zero]
  have hρ_le_Mρ : rosenauEnergyNormSq hx β σ₀ σ₁ ρ ≤ Mρ := by
    rw [hρ_en_eq]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity)
  have htri := rosenauEnergyNormSq_sub_le hx β hσ₀.le hσ₁.le ρ ξ.1
  rw [← hη_split] at htri
  have hcomb : rosenauEnergyNormSq hx β σ₀ σ₁
      (brokenHsOfGlobal hx s u - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u).1) ≤
      (2 + 8 * C_b) * Mρ := by
    linarith [hρ_le_Mρ, hD_le]
  exact hcomb.trans ((mul_le_mul_of_nonneg_left hρ_bound (by positivity)).trans_eq (by ring))

end Papers.arxiv_1911_12795
