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

public import PaperLib.Geometry.Contact.CompatibleMetric
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import PaperLib.Geometry.Contact.BMetric
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Indefinite Almost Contact Metric Manifolds, Sasakian Manifolds, and Space Forms

Smooth indefinite almost contact metric manifolds `(M, φ̄, ζ, η, ḡ)` of positive semi-Riemannian
index `ν > 0`, contact metric and normal contact conditions, indefinite Sasakian manifolds,
`φ̄`-sections and `φ̄`-sectional curvature, and indefinite Sasakian space forms `M̄(c)`, formalized
in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_1911_02956.IndefiniteAlmostContactMetricStructure`: smooth indefinite almost
  contact metric structure `(φ, ζ, η, g)` on a finite-dimensional smooth manifold `(M, I)`, built
  on `TauCeti.AlmostContactStructure` and `TauCeti.Manifold.ContMDiffNondegenerateMetric` with
  positive negative-inertia index `0 < (metric.signature x).2`.
- `Papers.arxiv_1911_02956.IndefiniteAlmostContactMetricStructure.metric_ζ_right`,
  `metric_ζ_left`, `metric_ζ_ζ`, `metric_φ_left`, `metric_φ_right`: automatic derivation of
  `g(u, ζ) = η(u)`, `g(ζ, ζ) = 1`, and skew-symmetry `g(φ u, v) = -g(u, φ v)` from
  `g(φ u, φ v) = g(u, v) - η(u) η(v)`.
- `Papers.arxiv_1911_02956.IndefiniteAlmostContactMetricStructure.twoDEta`, `dEta`,
  `IsContactMetric`, `IsContactMetric.dEta_eq_neg_metric_φ_left`, `nijenhuisPhi`,
  `normalityTensor`, `IsNormalContact`: exterior derivative of `η`, Nijenhuis torsion of `φ`, and
  normality tensor `N_φ + 2 dη ⊗ ζ`.
- `Papers.arxiv_1911_02956.IndefiniteAlmostContactMetricStructure.covDerivPhi`,
  `IsIndefiniteSasakian`, `IsIndefiniteSasakian.covDeriv_ζ`, `IsIndefiniteSasakian.covDeriv_η`,
  `IsIndefiniteSasakian.dEta_eq`, `IsIndefiniteSasakian.dEta_eq_neg_metric_φ_left`,
  `IsIndefiniteSasakian.not_forall_dEta_eq_metric_φ_left`,
  `IsIndefiniteSasakian.isContactMetric`, `IsIndefiniteSasakian.isNormalContact`: Sasakian
  covariant derivative condition `(∇_X φ) Y = g(X, Y) ζ - η(Y) X` and its consequences
  `∇_X ζ = -φ X`, `(∇_X η) Y = g(X, φ Y) = -g(φ X, Y)`, contact metric compatibility, and
  normality.
- `Papers.arxiv_1911_02956.IndefiniteAlmostContactMetricStructure.IsPhiSection`,
  `phiSectionalCurvature`, `exists_timelike_isPhiSection`, `IsIndefiniteSasakianSpaceForm`,
  `IsIndefiniteSasakianSpaceForm.curvatureTensor_eq`,
  `IsIndefiniteSasakianSpaceForm.phiSectionalCurvature_eq`: `φ`-sections, `φ`-sectional curvature,
  and indefinite Sasakian space forms `M̄(c)`.

## Source correspondence

- `main.tex`, Section 2, lines 113–133:
  - Eq. (2.10) (line 115): `φ_apply_φ`, `φ_ζ`, `η_φ`, `η_ζ`.
  - Eq. (2.11) (line 116): `metric_φ_φ`, `metric_ζ_left`, `metric_ζ_right`, `metric_ζ_ζ`.
  - Eq. (2.12) and normality (lines 117–119): `twoDEta`, `dEta`, `IsContactMetric`,
    `IsContactMetric.dEta_eq_neg_metric_φ_left`,
    `IsIndefiniteSasakian.not_forall_dEta_eq_metric_φ_left`, `nijenhuisPhi`, `normalityTensor`,
    `IsNormalContact` (using Blair's standard exterior-derivative scaling
    `2 dη(X, Y) = X(η Y) - Y(η X) - η([X, Y])`, under which `(∇_X φ) Y = g(X, Y) ζ - η(Y) X`
    gives `dη(X, Y) = g(X, φ Y) = -g(φ X, Y)` and `N_φ + 2 dη ⊗ ζ = 0`; see `README.md`).
  - Eq. (2.13) (lines 120–123): `covDerivPhi`, `IsIndefiniteSasakian`, `indefinite`.
  - Eq. (2.14) (line 125): `IsIndefiniteSasakian.covDeriv_ζ`.
  - Eq. (2.15) (lines 128–133): `IsPhiSection`, `phiSectionalCurvature`,
    `IsIndefiniteSasakianSpaceForm`, `IsIndefiniteSasakianSpaceForm.curvatureTensor_eq`, and
    `IsIndefiniteSasakianSpaceForm.phiSectionalCurvature_eq` (concrete `c = -3` space-form model in
    `Papers.arxiv_1911_02956.HeisenbergSpaceForm`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1911_02956

/-! ### 1. Smooth Indefinite Almost Contact Metric Structures -/

section Definition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **indefinite almost contact metric structure** `(φ, ζ, η, g)` on a finite-dimensional
smooth manifold `M`, consisting of a smooth pointwise almost contact structure `(φ_x, ζ_x, η_x)`
and a smooth symmetric nondegenerate metric `g` of positive negative-inertia index satisfying
`g(φ u, φ v) = g(u, v) - η(u) η(v)`. -/
structure IndefiniteAlmostContactMetricStructure where
  /-- Pointwise almost contact structure `(φ_x, ζ_x, η_x)` on each tangent space `T_x M`. -/
  toAlmostContact : ∀ x : M, TauCeti.AlmostContactStructure (TangentSpace I x)
  /-- Smooth symmetric nondegenerate semi-Riemannian metric `g`. -/
  metric : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Smoothness of the characteristic vector field `ζ`. -/
  contMDiff_ζ : CMDiff ∞ (T% fun x : M ↦ (toAlmostContact x).ξ)
  /-- Smoothness of `φ` as a section of `Hom(TM, TM)`. -/
  contMDiff_φ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (toAlmostContact x).φ.toContinuousLinearMap)
  /-- Metric compatibility `g(φ u, φ v) = g(u, v) - η(u) η(v)`. -/
  metric_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    metric x ((toAlmostContact x).φ u) ((toAlmostContact x).φ v) =
      metric x u v - (toAlmostContact x).η u * (toAlmostContact x).η v
  /-- Positive semi-Riemannian negative-inertia index `ν(x) > 0` at every point `x : M`. -/
  indefinite : ∀ x : M, 0 < (metric.signature x).2

end Definition

namespace IndefiniteAlmostContactMetricStructure

section Core

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Half-dimension `n = (dim M - 1) / 2` of an indefinite almost contact metric manifold. -/
def halfDim : IndefiniteAlmostContactMetricStructure I M → ℕ :=
  fun _ ↦ (Module.finrank ℝ E - 1) / 2

theorem halfDim_def (S : IndefiniteAlmostContactMetricStructure I M) :
    S.halfDim = (Module.finrank ℝ E - 1) / 2 := by rfl

variable (S : IndefiniteAlmostContactMetricStructure I M)

/-- The `(1, 1)`-tensor field `φ` at `x : M`. -/
@[expose] def φ (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toAlmostContact x).φ
/-- Continuous-linear-map view of `φ` at `x : M`. -/
@[expose] def φCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (S.toAlmostContact x).φ.toContinuousLinearMap
/-- The characteristic vector field `ζ` at `x : M`. -/
@[expose] def ζ (x : M) : TangentSpace I x := (S.toAlmostContact x).ξ
/-- The contact `1`-form `η` at `x : M`. -/
@[expose] def η (x : M) : Module.Dual ℝ (TangentSpace I x) := (S.toAlmostContact x).η
/-- Continuous-linear-map view of `η` at `x : M`, realized via `g(ζ, ·)`. -/
def ηCLM (x : M) : TangentSpace I x →L[ℝ] ℝ := S.metric x (S.ζ x)
/-- Horizontal projection `u ↦ u - η(u) • ζ = -φ(φ u)` onto `ker(η_x)`. -/
@[expose] def horizProj (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.id - (S.η x).smulRight (S.ζ x)
/-- The Levi-Civita connection `∇` of the semi-Riemannian metric `S.metric`. -/
def cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  S.metric.leviCivitaConnection

theorem φ_def (x : M) : S.φ x = (S.toAlmostContact x).φ := by rfl
theorem φCLM_def (x : M) : S.φCLM x = (S.toAlmostContact x).φ.toContinuousLinearMap := by rfl
theorem ζ_def (x : M) : S.ζ x = (S.toAlmostContact x).ξ := by rfl
theorem η_def (x : M) : S.η x = (S.toAlmostContact x).η := by rfl
theorem ηCLM_def (x : M) : S.ηCLM x = S.metric x (S.ζ x) := by rfl
theorem horizProj_def (x : M) : S.horizProj x = LinearMap.id - (S.η x).smulRight (S.ζ x) := by rfl
theorem cov_def : S.cov = S.metric.leviCivitaConnection := by rfl

/-- Two indefinite almost contact metric structures with the same `(φ, ζ, η, g)` are equal. -/
@[ext] theorem ext {S₁ S₂ : IndefiniteAlmostContactMetricStructure I M}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hζ : ∀ x, S₁.ζ x = S₂.ζ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) (hg : ∀ x u v, S₁.metric x u v = S₂.metric x u v) :
    S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨funext fun x ↦ TauCeti.AlmostContactStructure.ext (hφ x) (hζ x) (hη x),
    TauCeti.Manifold.ContMDiffNondegenerateMetric.ext hg⟩

@[simp, grind =] theorem φCLM_apply (x : M) (u : TangentSpace I x) : S.φCLM x u = S.φ x u := by rfl
@[simp, grind =] theorem φ_apply_φ (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = -u + S.η x u • S.ζ x := (S.toAlmostContact x).φ_apply_φ u
@[simp, grind =] theorem η_ζ (x : M) : S.η x (S.ζ x) = 1 := (S.toAlmostContact x).η_ξ
@[simp, grind =] theorem φ_ζ (x : M) : S.φ x (S.ζ x) = 0 := (S.toAlmostContact x).φ_ξ
@[simp, grind =] theorem η_φ (x : M) (u : TangentSpace I x) : S.η x (S.φ x u) = 0 :=
  (S.toAlmostContact x).η_φ u
theorem ζ_ne_zero (x : M) : S.ζ x ≠ 0 := (S.toAlmostContact x).ξ_ne_zero
theorem metric_φ_φ' (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) (S.φ x v) = S.metric x u v - S.η x u * S.η x v := S.metric_φ_φ x u v

/-- Metric duality `g(u, ζ) = η(u)`, forced automatically by `metric_φ_φ`, `φ ζ = 0`, and
`η ζ = 1`. -/
@[simp, grind =] theorem metric_ζ_right (x : M) (u : TangentSpace I x) :
    S.metric x u (S.ζ x) = S.η x u := by
  have h := S.metric_φ_φ' x u (S.ζ x); rw [S.φ_ζ, map_zero, S.η_ζ, mul_one] at h; linarith

/-- Metric duality `g(ζ, u) = η(u)`. -/
@[simp, grind =] theorem metric_ζ_left (x : M) (u : TangentSpace I x) :
    S.metric x (S.ζ x) u = S.η x u := by rw [S.metric.apply_comm, S.metric_ζ_right]

/-- The characteristic vector `ζ` has unit square `g(ζ, ζ) = 1` (hence is never null). -/
@[grind =] theorem metric_ζ_ζ (x : M) : S.metric x (S.ζ x) (S.ζ x) = 1 := by
  rw [S.metric_ζ_right, S.η_ζ]

@[grind =] theorem metric_φ_ζ (x : M) (u : TangentSpace I x) :
    S.metric x (S.φ x u) (S.ζ x) = 0 := by rw [S.metric_ζ_right, S.η_φ]
@[grind =] theorem metric_ζ_φ (x : M) (u : TangentSpace I x) :
    S.metric x (S.ζ x) (S.φ x u) = 0 := by rw [S.metric_ζ_left, S.η_φ]

/-- Skew-symmetry of `φ` with respect to `g`: `g(φ u, v) = -g(u, φ v)`. -/
theorem metric_φ_left (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) v = -S.metric x u (S.φ x v) := by
  have h := S.metric_φ_φ' x u (S.φ x v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, sub_zero, map_add, map_neg, map_smul, smul_eq_mul,
    S.metric_φ_ζ, mul_zero, add_zero] at h
  linarith

/-- Skew-symmetry of `φ` in the right slot: `g(u, φ v) = -g(φ u, v)`. -/
theorem metric_φ_right (x : M) (u v : TangentSpace I x) :
    S.metric x u (S.φ x v) = -S.metric x (S.φ x u) v := by rw [S.metric_φ_left, neg_neg]

@[simp, grind =] theorem metric_φ_self (x : M) (u : TangentSpace I x) :
    S.metric x (S.φ x u) u = 0 := by
  have h := S.metric_φ_left x u u; rw [S.metric.apply_comm x u (S.φ x u)] at h; linarith

@[simp, grind =] theorem metric_self_φ (x : M) (u : TangentSpace I x) :
    S.metric x u (S.φ x u) = 0 := by rw [S.metric.apply_comm, S.metric_φ_self]

@[simp, grind =] theorem ηCLM_apply (x : M) (u : TangentSpace I x) : S.ηCLM x u = S.η x u :=
  S.metric_ζ_left x u
@[simp, grind =] theorem horizProj_apply (x : M) (u : TangentSpace I x) :
    S.horizProj x u = u - S.η x u • S.ζ x := by rfl
@[grind =] theorem horizProj_ζ (x : M) : S.horizProj x (S.ζ x) = 0 := by simp
@[grind =] theorem η_horizProj (x : M) (u : TangentSpace I x) :
    S.η x (S.horizProj x u) = 0 := by simp
@[grind =] theorem φ_horizProj (x : M) (u : TangentSpace I x) :
    S.φ x (S.horizProj x u) = S.φ x u := by simp
@[grind =] theorem horizProj_φ (x : M) (u : TangentSpace I x) :
    S.horizProj x (S.φ x u) = S.φ x u := by simp
theorem horizProj_add_smul_ζ (x : M) (u : TangentSpace I x) :
    S.horizProj x u + S.η x u • S.ζ x = u := by simp

/-- At every point `x : M`, `g(ζ, ζ) = 1 > 0` forces `(signature x).1 ≥ 1`. -/
theorem one_le_signature_fst (x : M) : 1 ≤ (S.metric.signature x).1 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst]
  have hv : (S.metric x).toBilinForm.iIsOrtho (fun _ : Unit ↦ S.ζ x) :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))
  have hpos : ∀ _ : Unit, 0 < (S.metric x).toBilinForm (S.ζ x) (S.ζ x) := fun _ ↦ by
    change 0 < S.metric x (S.ζ x) (S.ζ x); rw [S.metric_ζ_ζ]; exact zero_lt_one
  simpa using LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho
    (S.metric x).toBilinForm hv hpos

include S in
/-- Every nonempty manifold carrying an indefinite almost contact metric structure has odd
dimension `2n + 1`. -/
theorem exists_finrank_eq_two_mul_add_one [Nonempty M] :
    ∃ n : ℕ, Module.finrank ℝ E = 2 * n + 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  exact (S.toAlmostContact x).exists_finrank_eq_two_mul_add_one

/-- On any nonempty indefinite almost contact metric manifold, `dim M = 2 * halfDim + 1`. -/
theorem finrank_eq_two_mul_halfDim_add_one [Nonempty M] :
    Module.finrank ℝ E = 2 * S.halfDim + 1 := by
  obtain ⟨n, hn⟩ := S.exists_finrank_eq_two_mul_add_one; rw [halfDim_def]; omega

include S in
/-- Every nonempty indefinite almost contact metric manifold has dimension at least `3`. -/
theorem three_le_finrank [Nonempty M] : 3 ≤ Module.finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hpos := S.one_le_signature_fst x; have hneg := S.indefinite x
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst] at hpos
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd] at hneg
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    (S.metric x).toBilinForm.toQuadraticMap
    ((S.metric.nondegenerate x).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (S.metric.symm x)))
  change sigPos _ + sigNeg _ = Module.finrank ℝ E at hsum
  have hodd := S.finrank_eq_two_mul_halfDim_add_one; omega

private theorem exists_timelike_η_eq_zero (x : M) :
    ∃ u : TangentSpace I x, S.metric x u u < 0 ∧ S.η x u = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  by_contra! hnonneg
  have hQ : ∀ v : TangentSpace I x, 0 ≤ (S.metric x).toBilinForm.toQuadraticMap v := by
    intro v; change 0 ≤ S.metric x v v
    have hv := S.horizProj_add_smul_ζ x v
    have hker : S.η x (S.horizProj x v) = 0 := S.η_horizProj x v
    have h0 : 0 ≤ S.metric x (S.horizProj x v) (S.horizProj x v) := by
      by_contra hlt
      exact absurd hker (hnonneg (S.horizProj x v) (not_le.mp hlt))
    conv_rhs => rw [← hv]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, S.metric_ζ_left,
      S.metric_ζ_right, hker, S.η_ζ, mul_zero, add_zero, mul_one]
    nlinarith [sq_nonneg (S.η x v)]
  have hsig0 := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero
    (S.metric x).toBilinForm.toQuadraticMap).mp hQ
  have hpos := S.indefinite x
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, hsig0] at hpos
  exact lt_irrefl 0 hpos

theorem isLeviCivitaConnection : S.metric.IsLeviCivitaConnection S.cov :=
  S.metric.isLeviCivitaConnection_leviCivitaConnection
theorem isMetricCompatible : S.metric.IsMetricCompatible S.cov :=
  S.isLeviCivitaConnection.isMetricCompatible
instance instContMDiffCovariantDerivative : ContMDiffCovariantDerivative S.cov ∞ :=
  S.isLeviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- Torsion-freeness of `S.cov`: `∇_X Y - ∇_Y X = [X, Y]` at differentiable points. -/
theorem cov_sub_cov_eq_mlieBracket {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.cov Y x (X x) - S.cov X x (Y x) = mlieBracket I X Y x :=
  (S.cov.torsion_eq_zero_iff.mp S.isLeviCivitaConnection.torsion) hX hY

theorem contMDiff_φ_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.φ x (X x)) := S.contMDiff_φ.clm_bundle_apply hX
theorem contMDiff_ηCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.ηCLM x)) :=
  S.metric.contMDiff.clm_bundle_apply S.contMDiff_ζ
theorem contMDiff_η_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) := by
  rw [show (fun x ↦ S.η x (X x)) = fun x ↦ S.metric x (S.ζ x) (X x) from
    funext fun x ↦ (S.metric_ζ_left x (X x)).symm]
  exact fun x ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((S.contMDiff_ηCLM x).clm_bundle_apply (hX x))).2
theorem mdifferentiableAt_ζ (x : M) : MDiffAt (T% S.ζ) x :=
  S.contMDiff_ζ.contMDiffAt.mdifferentiableAt (by simp)
theorem mdifferentiableAt_φ (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.φCLM y)) x :=
  (S.contMDiff_φ x).mdifferentiableAt (by simp)
theorem mdifferentiableAt_φ_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.φ y (Y y)) x :=
  (S.mdifferentiableAt_φ x).clm_bundle_apply hY
theorem mdifferentiableAt_η_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ S.η y (Y y)) x := by
  rw [show (fun y ↦ S.η y (Y y)) = fun y ↦ S.metric y (S.ζ y) (Y y) from
    funext fun y ↦ (S.metric_ζ_left y (Y y)).symm]
  exact S.metric.mdifferentiableAt_apply (S.mdifferentiableAt_ζ x) hY

/-- Since `g(ζ, ζ) = 1`, `∇_u ζ` is `g`-orthogonal to `ζ`: `η(∇_u ζ) = 0`. -/
@[simp, grind =] theorem η_cov_ζ (x : M) (u : TangentSpace I x) :
    S.η x (S.cov S.ζ x u) = 0 := by
  have hm := S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_ζ x) (S.mdifferentiableAt_ζ x) u
  have hc : (fun y ↦ S.metric y (S.ζ y) (S.ζ y)) = fun _ ↦ (1 : ℝ) := funext S.metric_ζ_ζ
  rw [hc, mvfderiv_const, zero_apply, S.metric_ζ_right, S.metric_ζ_left] at hm; linarith

/-- Covariant derivative identity `(∇_u η)(Y) = u(η Y) - η(∇_u Y) = g(∇_u ζ, Y)`. -/
theorem covDerivEta_eq_metric_cov_ζ {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u) =
      S.metric x (S.cov S.ζ x u) (Y x) := by
  rw [show (fun y ↦ S.η y (Y y)) = fun y ↦ S.metric y (S.ζ y) (Y y) from
    funext fun y ↦ (S.metric_ζ_left y (Y y)).symm,
    S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_ζ x) hY u, S.metric_ζ_left]; ring

/-! ### 2. Contact Metric, Normal Contact, and Indefinite Sasakian Structures -/

/-- Twice the exterior derivative `2 dη(X, Y) = X(η Y) - Y(η X) - η([X, Y])`. -/
@[expose] def twoDEta (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
    mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x)
theorem twoDEta_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.twoDEta X Y x = mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x) := by rfl

/-- Exterior derivative `dη(X, Y) = (1 / 2) (X(η Y) - Y(η X) - η([X, Y]))`. -/
@[expose] def dEta (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (1 / 2 : ℝ) * S.twoDEta X Y x
theorem dEta_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.dEta X Y x = (1 / 2 : ℝ) * (mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x)) := by rfl

theorem twoDEta_eq_metric_cov_ζ {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.twoDEta X Y x =
      S.metric x (S.cov S.ζ x (X x)) (Y x) - S.metric x (S.cov S.ζ x (Y x)) (X x) := by
  have h1 := S.covDerivEta_eq_metric_cov_ζ hY (X x)
  have h2 := S.covDerivEta_eq_metric_cov_ζ hX (Y x)
  rw [twoDEta_def, ← S.cov_sub_cov_eq_mlieBracket hX hY, map_sub]; linarith

/-- An indefinite almost contact metric structure is **contact metric** if
`dη(X, Y) = g(X, φ Y)` (`= -g(φ X, Y)`) for all smooth vector fields `X, Y`. -/
def IsContactMetric : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.dEta X Y x = S.metric x (X x) (S.φ x (Y x))
theorem isContactMetric_def :
    S.IsContactMetric ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.dEta X Y x = S.metric x (X x) (S.φ x (Y x)) := Iff.rfl
@[simp, grind =] theorem isContactMetric_iff :
    S.IsContactMetric ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.dEta X Y x = S.metric x (X x) (S.φ x (Y x)) := Iff.rfl

/-- Skew-symmetric form `dη(X, Y) = -g(φ X, Y)` of the contact metric condition. -/
theorem IsContactMetric.dEta_eq_neg_metric_φ_left {S : IndefiniteAlmostContactMetricStructure I M}
    (h : S.IsContactMetric) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.dEta X Y x = -S.metric x (S.φ x (X x)) (Y x) := by
  rw [h hX hY x, S.metric_φ_right]

/-- The Nijenhuis torsion `N_φ(X, Y) = [φ X, φ Y] + φ²([X, Y]) - φ([φ X, Y]) - φ([X, φ Y])` of `φ`.
-/
@[expose] def nijenhuisPhi (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
    S.φ x (S.φ x (mlieBracket I X Y x)) -
    S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
    S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x)
theorem nijenhuisPhi_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.nijenhuisPhi X Y x =
      mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
        S.φ x (S.φ x (mlieBracket I X Y x)) -
        S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
        S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x) := by rfl

/-- Sasaki–Hatakeyama normality tensor `(N_φ + 2 dη ⊗ ζ)(X, Y) = N_φ(X, Y) + 2 dη(X, Y) • ζ`. -/
@[expose] def normalityTensor (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  S.nijenhuisPhi X Y x + S.twoDEta X Y x • S.ζ x
theorem normalityTensor_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.normalityTensor X Y x = S.nijenhuisPhi X Y x + S.twoDEta X Y x • S.ζ x := by rfl
theorem normalityTensor_eq_dEta (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.normalityTensor X Y x = S.nijenhuisPhi X Y x + (2 * S.dEta X Y x) • S.ζ x := by
  rw [normalityTensor_def, dEta_def, ← twoDEta_def]
  congr 1; rw [show 2 * ((1 / 2 : ℝ) * S.twoDEta X Y x) = S.twoDEta X Y x by ring]

/-- An indefinite almost contact metric structure is **normal** if `N_φ + 2 dη ⊗ ζ = 0` on all
smooth vector fields. -/
def IsNormalContact : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.normalityTensor X Y x = 0
theorem isNormalContact_def :
    S.IsNormalContact ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.normalityTensor X Y x = 0 := Iff.rfl
@[simp, grind =] theorem isNormalContact_iff :
    S.IsNormalContact ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.nijenhuisPhi X Y x + S.twoDEta X Y x • S.ζ x = 0 := Iff.rfl

/-- Pointwise covariant derivative `∇φ` at `x : M`, viewed as `u ↦ v ↦ (∇_u φ)(v)`. -/
def covDerivPhi (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.cov.hom S.cov S.φCLM x).toLinearMap₁₂
theorem covDerivPhi_def (x : M) :
    S.covDerivPhi x = (S.cov.hom S.cov S.φCLM x).toLinearMap₁₂ := by rfl

/-- Evaluation `(∇_u φ)(Y_x) = ∇_u (φ Y) - φ(∇_u Y)` on a vector field `Y` differentiable at `x`.
-/
theorem covDerivPhi_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivPhi x u (Y x) = S.cov (fun y ↦ S.φ y (Y y)) x u - S.φ x (S.cov Y x u) :=
  S.cov.hom_apply S.cov (S.mdifferentiableAt_φ x) hY u

@[simp, grind =] theorem covDerivPhi_ζ (x : M) (u : TangentSpace I x) :
    S.covDerivPhi x u (S.ζ x) = -S.φ x (S.cov S.ζ x u) := by
  have hzero : (fun y ↦ S.φ y (S.ζ y)) = 0 := funext S.φ_ζ
  rw [S.covDerivPhi_apply (S.mdifferentiableAt_ζ x) u, hzero, S.cov.zero, Pi.zero_apply,
    zero_apply, zero_sub]

theorem nijenhuisPhi_eq_covDerivPhi {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.nijenhuisPhi X Y x =
      S.covDerivPhi x (S.φ x (X x)) (Y x) - S.covDerivPhi x (S.φ x (Y x)) (X x) +
        S.φ x (S.covDerivPhi x (Y x) (X x)) - S.φ x (S.covDerivPhi x (X x) (Y x)) := by
  have hφX := S.mdifferentiableAt_φ_apply hX; have hφY := S.mdifferentiableAt_φ_apply hY
  rw [nijenhuisPhi_def, ← S.cov_sub_cov_eq_mlieBracket hφX hφY,
    ← S.cov_sub_cov_eq_mlieBracket hX hY, ← S.cov_sub_cov_eq_mlieBracket hφX hY,
    ← S.cov_sub_cov_eq_mlieBracket hX hφY, S.covDerivPhi_apply hY (S.φ x (X x)),
    S.covDerivPhi_apply hX (S.φ x (Y x)), S.covDerivPhi_apply hX (Y x),
    S.covDerivPhi_apply hY (X x)]
  simp only [map_sub]; abel

/-- An indefinite almost contact metric manifold `(M, φ, ζ, η, g)` is **indefinite Sasakian** if
`(∇_u φ)(v) = g(u, v) • ζ - η(v) • u` for all `x : M` and `u, v ∈ T_x M`. -/
def IsIndefiniteSasakian : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    S.covDerivPhi x u v = S.metric x u v • S.ζ x - S.η x v • u
theorem isIndefiniteSasakian_def :
    S.IsIndefiniteSasakian ↔ ∀ (x : M) (u v : TangentSpace I x),
      S.covDerivPhi x u v = S.metric x u v • S.ζ x - S.η x v • u := Iff.rfl
@[simp, grind =] theorem isIndefiniteSasakian_iff :
    S.IsIndefiniteSasakian ↔ ∀ (x : M) (u v : TangentSpace I x),
      S.covDerivPhi x u v = S.metric x u v • S.ζ x - S.η x v • u := Iff.rfl

namespace IsIndefiniteSasakian

variable {S}

/-- Vector-field form `∇_u (φ Y) = φ(∇_u Y) + g(u, Y_x) • ζ_x - η(Y_x) • u`. -/
theorem cov_φ_apply (h : S.IsIndefiniteSasakian) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.cov (fun y ↦ S.φ y (Y y)) x u =
      S.φ x (S.cov Y x u) + S.metric x u (Y x) • S.ζ x - S.η x (Y x) • u := by
  have hφ := (S.covDerivPhi_apply hY u).symm.trans (h x u (Y x))
  calc
    S.cov (fun y ↦ S.φ y (Y y)) x u =
        S.φ x (S.cov Y x u) + (S.cov (fun y ↦ S.φ y (Y y)) x u - S.φ x (S.cov Y x u)) := by abel
    _ = S.φ x (S.cov Y x u) + (S.metric x u (Y x) • S.ζ x - S.η x (Y x) • u) := by rw [hφ]
    _ = S.φ x (S.cov Y x u) + S.metric x u (Y x) • S.ζ x - S.η x (Y x) • u := by abel

/-- On an indefinite Sasakian manifold, `∇_u ζ = -φ u` for every `x : M` and `u ∈ T_x M`. -/
theorem covDeriv_ζ (h : S.IsIndefiniteSasakian) (x : M) (u : TangentSpace I x) :
    S.cov S.ζ x u = -S.φ x u := by
  have h1 := (S.covDerivPhi_ζ x u).symm.trans (h x u (S.ζ x))
  rw [S.metric_ζ_right, S.η_ζ, one_smul] at h1
  have h2 := congrArg (S.φ x) h1
  rw [map_neg, S.φ_apply_φ, S.η_cov_ζ, zero_smul, add_zero, neg_neg, map_sub, map_smul, S.φ_ζ,
    smul_zero, zero_sub] at h2
  exact h2

/-- On an indefinite Sasakian manifold, `(∇_X η)(Y) = X(η Y) - η(∇_X Y) = g(X, φ Y)`. -/
theorem covDeriv_η (h : S.IsIndefiniteSasakian) (X : Π y : M, TangentSpace I y)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - S.η x (S.cov Y x (X x)) =
      S.metric x (X x) (S.φ x (Y x)) := by
  rw [S.covDerivEta_eq_metric_cov_ζ hY (X x), h.covDeriv_ζ, map_neg, neg_apply,
    S.metric_φ_left, neg_neg]

/-- Skew-symmetric form `(∇_X η)(Y) = -g(φ X, Y)` on an indefinite Sasakian manifold. -/
theorem covDeriv_η_neg (h : S.IsIndefiniteSasakian) (X : Π y : M, TangentSpace I y)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - S.η x (S.cov Y x (X x)) =
      -S.metric x (S.φ x (X x)) (Y x) := by rw [h.covDeriv_η X hY, S.metric_φ_right]

/-- On an indefinite Sasakian manifold, `2 dη(X, Y) = 2 g(X, φ Y) = -2 g(φ X, Y)`. -/
theorem twoDEta_eq (h : S.IsIndefiniteSasakian) {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.twoDEta X Y x = 2 * S.metric x (X x) (S.φ x (Y x)) := by
  rw [S.twoDEta_eq_metric_cov_ζ hX hY, h.covDeriv_ζ, h.covDeriv_ζ, map_neg, neg_apply,
    map_neg, neg_apply, S.metric_φ_left x (X x) (Y x), S.metric_φ_left x (Y x) (X x),
    S.metric.apply_comm x (Y x) (S.φ x (X x)), S.metric_φ_left x (X x) (Y x)]
  ring

/-- Pointwise-differentiable form `dη(X, Y) = g(X, φ Y)` on an indefinite Sasakian manifold. -/
theorem dEta_eq (h : S.IsIndefiniteSasakian) {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.dEta X Y x = S.metric x (X x) (S.φ x (Y x)) := by
  rw [dEta_def, ← twoDEta_def, h.twoDEta_eq hX hY]; ring

/-- Skew-symmetric form `dη(X, Y) = -g(φ X, Y)` on an indefinite Sasakian manifold. -/
theorem dEta_eq_neg_metric_φ_left (h : S.IsIndefiniteSasakian) {X Y : Π y : M, TangentSpace I y}
    {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.dEta X Y x = -S.metric x (S.φ x (X x)) (Y x) := by
  rw [h.dEta_eq hX hY, S.metric_φ_right]

/-- Every indefinite Sasakian manifold satisfies `dη(X, Y) = g(X, φ Y)`. -/
theorem isContactMetric (h : S.IsIndefiniteSasakian) : S.IsContactMetric := by
  intro X Y hX hY x
  exact h.dEta_eq (hX.contMDiffAt.mdifferentiableAt (by simp))
    (hY.contMDiffAt.mdifferentiableAt (by simp))

/-- Every indefinite Sasakian manifold is normal (`N_φ + 2 dη ⊗ ζ = 0`). -/
theorem isNormalContact (h : S.IsIndefiniteSasakian) : S.IsNormalContact := by
  intro X Y hX hY x
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  rw [normalityTensor_def, S.nijenhuisPhi_eq_covDerivPhi hXd hYd, h.twoDEta_eq hXd hYd,
    h x (S.φ x (X x)) (Y x), h x (S.φ x (Y x)) (X x), h x (Y x) (X x), h x (X x) (Y x)]
  simp only [map_sub, map_smul, S.φ_ζ, smul_zero, zero_sub]
  have hskew : S.metric x (S.φ x (Y x)) (X x) = -S.metric x (S.φ x (X x)) (Y x) := by
    rw [S.metric_φ_left, S.metric.apply_comm]
  rw [hskew, S.metric_φ_right]; module

/-- On any nonempty Hausdorff indefinite Sasakian manifold, the exterior derivative `dη` cannot
satisfy `dη(X, Y) = g(φ X, Y)` for all smooth vector fields `X, Y` (since it satisfies
`dη(X, Y) = g(X, φ Y) = -g(φ X, Y)` and every tangent space admits a timelike vector `u ∈ ker η`
with `g(φ u, φ u) = g(u, u) < 0`). -/
theorem not_forall_dEta_eq_metric_φ_left [T2Space M] [Nonempty M]
    (h : S.IsIndefiniteSasakian) :
    ¬ (∀ (X Y : Π x : M, TangentSpace I x),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.dEta X Y x = S.metric x (S.φ x (X x)) (Y x)) := by
  intro hall
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨u, hu_neg, hη⟩ := S.exists_timelike_η_eq_zero x
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I E ∞ (S.φ x u)
  have h1 := hall X Y hX hY x
  have h2 := h.isContactMetric.dEta_eq_neg_metric_φ_left hX hY x
  rw [hXx, hYx, S.metric_φ_φ', hη, mul_zero, sub_zero] at h1 h2
  linarith

end IsIndefiniteSasakian

/-! ### 3. `φ`-Sections, `φ`-Sectional Curvature, and Indefinite Sasakian Space Forms -/

/-- A tangent vector `u ∈ T_x M` generates a **`φ`-section** `span {u, φ u}` if `u` is non-null
(`g(u, u) ≠ 0`) and orthogonal to `ζ` (`η(u) = 0`). -/
def IsPhiSection (x : M) (u : TangentSpace I x) : Prop :=
  S.metric x u u ≠ 0 ∧ S.η x u = 0
theorem isPhiSection_def (x : M) (u : TangentSpace I x) :
    S.IsPhiSection x u ↔ S.metric x u u ≠ 0 ∧ S.η x u = 0 := Iff.rfl
@[simp, grind =] theorem isPhiSection_iff (x : M) (u : TangentSpace I x) :
    S.IsPhiSection x u ↔ S.metric x u u ≠ 0 ∧ S.η x u = 0 := Iff.rfl

/-- For any vector `u` orthogonal to `ζ`, `planeDisc(u, φ u) = g(u, u)²`. -/
theorem planeDisc_φ_eq_sq (x : M) {u : TangentSpace I x} (hη : S.η x u = 0) :
    S.metric.planeDisc x u (S.φ x u) = S.metric x u u ^ 2 := by
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.planeDisc_def, S.metric_φ_φ', hη,
    S.metric_self_φ]; ring

/-- Every `φ`-section `(u, φ u)` is a nondegenerate `2`-plane. -/
theorem IsPhiSection.isNonDegeneratePlane {x : M} {u : TangentSpace I x}
    (hu : S.IsPhiSection x u) : S.metric.IsNonDegeneratePlane x u (S.φ x u) := by
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
    S.planeDisc_φ_eq_sq x hu.2]
  exact pow_ne_zero 2 hu.1

/-- Every tangent space `T_x M` of an indefinite almost contact metric manifold admits a timelike
vector `u` orthogonal to `ζ` (`g(u, u) < 0` and `η(u) = 0`), hence a nondegenerate `φ`-section. -/
theorem exists_timelike_isPhiSection (x : M) :
    ∃ u : TangentSpace I x, S.metric x u u < 0 ∧ S.η x u = 0 ∧ S.IsPhiSection x u := by
  obtain ⟨u, hu, hη⟩ := S.exists_timelike_η_eq_zero x
  exact ⟨u, hu, hη, hu.ne, hη⟩

section SpaceForm

variable [T2Space M]

/-- The **`φ`-sectional curvature** `K(u, φ u)` of a `φ`-section generated by `u ∈ T_x M`. -/
def phiSectionalCurvature (x : M) (u : TangentSpace I x) : ℝ :=
  S.metric.sectionalCurvature S.cov x u (S.φ x u)
theorem phiSectionalCurvature_def (x : M) (u : TangentSpace I x) :
    S.phiSectionalCurvature x u = S.metric.sectionalCurvature S.cov x u (S.φ x u) := by rfl

/-- Explicit quotient formula `K(u, φ u) = g(R(u, φ u) φ u, u) / g(u, u)²` for `u ∈ ker(η_x)`. -/
theorem phiSectionalCurvature_eq_div (x : M) {u : TangentSpace I x} (hη : S.η x u = 0) :
    S.phiSectionalCurvature x u =
      S.metric x (S.cov.curvatureTensor x u (S.φ x u) (S.φ x u)) u / (S.metric x u u ^ 2) := by
  rw [phiSectionalCurvature_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.sectionalCurvature_def,
    S.planeDisc_φ_eq_sq x hη]

/-- Scaling invariance `K(r • u, φ(r • u)) = K(u, φ u)` for `r ≠ 0`. -/
theorem phiSectionalCurvature_smul (x : M) {r : ℝ} (hr : r ≠ 0) (u : TangentSpace I x) :
    S.phiSectionalCurvature x (r • u) = S.phiSectionalCurvature x u := by
  rw [phiSectionalCurvature_def, map_smul, S.metric.sectionalCurvature_smul_left S.cov x hr,
    S.isMetricCompatible.sectionalCurvature_smul_right x hr, ← phiSectionalCurvature_def]

/-- An indefinite almost contact metric manifold is an **indefinite Sasakian space form** `M̄(c)`
of constant `φ`-sectional curvature `c : ℝ` if it is indefinite Sasakian and its Levi-Civita
curvature tensor `R` satisfies
`4 R(u, v) w = (c + 3)(g(v, w) u - g(u, w) v) + (c - 1)(η(u) η(w) v - η(v) η(w) u +
  g(u, w) η(v) ζ - g(v, w) η(u) ζ + g(φ v, w) φ u - g(φ u, w) φ v - 2 g(φ u, v) φ w)`. -/
def IsIndefiniteSasakianSpaceForm (c : ℝ) : Prop :=
  S.IsIndefiniteSasakian ∧
    ∀ (x : M) (u v w : TangentSpace I x),
      (4 : ℝ) • S.cov.curvatureTensor x u v w =
        (c + 3) • (S.metric x v w • u - S.metric x u w • v) +
          (c - 1) • ((S.η x u * S.η x w) • v - (S.η x v * S.η x w) • u +
            (S.metric x u w * S.η x v) • S.ζ x - (S.metric x v w * S.η x u) • S.ζ x +
            S.metric x (S.φ x v) w • S.φ x u - S.metric x (S.φ x u) w • S.φ x v -
            (2 * S.metric x (S.φ x u) v) • S.φ x w)

theorem isIndefiniteSasakianSpaceForm_def (c : ℝ) :
    S.IsIndefiniteSasakianSpaceForm c ↔
      S.IsIndefiniteSasakian ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          (4 : ℝ) • S.cov.curvatureTensor x u v w =
            (c + 3) • (S.metric x v w • u - S.metric x u w • v) +
              (c - 1) • ((S.η x u * S.η x w) • v - (S.η x v * S.η x w) • u +
                (S.metric x u w * S.η x v) • S.ζ x - (S.metric x v w * S.η x u) • S.ζ x +
                S.metric x (S.φ x v) w • S.φ x u - S.metric x (S.φ x u) w • S.φ x v -
                (2 * S.metric x (S.φ x u) v) • S.φ x w) := Iff.rfl

namespace IsIndefiniteSasakianSpaceForm

variable {S} {c : ℝ}

theorem isIndefiniteSasakian (h : S.IsIndefiniteSasakianSpaceForm c) : S.IsIndefiniteSasakian :=
  h.1

/-- Four-times curvature tensor formula (`4 • R(u, v) w = ...`) with `ℕ`-scalar multiplication. -/
theorem four_nsmul_curvatureTensor_eq (h : S.IsIndefiniteSasakianSpaceForm c)
    (x : M) (u v w : TangentSpace I x) :
    4 • S.cov.curvatureTensor x u v w =
      (c + 3) • (S.metric x v w • u - S.metric x u w • v) +
        (c - 1) • ((S.η x u * S.η x w) • v - (S.η x v * S.η x w) • u +
          (S.metric x u w * S.η x v) • S.ζ x - (S.metric x v w * S.η x u) • S.ζ x +
          S.metric x (S.φ x v) w • S.φ x u - S.metric x (S.φ x u) w • S.φ x v -
          (2 * S.metric x (S.φ x u) v) • S.φ x w) := by
  simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℝ 4
    (S.cov.curvatureTensor x u v w)).symm.trans (h.2 x u v w)

/-- Divided-by-`4` curvature tensor formula for an indefinite Sasakian space form `M̄(c)`. -/
theorem curvatureTensor_eq (h : S.IsIndefiniteSasakianSpaceForm c)
    (x : M) (u v w : TangentSpace I x) :
    S.cov.curvatureTensor x u v w =
      ((c + 3) / 4) • (S.metric x v w • u - S.metric x u w • v) +
        ((c - 1) / 4) • ((S.η x u * S.η x w) • v - (S.η x v * S.η x w) • u +
          (S.metric x u w * S.η x v) • S.ζ x - (S.metric x v w * S.η x u) • S.ζ x +
          S.metric x (S.φ x v) w • S.φ x u - S.metric x (S.φ x u) w • S.φ x v -
          (2 * S.metric x (S.φ x u) v) • S.φ x w) := by
  have h4 := congrArg ((1 / 4 : ℝ) • ·) (h.2 x u v w)
  rw [smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul] at h4
  rw [h4]; module

/-- Specialization of `curvatureTensor_eq` to `c = -3`. -/
theorem curvatureTensor_eq_of_neg_three (h : S.IsIndefiniteSasakianSpaceForm (-3))
    (x : M) (u v w : TangentSpace I x) :
    S.cov.curvatureTensor x u v w =
      -(S.η x u * S.η x w) • v + (S.η x v * S.η x w) • u -
        (S.metric x u w * S.η x v) • S.ζ x + (S.metric x v w * S.η x u) • S.ζ x -
        S.metric x (S.φ x v) w • S.φ x u + S.metric x (S.φ x u) w • S.φ x v +
        (2 * S.metric x (S.φ x u) v) • S.φ x w := by
  rw [h.curvatureTensor_eq x u v w]; module

/-- On any indefinite Sasakian space form `M̄(c)`, `R(u, v) ζ = η(v) • u - η(u) • v`. -/
theorem curvatureTensor_ζ (h : S.IsIndefiniteSasakianSpaceForm c)
    (x : M) (u v : TangentSpace I x) :
    S.cov.curvatureTensor x u v (S.ζ x) = S.η x v • u - S.η x u • v := by
  rw [h.curvatureTensor_eq x u v (S.ζ x), S.metric_ζ_right, S.metric_ζ_right, S.η_ζ, S.φ_ζ,
    S.metric_φ_ζ, S.metric_φ_ζ]; module

/-- Every `φ`-section on an indefinite Sasakian space form `M̄(c)` has `φ`-sectional curvature `c`.
-/
theorem phiSectionalCurvature_eq (h : S.IsIndefiniteSasakianSpaceForm c)
    {x : M} {u : TangentSpace I x} (hu : S.IsPhiSection x u) :
    S.phiSectionalCurvature x u = c := by
  have hη : S.η x u = 0 := hu.2
  have hR : S.cov.curvatureTensor x u (S.φ x u) (S.φ x u) = (c * S.metric x u u) • u := by
    rw [h.curvatureTensor_eq x u (S.φ x u) (S.φ x u)]
    simp only [hη, S.η_φ, S.φ_apply_φ, S.metric_φ_φ', S.metric_self_φ, map_neg, neg_apply,
      neg_zero, mul_zero, sub_zero, zero_smul, add_zero, smul_neg]; module
  rw [S.phiSectionalCurvature_eq_div x hη, hR, map_smul, smul_apply, smul_eq_mul,
    show c * S.metric x u u * S.metric x u u = c * (S.metric x u u ^ 2) by ring,
    mul_div_cancel_right₀ c (pow_ne_zero 2 hu.1)]

/-- On any nonempty indefinite Sasakian space form, the constant `c` is uniquely determined. -/
theorem unique_constant [Nonempty M] {c₁ c₂ : ℝ}
    (h₁ : S.IsIndefiniteSasakianSpaceForm c₁) (h₂ : S.IsIndefiniteSasakianSpaceForm c₂) :
    c₁ = c₂ := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨u, -, -, hu⟩ := S.exists_timelike_isPhiSection x
  rw [← h₁.phiSectionalCurvature_eq hu, ← h₂.phiSectionalCurvature_eq hu]

end IsIndefiniteSasakianSpaceForm

end SpaceForm

end Core

end IndefiniteAlmostContactMetricStructure

end Papers.arxiv_1911_02956

end
