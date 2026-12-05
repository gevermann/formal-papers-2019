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

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Geodesic $(\alpha, E)$-Invex Sets, $(\alpha, E)$-Preinvex, and $(\alpha, E)$-Invex Functions

Core definitions, canonical unique-geodesic selectors, completeness characterizations via the
Riemannian exponential map, and special-case reductions from Sections 2 and 3 of:

Absos Ali Shaikh, Chandan Kumar Mondal, and Ravi P. Agarwal, *Some properties of geodesic
$(\alpha, E)$-preinvex functions on a Riemannian manifold*, `arXiv:1905.08182v2`.

## Main declarations

* `Papers.arxiv_1905_08182.IsGeodesicConvex`: geodesic convexity of a real-valued function on a
  Riemannian manifold (Definition 2.1).
* `Papers.arxiv_1905_08182.IsGeodesicInvexSet`, `Papers.arxiv_1905_08182.IsGeodesicPreinvexOn`,
  `Papers.arxiv_1905_08182.IsGeodesicInvexOn`: Barani–Pouryayevali geodesic invex sets, geodesic
  preinvex functions, and geodesic invex functions (Definitions 2.2 and 2.3).
* `Papers.arxiv_1905_08182.IsGeodesicAlphaEInvexSet`: geodesic $(\alpha, E)$-invex subsets of a
  Riemannian manifold (Definition 3.1), together with the canonical selector
  `IsGeodesicAlphaEInvexSet.uniqueGeodesic`, exponential-map characterization
  `isGeodesicAlphaEInvexSet_iff_riemannianExp` on complete Riemannian manifolds, and reductions
  `IsGeodesicAlphaInvexSet` and `IsGeodesicEInvexSet`.
* `Papers.arxiv_1905_08182.IsGeodesicAlphaEPreinvexOn`: geodesic $(\alpha, E)$-preinvex functions
  (Definition 3.2).
* `Papers.arxiv_1905_08182.IsGeodesicAlphaEInvexOn`: geodesic $(\alpha, E)$-invex functions
  (Definition 3.3).

## Source correspondence

Anchored to `main.tex` (`arXiv:1905.08182v2`):
* Section 2 (lines 77–93): `IsGeodesicConvex`, `IsGeodesicInvexSet`, `IsGeodesicInvexOn`,
  `IsGeodesicPreinvexOn`.
* Section 3 (lines 94–110): `IsGeodesicAlphaEInvexSet`, `IsGeodesicAlphaInvexSet`,
  `IsGeodesicEInvexSet`, `IsGeodesicAlphaEPreinvexOn`, `IsGeodesicAlphaEInvexOn`.

## Formalization notes

None in this module (Section 3 and 4 discrepancies are documented in
`Papers/arxiv_1905_08182/README.md`).
-/

@[expose] public section

open Bundle Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1905_08182

section BasicDefinitions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Geodesic convexity and geodesic invexity (Section 2) -/

variable (I) in
/-- A real-valued function `f : M → ℝ` on a Riemannian manifold is **geodesically convex**
if `f (γ t) ≤ (1 - t) * f (γ 0) + t * f (γ 1)` for every geodesic `γ` on `[0, 1]` and every
`t ∈ [0, 1]`. -/
def IsGeodesicConvex (f : M → ℝ) : Prop :=
  ∀ γ : ℝ → M, IsGeodesicCurveOn I γ (Icc 0 1) → ∀ t ∈ Icc (0 : ℝ) 1,
    f (γ t) ≤ (1 - t) * f (γ 0) + t * f (γ 1)

/-- Unfolding identity for `IsGeodesicConvex`. -/
theorem isGeodesicConvex_def (f : M → ℝ) :
    IsGeodesicConvex I f ↔
      ∀ γ : ℝ → M, IsGeodesicCurveOn I γ (Icc 0 1) → ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) ≤ (1 - t) * f (γ 0) + t * f (γ 1) :=
  Iff.rfl

/-- Characterization of `IsGeodesicConvex`. -/
@[simp]
theorem isGeodesicConvex_iff (f : M → ℝ) :
    IsGeodesicConvex I f ↔
      ∀ γ : ℝ → M, IsGeodesicCurveOn I γ (Icc 0 1) → ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) ≤ (1 - t) * f (γ 0) + t * f (γ 1) :=
  Iff.rfl

variable (I) in
/-- A nonempty subset `S` of a Riemannian manifold `M` is a **geodesic invex set** with respect
to `η : (x y : M) → T_y M` if for every `x, y ∈ S`, there exists a unique geodesic `γ : [0, 1] → M`
starting at `y` with initial velocity `η x y` and staying in `S` for all `t ∈ [0, 1]`. -/
def IsGeodesicInvexSet (η : (x y : M) → TangentSpace I y) (S : Set M) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S,
    (∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc 0 1) y (η x y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) ∧
    ∀ γ₁ γ₂ : ℝ → M,
      IsGeodesicCurveOnFrom I γ₁ (Icc 0 1) y (η x y) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ S) →
      IsGeodesicCurveOnFrom I γ₂ (Icc 0 1) y (η x y) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ S) →
      EqOn γ₁ γ₂ (Icc 0 1)

/-- Unfolding identity for `IsGeodesicInvexSet`. -/
theorem isGeodesicInvexSet_def (η : (x y : M) → TangentSpace I y) (S : Set M) :
    IsGeodesicInvexSet I η S ↔
      S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S,
        (∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc 0 1) y (η x y) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) ∧
        ∀ γ₁ γ₂ : ℝ → M,
          IsGeodesicCurveOnFrom I γ₁ (Icc 0 1) y (η x y) →
          (∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ S) →
          IsGeodesicCurveOnFrom I γ₂ (Icc 0 1) y (η x y) →
          (∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ S) →
          EqOn γ₁ γ₂ (Icc 0 1) :=
  Iff.rfl

/-! ### 2. Geodesic $(\alpha, E)$-invex sets (Section 3) -/

variable (I) in
/-- A nonempty subset `S` of a Riemannian manifold `M` is a **geodesic $(\alpha, E)$-invex set**
with respect to `η : (x y : M) → T_y M`, a nowhere-vanishing bifunction `α : M → M → ℝ`, and a
self-map `Emap : M → M`, if for every `x, y ∈ S`, there exists a unique geodesic `γ : [0, 1] → M`
starting at `Emap y` with initial velocity `α (Emap x) (Emap y) • η (Emap x) (Emap y)` and staying
in `S` for all `t ∈ [0, 1]`. -/
def IsGeodesicAlphaEInvexSet (η : (x y : M) → TangentSpace I y)
    (α : M → M → ℝ) (Emap : M → M) (S : Set M) : Prop :=
  (∀ x y, α x y ≠ 0) ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S,
    (∃ γ : ℝ → M,
      IsGeodesicCurveOnFrom I γ (Icc 0 1) (Emap y) (α (Emap x) (Emap y) • η (Emap x) (Emap y)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) ∧
    ∀ γ₁ γ₂ : ℝ → M,
      IsGeodesicCurveOnFrom I γ₁ (Icc 0 1) (Emap y) (α (Emap x) (Emap y) • η (Emap x) (Emap y)) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ S) →
      IsGeodesicCurveOnFrom I γ₂ (Icc 0 1) (Emap y) (α (Emap x) (Emap y) • η (Emap x) (Emap y)) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ S) →
      EqOn γ₁ γ₂ (Icc 0 1)

/-- Unfolding identity for `IsGeodesicAlphaEInvexSet`. -/
theorem isGeodesicAlphaEInvexSet_def (η : (x y : M) → TangentSpace I y)
    (α : M → M → ℝ) (Emap : M → M) (S : Set M) :
    IsGeodesicAlphaEInvexSet I η α Emap S ↔
      (∀ x y, α x y ≠ 0) ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S,
        (∃ γ : ℝ → M,
          IsGeodesicCurveOnFrom I γ (Icc 0 1) (Emap y)
            (α (Emap x) (Emap y) • η (Emap x) (Emap y)) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) ∧
        ∀ γ₁ γ₂ : ℝ → M,
          IsGeodesicCurveOnFrom I γ₁ (Icc 0 1) (Emap y)
            (α (Emap x) (Emap y) • η (Emap x) (Emap y)) →
          (∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ S) →
          IsGeodesicCurveOnFrom I γ₂ (Icc 0 1) (Emap y)
            (α (Emap x) (Emap y) • η (Emap x) (Emap y)) →
          (∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ S) →
          EqOn γ₁ γ₂ (Icc 0 1) :=
  Iff.rfl

section AlphaEInvexSetAPI

variable {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M}

/-- The bifunction `α` of a geodesic `(α, E)`-invex set never vanishes. -/
theorem IsGeodesicAlphaEInvexSet.alpha_ne_zero (hS : IsGeodesicAlphaEInvexSet I η α Emap S)
    (x y : M) : α x y ≠ 0 :=
  hS.1 x y

/-- A geodesic `(α, E)`-invex set is nonempty. -/
theorem IsGeodesicAlphaEInvexSet.nonempty (hS : IsGeodesicAlphaEInvexSet I η α Emap S) :
    S.Nonempty :=
  hS.2.1

/-- The canonical geodesic `γ_{E(x), E(y)} : [0, 1] → M` associated to `x, y ∈ S` in a geodesic
`(α, E)`-invex set `S`. -/
def IsGeodesicAlphaEInvexSet.uniqueGeodesic (hS : IsGeodesicAlphaEInvexSet I η α Emap S)
    {x y : M} (hx : x ∈ S) (hy : y ∈ S) : ℝ → M :=
  (hS.2.2 x hx y hy).1.choose

/-- Unfolding identity for `IsGeodesicAlphaEInvexSet.uniqueGeodesic`. -/
theorem IsGeodesicAlphaEInvexSet.uniqueGeodesic_def (hS : IsGeodesicAlphaEInvexSet I η α Emap S)
    {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    hS.uniqueGeodesic hx hy = (hS.2.2 x hx y hy).1.choose :=
  rfl

/-- `hS.uniqueGeodesic hx hy` is a geodesic on `[0, 1]` starting at `Emap y` with initial velocity
`α (Emap x) (Emap y) • η (Emap x) (Emap y)`. -/
theorem IsGeodesicAlphaEInvexSet.uniqueGeodesic_isGeodesicCurveOnFrom
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    IsGeodesicCurveOnFrom I (hS.uniqueGeodesic hx hy) (Icc 0 1) (Emap y)
      (α (Emap x) (Emap y) • η (Emap x) (Emap y)) :=
  (hS.2.2 x hx y hy).1.choose_spec.1

/-- `hS.uniqueGeodesic hx hy` is a geodesic on `[0, 1]`. -/
theorem IsGeodesicAlphaEInvexSet.uniqueGeodesic_isGeodesicCurveOn
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    IsGeodesicCurveOn I (hS.uniqueGeodesic hx hy) (Icc 0 1) :=
  (hS.uniqueGeodesic_isGeodesicCurveOnFrom hx hy).isGeodesicCurveOn

/-- At `t = 0`, `hS.uniqueGeodesic hx hy` evaluates to `Emap y`. -/
@[simp]
theorem IsGeodesicAlphaEInvexSet.uniqueGeodesic_zero
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    hS.uniqueGeodesic hx hy 0 = Emap y :=
  (hS.uniqueGeodesic_isGeodesicCurveOnFrom hx hy).base_eq

/-- At `t = 0`, the velocity of `hS.uniqueGeodesic hx hy` within `[0, 1]` is
`α (Emap x) (Emap y) • η (Emap x) (Emap y)`. -/
@[simp]
theorem IsGeodesicAlphaEInvexSet.uniqueGeodesic_velocity_zero
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    curveVelocityWithin I (hS.uniqueGeodesic hx hy) (Icc 0 1) 0 =
      α (Emap x) (Emap y) • η (Emap x) (Emap y) :=
  (hS.uniqueGeodesic_isGeodesicCurveOnFrom hx hy).velocity_eq

/-- Every point on `hS.uniqueGeodesic hx hy` for `t ∈ [0, 1]` lies in `S`. -/
theorem IsGeodesicAlphaEInvexSet.uniqueGeodesic_mem
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S) {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hS.uniqueGeodesic hx hy t ∈ S :=
  (hS.2.2 x hx y hy).1.choose_spec.2 t ht

/-- Any geodesic on `[0, 1]` with the same initial data staying in `S` agrees on `[0, 1]` with
`hS.uniqueGeodesic hx hy`. -/
theorem IsGeodesicAlphaEInvexSet.uniqueGeodesic_eq
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S) {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    {γ : ℝ → M}
    (hγ : IsGeodesicCurveOnFrom I γ (Icc 0 1) (Emap y)
      (α (Emap x) (Emap y) • η (Emap x) (Emap y)))
    (hγS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) :
    EqOn γ (hS.uniqueGeodesic hx hy) (Icc 0 1) :=
  (hS.2.2 x hx y hy).2 γ (hS.uniqueGeodesic hx hy) hγ hγS
    (hS.uniqueGeodesic_isGeodesicCurveOnFrom hx hy)
    (fun _ ht ↦ hS.uniqueGeodesic_mem hx hy ht)

/-- Any geodesic `(α, E)`-invex set is mapped into itself by `Emap`. -/
theorem IsGeodesicAlphaEInvexSet.apply_mem
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S) {y : M} (hy : y ∈ S) :
    Emap y ∈ S := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  simpa only [hS.uniqueGeodesic_zero hy hy] using hS.uniqueGeodesic_mem hy hy h0

end AlphaEInvexSetAPI

/-! ### 3. Special-case reductions of geodesic $(\alpha, E)$-invex sets -/

/-- When `α ≡ 1` and `Emap = id`, geodesic `(α, E)`-invex sets coincide with Barani–Pouryayevali
geodesic invex sets. -/
theorem isGeodesicInvexSet_iff_isGeodesicAlphaEInvexSet
    (η : (x y : M) → TangentSpace I y) (S : Set M) :
    IsGeodesicInvexSet I η S ↔ IsGeodesicAlphaEInvexSet I η (fun _ _ ↦ 1) id S := by
  simp only [IsGeodesicInvexSet, IsGeodesicAlphaEInvexSet, id_eq, one_smul]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun _ _ ↦ one_ne_zero, hne, h⟩, fun ⟨_, hne, h⟩ ↦ ⟨hne, h⟩⟩

variable (I) in
/-- A subset `S ⊆ M` is a **geodesic $\alpha$-invex set** (Agarwal et al.) when it is a geodesic
`(α, id)`-invex set. -/
def IsGeodesicAlphaInvexSet (η : (x y : M) → TangentSpace I y)
    (α : M → M → ℝ) (S : Set M) : Prop :=
  IsGeodesicAlphaEInvexSet I η α id S

/-- Unfolding identity for `IsGeodesicAlphaInvexSet`. -/
theorem isGeodesicAlphaInvexSet_def (η : (x y : M) → TangentSpace I y)
    (α : M → M → ℝ) (S : Set M) :
    IsGeodesicAlphaInvexSet I η α S ↔ IsGeodesicAlphaEInvexSet I η α id S :=
  Iff.rfl

variable (I) in
/-- A subset `S ⊆ M` is a **geodesic $E$-invex set** (Kumari–Jayswal) when it is a geodesic
`(1, E)`-invex set. -/
def IsGeodesicEInvexSet (η : (x y : M) → TangentSpace I y)
    (Emap : M → M) (S : Set M) : Prop :=
  IsGeodesicAlphaEInvexSet I η (fun _ _ ↦ 1) Emap S

/-- Unfolding identity for `IsGeodesicEInvexSet`. -/
theorem isGeodesicEInvexSet_def (η : (x y : M) → TangentSpace I y)
    (Emap : M → M) (S : Set M) :
    IsGeodesicEInvexSet I η Emap S ↔ IsGeodesicAlphaEInvexSet I η (fun _ _ ↦ 1) Emap S :=
  Iff.rfl

/-! ### 4. Geodesic $(\alpha, E)$-preinvex and $(\alpha, E)$-invex functions (Section 3) -/

variable (I) in
/-- A function `f : M → ℝ` is **geodesic $(\alpha, E)$-preinvex** on `S` with respect to `η` and
`α` if `S` is a geodesic `(α, E)`-invex set and `f (γ t) ≤ t * f (Emap x) + (1 - t) * f (Emap y)`
for every `x, y ∈ S`, every geodesic `γ : [0, 1] → M` from `Emap y` with velocity
`α (Emap x) (Emap y) • η (Emap x) (Emap y)` staying in `S`, and every `t ∈ [0, 1]`. -/
def IsGeodesicAlphaEPreinvexOn (η : (x y : M) → TangentSpace I y)
    (α : M → M → ℝ) (Emap : M → M) (S : Set M) (f : M → ℝ) : Prop :=
  IsGeodesicAlphaEInvexSet I η α Emap S ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ γ : ℝ → M,
      IsGeodesicCurveOnFrom I γ (Icc 0 1) (Emap y) (α (Emap x) (Emap y) • η (Emap x) (Emap y)) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) →
      ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ≤ t * f (Emap x) + (1 - t) * f (Emap y)

/-- Unfolding identity for `IsGeodesicAlphaEPreinvexOn`. -/
theorem isGeodesicAlphaEPreinvexOn_def (η : (x y : M) → TangentSpace I y)
    (α : M → M → ℝ) (Emap : M → M) (S : Set M) (f : M → ℝ) :
    IsGeodesicAlphaEPreinvexOn I η α Emap S f ↔
      IsGeodesicAlphaEInvexSet I η α Emap S ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ γ : ℝ → M,
          IsGeodesicCurveOnFrom I γ (Icc 0 1) (Emap y)
            (α (Emap x) (Emap y) • η (Emap x) (Emap y)) →
          (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) →
          ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ≤ t * f (Emap x) + (1 - t) * f (Emap y) :=
  Iff.rfl

/-- The underlying set of a geodesic `(α, E)`-preinvex function is a geodesic `(α, E)`-invex set. -/
theorem IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEPreinvexOn I η α Emap S f) :
    IsGeodesicAlphaEInvexSet I η α Emap S :=
  hf.1

/-- Evaluation of the geodesic `(α, E)`-preinvexity inequality along `uniqueGeodesic`. -/
theorem IsGeodesicAlphaEPreinvexOn.apply_uniqueGeodesic
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEPreinvexOn I η α Emap S f) {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f (hf.isGeodesicAlphaEInvexSet.uniqueGeodesic hx hy t) ≤
      t * f (Emap x) + (1 - t) * f (Emap y) :=
  hf.2 x hx y hy (hf.isGeodesicAlphaEInvexSet.uniqueGeodesic hx hy)
    (hf.isGeodesicAlphaEInvexSet.uniqueGeodesic_isGeodesicCurveOnFrom hx hy)
    (fun _ hs ↦ hf.isGeodesicAlphaEInvexSet.uniqueGeodesic_mem hx hy hs) t ht

/-- Geodesic `(α, E)`-preinvexity is equivalent to the preinvexity inequality along the canonical
`uniqueGeodesic`. -/
theorem isGeodesicAlphaEPreinvexOn_iff_uniqueGeodesic
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ} :
    IsGeodesicAlphaEPreinvexOn I η α Emap S f ↔
      ∃ hS : IsGeodesicAlphaEInvexSet I η α Emap S,
        ∀ (x : M) (hx : x ∈ S) (y : M) (hy : y ∈ S) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
          f (hS.uniqueGeodesic hx hy t) ≤ t * f (Emap x) + (1 - t) * f (Emap y) := by
  refine ⟨fun hf ↦ ⟨hf.1, fun x hx y hy t ht ↦ hf.apply_uniqueGeodesic hx hy ht⟩, ?_⟩
  rintro ⟨hS, h⟩
  refine ⟨hS, fun x hx y hy γ hγ hγS t ht ↦ ?_⟩
  rw [hS.uniqueGeodesic_eq hx hy hγ hγS ht]
  exact h x hx y hy t ht

variable (I) in
/-- A function `f : M → ℝ` is **geodesic $\eta$-preinvex** on `S` (Barani–Pouryayevali) when it
is geodesic `(1, id)`-preinvex on `S`. -/
def IsGeodesicPreinvexOn (η : (x y : M) → TangentSpace I y) (S : Set M) (f : M → ℝ) : Prop :=
  IsGeodesicAlphaEPreinvexOn I η (fun _ _ ↦ 1) id S f

/-- Unfolding identity for `IsGeodesicPreinvexOn`. -/
theorem isGeodesicPreinvexOn_def (η : (x y : M) → TangentSpace I y) (S : Set M) (f : M → ℝ) :
    IsGeodesicPreinvexOn I η S f ↔ IsGeodesicAlphaEPreinvexOn I η (fun _ _ ↦ 1) id S f :=
  Iff.rfl

/-- Characterization of Barani–Pouryayevali geodesic `η`-preinvexity (Definition 2.3): `S` is a
geodesic invex set with respect to `η` and `f (γ t) ≤ t * f x + (1 - t) * f y` along the unique
geodesic `γ` from `y` with initial velocity `η x y`. -/
theorem isGeodesicPreinvexOn_iff (η : (x y : M) → TangentSpace I y) (S : Set M) (f : M → ℝ) :
    IsGeodesicPreinvexOn I η S f ↔
      IsGeodesicInvexSet I η S ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ γ : ℝ → M,
          IsGeodesicCurveOnFrom I γ (Icc 0 1) y (η x y) →
          (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) →
          ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ≤ t * f x + (1 - t) * f y := by
  rw [isGeodesicPreinvexOn_def, isGeodesicAlphaEPreinvexOn_def,
    ← isGeodesicInvexSet_iff_isGeodesicAlphaEInvexSet]
  simp only [id_eq, one_smul]

variable (I) in
/-- A differentiable function `f : M → ℝ` on an open geodesic `(α, E)`-invex set `S` is
**geodesic $(\alpha, E)$-invex** on `S` if
`df_{E(y)}(α(E(x), E(y)) η(E(x), E(y))) ≤ f(E(x)) - f(E(y))` for all `x, y ∈ S`. -/
def IsGeodesicAlphaEInvexOn (η : (x y : M) → TangentSpace I y)
    (α : M → M → ℝ) (Emap : M → M) (S : Set M) (f : M → ℝ) : Prop :=
  IsOpen S ∧ IsGeodesicAlphaEInvexSet I η α Emap S ∧ MDifferentiableOn I 𝓘(ℝ, ℝ) f S ∧
    ∀ x ∈ S, ∀ y ∈ S,
      mvfderiv I f (Emap y) (α (Emap x) (Emap y) • η (Emap x) (Emap y)) ≤
        f (Emap x) - f (Emap y)

/-- Unfolding identity for `IsGeodesicAlphaEInvexOn`. -/
theorem isGeodesicAlphaEInvexOn_def (η : (x y : M) → TangentSpace I y)
    (α : M → M → ℝ) (Emap : M → M) (S : Set M) (f : M → ℝ) :
    IsGeodesicAlphaEInvexOn I η α Emap S f ↔
      IsOpen S ∧ IsGeodesicAlphaEInvexSet I η α Emap S ∧ MDifferentiableOn I 𝓘(ℝ, ℝ) f S ∧
        ∀ x ∈ S, ∀ y ∈ S,
          mvfderiv I f (Emap y) (α (Emap x) (Emap y) • η (Emap x) (Emap y)) ≤
            f (Emap x) - f (Emap y) :=
  Iff.rfl

/-- The domain of a geodesic `(α, E)`-invex function is open. -/
theorem IsGeodesicAlphaEInvexOn.isOpen
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEInvexOn I η α Emap S f) : IsOpen S :=
  hf.1

/-- The domain of a geodesic `(α, E)`-invex function is a geodesic `(α, E)`-invex set. -/
theorem IsGeodesicAlphaEInvexOn.isGeodesicAlphaEInvexSet
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEInvexOn I η α Emap S f) :
    IsGeodesicAlphaEInvexSet I η α Emap S :=
  hf.2.1

/-- A geodesic `(α, E)`-invex function is differentiable on `S`. -/
theorem IsGeodesicAlphaEInvexOn.mdifferentiableOn
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEInvexOn I η α Emap S f) :
    MDifferentiableOn I 𝓘(ℝ, ℝ) f S :=
  hf.2.2.1

/-- The first-order geodesic `(α, E)`-invexity inequality at every `x, y ∈ S`. -/
theorem IsGeodesicAlphaEInvexOn.mvfderiv_le
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} {f : M → ℝ}
    (hf : IsGeodesicAlphaEInvexOn I η α Emap S f) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    mvfderiv I f (Emap y) (α (Emap x) (Emap y) • η (Emap x) (Emap y)) ≤
      f (Emap x) - f (Emap y) :=
  hf.2.2.2 x hx y hy

variable (I) in
/-- A differentiable function `f : M → ℝ` on an open geodesic invex set `S` is **geodesic
$\eta$-invex** on `S` (Barani–Pouryayevali) when it is geodesic `(1, id)`-invex on `S`. -/
def IsGeodesicInvexOn (η : (x y : M) → TangentSpace I y) (S : Set M) (f : M → ℝ) : Prop :=
  IsGeodesicAlphaEInvexOn I η (fun _ _ ↦ 1) id S f

/-- Unfolding identity for `IsGeodesicInvexOn`. -/
theorem isGeodesicInvexOn_def (η : (x y : M) → TangentSpace I y) (S : Set M) (f : M → ℝ) :
    IsGeodesicInvexOn I η S f ↔ IsGeodesicAlphaEInvexOn I η (fun _ _ ↦ 1) id S f :=
  Iff.rfl

/-- Characterization of Barani–Pouryayevali geodesic `η`-invexity (Definition 2.3): `S` is an open
geodesic invex set with respect to `η`, `f` is differentiable on `S`, and
`df_y (η x y) ≤ f x - f y` for all `x, y ∈ S`. -/
theorem isGeodesicInvexOn_iff (η : (x y : M) → TangentSpace I y) (S : Set M) (f : M → ℝ) :
    IsGeodesicInvexOn I η S f ↔
      IsOpen S ∧ IsGeodesicInvexSet I η S ∧ MDifferentiableOn I 𝓘(ℝ, ℝ) f S ∧
        ∀ x ∈ S, ∀ y ∈ S, mvfderiv I f y (η x y) ≤ f x - f y := by
  rw [isGeodesicInvexOn_def, isGeodesicAlphaEInvexOn_def,
    ← isGeodesicInvexSet_iff_isGeodesicAlphaEInvexSet]
  simp only [id_eq, one_smul]

end BasicDefinitions

/-! ### 5. Completeness characterization via the Riemannian exponential map -/

section CompleteManifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- On a complete smooth Riemannian manifold, `S` is a geodesic `(α, E)`-invex set if and only if
`α` is nowhere zero, `S` is nonempty, and for all `x, y ∈ S` and `t ∈ [0, 1]`, the radial
exponential segment `exp_{E(y)}(t • (α(E(x), E(y)) • η(E(x), E(y))))` lies in `S`. -/
theorem isGeodesicAlphaEInvexSet_iff_riemannianExp
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M} :
    IsGeodesicAlphaEInvexSet I η α Emap S ↔
      (∀ x y, α x y ≠ 0) ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
        riemannianExp I M (Emap y) (t • (α (Emap x) (Emap y) • η (Emap x) (Emap y))) ∈ S := by
  refine ⟨fun hS ↦ ⟨hS.1, hS.2.1, fun x hx y hy t ht ↦ ?_⟩, ?_⟩
  · set v := α (Emap x) (Emap y) • η (Emap x) (Emap y)
    have hmax := isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) (Emap y) v
    have hmax01 : IsGeodesicCurveOnFrom I (maximalGeodesic I M (Emap y) v) (Icc 0 1) (Emap y) v :=
      hmax.mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _) ⟨le_rfl, zero_le_one⟩
    have heq : EqOn (maximalGeodesic I M (Emap y) v) (hS.uniqueGeodesic hx hy) (Icc 0 1) :=
      hmax01.isGeodesicCurveOn.eqOn_of_curveVelocityLiftWithin_eq
        (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) isPreconnected_Icc ⟨le_rfl, zero_le_one⟩ (by
          simp only [curveVelocityLiftWithin_apply]
          exact hmax01.initial_eq.trans
            (hS.uniqueGeodesic_isGeodesicCurveOnFrom hx hy).initial_eq.symm)
    rw [riemannianExp_smul, heq ht]
    exact hS.uniqueGeodesic_mem hx hy ht
  · rintro ⟨hα, hne, hexp⟩
    refine ⟨hα, hne, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
    · set v := α (Emap x) (Emap y) • η (Emap x) (Emap y)
      refine ⟨maximalGeodesic I M (Emap y) v,
        (isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) (Emap y) v).mono
          (uniqueDiffOn_Icc zero_lt_one) (subset_univ _) ⟨le_rfl, zero_le_one⟩,
        fun t ht ↦ ?_⟩
      rw [← riemannianExp_smul]
      exact hexp x hx y hy t ht
    · intro γ₁ γ₂ hγ₁ _ hγ₂ _
      exact hγ₁.isGeodesicCurveOn.eqOn_of_curveVelocityLiftWithin_eq hγ₂.isGeodesicCurveOn
        isPreconnected_Icc ⟨le_rfl, zero_le_one⟩ (by
          simp only [curveVelocityLiftWithin_apply]
          exact hγ₁.initial_eq.trans hγ₂.initial_eq.symm)

/-- On a complete smooth Riemannian manifold, `hS.uniqueGeodesic hx hy t` equals
`riemannianExp I M (Emap y) (t • (α (Emap x) (Emap y) • η (Emap x) (Emap y)))` for `t ∈ [0, 1]`. -/
theorem IsGeodesicAlphaEInvexSet.uniqueGeodesic_eq_riemannianExp
    {η : (x y : M) → TangentSpace I y} {α : M → M → ℝ} {Emap : M → M} {S : Set M}
    (hS : IsGeodesicAlphaEInvexSet I η α Emap S) {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hS.uniqueGeodesic hx hy t =
      riemannianExp I M (Emap y) (t • (α (Emap x) (Emap y) • η (Emap x) (Emap y))) := by
  set v := α (Emap x) (Emap y) • η (Emap x) (Emap y)
  have hmax01 : IsGeodesicCurveOnFrom I (maximalGeodesic I M (Emap y) v) (Icc 0 1) (Emap y) v :=
    (isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) (Emap y) v).mono
      (uniqueDiffOn_Icc zero_lt_one) (subset_univ _) ⟨le_rfl, zero_le_one⟩
  have heq : EqOn (maximalGeodesic I M (Emap y) v) (hS.uniqueGeodesic hx hy) (Icc 0 1) :=
    hmax01.isGeodesicCurveOn.eqOn_of_curveVelocityLiftWithin_eq
      (hS.uniqueGeodesic_isGeodesicCurveOn hx hy) isPreconnected_Icc ⟨le_rfl, zero_le_one⟩ (by
        simp only [curveVelocityLiftWithin_apply]
        exact hmax01.initial_eq.trans
          (hS.uniqueGeodesic_isGeodesicCurveOnFrom hx hy).initial_eq.symm)
  rw [riemannianExp_smul, heq ht]

end CompleteManifold

end Papers.arxiv_1905_08182
