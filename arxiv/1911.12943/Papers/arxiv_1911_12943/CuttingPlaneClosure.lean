module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoran Zhu, "The k-aggregation Closure for Covering Sets", arXiv:1911.12943v4,
https://arxiv.org/abs/1911.12943. Original paper copyright (c) 2019 the author, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Analysis.Convex.Straszewicz
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Conic.FinitelyGenerated
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Geometry.Convex.Cone.Face.Finite

/-!
# Cutting-Plane Closure, Extended Farkas' Lemma, and Polyhedrality Characterization

This module develops the foundational convex-geometric characterization of polyhedrality for
cutting-plane closures in $\mathbb{R}^n$:

1. **Cutting-plane closures, valid inequalities, and facets**: `cuttingPlaneClosure`,
   `cuttingPlaneClosureFamily`, `IsValidInequality`, `IsFacet`, `IsFacetDefining`, and
   `isConvexPolyhedron_iff_exists_finite_cuttingPlaneClosure`.
2. **Closed conical hull, extreme rays, and Extended Farkas' Lemma**: `closedConicHull`,
   `IsExtremeRayGen`, `extremeRays`, `coneExtremeRays`, `extended_farkas_lemma`,
   `isValidInequality_cuttingPlaneClosure_iff`,
   `interior_cuttingPlaneClosure_nonempty_iff_isSalient`, and
   `isConvexPolyhedron_cuttingPlaneClosure_iff_fg_closedConicHull`.
3. **Lineality decomposition, orthogonal projection, and Theorem 1**:
   `exists_strict_supporting_inner_of_isSalient`, `fg_iff_finite_extremeRays_of_isSalient`,
   `linealitySpace`, `cone_direct_sum_lineality`,
   `closedConicHull_direct_sum_prodLinealityOrthProj`,
   `isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays`, and
   `isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays_of_interior_nonempty`.

## Main declarations

- `Papers.arxiv_1911_12943.cuttingPlaneClosure`,
  `Papers.arxiv_1911_12943.cuttingPlaneClosureFamily`,
  `Papers.arxiv_1911_12943.IsValidInequality`, `Papers.arxiv_1911_12943.IsFacet`,
  `Papers.arxiv_1911_12943.IsFacetDefining`, `Papers.arxiv_1911_12943.closedConicHull`,
  `Papers.arxiv_1911_12943.IsExtremeRayGen`, `Papers.arxiv_1911_12943.extremeRays`,
  `Papers.arxiv_1911_12943.IsConeExtremeRayGen`, `Papers.arxiv_1911_12943.coneExtremeRays`.
- `Papers.arxiv_1911_12943.extended_farkas_lemma`,
  `Papers.arxiv_1911_12943.isValidInequality_cuttingPlaneClosure_iff`,
  `Papers.arxiv_1911_12943.isConvexPolyhedron_cuttingPlaneClosure_iff_fg_closedConicHull`,
  `Papers.arxiv_1911_12943.linealitySpace`, `Papers.arxiv_1911_12943.cone_direct_sum_lineality`,
  `Papers.arxiv_1911_12943.closedConicHull_direct_sum_prodLinealityOrthProj`,
  `Papers.arxiv_1911_12943.isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays`.

## Source correspondence

Read against `elsarticle_closure.tex` (`arXiv:1911.12943v4`):
- Def. 1 (`\label{def: closure}`, lines 252–256) and Eq. (1) (`\label{def: closure2}`,
  lines 264–267): `cuttingPlaneClosureFamily`, `cuttingPlaneClosure`, `IsValidInequality`,
  `IsFacet`, `IsFacetDefining`.
- Thm. 1 (`\label{theo: equiv}`, lines 271–275, 422–425):
  `isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays` (adds the needed `I(Ω).Nonempty`
  guard), plus `isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays_of_interior_nonempty`.
- Thm. 3 (`\label{theo: extended_farkas_lemma}`, lines 370–373): `extended_farkas_lemma`.
- Prop. 1 (`\label{prop: valid_ineq_for_closure}`, lines 377–380):
  `isValidInequality_cuttingPlaneClosure_iff`.
- Cor. 1 (`\label{coro: iff_polyhedral_cone}`, lines 389–392):
  `isConvexPolyhedron_cuttingPlaneClosure_iff_fg_closedConicHull`.
- Lem. 1 (`\label{lem: easy_lemma}`, lines 397–401):
  `closedConicHull_direct_sum_prodLinealityOrthProj`, `closedConicHull_image_linealityOrthProj`.
- Lem. 2 (`\label{lem: cone_direct_sum}`, lines 406–409): `cone_direct_sum_lineality`,
  `cone_eq_inf_orthogonal_add_lineality`.
- Lem. 4 (`\label{lem: supporting_hyperplane_pointed}`, lines 587–590):
  `exists_strict_supporting_inner_of_isSalient`, `exists_strict_supporting_functional_of_isSalient`,
  `exists_strict_supporting_prod_of_isSalient`.
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace Papers.arxiv_1911_12943

/-! ### Section 1: Cutting-plane closures, valid inequalities, and facets -/

section ClosureDefs

variable {n : ℕ}

/-- The cutting-plane closure of a set `Ω ⊆ (Fin n → ℝ) × ℝ` of linear inequalities, defined as
the intersection of the half-spaces `{x | α ⬝ᵥ x ≤ β}` for `(α, β) ∈ Ω`. -/
@[expose] def cuttingPlaneClosure (Ω : Set ((Fin n → ℝ) × ℝ)) : Set (Fin n → ℝ) :=
  ⋂ p ∈ Ω, {x | p.1 ⬝ᵥ x ≤ p.2}

/-- Definitional equality for `cuttingPlaneClosure`. -/
lemma cuttingPlaneClosure_def (Ω : Set ((Fin n → ℝ) × ℝ)) :
    cuttingPlaneClosure Ω = ⋂ p ∈ Ω, {x | p.1 ⬝ᵥ x ≤ p.2} := rfl

/-- Membership in `cuttingPlaneClosure Ω` means satisfying `p.1 ⬝ᵥ x ≤ p.2` for all `p ∈ Ω`. -/
@[simp, grind =]
lemma mem_cuttingPlaneClosure_iff {Ω : Set ((Fin n → ℝ) × ℝ)} {x : Fin n → ℝ} :
    x ∈ cuttingPlaneClosure Ω ↔ ∀ p ∈ Ω, p.1 ⬝ᵥ x ≤ p.2 := by
  simp [cuttingPlaneClosure_def]

/-- The cutting-plane closure of an indexed family of half-spaces `{x | α i ⬝ᵥ x ≤ β i}`. -/
@[expose] def cuttingPlaneClosureFamily {ι : Type*} (α : ι → Fin n → ℝ) (β : ι → ℝ) :
    Set (Fin n → ℝ) :=
  ⋂ i, {x | α i ⬝ᵥ x ≤ β i}

/-- Definitional equality for `cuttingPlaneClosureFamily`. -/
lemma cuttingPlaneClosureFamily_def {ι : Type*} (α : ι → Fin n → ℝ) (β : ι → ℝ) :
    cuttingPlaneClosureFamily α β = ⋂ i, {x | α i ⬝ᵥ x ≤ β i} := rfl

/-- Membership in `cuttingPlaneClosureFamily α β` means satisfying `α i ⬝ᵥ x ≤ β i` for all `i`. -/
@[simp, grind =]
lemma mem_cuttingPlaneClosureFamily_iff {ι : Type*} {α : ι → Fin n → ℝ} {β : ι → ℝ}
    {x : Fin n → ℝ} :
    x ∈ cuttingPlaneClosureFamily α β ↔ ∀ i, α i ⬝ᵥ x ≤ β i := by
  simp [cuttingPlaneClosureFamily_def]

/-- An indexed cutting-plane closure equals the set-based cutting-plane closure of its range. -/
theorem cuttingPlaneClosureFamily_eq_cuttingPlaneClosure {ι : Type*} (α : ι → Fin n → ℝ)
    (β : ι → ℝ) :
    cuttingPlaneClosureFamily α β = cuttingPlaneClosure (Set.range fun i ↦ (α i, β i)) := by
  ext x
  simp

/-- Every cutting-plane closure is convex. -/
theorem convex_cuttingPlaneClosure (Ω : Set ((Fin n → ℝ) × ℝ)) :
    Convex ℝ (cuttingPlaneClosure Ω) := by
  rw [cuttingPlaneClosure_def]
  refine convex_iInter fun p ↦ convex_iInter fun _ ↦ ?_
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ p.1 ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add p.1 x y
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }
  exact (convex_Iic p.2).linear_preimage L

/-- Every cutting-plane closure is closed. -/
theorem isClosed_cuttingPlaneClosure (Ω : Set ((Fin n → ℝ) × ℝ)) :
    IsClosed (cuttingPlaneClosure Ω) := by
  rw [cuttingPlaneClosure_def]
  refine isClosed_biInter fun p _ ↦ ?_
  have hcont : Continuous (fun x : Fin n → ℝ ↦ p.1 ⬝ᵥ x) := by
    change Continuous (fun x : Fin n → ℝ ↦ ∑ i : Fin n, p.1 i * x i)
    fun_prop
  exact isClosed_le hcont continuous_const

/-- Cutting-plane closure is antitone in the set of inequalities. -/
theorem cuttingPlaneClosure_anti {Ω₁ Ω₂ : Set ((Fin n → ℝ) × ℝ)} (h : Ω₁ ⊆ Ω₂) :
    cuttingPlaneClosure Ω₂ ⊆ cuttingPlaneClosure Ω₁ := fun _ hx ↦
  mem_cuttingPlaneClosure_iff.mpr fun p hp ↦ mem_cuttingPlaneClosure_iff.mp hx p (h hp)

/-- Inserting the trivial inequality `0 ⬝ᵥ x ≤ 1` does not change a cutting-plane closure. -/
@[simp]
theorem cuttingPlaneClosure_insert_zero_one (Ω : Set ((Fin n → ℝ) × ℝ)) :
    cuttingPlaneClosure (insert ((0 : Fin n → ℝ), (1 : ℝ)) Ω) = cuttingPlaneClosure Ω := by
  ext x
  simp only [mem_cuttingPlaneClosure_iff, Set.mem_insert_iff, forall_eq_or_imp,
    zero_dotProduct, zero_le_one, true_and]

/-- An inequality `α ⬝ᵥ x ≤ β` is *valid* for a set `S ⊆ Fin n → ℝ` if it holds for all `x ∈ S`. -/
@[expose] def IsValidInequality (S : Set (Fin n → ℝ)) (α : Fin n → ℝ) (β : ℝ) : Prop :=
  ∀ x ∈ S, α ⬝ᵥ x ≤ β

/-- Definitional equality for `IsValidInequality`. -/
lemma isValidInequality_def (S : Set (Fin n → ℝ)) (α : Fin n → ℝ) (β : ℝ) :
    IsValidInequality S α β = ∀ x ∈ S, α ⬝ᵥ x ≤ β := rfl

/-- Characterization of `IsValidInequality`: `α ⬝ᵥ x ≤ β` holds for every `x ∈ S`. -/
@[simp, grind =]
lemma isValidInequality_iff {S : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β : ℝ} :
    IsValidInequality S α β ↔ ∀ x ∈ S, α ⬝ᵥ x ≤ β := .rfl

/-- The trivial inequality `0 ⬝ᵥ x ≤ 1` is valid for every set. -/
theorem isValidInequality_zero_one (S : Set (Fin n → ℝ)) :
    IsValidInequality S (0 : Fin n → ℝ) 1 := fun _ _ ↦ by
  rw [zero_dotProduct]; exact zero_le_one

/-- Nonnegative scalar multiplication preserves validity of an inequality. -/
theorem isValidInequality_smul {S : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β c : ℝ}
    (hc : 0 ≤ c) (h : IsValidInequality S α β) :
    IsValidInequality S (c • α) (c * β) := fun x hx ↦ by
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h x hx) hc

/-- Sum of two valid inequalities is valid. -/
theorem isValidInequality_add {S : Set (Fin n → ℝ)} {α₁ α₂ : Fin n → ℝ} {β₁ β₂ : ℝ}
    (h₁ : IsValidInequality S α₁ β₁) (h₂ : IsValidInequality S α₂ β₂) :
    IsValidInequality S (α₁ + α₂) (β₁ + β₂) := fun x hx ↦ by
  rw [add_dotProduct]
  exact add_le_add (h₁ x hx) (h₂ x hx)

/-- Validity of an inequality is antitone in the set `S`. -/
theorem isValidInequality_anti {S₁ S₂ : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β : ℝ}
    (hsub : S₁ ⊆ S₂) (h : IsValidInequality S₂ α β) :
    IsValidInequality S₁ α β := fun x hx ↦ h x (hsub hx)

/-- A *facet* of `S ⊆ Fin n → ℝ` is an inclusionwise maximal proper convex face of `S`. -/
@[expose] def IsFacet (S F : Set (Fin n → ℝ)) : Prop :=
  Set.IsMaximalProperFace S F

/-- Definitional equality for `IsFacet`. -/
lemma isFacet_def (S F : Set (Fin n → ℝ)) :
    IsFacet S F = Set.IsMaximalProperFace S F := rfl

/-- Characterization of `IsFacet` via `Set.IsMaximalProperFace`. -/
@[simp, grind =]
lemma isFacet_iff {S F : Set (Fin n → ℝ)} :
    IsFacet S F ↔ Set.IsMaximalProperFace S F := .rfl

/-- An inequality `α ⬝ᵥ x ≤ β` is *facet-defining* for `S` if it is valid for `S`, has nonzero
normal `α ≠ 0`, and its induced face `S ∩ {x | α ⬝ᵥ x = β}` is a facet of `S`. -/
@[expose] def IsFacetDefining (S : Set (Fin n → ℝ)) (α : Fin n → ℝ) (β : ℝ) : Prop :=
  IsValidInequality S α β ∧ α ≠ 0 ∧ IsFacet S (S ∩ {x | α ⬝ᵥ x = β})

/-- Definitional equality for `IsFacetDefining`. -/
lemma isFacetDefining_def (S : Set (Fin n → ℝ)) (α : Fin n → ℝ) (β : ℝ) :
    IsFacetDefining S α β =
      (IsValidInequality S α β ∧ α ≠ 0 ∧ IsFacet S (S ∩ {x | α ⬝ᵥ x = β})) := rfl

/-- Characterization of `IsFacetDefining`. -/
@[simp, grind =]
lemma isFacetDefining_iff {S : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β : ℝ} :
    IsFacetDefining S α β ↔
      IsValidInequality S α β ∧ α ≠ 0 ∧ IsFacet S (S ∩ {x | α ⬝ᵥ x = β}) := .rfl

private lemma dotProduct_eq_apply_contLinear (f : (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) :
    (fun i : Fin n ↦ f (Pi.single i 1)) ⬝ᵥ x = f x := by
  classical
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul, mul_comm]

/-- A subset of `Fin n → ℝ` is a convex polyhedron if and only if it is the cutting-plane closure
of a finite set of linear inequalities. -/
theorem isConvexPolyhedron_iff_exists_finite_cuttingPlaneClosure {S : Set (Fin n → ℝ)} :
    TauCeti.IsConvexPolyhedron S ↔
      ∃ Ω : Set ((Fin n → ℝ) × ℝ), Ω.Finite ∧ S = cuttingPlaneClosure Ω := by
  classical
  constructor
  · intro hpoly
    rw [TauCeti.isConvexPolyhedron_iff] at hpoly
    rcases hpoly with ⟨m, g, rfl⟩
    let α : Fin m → Fin n → ℝ := fun i j ↦ (g i).contLinear (Pi.single j 1)
    let β : Fin m → ℝ := fun i ↦ -(g i 0)
    refine ⟨Set.range (fun i ↦ (α i, β i)), Set.finite_range _, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, mem_cuttingPlaneClosure_iff, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
    refine forall_congr' fun i ↦ ?_
    have h0 := (g i).contLinear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at h0
    rw [← dotProduct_eq_apply_contLinear] at h0
    have haff : g i x = α i ⬝ᵥ x - β i := by dsimp only [α, β]; linarith
    rw [haff, sub_nonpos]
  · rintro ⟨Ω, hΩfin, rfl⟩
    let _ : Finite Ω := hΩfin.to_subtype
    let g : Ω → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := fun p ↦
      { toFun := fun x ↦ p.1.1 ⬝ᵥ x - p.1.2
        linear :=
          { toFun := fun x ↦ p.1.1 ⬝ᵥ x
            map_add' := dotProduct_add p.1.1
            map_smul' := fun r x ↦ by simp [dotProduct_smul] }
        map_vadd' := fun x v ↦ by
          simp only [vadd_eq_add, dotProduct_add, LinearMap.coe_mk, AddHom.coe_mk]; ring
        cont := (by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∑ i, p.1.1 i * x i).sub
          continuous_const }
    have hEq : cuttingPlaneClosure Ω = {x | ∀ p : Ω, g p x ≤ 0} := by
      ext x; simp only [mem_cuttingPlaneClosure_iff, Set.mem_ofPred_eq, Subtype.forall]
      exact forall₂_congr fun p _ ↦ sub_nonpos.symm
    rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

end ClosureDefs

/-! ### Section 2: Closed conical hull and extreme rays -/

section ClosedConicHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed conical hull of a subset `Ω` of a real normed space, defined as the topological
closure of `PointedCone.hull ℝ Ω` packaged as a `ProperCone ℝ E`. -/
@[expose] def closedConicHull (Ω : Set E) : ProperCone ℝ E where
  toSubmodule := (PointedCone.hull ℝ Ω).closure
  isClosed' := isClosed_closure

/-- Definitional equality for `closedConicHull`. -/
lemma closedConicHull_def (Ω : Set E) :
    closedConicHull Ω = ⟨(PointedCone.hull ℝ Ω).closure, isClosed_closure⟩ := rfl

/-- The underlying set of `closedConicHull Ω` is `closure (PointedCone.hull ℝ Ω : Set E)`. -/
@[simp]
lemma coe_closedConicHull (Ω : Set E) :
    (closedConicHull Ω : Set E) = closure (PointedCone.hull ℝ Ω : Set E) := rfl

/-- Membership in `closedConicHull Ω` is membership in `closure (PointedCone.hull ℝ Ω : Set E)`. -/
@[simp, grind =]
lemma mem_closedConicHull_iff {Ω : Set E} {x : E} :
    x ∈ closedConicHull Ω ↔ x ∈ closure (PointedCone.hull ℝ Ω : Set E) := .rfl

/-- Every element of `Ω` belongs to `closedConicHull Ω`. -/
theorem subset_closedConicHull (Ω : Set E) : Ω ⊆ (closedConicHull Ω : Set E) :=
  PointedCone.subset_hull.trans subset_closure

/-- `PointedCone.hull ℝ Ω` is contained in `(closedConicHull Ω).toSubmodule`. -/
theorem hull_le_closedConicHull (Ω : Set E) :
    PointedCone.hull ℝ Ω ≤ (closedConicHull Ω).toSubmodule :=
  subset_closure

/-- `closedConicHull` is monotone under set inclusion. -/
theorem closedConicHull_mono {Ω₁ Ω₂ : Set E} (h : Ω₁ ⊆ Ω₂) :
    closedConicHull Ω₁ ≤ closedConicHull Ω₂ :=
  closure_mono (Submodule.span_mono h)

/-- In a finite-dimensional real normed space, the closed conical hull of a finite set agrees with
its pointed conical hull. -/
theorem closedConicHull_eq_hull_of_finite [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : Ω.Finite) :
    (closedConicHull Ω).toSubmodule = PointedCone.hull ℝ Ω := by
  have hcl : IsClosed (PointedCone.hull ℝ Ω : Set E) :=
    PointedCone.isClosed_of_fg (Submodule.fg_span hΩ)
  ext x
  change x ∈ closure (PointedCone.hull ℝ Ω : Set E) ↔ x ∈ PointedCone.hull ℝ Ω
  rw [hcl.closure_eq]
  rfl

end ClosedConicHull

section ExtremeRays

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- A vector `r : E` is an *extreme ray generator* of a proper cone `K` if `r ≠ 0` and the ray
`ℝ ∙₊ r` is a face of `K.toSubmodule`. -/
@[expose] def IsExtremeRayGen (K : ProperCone ℝ E) (r : E) : Prop :=
  r ≠ 0 ∧ (ℝ ∙₊ r).IsFaceOf K.toSubmodule

/-- Definitional equality for `IsExtremeRayGen`. -/
lemma isExtremeRayGen_def (K : ProperCone ℝ E) (r : E) :
    IsExtremeRayGen K r = (r ≠ 0 ∧ (ℝ ∙₊ r).IsFaceOf K.toSubmodule) := rfl

/-- Characterization of `IsExtremeRayGen`. -/
@[simp, grind =]
lemma isExtremeRayGen_iff {K : ProperCone ℝ E} {r : E} :
    IsExtremeRayGen K r ↔ r ≠ 0 ∧ (ℝ ∙₊ r).IsFaceOf K.toSubmodule := .rfl

/-- An extreme ray generator of `K` belongs to `K`. -/
theorem IsExtremeRayGen.mem {K : ProperCone ℝ E} {r : E} (hr : IsExtremeRayGen K r) :
    r ∈ K :=
  hr.2.le (PointedCone.subset_hull (Set.mem_singleton r))

/-- An extreme ray generator of `K` is nonzero. -/
theorem IsExtremeRayGen.ne_zero {K : ProperCone ℝ E} {r : E} (hr : IsExtremeRayGen K r) :
    r ≠ 0 := hr.1

/-- The ray generated by an extreme ray generator is a face of `K.toSubmodule`. -/
theorem IsExtremeRayGen.isFaceOf {K : ProperCone ℝ E} {r : E} (hr : IsExtremeRayGen K r) :
    (ℝ ∙₊ r).IsFaceOf K.toSubmodule := hr.2

/-- The set of extreme rays of a proper cone `K`, realized as pointed cones `ℝ ∙₊ r` for extreme
ray generators `r` of `K`. -/
@[expose] def extremeRays (K : ProperCone ℝ E) : Set (PointedCone ℝ E) :=
  {R | ∃ r, IsExtremeRayGen K r ∧ R = ℝ ∙₊ r}

/-- Definitional equality for `extremeRays`. -/
lemma extremeRays_def (K : ProperCone ℝ E) :
    extremeRays K = {R | ∃ r, IsExtremeRayGen K r ∧ R = ℝ ∙₊ r} := rfl

/-- Membership in `extremeRays K`. -/
@[simp, grind =]
lemma mem_extremeRays_iff {K : ProperCone ℝ E} {R : PointedCone ℝ E} :
    R ∈ extremeRays K ↔ ∃ r, IsExtremeRayGen K r ∧ R = ℝ ∙₊ r := .rfl

/-- Characterization of `IsExtremeRayGen K r` by additive decompositions inside `K`. -/
theorem isExtremeRayGen_iff_forall_add {K : ProperCone ℝ E} {r : E} :
    IsExtremeRayGen K r ↔
      r ∈ K ∧ r ≠ 0 ∧
        ∀ x ∈ K, ∀ y ∈ K, x + y = r →
          (∃ c : ℝ, 0 ≤ c ∧ x = c • r) ∧ (∃ c : ℝ, 0 ≤ c ∧ y = c • r) := by
  constructor
  · intro hr
    refine ⟨hr.mem, hr.ne_zero, fun x hx y hy hxy ↦ ?_⟩
    have hr_mem : x + y ∈ ℝ ∙₊ r := by
      rw [hxy]; exact PointedCone.subset_hull (Set.mem_singleton r)
    obtain ⟨hx_ray, hy_ray⟩ := (hr.isFaceOf.add_mem_iff_mem hx hy).mp hr_mem
    obtain ⟨cx, hcx, hx_eq⟩ := PointedCone.mem_hull_singleton.mp hx_ray
    obtain ⟨cy, hcy, hy_eq⟩ := PointedCone.mem_hull_singleton.mp hy_ray
    exact ⟨⟨cx, hcx, hx_eq.symm⟩, ⟨cy, hcy, hy_eq.symm⟩⟩
  · rintro ⟨hrK, hr0, hadd⟩
    refine ⟨hr0, PointedCone.IsFaceOf.of_mem_of_add_mem_left ?_ ?_⟩
    · intro z hz
      obtain ⟨c, hc, rfl⟩ := PointedCone.mem_hull_singleton.mp hz
      exact K.smul_mem hrK hc
    · intro x y hx hy hxy
      obtain ⟨c, hc, hxy_eq⟩ := PointedCone.mem_hull_singleton.mp hxy
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · rw [zero_smul] at hxy_eq
        have hsum1 : x + (y + r) = r := by rw [← add_assoc, ← hxy_eq, zero_add]
        have hsum2 : (x + r) + y = r := by
          rw [add_assoc, add_comm r y, ← add_assoc, ← hxy_eq, zero_add]
        obtain ⟨⟨cx, hcx, hxr⟩, _⟩ := hadd x hx (y + r) (K.add_mem hy hrK) hsum1
        obtain ⟨_, ⟨cy, hcy, hyr⟩⟩ := hadd (x + r) (K.add_mem hx hrK) y hy hsum2
        have hsum0 : (cx + cy) • r = 0 := by rw [add_smul, ← hxr, ← hyr, ← hxy_eq]
        have hcxcy : cx + cy = 0 := (smul_eq_zero.mp hsum0).resolve_right hr0
        have hcx0 : cx = 0 := by linarith
        refine PointedCone.mem_hull_singleton.mpr ⟨0, le_rfl, ?_⟩
        rw [hxr, hcx0]
      · have hinv : 0 < c⁻¹ := inv_pos.mpr hc_pos
        have hsum : c⁻¹ • x + c⁻¹ • y = r := by
          rw [← smul_add, ← hxy_eq, inv_smul_smul₀ hc_pos.ne']
        obtain ⟨⟨cx, hcx, hxeq⟩, _⟩ :=
          hadd (c⁻¹ • x) (K.smul_mem hx hinv.le) (c⁻¹ • y) (K.smul_mem hy hinv.le) hsum
        refine PointedCone.mem_hull_singleton.mpr ⟨c * cx, mul_nonneg hc hcx, ?_⟩
        rw [mul_smul, ← hxeq, smul_inv_smul₀ hc_pos.ne']

/-- Scaling by a positive scalar preserves being an extreme ray generator. -/
theorem isExtremeRayGen_smul_iff {K : ProperCone ℝ E} {r : E} {c : ℝ} (hc : 0 < c) :
    IsExtremeRayGen K (c • r) ↔ IsExtremeRayGen K r := by
  have hray : ℝ ∙₊ (c • r) = ℝ ∙₊ r := by
    ext x
    simp only [PointedCone.mem_hull_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * c, mul_nonneg ht hc.le, mul_smul t c r⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t * c⁻¹, mul_nonneg ht (inv_nonneg.mpr hc.le), ?_⟩
      rw [mul_smul, inv_smul_smul₀ hc.ne']
  simp only [isExtremeRayGen_iff, hray, ne_eq, smul_eq_zero, hc.ne', false_or]

end ExtremeRays

section ExtremeRaysAlg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For a nonzero vector `u`, the ray `ℝ ∙₊ u` equals `ℝ ∙₊ v` if and only if `u = c • v` for some
strictly positive scalar `c : ℝ`. -/
theorem ray_eq_ray_iff_exists_pos_smul {u v : E} (hu : u ≠ 0) :
    (ℝ ∙₊ u : PointedCone ℝ E) = ℝ ∙₊ v ↔ ∃ c : ℝ, 0 < c ∧ u = c • v := by
  constructor
  · intro heq
    have hu_mem : u ∈ ℝ ∙₊ v := by
      rw [← heq]; exact PointedCone.subset_hull (Set.mem_singleton u)
    obtain ⟨c, hc0, hcv⟩ := PointedCone.mem_hull_singleton.mp hu_mem
    have hc_pos : 0 < c := hc0.lt_of_ne' fun h0 ↦ hu (by rw [← hcv, h0, zero_smul])
    exact ⟨c, hc_pos, hcv.symm⟩
  · rintro ⟨c, hc, rfl⟩
    ext x
    simp only [PointedCone.mem_hull_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * c, mul_nonneg ht hc.le, mul_smul t c v⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t * c⁻¹, mul_nonneg ht (inv_nonneg.mpr hc.le), ?_⟩
      rw [mul_smul, inv_smul_smul₀ hc.ne']

end ExtremeRaysAlg

section ExtremeRaysHull

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- If an extreme ray generator `r` of `K` lies in the pointed conical hull of a subset `s ⊆ K`,
then `r` is a positive scalar multiple of some element of `s`. -/
theorem IsExtremeRayGen.exists_mem_of_mem_hull_finset {K : ProperCone ℝ E} {r : E}
    (hr : IsExtremeRayGen K r) {s : Set E} (hs : s ⊆ (K : Set E))
    (hr_mem : r ∈ PointedCone.hull ℝ s) :
    ∃ ω ∈ s, ∃ c : ℝ, 0 < c ∧ r = c • ω := by
  rw [PointedCone.mem_hull_set] at hr_mem
  obtain ⟨f, hfsupp, hf0, hfsum⟩ := hr_mem
  have hne : ∃ ω ∈ f.support, f ω • ω ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hr.ne_zero
    rw [← hfsum, Finsupp.sum]
    exact Finset.sum_eq_zero hall
  obtain ⟨ω, hωsupp, hωne⟩ := hne
  have hωs : ω ∈ s := hfsupp hωsupp
  have hfω_pos : 0 < f ω := (hf0 ω).lt_of_ne' fun h0 ↦ hωne (by rw [h0, zero_smul])
  have hω_ne : ω ≠ 0 := fun h0 ↦ hωne (by rw [h0, smul_zero])
  have hω_ray : ω ∈ ℝ ∙₊ r := by
    let idx := f.support
    have hsum_in : ∑ x : idx, f x.1 • x.1 ∈ ℝ ∙₊ r := by
      have hEq : ∑ x : idx, f x.1 • x.1 = r := by
        rw [← hfsum, Finsupp.sum]
        exact Finset.sum_coe_sort f.support (fun x ↦ f x • x)
      rw [hEq]
      exact PointedCone.subset_hull (Set.mem_singleton r)
    exact hr.isFaceOf.mem_of_sum_smul_mem (fun x : idx ↦ hs (hfsupp x.2))
      (fun x : idx ↦ hf0 x.1) hsum_in ⟨ω, hωsupp⟩ hfω_pos
  obtain ⟨t, ht0, htr⟩ := PointedCone.mem_hull_singleton.mp hω_ray
  have ht_pos : 0 < t := ht0.lt_of_ne' fun h0 ↦ hω_ne (by rw [← htr, h0, zero_smul])
  exact ⟨ω, hωs, t⁻¹, inv_pos.mpr ht_pos, by rw [← htr, inv_smul_smul₀ ht_pos.ne']⟩

end ExtremeRaysHull

section ConeExtremeRays

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A vector `r : E` is an *extreme ray generator* of a pointed cone `C : PointedCone ℝ E` if
`r ≠ 0` and `ℝ ∙₊ r` is a face of `C`. -/
@[expose] def IsConeExtremeRayGen (C : PointedCone ℝ E) (r : E) : Prop :=
  r ≠ 0 ∧ (ℝ ∙₊ r).IsFaceOf C

lemma isConeExtremeRayGen_def (C : PointedCone ℝ E) (r : E) :
    IsConeExtremeRayGen C r = (r ≠ 0 ∧ (ℝ ∙₊ r).IsFaceOf C) := rfl

@[simp, grind =]
lemma isConeExtremeRayGen_iff {C : PointedCone ℝ E} {r : E} :
    IsConeExtremeRayGen C r ↔ r ≠ 0 ∧ (ℝ ∙₊ r).IsFaceOf C := .rfl

theorem IsConeExtremeRayGen.mem {C : PointedCone ℝ E} {r : E} (hr : IsConeExtremeRayGen C r) :
    r ∈ C := hr.2.le (PointedCone.subset_hull (Set.mem_singleton r))

theorem IsConeExtremeRayGen.ne_zero {C : PointedCone ℝ E} {r : E} (hr : IsConeExtremeRayGen C r) :
    r ≠ 0 := hr.1

theorem IsConeExtremeRayGen.isFaceOf {C : PointedCone ℝ E} {r : E}
    (hr : IsConeExtremeRayGen C r) : (ℝ ∙₊ r).IsFaceOf C := hr.2

/-- The set of extreme rays `ℝ ∙₊ r` of a pointed cone `C`. -/
@[expose] def coneExtremeRays (C : PointedCone ℝ E) : Set (PointedCone ℝ E) :=
  {R | ∃ r, IsConeExtremeRayGen C r ∧ R = ℝ ∙₊ r}

lemma coneExtremeRays_def (C : PointedCone ℝ E) :
    coneExtremeRays C = {R | ∃ r, IsConeExtremeRayGen C r ∧ R = ℝ ∙₊ r} := rfl

@[simp, grind =]
lemma mem_coneExtremeRays_iff {C : PointedCone ℝ E} {R : PointedCone ℝ E} :
    R ∈ coneExtremeRays C ↔ ∃ r, IsConeExtremeRayGen C r ∧ R = ℝ ∙₊ r := .rfl

/-- Scaling by a positive scalar preserves being an extreme ray generator of a pointed cone. -/
theorem isConeExtremeRayGen_smul_iff {C : PointedCone ℝ E} {r : E} {c : ℝ} (hc : 0 < c) :
    IsConeExtremeRayGen C (c • r) ↔ IsConeExtremeRayGen C r := by
  have hray : ℝ ∙₊ (c • r) = ℝ ∙₊ r := by
    ext x; simp only [PointedCone.mem_hull_singleton]; refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t * c, mul_nonneg ht hc.le, mul_smul t c r⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * c⁻¹, mul_nonneg ht (inv_nonneg.mpr hc.le), by rw [mul_smul, inv_smul_smul₀ hc.ne']⟩
  simp only [isConeExtremeRayGen_iff, hray, ne_eq, smul_eq_zero, hc.ne', false_or]

/-- If an extreme ray generator `r` of `C` lies in `PointedCone.hull ℝ s` (`s ⊆ C`), then `r` is
a positive scalar multiple of some element of `s`. -/
theorem IsConeExtremeRayGen.exists_mem_of_mem_hull {C : PointedCone ℝ E} {r : E}
    (hr : IsConeExtremeRayGen C r) {s : Set E} (hs : s ⊆ (C : Set E))
    (hr_mem : r ∈ PointedCone.hull ℝ s) : ∃ ω ∈ s, ∃ c : ℝ, 0 < c ∧ r = c • ω := by
  rw [PointedCone.mem_hull_set] at hr_mem; obtain ⟨f, hfsupp, hf0, hfsum⟩ := hr_mem
  have hne : ∃ ω ∈ f.support, f ω • ω ≠ 0 := by
    by_contra hall; push Not at hall
    apply hr.ne_zero; rw [← hfsum, Finsupp.sum]; exact Finset.sum_eq_zero hall
  obtain ⟨ω, hωsupp, hωne⟩ := hne
  have hfω_pos : 0 < f ω := (hf0 ω).lt_of_ne' fun h0 ↦ hωne (by rw [h0, zero_smul])
  have hω_ne : ω ≠ 0 := fun h0 ↦ hωne (by rw [h0, smul_zero])
  have hω_ray : ω ∈ ℝ ∙₊ r := by
    let idx := f.support
    have hsum_in : ∑ x : idx, f x.1 • x.1 ∈ ℝ ∙₊ r := by
      have hEq : ∑ x : idx, f x.1 • x.1 = r := by
        rw [← hfsum, Finsupp.sum]; exact Finset.sum_coe_sort f.support (fun x ↦ f x • x)
      rw [hEq]; exact PointedCone.subset_hull (Set.mem_singleton r)
    exact hr.isFaceOf.mem_of_sum_smul_mem (fun x : idx ↦ hs (hfsupp x.2))
      (fun x : idx ↦ hf0 x.1) hsum_in ⟨ω, hωsupp⟩ hfω_pos
  obtain ⟨t, ht0, htr⟩ := PointedCone.mem_hull_singleton.mp hω_ray
  have ht_pos : 0 < t := ht0.lt_of_ne' fun h0 ↦ hω_ne (by rw [← htr, h0, zero_smul])
  exact ⟨ω, hfsupp hωsupp, t⁻¹, inv_pos.mpr ht_pos, by rw [← htr, inv_smul_smul₀ ht_pos.ne']⟩

/-- Every extreme ray generator of `PointedCone.hull ℝ s` is a positive scalar multiple of an
element of `s`. -/
theorem IsConeExtremeRayGen.exists_mem_of_hull_eq {C : PointedCone ℝ E} {s : Set E}
    (hC : C = PointedCone.hull ℝ s) {r : E} (hr : IsConeExtremeRayGen C r) :
    ∃ ω ∈ s, ∃ c : ℝ, 0 < c ∧ r = c • ω :=
  hr.exists_mem_of_mem_hull (hC ▸ PointedCone.subset_hull) (hC ▸ hr.mem)

end ConeExtremeRays

section ConeExtremeRaysTop

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- An extreme ray generator of a proper cone `K` lying in `C ≤ K.toSubmodule` is an extreme ray
generator of `C`. -/
theorem IsExtremeRayGen.to_isConeExtremeRayGen {K : ProperCone ℝ E} {C : PointedCone ℝ E}
    (hCK : C ≤ K.toSubmodule) {r : E} (hr : IsExtremeRayGen K r) (hrC : r ∈ C) :
    IsConeExtremeRayGen C r := by
  refine ⟨hr.ne_zero, PointedCone.IsFaceOf.of_mem_of_add_mem_left
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hrC)) ?_⟩
  intro x y hx hy hxy
  exact ((hr.isFaceOf.add_mem_iff_mem (hCK hx) (hCK hy)).mp hxy).1

end ConeExtremeRaysTop

/-! ### Section 3: Extended Farkas' Lemma, valid inequalities, and salience -/

section ExtendedFarkas

variable {n : ℕ}

private lemma continuousLinearMap_prod_eq_dotProduct
    (f : StrongDual ℝ ((Fin n → ℝ) × ℝ)) (α : Fin n → ℝ) (β : ℝ) :
    f (α, β) = α ⬝ᵥ (fun i : Fin n ↦ f (Pi.single i 1, 0)) + β * f (0, 1) := by
  classical
  have hα : (α, β) = (∑ i : Fin n, α i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
      β • ((0 : Fin n → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · ext j
      simp [Prod.fst_sum, Pi.single_apply]
    · simp [Prod.snd_sum]
  conv_lhs => rw [hα, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]

/-- **Extended Farkas' Lemma**: for a consistent system `{b t ≤ a t ⬝ᵥ x | t ∈ T}` in
`Fin n → ℝ`, the inequality `β ≤ α ⬝ᵥ x` is a logical consequence of the system if and only if
`(α, β)` lies in the closed conical hull of `{(a t, b t) | t ∈ T} ∪ {(0, -1)}`. -/
theorem extended_farkas_lemma {T : Type*} (a : T → Fin n → ℝ) (b : T → ℝ)
    (hcons : ∃ x : Fin n → ℝ, ∀ t, b t ≤ a t ⬝ᵥ x) (α : Fin n → ℝ) (β : ℝ) :
    (∀ x : Fin n → ℝ, (∀ t, b t ≤ a t ⬝ᵥ x) → β ≤ α ⬝ᵥ x) ↔
      (α, β) ∈ closedConicHull
        (Set.range (fun t ↦ (a t, b t)) ∪ {((0 : Fin n → ℝ), (-1 : ℝ))}) := by
  set S : Set ((Fin n → ℝ) × ℝ) :=
    Set.range (fun t ↦ (a t, b t)) ∪ {((0 : Fin n → ℝ), (-1 : ℝ))}
  set K : ProperCone ℝ ((Fin n → ℝ) × ℝ) := closedConicHull S
  constructor
  · intro himp
    by_contra hnotmem
    obtain ⟨f, c, hfcK, hcf⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hnotmem
    have hf_nonpos : ∀ p ∈ K, f p ≤ 0 := fun p hp ↦ by
      by_contra hpos; push Not at hpos
      have ht : 0 ≤ (max c 0 + 1) / f p := div_nonneg (by linarith [le_max_right c 0]) hpos.le
      have hbig : f (((max c 0 + 1) / f p) • p) < c := hfcK _ (K.smul_mem hp ht)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hbig
      linarith [le_max_left c 0]
    have hf_ab_pos : 0 < f (α, β) := lt_trans (by linarith [hfcK 0 K.zero_mem, map_zero f]) hcf
    let u : Fin n → ℝ := fun i ↦ f (Pi.single i 1, 0)
    let γ : ℝ := f (0, 1)
    have hf_form : ∀ p : (Fin n → ℝ) × ℝ, f p = p.1 ⬝ᵥ u + p.2 * γ := fun p ↦
      continuousLinearMap_prod_eq_dotProduct f p.1 p.2
    have hγ_nonneg : 0 ≤ γ := by
      have hle := hf_nonpos _ (subset_closedConicHull S (Or.inr rfl))
      rw [hf_form, zero_dotProduct, zero_add] at hle; linarith
    have hab_le : ∀ t, a t ⬝ᵥ u + b t * γ ≤ 0 := fun t ↦ by
      have hle := hf_nonpos _ (subset_closedConicHull S (Or.inl ⟨t, rfl⟩))
      rwa [hf_form] at hle
    have hαβ_pos : 0 < α ⬝ᵥ u + β * γ := by rwa [← hf_form (α, β)]
    rcases eq_or_lt_of_le hγ_nonneg with hγ0 | hγ_pos
    · obtain ⟨x₀, hx₀⟩ := hcons
      have hαu_pos : 0 < α ⬝ᵥ u := by rw [← hγ0, mul_zero, add_zero] at hαβ_pos; exact hαβ_pos
      have hau_le : ∀ t, a t ⬝ᵥ u ≤ 0 := fun t ↦ by
        have h := hab_le t; rw [← hγ0, mul_zero, add_zero] at h; exact h
      let lam : ℝ := max 0 ((α ⬝ᵥ x₀ - β + 1) / (α ⬝ᵥ u))
      have hlam0 : 0 ≤ lam := le_max_left _ _
      have hfeas : ∀ t, b t ≤ a t ⬝ᵥ (x₀ - lam • u) := fun t ↦ by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        linarith [hx₀ t, mul_nonpos_of_nonneg_of_nonpos hlam0 (hau_le t)]
      have hconseq := himp (x₀ - lam • u) hfeas
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hconseq
      linarith [(div_le_iff₀ hαu_pos).mp (le_max_right 0 ((α ⬝ᵥ x₀ - β + 1) / (α ⬝ᵥ u)))]
    · have hfeas : ∀ t, b t ≤ a t ⬝ᵥ ((-γ⁻¹) • u) := fun t ↦ by
        rw [dotProduct_smul, smul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_left (hab_le t) (inv_pos.mpr hγ_pos).le
        rw [mul_zero, mul_add, mul_left_comm, inv_mul_cancel₀ hγ_pos.ne', mul_one] at hmul
        linarith
      have hconseq := himp ((-γ⁻¹) • u) hfeas
      rw [dotProduct_smul, smul_eq_mul] at hconseq
      have hmul := mul_le_mul_of_nonneg_left hconseq hγ_pos.le
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hγ_pos.ne', neg_one_mul] at hmul
      linarith
  · intro hmem x hx
    let H : Set ((Fin n → ℝ) × ℝ) := {p | p.2 ≤ p.1 ⬝ᵥ x}
    have hH_closed : IsClosed H :=
      isClosed_le continuous_snd
        (by fun_prop : Continuous fun p : (Fin n → ℝ) × ℝ ↦ ∑ i, p.1 i * x i)
    have hS_sub : S ⊆ H := by
      rintro p (⟨t, rfl⟩ | hp)
      · exact hx t
      · rw [Set.mem_singleton_iff.mp hp]; change (-1 : ℝ) ≤ (0 : Fin n → ℝ) ⬝ᵥ x
        rw [zero_dotProduct]; norm_num
    have hcone_sub : (PointedCone.hull ℝ S : Set ((Fin n → ℝ) × ℝ)) ⊆ H := fun p hp ↦ by
      refine Submodule.span_induction (p := fun q _ ↦ q ∈ H) (fun q hq ↦ hS_sub hq)
        (by change (0 : ℝ) ≤ (0 : Fin n → ℝ) ⬝ᵥ x; rw [zero_dotProduct]) ?_ ?_ hp
      · intro p₁ p₂ _ _ hp₁ hp₂
        change p₁.2 + p₂.2 ≤ (p₁.1 + p₂.1) ⬝ᵥ x; rw [add_dotProduct]; exact add_le_add hp₁ hp₂
      · rintro ⟨c, hc⟩ p _ hp
        change c * p.2 ≤ (c • p.1) ⬝ᵥ x; rw [smul_dotProduct, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hp hc
    exact closure_minimal hcone_sub hH_closed hmem

/-- **Valid inequalities of a cutting-plane closure**: when `(0, 1) ∈ Ω` and
`cuttingPlaneClosure Ω` is nonempty, `α ⬝ᵥ x ≤ β` is valid for `cuttingPlaneClosure Ω` if and only
if `(α, β) ∈ closedConicHull Ω`. -/
theorem isValidInequality_cuttingPlaneClosure_iff {Ω : Set ((Fin n → ℝ) × ℝ)}
    (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω) (hne : (cuttingPlaneClosure Ω).Nonempty)
    (α : Fin n → ℝ) (β : ℝ) :
    IsValidInequality (cuttingPlaneClosure Ω) α β ↔ (α, β) ∈ closedConicHull Ω := by
  let a : Ω → Fin n → ℝ := fun p ↦ -p.1.1
  let b : Ω → ℝ := fun p ↦ -p.1.2
  have hcons : ∃ x : Fin n → ℝ, ∀ p : Ω, b p ≤ a p ⬝ᵥ x := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, fun p ↦ ?_⟩
    dsimp only [a, b]
    rw [neg_dotProduct, neg_le_neg_iff]
    exact mem_cuttingPlaneClosure_iff.mp hx p.1 p.2
  have hvalid : IsValidInequality (cuttingPlaneClosure Ω) α β ↔
      ∀ x : Fin n → ℝ, (∀ p : Ω, b p ≤ a p ⬝ᵥ x) → -β ≤ (-α) ⬝ᵥ x := by
    simp only [isValidInequality_iff, mem_cuttingPlaneClosure_iff, Subtype.forall, a, b,
      neg_dotProduct, neg_le_neg_iff]
  rw [hvalid, extended_farkas_lemma a b hcons (-α) (-β)]
  have hset : Set.range (fun p : Ω ↦ (a p, b p)) ∪ {((0 : Fin n → ℝ), (-1 : ℝ))} = -Ω := by
    ext ⟨u, v⟩
    simp only [Set.mem_union, Set.mem_range, Subtype.exists, Set.mem_singleton_iff, Prod.mk.injEq,
      Set.mem_neg, Prod.neg_mk, a, b]
    constructor
    · rintro (⟨⟨p₁, p₂⟩, hp, hp₁, hp₂⟩ | ⟨rfl, rfl⟩)
      · have h1 : -u = p₁ := by rw [← hp₁, neg_neg]
        have h2 : -v = p₂ := by rw [← hp₂, neg_neg]
        rwa [h1, h2]
      · simpa using h01
    · intro hneg
      exact Or.inl ⟨(-u, -v), hneg, neg_neg u, neg_neg v⟩
  rw [hset]
  let negEquiv : ((Fin n → ℝ) × ℝ) ≃ₜ ((Fin n → ℝ) × ℝ) := Homeomorph.neg _
  have hhull : (PointedCone.hull ℝ (-Ω) : Set ((Fin n → ℝ) × ℝ)) =
      negEquiv '' (PointedCone.hull ℝ Ω : Set ((Fin n → ℝ) × ℝ)) := by
    ext p
    simp only [SetLike.mem_coe, Set.mem_image]
    constructor
    · intro hp
      refine ⟨-p, ?_, by change -(-p) = p; exact neg_neg p⟩
      refine Submodule.span_induction (p := fun q _ ↦ -q ∈ PointedCone.hull ℝ Ω)
        (fun q hq ↦ PointedCone.subset_hull (Set.mem_neg.mp hq))
        (by rw [neg_zero]; exact (PointedCone.hull ℝ Ω).zero_mem)
        (fun q₁ q₂ _ _ h₁ h₂ ↦ by rw [neg_add]; exact (PointedCone.hull ℝ Ω).add_mem h₁ h₂)
        (fun c q _ hq ↦ by rw [← smul_neg]; exact (PointedCone.hull ℝ Ω).smul_mem c.2 hq) hp
    · rintro ⟨q, hq, rfl⟩
      change -q ∈ PointedCone.hull ℝ (-Ω)
      refine Submodule.span_induction (p := fun r _ ↦ -r ∈ PointedCone.hull ℝ (-Ω))
        (fun r hr ↦ PointedCone.subset_hull (Set.neg_mem_neg.mpr hr))
        (by rw [neg_zero]; exact (PointedCone.hull ℝ (-Ω)).zero_mem)
        (fun r₁ r₂ _ _ h₁ h₂ ↦ by rw [neg_add]; exact (PointedCone.hull ℝ (-Ω)).add_mem h₁ h₂)
        (fun c r _ hr ↦ by rw [← smul_neg]; exact (PointedCone.hull ℝ (-Ω)).smul_mem c.2 hr) hq
  rw [mem_closedConicHull_iff, mem_closedConicHull_iff, hhull, ← negEquiv.image_closure]
  constructor
  · rintro ⟨p, hp, hp_eq⟩
    have hEq : p = (α, β) := by
      have : -p = -(α, β) := hp_eq
      exact neg_injective this
    rwa [← hEq]
  · intro hmem
    exact ⟨(α, β), hmem, rfl⟩

/-- When `(0, 1) ∈ Ω` and `cuttingPlaneClosure Ω` is nonempty, `cuttingPlaneClosure Ω` has
nonempty interior (is full-dimensional) if and only if `closedConicHull Ω` is salient (pointed). -/
theorem interior_cuttingPlaneClosure_nonempty_iff_isSalient {Ω : Set ((Fin n → ℝ) × ℝ)}
    (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω) (hne : (cuttingPlaneClosure Ω).Nonempty) :
    (interior (cuttingPlaneClosure Ω)).Nonempty ↔ (closedConicHull Ω).IsSalient := by
  classical
  rw [(convex_cuttingPlaneClosure Ω).interior_nonempty_iff_affineSpan_eq_top]
  rw [ProperCone.isSalient_iff]
  constructor
  · intro htop ⟨α, β⟩ hmem hneg
    have heq_on : ∀ x ∈ cuttingPlaneClosure Ω, α ⬝ᵥ x = β := fun x hx ↦ by
      have h1 := (isValidInequality_cuttingPlaneClosure_iff h01 hne α β).mpr hmem x hx
      have h2 := (isValidInequality_cuttingPlaneClosure_iff h01 hne (-α) (-β)).mpr hneg x hx
      rw [neg_dotProduct, neg_le_neg_iff] at h2; exact le_antisymm h1 h2
    obtain ⟨x₀, hx₀⟩ := hne
    have hsub_zero : ∀ v ∈ vectorSpan ℝ (cuttingPlaneClosure Ω), α ⬝ᵥ v = 0 := fun v hv ↦ by
      refine Submodule.span_induction (p := fun w _ ↦ α ⬝ᵥ w = 0) ?_ (dotProduct_zero α)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
        (fun _ _ _ hw ↦ by rw [dotProduct_smul, hw, smul_zero]) hv
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [vsub_eq_sub, dotProduct_sub, heq_on x hx, heq_on y hy, sub_self]
    have hdir : vectorSpan ℝ (cuttingPlaneClosure Ω) = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    have hα_zero : α = 0 := by
      ext i
      simpa [dotProduct_single] using
        hsub_zero (Pi.single i 1) (by rw [hdir]; trivial)
    have hβ_zero : β = 0 := by rw [← heq_on x₀ hx₀, hα_zero, zero_dotProduct]
    exact Prod.ext hα_zero hβ_zero
  · intro hsal
    by_contra hntop
    obtain ⟨x₀, hx₀⟩ := hne
    have hne' : (cuttingPlaneClosure Ω).Nonempty := ⟨x₀, hx₀⟩
    let W : Submodule ℝ (Fin n → ℝ) := vectorSpan ℝ (cuttingPlaneClosure Ω)
    have hW_ntop : W ≠ ⊤ := fun hdir ↦ hntop <| eq_top_iff.mpr fun y _ ↦ by
      have hy : y - x₀ ∈ (affineSpan ℝ (cuttingPlaneClosure Ω)).direction := by
        rw [direction_affineSpan]; change y - x₀ ∈ W; rw [hdir]; trivial
      simpa [vadd_eq_add] using
        AffineSubspace.vadd_mem_of_mem_direction hy (subset_affineSpan ℝ _ hx₀)
    obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, y ∉ W := by
      by_contra hall; push Not at hall; exact hW_ntop (eq_top_iff.mpr fun y _ ↦ hall y)
    obtain ⟨f, c, hfcW, hcfy⟩ :=
      geometric_hahn_banach_closed_point W.convex W.isClosed_of_finiteDimensional hy
    have hfW : ∀ w ∈ W, f w = 0 := fun w hw ↦ by
      by_contra hfw
      have hbig : f (((max c 0 + 1) / f w) • w) < c :=
        hfcW _ (W.smul_mem ((max c 0 + 1) / f w) hw)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw] at hbig
      linarith [le_max_left c 0]
    let α : Fin n → ℝ := fun i ↦ f (Pi.single i 1)
    let β : ℝ := α ⬝ᵥ x₀
    have hf_eq : ∀ z : Fin n → ℝ, α ⬝ᵥ z = f z := dotProduct_eq_apply_contLinear f
    have hα_ne : α ≠ 0 := fun hα0 ↦ by
      have hfy : f y = 0 := by rw [← hf_eq y, hα0, zero_dotProduct]
      linarith [hfcW 0 W.zero_mem, map_zero f]
    have heq_on : ∀ x ∈ cuttingPlaneClosure Ω, α ⬝ᵥ x = β := fun x hx ↦ by
      have hdiff : x - x₀ ∈ W := vsub_mem_vectorSpan ℝ hx hx₀
      have h0 : α ⬝ᵥ (x - x₀) = 0 := by rw [hf_eq, hfW _ hdiff]
      rw [dotProduct_sub] at h0; dsimp only [β]; linarith
    have hmem : (α, β) ∈ closedConicHull Ω :=
      (isValidInequality_cuttingPlaneClosure_iff h01 hne' α β).mp fun x hx ↦ (heq_on x hx).le
    have hneg : -(α, β) ∈ closedConicHull Ω :=
      (isValidInequality_cuttingPlaneClosure_iff h01 hne' (-α) (-β)).mp fun x hx ↦ by
        rw [neg_dotProduct, heq_on x hx]
    exact hα_ne (congrArg Prod.fst (hsal hmem hneg))

/-- Full-dimensionality via `affineSpan`: when `(0, 1) ∈ Ω` and `cuttingPlaneClosure Ω` is
nonempty, `affineSpan ℝ (cuttingPlaneClosure Ω) = ⊤` if and only if `closedConicHull Ω` is
salient. -/
theorem affineSpan_cuttingPlaneClosure_eq_top_iff_isSalient {Ω : Set ((Fin n → ℝ) × ℝ)}
    (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω) (hne : (cuttingPlaneClosure Ω).Nonempty) :
    affineSpan ℝ (cuttingPlaneClosure Ω) = ⊤ ↔ (closedConicHull Ω).IsSalient := by
  rw [← (convex_cuttingPlaneClosure Ω).interior_nonempty_iff_affineSpan_eq_top]
  exact interior_cuttingPlaneClosure_nonempty_iff_isSalient h01 hne

end ExtendedFarkas

/-! ### Section 4: Supporting hyperplanes, polyhedral pointed cones, and main characterization -/

section SupportingHyperplane

/-- **Supporting Hyperplane Theorem for salient proper cones** (inner-product form): in a
finite-dimensional real inner product space, every salient proper cone `K` admits a vector `h`
with `0 < inner ℝ h x` for all nonzero `x ∈ K`. -/
theorem exists_strict_supporting_inner_of_isSalient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} (hK : K.IsSalient) :
    ∃ h : E, ∀ x ∈ K, x ≠ 0 → 0 < inner ℝ h x := by
  have hsol : (ProperCone.innerDual (K : Set E)).IsSolid :=
    ProperCone.isSolid_innerDual_iff_isSalient.mpr hK
  obtain ⟨h, hh⟩ := hsol
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos, ProperCone.innerDual_innerDual] at hh
  exact ⟨h, hh⟩

/-- **Supporting Hyperplane Theorem for salient proper cones** (normed-space dual form): in a
finite-dimensional real normed space, every salient proper cone `K` admits a continuous linear
functional `h : StrongDual ℝ E` with `0 < h x` for all nonzero `x ∈ K`. -/
theorem exists_strict_supporting_functional_of_isSalient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} (hK : K.IsSalient) :
    ∃ h : StrongDual ℝ E, ∀ x ∈ K, x ≠ 0 → 0 < h x := by
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (b.equivFun.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv)
      |>.toContinuousLinearEquiv
  let K' : ProperCone ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    K.comap e.symm.toContinuousLinearMap
  have hK' : K'.IsSalient := hK.comap_of_injective e.symm.injective
  obtain ⟨v, hv⟩ := exists_strict_supporting_inner_of_isSalient hK'
  let h : StrongDual ℝ E := (innerSL ℝ v).comp e.toContinuousLinearMap
  refine ⟨h, fun x hx hx0 ↦ ?_⟩
  have hex : e x ∈ K' := by
    change e.symm (e x) ∈ K
    simpa using hx
  have hex0 : e x ≠ 0 := fun h0 ↦ hx0 (e.injective (by simpa using h0))
  exact hv (e x) hex hex0

/-- **Supporting Hyperplane Theorem for salient proper cones** (product dot-product form): every
salient proper cone `K` in `(Fin n → ℝ) × ℝ` admits `h` with `0 < h.1 ⬝ᵥ x.1 + h.2 * x.2` for all
nonzero `x ∈ K`. -/
theorem exists_strict_supporting_prod_of_isSalient {n : ℕ}
    {K : ProperCone ℝ ((Fin n → ℝ) × ℝ)} (hK : K.IsSalient) :
    ∃ h : (Fin n → ℝ) × ℝ, ∀ x ∈ K, x ≠ 0 → 0 < h.1 ⬝ᵥ x.1 + h.2 * x.2 := by
  obtain ⟨f, hf⟩ := exists_strict_supporting_functional_of_isSalient hK
  let h : (Fin n → ℝ) × ℝ := (fun i : Fin n ↦ f (Pi.single i 1, 0), f (0, 1))
  refine ⟨h, fun x hx hx0 ↦ ?_⟩
  have hEq : f x = h.1 ⬝ᵥ x.1 + h.2 * x.2 := by
    have h1 := continuousLinearMap_prod_eq_dotProduct f x.1 x.2
    rw [dotProduct_comm, mul_comm] at h1
    exact h1
  rw [← hEq]
  exact hf x hx hx0

end SupportingHyperplane

section PolyhedralCones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isExtremeRayGen_of_mem_extremePoints_slice {K : ProperCone ℝ E} {h : StrongDual ℝ E}
    (hh : ∀ x ∈ K, x ≠ 0 → 0 < h x) {x : E}
    (hx : x ∈ ((K : Set E) ∩ {y | h y = 1}).extremePoints ℝ) :
    IsExtremeRayGen K x := by
  have hxK : x ∈ K := hx.1.1
  have hxh : h x = 1 := hx.1.2
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hxh
  rw [isExtremeRayGen_iff_forall_add]
  refine ⟨hxK, hx0, fun u hu v hv huv ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [zero_add] at huv
    exact ⟨⟨0, le_rfl, (zero_smul ℝ x).symm⟩, ⟨1, zero_le_one, by rw [one_smul, huv]⟩⟩
  · rcases eq_or_ne v 0 with rfl | hv0
    · rw [add_zero] at huv
      exact ⟨⟨1, zero_le_one, by rw [one_smul, huv]⟩, ⟨0, le_rfl, (zero_smul ℝ x).symm⟩⟩
    · have hhu : 0 < h u := hh u hu hu0
      have hhv : 0 < h v := hh v hv hv0
      have hsum_h : h u + h v = 1 := by rw [← map_add, huv, hxh]
      have hu'B : (h u)⁻¹ • u ∈ (K : Set E) ∩ {y | h y = 1} :=
        ⟨K.smul_mem hu (inv_nonneg.mpr hhu.le), by
          change h ((h u)⁻¹ • u) = 1; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hhu.ne']⟩
      have hv'B : (h v)⁻¹ • v ∈ (K : Set E) ∩ {y | h y = 1} :=
        ⟨K.smul_mem hv (inv_nonneg.mpr hhv.le), by
          change h ((h v)⁻¹ • v) = 1; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hhv.ne']⟩
      have hx_seg : x ∈ openSegment ℝ ((h u)⁻¹ • u) ((h v)⁻¹ • v) :=
        ⟨h u, h v, hhu, hhv, hsum_h, by
          rw [smul_inv_smul₀ hhu.ne', smul_inv_smul₀ hhv.ne', huv]⟩
      have hu'_eq : (h u)⁻¹ • u = x := hx.2 hu'B hv'B hx_seg
      have hv'_eq : (h v)⁻¹ • v = x := hx.2 hv'B hu'B (by rwa [openSegment_symm])
      exact ⟨⟨h u, hhu.le, by rw [← hu'_eq, smul_inv_smul₀ hhu.ne']⟩,
        ⟨h v, hhv.le, by rw [← hv'_eq, smul_inv_smul₀ hhv.ne']⟩⟩

variable [FiniteDimensional ℝ E]

private lemma isCompact_slice_of_strict_supporting {K : ProperCone ℝ E} {h : StrongDual ℝ E}
    (hh : ∀ x ∈ K, x ≠ 0 → 0 < h x) :
    IsCompact ((K : Set E) ∩ {x | h x = 1}) := by
  set B : Set E := (K : Set E) ∩ {x | h x = 1}
  have hcl : IsClosed B := K.isClosed.inter (isClosed_singleton.preimage h.continuous)
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  let S : Set E := Metric.sphere (0 : E) 1 ∩ (K : Set E)
  have hunit {x : E} (hxK : x ∈ K) (hx0 : x ≠ 0) : ‖x‖⁻¹ • x ∈ S := by
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨?_, K.smul_mem hxK (inv_nonneg.mpr hn.le)⟩
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  rcases S.eq_empty_or_nonempty with hS | hS
  · suffices B = ∅ by rw [this]; exact Bornology.isBounded_empty
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxK, hxh⟩
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hxh
    have hmem := hunit hxK hx0; rw [hS] at hmem; exact hmem
  · have hS_comp : IsCompact S := (isCompact_sphere (0 : E) 1).inter_right K.isClosed
    obtain ⟨y₀, hy₀, hmin⟩ := hS_comp.exists_isMinOn hS h.continuous.continuousOn
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by have h1 := hy₀.1; simp [h0] at h1
    have hδ : 0 < h y₀ := hh y₀ hy₀.2 hy₀_ne
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(h y₀)⁻¹, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0 : x ≠ 0 := fun h0 ↦ by have h1 := hx.2; simp [h0] at h1
    have hle : h y₀ ≤ h (‖x‖⁻¹ • x) := hmin (hunit hx.1 hx0)
    rw [map_smul, smul_eq_mul, hx.2, mul_one] at hle
    exact (le_inv_comm₀ hδ (norm_pos_iff.mpr hx0)).mp hle

/-- A salient proper cone in a finite-dimensional real normed space is finitely generated
(polyhedral) if and only if it has finitely many extreme rays. -/
theorem fg_iff_finite_extremeRays_of_isSalient {K : ProperCone ℝ E} (hK : K.IsSalient) :
    K.toSubmodule.FG ↔ (extremeRays K).Finite := by
  constructor
  · intro hfg
    have hfin : Finite (PointedCone.Face K.toSubmodule) := PointedCone.FG.finite_face hfg
    let f : extremeRays K → PointedCone.Face K.toSubmodule := fun R ↦
      ⟨R.1, by obtain ⟨r, hr, hEq⟩ := R.2; rw [hEq]; exact hr.isFaceOf⟩
    have hfinj : Function.Injective f := fun R₁ R₂ h ↦
      Subtype.ext (congrArg PointedCone.Face.toPointedCone h)
    exact Set.finite_coe_iff.mp (Finite.of_injective f hfinj)
  · intro hfin
    obtain ⟨h, hh⟩ := exists_strict_supporting_functional_of_isSalient hK
    let B : Set E := (K : Set E) ∩ {x | h x = 1}
    have hB_convex : Convex ℝ B :=
      K.convex.inter ((convex_singleton 1).linear_preimage h.toLinearMap)
    have hB_compact : IsCompact B := isCompact_slice_of_strict_supporting hh
    have hext_ray : ∀ x ∈ B.extremePoints ℝ, IsExtremeRayGen K x := fun x hx ↦
      isExtremeRayGen_of_mem_extremePoints_slice hh hx
    have hext_fin : (B.extremePoints ℝ).Finite := by
      let φ : B.extremePoints ℝ → extremeRays K := fun x ↦
        ⟨ℝ ∙₊ x.1, x.1, hext_ray x.1 x.2, rfl⟩
      have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
        have hray : (ℝ ∙₊ x.1 : PointedCone ℝ E) = ℝ ∙₊ y.1 := congrArg Subtype.val hxy
        have hx0 : x.1 ≠ 0 := (hext_ray x.1 x.2).ne_zero
        obtain ⟨c, _, hEq⟩ := (ray_eq_ray_iff_exists_pos_smul hx0).mp hray
        have hc1 : c = 1 := by
          have hx1 : h x.1 = 1 := x.2.1.2
          have hy1 : h y.1 = 1 := y.2.1.2
          rw [hEq, map_smul, smul_eq_mul, hy1, mul_one] at hx1
          exact hx1
        exact Subtype.ext (by rw [hEq, hc1, one_smul])
      let _ : Finite (extremeRays K) := hfin.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)
    have hK_eq : K.toSubmodule = PointedCone.hull ℝ (B.extremePoints ℝ) := by
      refine le_antisymm ?_
        (Submodule.span_le.mpr (extremePoints_subset.trans Set.inter_subset_left))
      have hB_eq : B = convexHull ℝ (B.extremePoints ℝ) := by
        have hkm := closure_convexHull_extremePoints hB_compact hB_convex
        rw [(hext_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hkm
        exact hkm.symm
      intro x hxK
      rcases eq_or_ne x 0 with rfl | hx0
      · exact (PointedCone.hull ℝ (B.extremePoints ℝ)).zero_mem
      · have hhx : 0 < h x := hh x hxK hx0
        have hx'_mem : (h x)⁻¹ • x ∈ B :=
          ⟨K.smul_mem hxK (inv_nonneg.mpr hhx.le),
            by rw [Set.mem_ofPred_eq, map_smul, smul_eq_mul, inv_mul_cancel₀ hhx.ne']⟩
        rw [hB_eq] at hx'_mem
        have hsub : convexHull ℝ (B.extremePoints ℝ) ⊆
            (PointedCone.hull ℝ (B.extremePoints ℝ) : Set E) :=
          convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ (B.extremePoints ℝ)).convex
        have hsmul :=
          (PointedCone.hull ℝ (B.extremePoints ℝ)).smul_mem hhx.le (hsub hx'_mem)
        rwa [smul_inv_smul₀ hhx.ne'] at hsmul
    rw [hK_eq]
    exact Submodule.fg_span hext_fin

end PolyhedralCones

section MainTheorem

variable {n : ℕ}

/-- **Polyhedrality via finite generation of `closedConicHull Ω`** (Corollary 1 in Section 2):
when `(0, 1) ∈ Ω` and `cuttingPlaneClosure Ω` is nonempty, `cuttingPlaneClosure Ω` is a convex
polyhedron if and only if `(closedConicHull Ω).toSubmodule` is finitely generated. -/
theorem isConvexPolyhedron_cuttingPlaneClosure_iff_fg_closedConicHull
    {Ω : Set ((Fin n → ℝ) × ℝ)} (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω)
    (hne : (cuttingPlaneClosure Ω).Nonempty) :
    TauCeti.IsConvexPolyhedron (cuttingPlaneClosure Ω) ↔
      (closedConicHull Ω).toSubmodule.FG := by
  rw [isConvexPolyhedron_iff_exists_finite_cuttingPlaneClosure]
  constructor
  · rintro ⟨Ω', hΩ'fin, hEq⟩
    let Ω'' : Set ((Fin n → ℝ) × ℝ) := insert ((0 : Fin n → ℝ), (1 : ℝ)) Ω'
    have hΩ''fin : Ω''.Finite := hΩ'fin.insert _
    have hEq'' : cuttingPlaneClosure Ω = cuttingPlaneClosure Ω'' := by
      dsimp only [Ω'']
      rw [cuttingPlaneClosure_insert_zero_one, hEq]
    have hne'' : (cuttingPlaneClosure Ω'').Nonempty := by rwa [← hEq'']
    have hcone_eq : closedConicHull Ω = closedConicHull Ω'' := by
      ext ⟨α, β⟩
      rw [← isValidInequality_cuttingPlaneClosure_iff h01 hne α β,
        ← isValidInequality_cuttingPlaneClosure_iff (Set.mem_insert _ _) hne'' α β, hEq'']
    rw [hcone_eq, closedConicHull_eq_hull_of_finite hΩ''fin]
    exact Submodule.fg_span hΩ''fin
  · intro hfg
    obtain ⟨C, hC⟩ := hfg
    let Ω' : Set ((Fin n → ℝ) × ℝ) := insert ((0 : Fin n → ℝ), (1 : ℝ)) (C : Set ((Fin n → ℝ) × ℝ))
    have hΩ'fin : Ω'.Finite := C.finite_toSet.insert _
    have hC_sub : (C : Set ((Fin n → ℝ) × ℝ)) ⊆ (closedConicHull Ω : Set ((Fin n → ℝ) × ℝ)) := by
      intro p hp
      change p ∈ (closedConicHull Ω).toSubmodule
      rw [← hC]
      exact Submodule.subset_span hp
    have hΩ'_sub : Ω' ⊆ (closedConicHull Ω : Set ((Fin n → ℝ) × ℝ)) := by
      rintro p (rfl | hp)
      · exact subset_closedConicHull Ω h01
      · exact hC_sub hp
    have hsub1 : cuttingPlaneClosure Ω ⊆ cuttingPlaneClosure Ω' := fun x hx ↦
      mem_cuttingPlaneClosure_iff.mpr fun p hp ↦
        (isValidInequality_cuttingPlaneClosure_iff h01 hne p.1 p.2).mpr (hΩ'_sub hp) x hx
    have hne' : (cuttingPlaneClosure Ω').Nonempty := hne.mono hsub1
    have hcone_eq : closedConicHull Ω' = closedConicHull Ω := by
      refine le_antisymm ?_ ?_
      · exact closure_minimal (Submodule.span_le.mpr hΩ'_sub) (closedConicHull Ω).isClosed
      · intro p hp
        change p ∈ (closedConicHull Ω).toSubmodule at hp
        rw [← hC] at hp
        exact subset_closure (Submodule.span_mono (Set.subset_insert _ _) hp)
    refine ⟨Ω', hΩ'fin, subset_antisymm hsub1 fun x hx ↦ ?_⟩
    rw [mem_cuttingPlaneClosure_iff]
    intro p hp
    have hp_cone : p ∈ closedConicHull Ω' := by
      rw [hcone_eq]; exact subset_closedConicHull Ω hp
    exact (isValidInequality_cuttingPlaneClosure_iff (Set.mem_insert _ _) hne' p.1 p.2).mpr
      hp_cone x hx

end MainTheorem

/-! ### Section 5: Lineality decomposition, orthogonal projection, and general polyhedrality -/

section LinealitySpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lineality space `K ∩ (-K)` of a proper cone `K : ProperCone ℝ E`, as a linear
subspace `Submodule ℝ E`. -/
@[expose] def linealitySpace (K : ProperCone ℝ E) : Submodule ℝ E where
  carrier := {x | x ∈ K ∧ -x ∈ K}
  add_mem' hx hy := ⟨K.add_mem hx.1 hy.1, by rw [neg_add]; exact K.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨K.zero_mem, by rw [neg_zero]; exact K.zero_mem⟩
  smul_mem' c x hx := by
    rcases le_total 0 c with hc | hc
    · refine ⟨K.smul_mem hx.1 hc, ?_⟩
      rw [← smul_neg]
      exact K.smul_mem hx.2 hc
    · have hneg : 0 ≤ -c := neg_nonneg.mpr hc
      refine ⟨?_, ?_⟩
      · rw [show c • x = (-c) • (-x) by simp [smul_neg, neg_smul]]
        exact K.smul_mem hx.2 hneg
      · rw [show -(c • x) = (-c) • x by simp [neg_smul]]
        exact K.smul_mem hx.1 hneg

/-- Membership in `linealitySpace K` holds iff both `x ∈ K` and `-x ∈ K`. -/
@[simp, grind =]
lemma mem_linealitySpace_iff {K : ProperCone ℝ E} {x : E} :
    x ∈ linealitySpace K ↔ x ∈ K ∧ -x ∈ K := .rfl

/-- `linealitySpace K` is closed. -/
theorem isClosed_linealitySpace (K : ProperCone ℝ E) :
    IsClosed (linealitySpace K : Set E) :=
  K.isClosed.inter (K.isClosed.preimage continuous_neg)

/-- The lineality space `linealitySpace K` packaged as a `ProperCone ℝ E`. -/
@[expose] def linealityProperCone (K : ProperCone ℝ E) : ProperCone ℝ E where
  toSubmodule := PointedCone.ofSubmodule (linealitySpace K)
  isClosed' := isClosed_linealitySpace K

/-- A proper cone `K` is salient (pointed) if and only if its lineality space is trivial. -/
theorem isSalient_iff_linealitySpace_eq_bot {K : ProperCone ℝ E} :
    K.IsSalient ↔ linealitySpace K = ⊥ := by
  rw [ProperCone.isSalient_iff, Submodule.eq_bot_iff]
  exact ⟨fun h x hx ↦ h hx.1 hx.2, fun h x hx hnx ↦ h x ⟨hx, hnx⟩⟩

end LinealitySpace

section LinealityInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal complement `(linealitySpace K)ᗮ` packaged as a `ProperCone ℝ E`. -/
@[expose] noncomputable def linealityOrthProperCone (K : ProperCone ℝ E) : ProperCone ℝ E where
  toSubmodule := PointedCone.ofSubmodule (linealitySpace K)ᗮ
  isClosed' := Submodule.isClosed_of_finiteDimensional _

/-- Membership in `linealityOrthProperCone K` is membership in `(linealitySpace K)ᗮ`. -/
@[simp, grind =]
lemma mem_linealityOrthProperCone_iff {K : ProperCone ℝ E} {x : E} :
    x ∈ linealityOrthProperCone K ↔ x ∈ (linealitySpace K)ᗮ := .rfl

/-- `K ∩ (linealitySpace K)ᗮ` is a salient (pointed) proper cone. -/
theorem isSalient_inf_linealityOrthProperCone (K : ProperCone ℝ E) :
    (K ⊓ linealityOrthProperCone K).IsSalient := by
  rw [ProperCone.isSalient_iff]
  rintro x ⟨hxK, hxO⟩ ⟨hnxK, _⟩
  have hxL : x ∈ linealitySpace K := ⟨hxK, hnxK⟩
  have hinner : inner ℝ x x = 0 := (Submodule.mem_orthogonal' (linealitySpace K) x).mp hxO x hxL
  exact inner_self_eq_zero.mp hinner

/-- **Lineality direct-sum decomposition of a closed convex cone** (Lemma 2 in Section 2,
unique decomposition form): every `x ∈ K` decomposes uniquely as `u + v` with `u ∈ K ∩ L_K^⊥` and
`v ∈ L_K`. -/
theorem cone_direct_sum_lineality (K : ProperCone ℝ E) :
    ∀ x ∈ K, ∃! uv : E × E,
      uv.1 ∈ K ⊓ linealityOrthProperCone K ∧ uv.2 ∈ linealitySpace K ∧ uv.1 + uv.2 = x := by
  intro x hxK
  let L := linealitySpace K
  let u : E := Lᗮ.starProjection x
  let v : E := L.starProjection x
  have hvL : v ∈ L := Submodule.starProjection_apply_mem L x
  have hu_eq : u = x - v := Submodule.starProjection_orthogonal_val x
  have huK : u ∈ K := by
    rw [hu_eq, sub_eq_add_neg]; exact K.add_mem hxK hvL.2
  have huO : u ∈ Lᗮ := Submodule.starProjection_apply_mem Lᗮ x
  refine ⟨(u, v), ⟨⟨huK, huO⟩, hvL, by rw [hu_eq]; exact sub_add_cancel x v⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨⟨_, hu'O⟩, hv'L, huv'⟩
  have hsum : u' + v' = u + v := huv'.trans (by rw [hu_eq]; exact (sub_add_cancel x v).symm)
  have hdiff_L : u' - u ∈ L := by
    have hsub : u' - u = v - v' := sub_eq_sub_iff_add_eq_add.mpr (by rw [hsum, add_comm u v])
    rw [hsub]; exact L.sub_mem hvL hv'L
  have hu_eq' : u' = u := sub_eq_zero.mp <| inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal' L (u' - u)).mp (Lᗮ.sub_mem hu'O huO) _ hdiff_L)
  exact Prod.ext hu_eq' (add_left_cancel (calc u + v' = u' + v' := by rw [hu_eq']
    _ = u + v := hsum))

/-- **Lineality direct-sum decomposition of a closed convex cone** (Lemma 2, set-addition):
`K = (K ∩ L_K^⊥) + L_K`. -/
theorem cone_eq_inf_orthogonal_add_lineality (K : ProperCone ℝ E) :
    (K : Set E) = (K ⊓ linealityOrthProperCone K : Set E) + (linealitySpace K : Set E) := by
  ext x; refine ⟨fun hxK ↦ ?_, fun ⟨u, ⟨huK, _⟩, v, hvL, huv⟩ ↦ huv ▸ K.add_mem huK hvL.1⟩
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, -⟩ := cone_direct_sum_lineality K x hxK
  exact ⟨u, hu, v, hv, huv⟩

/-- **Lineality direct-sum decomposition of a closed convex cone** (pointed-cone supremum form):
`K.toSubmodule = (K ⊓ L_K^⊥).toSubmodule ⊔ L_K`. -/
theorem cone_toSubmodule_eq_inf_sup_lineality (K : ProperCone ℝ E) :
    K.toSubmodule =
      (K ⊓ linealityOrthProperCone K).toSubmodule ⊔ PointedCone.ofSubmodule (linealitySpace K) := by
  refine le_antisymm (fun x hxK ↦ ?_) (sup_le inf_le_left fun x hx ↦ hx.1)
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, -⟩ := cone_direct_sum_lineality K x hxK
  exact Submodule.mem_sup.mpr ⟨u, hu, v, hv, huv⟩

private lemma image_pointedCone_hull_subset {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] (f : E' →L[ℝ] F') (S : Set E') :
    f '' (PointedCone.hull ℝ S : Set E') ⊆ (PointedCone.hull ℝ (f '' S) : Set F') := by
  rintro _ ⟨y, hy, rfl⟩
  refine Submodule.span_induction (p := fun z _ ↦ f z ∈ PointedCone.hull ℝ (f '' S))
    (fun ω hω ↦ PointedCone.subset_hull ⟨ω, hω, rfl⟩)
    (by rw [map_zero]; exact (PointedCone.hull ℝ (f '' S)).zero_mem)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact (PointedCone.hull ℝ (f '' S)).add_mem h₁ h₂)
    (fun c _ _ hz ↦ by
      change f (c.1 • _) ∈ _
      rw [map_smul]
      exact (PointedCone.hull ℝ (f '' S)).smul_mem c.2 hz) hy

/-- **Orthogonal projection of generators onto `L^⊥`** (Lemma 1 in Section 2):
`closedConicHull (proj_{L^⊥} '' Ω) = closedConicHull Ω ⊓ L^⊥`. -/
theorem closedConicHull_image_linealityOrthProj (Ω : Set E) :
    closedConicHull ((linealitySpace (closedConicHull Ω))ᗮ.starProjection '' Ω) =
      closedConicHull Ω ⊓ linealityOrthProperCone (closedConicHull Ω) := by
  let K := closedConicHull Ω; let L := linealitySpace K; let P : E →L[ℝ] E := Lᗮ.starProjection
  refine le_antisymm ?_ ?_
  · refine closure_minimal (Submodule.span_le.mpr ?_) (K ⊓ linealityOrthProperCone K).isClosed
    rintro _ ⟨ω, hω, rfl⟩
    have hvL : L.starProjection ω ∈ L := Submodule.starProjection_apply_mem L ω
    have hP_eq : P ω = ω + (-L.starProjection ω) := by
      change Lᗮ.starProjection ω = ω + (-L.starProjection ω)
      rw [Submodule.starProjection_orthogonal_val, sub_eq_add_neg]
    exact ⟨hP_eq ▸ K.add_mem (subset_closedConicHull Ω hω) hvL.2,
      Submodule.starProjection_apply_mem Lᗮ ω⟩
  · rintro x ⟨hxK, hxO⟩
    exact closure_mono (image_pointedCone_hull_subset P Ω)
      (image_closure_subset_closure_image P.continuous
        ⟨x, hxK, Submodule.starProjection_eq_self_iff.mpr hxO⟩)

/-- `closedConicHull (proj_{L^⊥} '' Ω)` is a salient proper cone. -/
theorem isSalient_closedConicHull_image_linealityOrthProj (Ω : Set E) :
    (closedConicHull ((linealitySpace (closedConicHull Ω))ᗮ.starProjection '' Ω)).IsSalient := by
  rw [closedConicHull_image_linealityOrthProj Ω]
  exact isSalient_inf_linealityOrthProperCone (closedConicHull Ω)

/-- `closedConicHull Ω` decomposes as the direct sum of `closedConicHull (proj_{L^⊥} '' Ω)` and
`linealitySpace (closedConicHull Ω)`. -/
theorem closedConicHull_direct_sum_linealityOrthProj (Ω : Set E) :
    ∀ x ∈ closedConicHull Ω, ∃! uv : E × E,
      uv.1 ∈ closedConicHull ((linealitySpace (closedConicHull Ω))ᗮ.starProjection '' Ω) ∧
      uv.2 ∈ linealitySpace (closedConicHull Ω) ∧ uv.1 + uv.2 = x := by
  simpa only [closedConicHull_image_linealityOrthProj Ω] using
    cone_direct_sum_lineality (closedConicHull Ω)

end LinealityInnerProduct

section ProdLinealityProjection

variable {n : ℕ}

private def prodToSumLinearEquiv (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] (Fin n ⊕ Unit → ℝ) where
  toFun p := Sum.elim p.1 (fun _ ↦ p.2)
  invFun f := (fun i ↦ f (Sum.inl i), f (Sum.inr ()))
  left_inv _ := Prod.ext rfl rfl
  right_inv _ := funext fun x ↦ by rcases x with i | ⟨⟩ <;> rfl
  map_add' _ _ := funext fun x ↦ by rcases x with i | ⟨⟩ <;> rfl
  map_smul' _ _ := funext fun x ↦ by rcases x with i | ⟨⟩ <;> rfl

/-- Equivalence `(Fin n → ℝ) × ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Unit)`. -/
noncomputable def prodEuclideanEquiv (n : ℕ) :
    ((Fin n → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Unit) :=
  ((prodToSumLinearEquiv n).trans
    (EuclideanSpace.equiv (Fin n ⊕ Unit) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

private lemma coe_closedConicHull_image_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (S : Set E) :
    (closedConicHull (e '' S) : Set F) = e '' (closedConicHull S : Set E) := by
  have hhull : (PointedCone.hull ℝ (e '' S) : Set F) = e '' (PointedCone.hull ℝ S : Set E) := by
    refine le_antisymm ?_ (image_pointedCone_hull_subset e.toContinuousLinearMap S)
    rintro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hsub := image_pointedCone_hull_subset e.symm.toContinuousLinearMap (e '' S)
    rw [Set.image_image] at hsub
    have hS : (fun x ↦ e.symm (e x)) '' S = S := by ext x; simp
    exact hS ▸ hsub ⟨y, hy, rfl⟩
  change closure (PointedCone.hull ℝ (e '' S) : Set F) =
    e '' closure (PointedCone.hull ℝ S : Set E)
  rw [hhull]
  simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using
    (e.toHomeomorph.image_closure (PointedCone.hull ℝ S : Set E)).symm

private lemma mem_linealitySpace_closedConicHull_image_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (S : Set E) (x : E) :
    e x ∈ linealitySpace (closedConicHull (e '' S)) ↔ x ∈ linealitySpace (closedConicHull S) := by
  rw [mem_linealitySpace_iff, mem_linealitySpace_iff, ← SetLike.mem_coe, ← SetLike.mem_coe,
    ← SetLike.mem_coe, ← SetLike.mem_coe, coe_closedConicHull_image_equiv e S, ← map_neg]
  simp only [Set.mem_image, e.injective.eq_iff, exists_eq_right]

/-- Orthogonal projection of `(Fin n → ℝ) × ℝ` onto the orthogonal complement `L^⊥` (under
`prodEuclideanEquiv n`) of the lineality space `L = linealitySpace (closedConicHull Ω)`. -/
noncomputable def prodLinealityOrthProj (Ω : Set ((Fin n → ℝ) × ℝ)) :
    ((Fin n → ℝ) × ℝ) →L[ℝ] ((Fin n → ℝ) × ℝ) :=
  let e := prodEuclideanEquiv n
  let L' : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)) :=
    linealitySpace (closedConicHull (e '' Ω))
  e.symm.toContinuousLinearMap.comp (L'ᗮ.starProjection.comp e.toContinuousLinearMap)

/-- The subspace `L^⊥` in `(Fin n → ℝ) × ℝ` onto which `prodLinealityOrthProj Ω` projects. -/
noncomputable def prodLinealityOrthSubmodule (Ω : Set ((Fin n → ℝ) × ℝ)) :
    Submodule ℝ ((Fin n → ℝ) × ℝ) :=
  (linealitySpace (closedConicHull (prodEuclideanEquiv n '' Ω)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)))ᗮ.comap (prodEuclideanEquiv n).toLinearMap

/-- When `closedConicHull Ω` is salient, `prodLinealityOrthProj Ω` is the identity map. -/
theorem prodLinealityOrthProj_eq_id_of_isSalient {Ω : Set ((Fin n → ℝ) × ℝ)}
    (hsal : (closedConicHull Ω).IsSalient) :
    prodLinealityOrthProj Ω = ContinuousLinearMap.id ℝ ((Fin n → ℝ) × ℝ) := by
  let e := prodEuclideanEquiv n
  let L' : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)) :=
    linealitySpace (closedConicHull (e '' Ω))
  have hL : linealitySpace (closedConicHull Ω) = ⊥ := isSalient_iff_linealitySpace_eq_bot.mp hsal
  have hL' : L' = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy
    have hmem := (mem_linealitySpace_closedConicHull_image_equiv e Ω (e.symm y)).mp
      (by simpa [L'] using hy)
    rw [hL, Submodule.mem_bot] at hmem
    simpa [e] using congrArg e hmem
  have hep : ∀ p : (Fin n → ℝ) × ℝ, e p ∈ L'ᗮ := fun p ↦ by
    rw [hL', Submodule.mem_orthogonal']
    intro _ h; rw [Submodule.mem_bot] at h; rw [h, inner_zero_right]
  refine ContinuousLinearMap.ext fun p ↦ ?_
  change e.symm (L'ᗮ.starProjection (e p)) = p
  rw [Submodule.starProjection_eq_self_iff.mpr (hep p), e.symm_apply_apply]

/-- `prodLinealityOrthProj Ω` acts as the identity on `prodLinealityOrthSubmodule Ω`. -/
theorem prodLinealityOrthProj_eq_self_iff {Ω : Set ((Fin n → ℝ) × ℝ)} {p : (Fin n → ℝ) × ℝ} :
    prodLinealityOrthProj Ω p = p ↔ p ∈ prodLinealityOrthSubmodule Ω := by
  dsimp only [prodLinealityOrthProj, prodLinealityOrthSubmodule, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Submodule.mem_comap]
  rw [ContinuousLinearEquiv.symm_apply_eq, Submodule.starProjection_eq_self_iff]; rfl

/-- `prodLinealityOrthProj Ω` vanishes on `linealitySpace (closedConicHull Ω)`. -/
theorem prodLinealityOrthProj_eq_zero_of_mem_lineality {Ω : Set ((Fin n → ℝ) × ℝ)}
    {v : (Fin n → ℝ) × ℝ} (hv : v ∈ linealitySpace (closedConicHull Ω)) :
    prodLinealityOrthProj Ω v = 0 := by
  have hv' := (mem_linealitySpace_closedConicHull_image_equiv (prodEuclideanEquiv n) Ω v).mpr hv
  dsimp only [prodLinealityOrthProj, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hv',
    sub_self, map_zero]

/-- `closedConicHull (prodLinealityOrthProj Ω '' Ω)` equals
`closedConicHull Ω ∩ prodLinealityOrthSubmodule Ω`. -/
theorem closedConicHull_image_prodLinealityOrthProj_eq_inter (Ω : Set ((Fin n → ℝ) × ℝ)) :
    (closedConicHull (prodLinealityOrthProj Ω '' Ω) : Set ((Fin n → ℝ) × ℝ)) =
      (closedConicHull Ω : Set ((Fin n → ℝ) × ℝ)) ∩
        (prodLinealityOrthSubmodule Ω : Set ((Fin n → ℝ) × ℝ)) := by
  let e := prodEuclideanEquiv n
  let L' : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)) :=
    linealitySpace (closedConicHull (e '' Ω))
  let P' := L'ᗮ.starProjection
  have himg : e '' (prodLinealityOrthProj Ω '' Ω) = P' '' (e '' Ω) := by
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨ω, hω, rfl⟩, rfl⟩; exact ⟨e ω, ⟨ω, hω, rfl⟩, (e.apply_symm_apply _).symm⟩
    · rintro ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨prodLinealityOrthProj Ω ω, ⟨ω, hω, rfl⟩, e.apply_symm_apply _⟩
  have hL1 := congrArg (SetLike.coe : ProperCone ℝ _ → Set _)
    (closedConicHull_image_linealityOrthProj (e '' Ω))
  ext x
  have hx_eq : x ∈ (closedConicHull (prodLinealityOrthProj Ω '' Ω) : Set _) ↔
      e x ∈ (closedConicHull (e '' (prodLinealityOrthProj Ω '' Ω)) : Set _) := by
    rw [coe_closedConicHull_image_equiv e _]
    exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨y, hy, hye⟩ ↦ (e.injective hye) ▸ hy⟩
  rw [hx_eq, himg]; change e x ∈ (closedConicHull (P' '' (e '' Ω)) : Set _) ↔ _; rw [hL1]
  change (e x ∈ (closedConicHull (e '' Ω) : Set _) ∧ e x ∈ L'ᗮ) ↔ _
  rw [coe_closedConicHull_image_equiv e Ω]
  simp only [Set.mem_image, e.injective.eq_iff, exists_eq_right]; rfl

/-- `closedConicHull (prodLinealityOrthProj Ω '' Ω)` is a salient proper cone. -/
theorem isSalient_closedConicHull_prodLinealityOrthProj (Ω : Set ((Fin n → ℝ) × ℝ)) :
    (closedConicHull (prodLinealityOrthProj Ω '' Ω)).IsSalient := by
  rw [ProperCone.isSalient_iff]; intro x hx hnx
  have hx' := (Set.ext_iff.mp (closedConicHull_image_prodLinealityOrthProj_eq_inter Ω) x).mp hx
  have hnx' := (Set.ext_iff.mp (closedConicHull_image_prodLinealityOrthProj_eq_inter Ω) (-x)).mp hnx
  exact (prodLinealityOrthProj_eq_self_iff.mpr hx'.2).symm.trans
    (prodLinealityOrthProj_eq_zero_of_mem_lineality ⟨hx'.1, hnx'.1⟩)

/-- **Lemma 1 in `(Fin n → ℝ) × ℝ`**: `closedConicHull Ω` decomposes as the direct sum of
`closedConicHull (prodLinealityOrthProj Ω '' Ω)` and `linealitySpace (closedConicHull Ω)`. -/
theorem closedConicHull_direct_sum_prodLinealityOrthProj (Ω : Set ((Fin n → ℝ) × ℝ)) :
    ∀ x ∈ closedConicHull Ω, ∃! uv : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ),
      uv.1 ∈ closedConicHull (prodLinealityOrthProj Ω '' Ω) ∧
      uv.2 ∈ linealitySpace (closedConicHull Ω) ∧ uv.1 + uv.2 = x := by
  intro x hx; let P := prodLinealityOrthProj Ω
  have hPx_mem : P x ∈ closedConicHull (P '' Ω) :=
    closure_mono (image_pointedCone_hull_subset P Ω)
      (image_closure_subset_closure_image P.continuous ⟨x, hx, rfl⟩)
  have hvx_mem : x - P x ∈ linealitySpace (closedConicHull Ω) := by
    let e := prodEuclideanEquiv n
    let L' : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)) :=
      linealitySpace (closedConicHull (e '' Ω))
    have hsub : e (x - P x) = L'.starProjection (e x) := by
      rw [map_sub]; dsimp only [P, prodLinealityOrthProj, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
      rw [e.apply_symm_apply, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    exact (mem_linealitySpace_closedConicHull_image_equiv e Ω (x - P x)).mp
      (hsub ▸ Submodule.starProjection_apply_mem L' (e x))
  refine ⟨(P x, x - P x), ⟨hPx_mem, hvx_mem, add_sub_cancel (P x) x⟩, ?_⟩
  rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁, rfl⟩
  have hu₁O :=
    ((Set.ext_iff.mp (closedConicHull_image_prodLinealityOrthProj_eq_inter Ω) u₁).mp hu₁).2
  have hPsum : P (u₁ + v₁) = u₁ := by
    rw [map_add, prodLinealityOrthProj_eq_self_iff.mpr hu₁O,
      prodLinealityOrthProj_eq_zero_of_mem_lineality hv₁, add_zero]
  exact Prod.ext hPsum.symm (by rw [hPsum, add_sub_cancel_left])

private theorem fg_pointedCone_ofSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℝ E) : (PointedCone.ofSubmodule L).FG := by
  classical
  let b := Module.finBasis ℝ L
  let S : Set E := Set.range (fun i ↦ ((b i : L) : E)) ∪ Set.range (fun i ↦ -((b i : L) : E))
  have hEq : PointedCone.ofSubmodule L = PointedCone.hull ℝ S := by
    refine le_antisymm (fun x hxL ↦ ?_) (Submodule.span_le.mpr ?_)
    · let c := b.repr ⟨x, hxL⟩
      have hx_eq : x = ∑ i, (max (c i) 0 • ((b i : L) : E) +
          max (-c i) 0 • (-((b i : L) : E))) := by
        have hval := congrArg Subtype.val (b.sum_repr ⟨x, hxL⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul] at hval; rw [← hval]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases le_total 0 (c i) with hci | hci
        · rw [max_eq_left hci, max_eq_right (neg_nonpos.mpr hci), zero_smul, add_zero]
        · rw [max_eq_right hci, max_eq_left (neg_nonneg.mpr hci), zero_smul, zero_add,
            smul_neg, neg_smul, neg_neg]
      rw [hx_eq]; let H := PointedCone.hull ℝ S
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _
        (H.smul_mem (le_max_right _ 0) (PointedCone.subset_hull (Or.inl ⟨i, rfl⟩)))
        (H.smul_mem (le_max_right _ 0) (PointedCone.subset_hull (Or.inr ⟨i, rfl⟩)))
    · rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [(b i).2, L.neg_mem (b i).2]
  rw [hEq]; exact Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))

private theorem fg_closedConicHull_iff_fg_closedConicHull_prodLinealityOrthProj
    (Ω : Set ((Fin n → ℝ) × ℝ)) :
    (closedConicHull Ω).toSubmodule.FG ↔
      (closedConicHull (prodLinealityOrthProj Ω '' Ω)).toSubmodule.FG := by
  let K := closedConicHull Ω; let KL := closedConicHull (prodLinealityOrthProj Ω '' Ω)
  let L := linealitySpace K; let P := prodLinealityOrthProj Ω
  have hKL_map : KL.toSubmodule = K.toSubmodule.map
      (P.toLinearMap.restrictScalars {c : ℝ // 0 ≤ c}) := by
    refine le_antisymm (fun u hu ↦ ?_) ?_
    · have hmem := (Set.ext_iff.mp (closedConicHull_image_prodLinealityOrthProj_eq_inter Ω) u).mp hu
      exact ⟨u, hmem.1, prodLinealityOrthProj_eq_self_iff.mpr hmem.2⟩
    · rintro _ ⟨x, hxK, rfl⟩
      obtain ⟨⟨u, v⟩, ⟨hu, hv, rfl⟩, -⟩ := closedConicHull_direct_sum_prodLinealityOrthProj Ω x hxK
      have hPu : P u = u := prodLinealityOrthProj_eq_self_iff.mpr
        ((Set.ext_iff.mp (closedConicHull_image_prodLinealityOrthProj_eq_inter Ω) u).mp hu).2
      change P (u + v) ∈ KL
      rw [map_add, hPu, prodLinealityOrthProj_eq_zero_of_mem_lineality hv, add_zero]; exact hu
  have hK_sup : K.toSubmodule = KL.toSubmodule ⊔ PointedCone.ofSubmodule L := by
    refine le_antisymm (fun x hxK ↦ ?_) (sup_le (fun u hu ↦ ?_) fun x hx ↦ hx.1)
    · obtain ⟨⟨u, v⟩, ⟨hu, hv, rfl⟩, -⟩ := closedConicHull_direct_sum_prodLinealityOrthProj Ω x hxK
      exact Submodule.mem_sup.mpr ⟨u, hu, v, hv, rfl⟩
    · exact ((Set.ext_iff.mp (closedConicHull_image_prodLinealityOrthProj_eq_inter Ω) u).mp hu).1
  exact ⟨fun hfg ↦ hKL_map ▸ Submodule.FG.map _ hfg,
    fun hfg ↦ hK_sup ▸ Submodule.FG.sup hfg (fg_pointedCone_ofSubmodule L)⟩

end ProdLinealityProjection

section MainTheorem

variable {n : ℕ}

/-- **General characterization of polyhedral cutting-plane closures** (`\label{theo: equiv}`):
for any `Ω ⊆ (Fin n → ℝ) × ℝ` with `(0, 1) ∈ Ω` and nonempty `cuttingPlaneClosure Ω` (without
requiring full-dimensionality), `cuttingPlaneClosure Ω` is a convex polyhedron if and only if
`closedConicHull (prodLinealityOrthProj Ω '' Ω)` has finitely many extreme rays. -/
theorem isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays
    {Ω : Set ((Fin n → ℝ) × ℝ)} (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω)
    (hne : (cuttingPlaneClosure Ω).Nonempty) :
    TauCeti.IsConvexPolyhedron (cuttingPlaneClosure Ω) ↔
      (extremeRays (closedConicHull (prodLinealityOrthProj Ω '' Ω))).Finite := by
  rw [isConvexPolyhedron_cuttingPlaneClosure_iff_fg_closedConicHull h01 hne,
    fg_closedConicHull_iff_fg_closedConicHull_prodLinealityOrthProj Ω,
    fg_iff_finite_extremeRays_of_isSalient (isSalient_closedConicHull_prodLinealityOrthProj Ω)]

/-- **Characterization of polyhedral full-dimensional cutting-plane closures**: given
`Ω ⊆ (Fin n → ℝ) × ℝ` with `(0, 1) ∈ Ω` such that `cuttingPlaneClosure Ω` has nonempty interior,
`cuttingPlaneClosure Ω` is a convex polyhedron if and only if `closedConicHull Ω` has finitely many
extreme rays. -/
theorem isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays_of_interior_nonempty
    {Ω : Set ((Fin n → ℝ) × ℝ)} (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω)
    (hfull : (interior (cuttingPlaneClosure Ω)).Nonempty) :
    TauCeti.IsConvexPolyhedron (cuttingPlaneClosure Ω) ↔
      (extremeRays (closedConicHull Ω)).Finite := by
  have hne : (cuttingPlaneClosure Ω).Nonempty := hfull.mono interior_subset
  have hsal : (closedConicHull Ω).IsSalient :=
    (interior_cuttingPlaneClosure_nonempty_iff_isSalient h01 hne).mp hfull
  rw [isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays h01 hne,
    prodLinealityOrthProj_eq_id_of_isSalient hsal, ContinuousLinearMap.coe_id', Set.image_id]

end MainTheorem

end Papers.arxiv_1911_12943
