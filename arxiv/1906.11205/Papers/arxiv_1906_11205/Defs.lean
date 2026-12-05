module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. A. Ayupov, A. A. Zaitov, "On a metric
   on the space of monetary risk measures", arXiv:1906.11205v1, https://arxiv.org/abs/1906.11205.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UrysohnsLemma

/-!
# Normed Monetary Risk Measures, Pointwise Topology, $O$-Convexity, and Functoriality

This module formalizes the Section 1 foundations of Sh. A. Ayupov and A. A. Zaitov,
"On a metric on the space of monetary risk measures" (`arXiv:1906.11205v1`):

1. **Monetary and normed monetary risk measures**: predicates `IsMonetaryRiskMeasure` and
   `IsNormedMonetaryRiskMeasure` on functionals `C(X, ℝ) → ℝ`, and the bundled structure
   `NormedMonetaryRiskMeasure X` ($O(X)$) of order-preserving, cash-translation equivariant,
   unit-normalized functionals.
2. **Lattice and pointwise convergence topology**: pointwise partial order and lattice operations
   (`inf` and `sup`), the pointwise convergence topology induced from `C(X, ℝ) → ℝ`, Hausdorff
   separation (`T2Space`), and compactness (`CompactSpace`) when `X` is compact.
3. **Dirac measures and convex combinations**: the continuous Dirac embedding `dirac : X → O(X)`,
   its injectivity on compact Hausdorff spaces via Urysohn's lemma, and convex combinations
   `convexComb`.
4. **$O$-convexity and covariant functoriality**: `IsOConvex` via closedness and extended-real
   pointwise `sInf`/`sSup` sandwiches (together with its real-valued equivalence on nonempty
   subsets for compact `X`), closure under binary intersections (`IsOConvex.inter`), and the
   covariant functorial map `functorMap f : C(O(X), O(Y))` with fiber $O$-convexity
   (`isOConvex_preimage_functorMap`).

## Main declarations

* `Papers.arxiv_1906_11205.IsMonetaryRiskMeasure`,
  `Papers.arxiv_1906_11205.IsNormedMonetaryRiskMeasure`: predicates for monetary and normed
  monetary risk measures on `C(X, ℝ)`.
* `Papers.arxiv_1906_11205.NormedMonetaryRiskMeasure`: bundled normed monetary risk measures
  `O(X)` with `FunLike`, `PartialOrder`, `Lattice`, `TopologicalSpace`, `T2Space`, and
  `CompactSpace` (when `[CompactSpace X]`) instances.
* `Papers.arxiv_1906_11205.NormedMonetaryRiskMeasure.dirac`,
  `Papers.arxiv_1906_11205.NormedMonetaryRiskMeasure.dirac_injective`: Dirac evaluation
  measures and injectivity on compact Hausdorff spaces.
* `Papers.arxiv_1906_11205.NormedMonetaryRiskMeasure.convexComb`: convex combinations of
  normed monetary risk measures.
* `Papers.arxiv_1906_11205.IsOConvex`, `Papers.arxiv_1906_11205.isOConvex_iff_of_nonempty`,
  `Papers.arxiv_1906_11205.IsOConvex.inter`: $O$-convex subsets and closure under intersection.
* `Papers.arxiv_1906_11205.functorMap`, `Papers.arxiv_1906_11205.isOConvex_preimage_functorMap`:
  covariant pullback action on `NormedMonetaryRiskMeasure` and $O$-convexity of point fibers.

## Source correspondence

* Section 1 (Definition 1.1): `IsMonetaryRiskMeasure`, `IsNormedMonetaryRiskMeasure`,
  `NormedMonetaryRiskMeasure`, `NormedMonetaryRiskMeasure.dirac`,
  `NormedMonetaryRiskMeasure.convexComb`.
* Section 1 (Proposition 1.1): `IsOConvex`, `IsOConvex.isClosed`, `IsOConvex.inter`.
* Section 1 (Radul 1999 Lemma 3, $O$-convexity of preimages): `functorMap`, `functorMap_id`,
  `functorMap_comp`, `functorMap_dirac`, `isOConvex_preimage_functorMap`.
-/

@[expose] public section

namespace Papers.arxiv_1906_11205

/-! ### Monetary and normed monetary risk measure predicates -/

section Predicates

/-- A functional `μ : C(X, ℝ) → ℝ` is a **monetary risk measure** if it is monotone and
cash-translation equivariant relative to the unit constant function `1 : C(X, ℝ)`. -/
def IsMonetaryRiskMeasure (X : Type*) [TopologicalSpace X] (μ : C(X, ℝ) → ℝ) : Prop :=
  ProbabilityTheory.IsMonetaryRiskMeasure (1 : C(X, ℝ)) μ

/-- Definitional equality for `IsMonetaryRiskMeasure`. -/
lemma isMonetaryRiskMeasure_def (X : Type*) [TopologicalSpace X] (μ : C(X, ℝ) → ℝ) :
    IsMonetaryRiskMeasure X μ = ProbabilityTheory.IsMonetaryRiskMeasure (1 : C(X, ℝ)) μ :=
  rfl

/-- Equivalence characterization of `IsMonetaryRiskMeasure`. -/
@[simp, grind =]
lemma isMonetaryRiskMeasure_iff {X : Type*} [TopologicalSpace X] {μ : C(X, ℝ) → ℝ} :
    IsMonetaryRiskMeasure X μ ↔
      Monotone μ ∧ ∀ (φ : C(X, ℝ)) (c : ℝ), μ (φ + ContinuousMap.const X c) = μ φ + c := by
  have hsmul : ∀ c : ℝ, c • (1 : C(X, ℝ)) = ContinuousMap.const X c := fun c ↦ by
    ext x
    simp
  simp only [IsMonetaryRiskMeasure, ProbabilityTheory.isMonetaryRiskMeasure_iff, hsmul]

/-- A monetary risk measure `μ : C(X, ℝ) → ℝ` is **normed** if `μ 1 = 1`. -/
def IsNormedMonetaryRiskMeasure (X : Type*) [TopologicalSpace X] (μ : C(X, ℝ) → ℝ) : Prop :=
  IsMonetaryRiskMeasure X μ ∧ μ 1 = 1

/-- Definitional equality for `IsNormedMonetaryRiskMeasure`. -/
lemma isNormedMonetaryRiskMeasure_def (X : Type*) [TopologicalSpace X] (μ : C(X, ℝ) → ℝ) :
    IsNormedMonetaryRiskMeasure X μ = (IsMonetaryRiskMeasure X μ ∧ μ 1 = 1) :=
  rfl

/-- Equivalence characterization of `IsNormedMonetaryRiskMeasure`. -/
@[simp, grind =]
lemma isNormedMonetaryRiskMeasure_iff {X : Type*} [TopologicalSpace X] {μ : C(X, ℝ) → ℝ} :
    IsNormedMonetaryRiskMeasure X μ ↔ IsMonetaryRiskMeasure X μ ∧ μ 1 = 1 :=
  Iff.rfl

end Predicates

/-! ### Bundled normed monetary risk measures -/

/-- The space `O(X)` of **normed monetary risk measures** (order-preserving functionals) on a
topological space `X`. -/
@[ext]
structure NormedMonetaryRiskMeasure (X : Type*) [TopologicalSpace X] where
  /-- The underlying real-valued functional on `C(X, ℝ)`. -/
  toFun : C(X, ℝ) → ℝ
  /-- Monotonicity with respect to the pointwise partial order on `C(X, ℝ)`. -/
  monotone' : Monotone toFun
  /-- Cash-translation equivariance under addition of real constant functions. -/
  map_add_const' : ∀ (φ : C(X, ℝ)) (c : ℝ), toFun (φ + ContinuousMap.const X c) = toFun φ + c
  /-- Normalization on the unit constant function `1`. -/
  map_one' : toFun 1 = 1

namespace NormedMonetaryRiskMeasure

section BasicAPI

variable {X : Type*} [TopologicalSpace X]

/-- Coercion from `NormedMonetaryRiskMeasure X` to functions `C(X, ℝ) → ℝ`. -/
instance : FunLike (NormedMonetaryRiskMeasure X) C(X, ℝ) ℝ where
  coe μ := μ.toFun
  coe_injective μ ν h := by
    cases μ
    cases ν
    congr

/-- Definitional equality between `μ.toFun` and function coercion `⇑μ`. -/
@[simp]
lemma toFun_eq_coe (μ : NormedMonetaryRiskMeasure X) : μ.toFun = μ :=
  rfl

/-- Coercion of `NormedMonetaryRiskMeasure.mk` to a function recovers `toFun`. -/
@[simp, grind =]
lemma coe_mk (f : C(X, ℝ) → ℝ) (hm : Monotone f)
    (ha : ∀ (φ : C(X, ℝ)) (c : ℝ), f (φ + ContinuousMap.const X c) = f φ + c)
    (h1 : f 1 = 1) :
    ((⟨f, hm, ha, h1⟩ : NormedMonetaryRiskMeasure X) : C(X, ℝ) → ℝ) = f :=
  rfl

/-- Every normed monetary risk measure satisfies `IsMonetaryRiskMeasure`. -/
lemma isMonetaryRiskMeasure (μ : NormedMonetaryRiskMeasure X) : IsMonetaryRiskMeasure X μ :=
  isMonetaryRiskMeasure_iff.mpr ⟨μ.monotone', μ.map_add_const'⟩

/-- Every normed monetary risk measure satisfies `IsNormedMonetaryRiskMeasure`. -/
lemma isNormedMonetaryRiskMeasure (μ : NormedMonetaryRiskMeasure X) :
    IsNormedMonetaryRiskMeasure X μ :=
  ⟨μ.isMonetaryRiskMeasure, μ.map_one'⟩

/-- Monotonicity of a normed monetary risk measure. -/
lemma monotone (μ : NormedMonetaryRiskMeasure X) : Monotone μ :=
  μ.monotone'

/-- Cash-translation equivariance of a normed monetary risk measure. -/
@[simp]
lemma map_add_const (μ : NormedMonetaryRiskMeasure X) (φ : C(X, ℝ)) (c : ℝ) :
    μ (φ + ContinuousMap.const X c) = μ φ + c :=
  μ.map_add_const' φ c

/-- Normalization of a normed monetary risk measure at `1`. -/
@[simp]
lemma map_one (μ : NormedMonetaryRiskMeasure X) : μ 1 = 1 :=
  μ.map_one'

/-- Every normed monetary risk measure vanishes at `0`. -/
@[simp]
lemma map_zero (μ : NormedMonetaryRiskMeasure X) : μ 0 = 0 := by
  have h : (1 : C(X, ℝ)) + ContinuousMap.const X (-1) = 0 := by
    ext x
    simp
  have h1 := μ.map_add_const 1 (-1)
  rw [h, μ.map_one, add_neg_cancel] at h1
  exact h1

/-- Every normed monetary risk measure preserves constant functions. -/
@[simp]
lemma map_const (μ : NormedMonetaryRiskMeasure X) (c : ℝ) :
    μ (ContinuousMap.const X c) = c := by
  have h : (0 : C(X, ℝ)) + ContinuousMap.const X c = ContinuousMap.const X c := zero_add _
  have h1 := μ.map_add_const 0 c
  rw [h, μ.map_zero, zero_add] at h1
  exact h1

/-- Cash-translation equivariance under subtraction of real constants. -/
lemma map_sub_const (μ : NormedMonetaryRiskMeasure X) (φ : C(X, ℝ)) (c : ℝ) :
    μ (φ - ContinuousMap.const X c) = μ φ - c := by
  have h : φ - ContinuousMap.const X c = φ + ContinuousMap.const X (-c) := by
    ext x
    simp [sub_eq_add_neg]
  rw [h, μ.map_add_const, sub_eq_add_neg]

/-- If `NormedMonetaryRiskMeasure X` is nonempty, then `X` is nonempty. -/
theorem nonempty_of_exists : Nonempty (NormedMonetaryRiskMeasure X) → Nonempty X := by
  rintro ⟨μ⟩
  by_contra hX
  have hempty : IsEmpty X := not_nonempty_iff.mp hX
  have h01 : (0 : C(X, ℝ)) = 1 := by
    ext x
    exact hempty.elim x
  have h0 : μ 0 = 0 := μ.map_zero
  rw [h01, μ.map_one] at h0
  exact one_ne_zero h0

/-- On a compact space `X`, pointwise bounds `a ≤ φ x ≤ b` imply `a ≤ μ φ ≤ b` for every
normed monetary risk measure `μ`. -/
theorem bounds_of_compact [CompactSpace X] (μ : NormedMonetaryRiskMeasure X) (φ : C(X, ℝ))
    {a b : ℝ} (ha : ∀ x, a ≤ φ x) (hb : ∀ x, φ x ≤ b) :
    a ≤ μ φ ∧ μ φ ≤ b := by
  have hne : Nonempty X := nonempty_of_exists ⟨μ⟩
  obtain ⟨xmin, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty φ.continuous.continuousOn
  obtain ⟨xmax, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty φ.continuous.continuousOn
  have hca : ContinuousMap.const X (φ xmin) ≤ φ := fun x ↦ hmin (Set.mem_univ x)
  have hcb : φ ≤ ContinuousMap.const X (φ xmax) := fun x ↦ hmax (Set.mem_univ x)
  exact ⟨(ha xmin).trans ((μ.map_const (φ xmin)).symm.trans_le (μ.monotone hca)),
    ((μ.monotone hcb).trans_eq (μ.map_const (φ xmax))).trans (hb xmax)⟩

end BasicAPI

/-! ### Order and lattice structures -/

section LatticeStructure

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise partial order on `NormedMonetaryRiskMeasure X`. -/
instance : PartialOrder (NormedMonetaryRiskMeasure X) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

/-- Pointwise binary infimum on `NormedMonetaryRiskMeasure X`. -/
instance : Min (NormedMonetaryRiskMeasure X) where
  min μ₁ μ₂ :=
    { toFun := fun φ ↦ μ₁ φ ⊓ μ₂ φ
      monotone' := fun _ _ hφ ↦ min_le_min (μ₁.monotone hφ) (μ₂.monotone hφ)
      map_add_const' := fun φ c ↦ by simp [min_add_add_right]
      map_one' := by simp }

/-- Pointwise binary supremum on `NormedMonetaryRiskMeasure X`. -/
instance : Max (NormedMonetaryRiskMeasure X) where
  max μ₁ μ₂ :=
    { toFun := fun φ ↦ μ₁ φ ⊔ μ₂ φ
      monotone' := fun _ _ hφ ↦ max_le_max (μ₁.monotone hφ) (μ₂.monotone hφ)
      map_add_const' := fun φ c ↦ by simp [max_add_add_right]
      map_one' := by simp }

/-- Pointwise lattice structure on `NormedMonetaryRiskMeasure X`. -/
instance : Lattice (NormedMonetaryRiskMeasure X) where
  sup := (· ⊔ ·)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h₁ h₂ φ := max_le (h₁ φ) (h₂ φ)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h₁ h₂ φ := le_min (h₁ φ) (h₂ φ)

/-- Pointwise evaluation of the infimum of two normed monetary risk measures. -/
@[simp, grind =]
lemma inf_apply (μ₁ μ₂ : NormedMonetaryRiskMeasure X) (φ : C(X, ℝ)) :
    (μ₁ ⊓ μ₂) φ = μ₁ φ ⊓ μ₂ φ :=
  rfl

/-- Pointwise evaluation of the supremum of two normed monetary risk measures. -/
@[simp, grind =]
lemma sup_apply (μ₁ μ₂ : NormedMonetaryRiskMeasure X) (φ : C(X, ℝ)) :
    (μ₁ ⊔ μ₂) φ = μ₁ φ ⊔ μ₂ φ :=
  rfl

end LatticeStructure

/-! ### Pointwise convergence topology, Hausdorffness, and compactness -/

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise convergence topology on `NormedMonetaryRiskMeasure X`, induced from `C(X, ℝ) → ℝ`. -/
instance : TopologicalSpace (NormedMonetaryRiskMeasure X) :=
  TopologicalSpace.induced DFunLike.coe Pi.topologicalSpace

/-- Coercion from `NormedMonetaryRiskMeasure X` to `C(X, ℝ) → ℝ` is continuous. -/
lemma continuous_coeFn :
    Continuous (DFunLike.coe : NormedMonetaryRiskMeasure X → C(X, ℝ) → ℝ) :=
  continuous_induced_dom

/-- Pointwise evaluation at `φ : C(X, ℝ)` is continuous on `NormedMonetaryRiskMeasure X`. -/
@[fun_prop]
lemma continuous_eval (φ : C(X, ℝ)) :
    Continuous fun μ : NormedMonetaryRiskMeasure X ↦ μ φ :=
  (continuous_apply φ).comp continuous_coeFn

/-- Convergence in `NormedMonetaryRiskMeasure X` is equivalent to pointwise convergence on all
`φ : C(X, ℝ)`. -/
theorem tendsto_iff_forall_eval {ι : Type*} {F : Filter ι}
    {μs : ι → NormedMonetaryRiskMeasure X} {μ : NormedMonetaryRiskMeasure X} :
    Filter.Tendsto μs F (nhds μ) ↔
      ∀ φ : C(X, ℝ), Filter.Tendsto (fun i ↦ μs i φ) F (nhds (μ φ)) := by
  have hind : Topology.IsInducing (DFunLike.coe : NormedMonetaryRiskMeasure X → C(X, ℝ) → ℝ) :=
    ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- `NormedMonetaryRiskMeasure X` is Hausdorff under the pointwise convergence topology. -/
instance : T2Space (NormedMonetaryRiskMeasure X) :=
  ⟨fun μ ν h ↦
    let hne : (μ : C(X, ℝ) → ℝ) ≠ ν := DFunLike.coe_injective.ne h
    let ⟨u, v, hu, hv, hμ, hν, huv⟩ := t2_separation hne
    ⟨DFunLike.coe ⁻¹' u, DFunLike.coe ⁻¹' v, hu.preimage continuous_coeFn,
      hv.preimage continuous_coeFn, hμ, hν, huv.preimage DFunLike.coe⟩⟩

/-- For any compact space `X`, `NormedMonetaryRiskMeasure X` is compact in the pointwise convergence
topology. -/
instance [CompactSpace X] : CompactSpace (NormedMonetaryRiskMeasure X) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hempty : IsEmpty (NormedMonetaryRiskMeasure X) :=
      ⟨fun μ ↦ hX.false (nonempty_of_exists ⟨μ⟩).some⟩
    exact Subsingleton.compactSpace
  · have hind : Topology.IsInducing (DFunLike.coe : NormedMonetaryRiskMeasure X → C(X, ℝ) → ℝ) :=
      ⟨rfl⟩
    refine ⟨hind.isCompact_iff.mpr ?_⟩
    rw [Set.image_univ]
    have hrange :
        Set.range (DFunLike.coe : NormedMonetaryRiskMeasure X → C(X, ℝ) → ℝ) =
          (⋂ (φ : C(X, ℝ)) (ψ : C(X, ℝ)) (_ : φ ≤ ψ), {f : C(X, ℝ) → ℝ | f φ ≤ f ψ}) ∩
          (⋂ (φ : C(X, ℝ)) (c : ℝ),
            {f : C(X, ℝ) → ℝ | f (φ + ContinuousMap.const X c) = f φ + c}) ∩
          {f : C(X, ℝ) → ℝ | f 1 = 1} := by
      ext f
      simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨μ, rfl⟩
        exact ⟨⟨fun φ ψ hφψ ↦ μ.monotone hφψ, fun φ c ↦ μ.map_add_const φ c⟩, μ.map_one⟩
      · rintro ⟨⟨hm, ha⟩, h1⟩
        exact ⟨⟨f, hm, ha, h1⟩, rfl⟩
    have hclosed :
        IsClosed (Set.range (DFunLike.coe : NormedMonetaryRiskMeasure X → C(X, ℝ) → ℝ)) := by
      rw [hrange]
      refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
      · exact isClosed_iInter fun φ ↦ isClosed_iInter fun ψ ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_apply φ) (continuous_apply ψ)
      · exact isClosed_iInter fun φ ↦ isClosed_iInter fun c ↦
          isClosed_eq (continuous_apply (φ + ContinuousMap.const X c))
            ((continuous_apply φ).add continuous_const)
      · exact isClosed_eq (continuous_apply 1) continuous_const
    choose xmin _ hmin using fun φ : C(X, ℝ) ↦
      isCompact_univ.exists_isMinOn Set.univ_nonempty φ.continuous.continuousOn
    choose xmax _ hmax using fun φ : C(X, ℝ) ↦
      isCompact_univ.exists_isMaxOn Set.univ_nonempty φ.continuous.continuousOn
    have hcompact_box :
        IsCompact (Set.pi Set.univ fun φ : C(X, ℝ) ↦ Set.Icc (φ (xmin φ)) (φ (xmax φ))) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hcompact_box.of_isClosed_subset hclosed ?_
    rintro f ⟨μ, rfl⟩ φ _
    exact bounds_of_compact μ φ (fun x ↦ hmin φ (Set.mem_univ x))
      (fun x ↦ hmax φ (Set.mem_univ x))

end Topology

/-! ### Dirac measures and convex combinations -/

section DiracAndConvex

variable {X : Type*} [TopologicalSpace X]

/-- The Dirac normed monetary risk measure `δ_x` concentrated at `x : X`, given by point
evaluation `φ ↦ φ x`. -/
def dirac (x : X) : NormedMonetaryRiskMeasure X where
  toFun φ := φ x
  monotone' _ _ hφ := hφ x
  map_add_const' φ c := by simp
  map_one' := by simp

/-- Pointwise evaluation of `dirac x` at `φ : C(X, ℝ)` equals `φ x`. -/
@[simp, grind =]
lemma dirac_apply (x : X) (φ : C(X, ℝ)) : dirac x φ = φ x :=
  rfl

/-- The Dirac embedding `x ↦ dirac x` from `X` into `NormedMonetaryRiskMeasure X` is continuous. -/
@[fun_prop]
theorem continuous_dirac : Continuous (dirac : X → NormedMonetaryRiskMeasure X) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  intro φ
  exact φ.continuous

/-- On a compact Hausdorff space `X`, the Dirac map `x ↦ dirac x` is injective. -/
theorem dirac_injective [T2Space X] [CompactSpace X] :
    Function.Injective (dirac : X → NormedMonetaryRiskMeasure X) := by
  intro x y hxy
  by_contra hne
  obtain ⟨φ, hx0, hy1, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (Set.disjoint_singleton.mpr hne)
  have heq : dirac x φ = dirac y φ := DFunLike.congr_fun hxy φ
  rw [dirac_apply, dirac_apply, hx0 (Set.mem_singleton x), hy1 (Set.mem_singleton y)] at heq
  exact zero_ne_one heq

/-- Convex combination `(1 - t) * μ₁ + t * μ₂` of two normed monetary risk measures for
`t ∈ [0, 1]`. -/
def convexComb (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) : NormedMonetaryRiskMeasure X where
  toFun φ := (1 - t) * μ₁ φ + t * μ₂ φ
  monotone' _ _ hφ :=
    add_le_add (mul_le_mul_of_nonneg_left (μ₁.monotone hφ) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (μ₂.monotone hφ) ht0)
  map_add_const' φ c := by
    simp only [map_add_const]
    ring
  map_one' := by
    simp only [map_one]
    ring

/-- Pointwise evaluation of `convexComb`. -/
@[simp, grind =]
lemma convexComb_apply (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) (φ : C(X, ℝ)) :
    convexComb t ht0 ht1 μ₁ μ₂ φ = (1 - t) * μ₁ φ + t * μ₂ φ :=
  rfl

end DiracAndConvex

end NormedMonetaryRiskMeasure

/-! ### $O$-convexity and covariant functoriality -/

section OConvexity

private lemma ereal_sInf_image_coe {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddBelow s) :
    sInf (Real.toEReal '' s) = ((sInf s : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · set z : EReal := sInf (Real.toEReal '' s)
    obtain ⟨x₀, hx₀⟩ := hne
    have hz_top : z ≠ ⊤ := ((sInf_le (Set.mem_image_of_mem Real.toEReal hx₀)).trans_lt
      (EReal.coe_lt_top x₀)).ne
    obtain ⟨a, ha⟩ := hbdd
    have haz : (a : EReal) ≤ z := le_sInf fun y ⟨x, hx, hy⟩ ↦ hy ▸ EReal.coe_le_coe (ha hx)
    have hz_bot : z ≠ ⊥ := ((EReal.bot_lt_coe a).trans_le haz).ne'
    rw [← EReal.coe_toReal hz_top hz_bot, EReal.coe_le_coe_iff]
    refine le_csInf ⟨x₀, hx₀⟩ fun x hx ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hz_top hz_bot]
    exact sInf_le (Set.mem_image_of_mem Real.toEReal hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe (csInf_le hbdd hx)

private lemma ereal_sSup_image_coe {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) :
    sSup (Real.toEReal '' s) = ((sSup s : ℝ) : EReal) := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe (le_csSup hbdd hx)
  · set w : EReal := sSup (Real.toEReal '' s)
    obtain ⟨x₀, hx₀⟩ := hne
    have hw_bot : w ≠ ⊥ := ((EReal.bot_lt_coe x₀).trans_le
      (le_sSup (Set.mem_image_of_mem Real.toEReal hx₀))).ne'
    obtain ⟨b, hb⟩ := hbdd
    have hwb : w ≤ (b : EReal) := sSup_le fun y ⟨x, hx, hy⟩ ↦ hy ▸ EReal.coe_le_coe (hb hx)
    have hw_top : w ≠ ⊤ := (hwb.trans_lt (EReal.coe_lt_top b)).ne
    rw [← EReal.coe_toReal hw_top hw_bot, EReal.coe_le_coe_iff]
    refine csSup_le ⟨x₀, hx₀⟩ fun x hx ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hw_top hw_bot]
    exact le_sSup (Set.mem_image_of_mem Real.toEReal hx)

/-- A subset `A` of `NormedMonetaryRiskMeasure X` is **$O$-convex** if it is closed and closed
under taking pointwise extended-real `sInf`/`sSup` sandwiches. -/
def IsOConvex {X : Type*} [TopologicalSpace X] (A : Set (NormedMonetaryRiskMeasure X)) : Prop :=
  IsClosed A ∧ ∀ μ : NormedMonetaryRiskMeasure X,
    (∀ φ : C(X, ℝ),
      sInf ((fun ν : NormedMonetaryRiskMeasure X ↦ (ν φ : EReal)) '' A) ≤ (μ φ : EReal) ∧
      (μ φ : EReal) ≤ sSup ((fun ν : NormedMonetaryRiskMeasure X ↦ (ν φ : EReal)) '' A)) →
    μ ∈ A

/-- Definitional equality for `IsOConvex`. -/
lemma isOConvex_def {X : Type*} [TopologicalSpace X] (A : Set (NormedMonetaryRiskMeasure X)) :
    IsOConvex A =
      (IsClosed A ∧ ∀ μ : NormedMonetaryRiskMeasure X,
        (∀ φ : C(X, ℝ),
          sInf ((fun ν : NormedMonetaryRiskMeasure X ↦ (ν φ : EReal)) '' A) ≤ (μ φ : EReal) ∧
          (μ φ : EReal) ≤ sSup ((fun ν : NormedMonetaryRiskMeasure X ↦ (ν φ : EReal)) '' A)) →
        μ ∈ A) :=
  rfl

/-- Equivalence characterization of `IsOConvex`. -/
@[simp, grind =]
lemma isOConvex_iff {X : Type*} [TopologicalSpace X] {A : Set (NormedMonetaryRiskMeasure X)} :
    IsOConvex A ↔
      IsClosed A ∧ ∀ μ : NormedMonetaryRiskMeasure X,
        (∀ φ : C(X, ℝ),
          sInf ((fun ν : NormedMonetaryRiskMeasure X ↦ (ν φ : EReal)) '' A) ≤ (μ φ : EReal) ∧
          (μ φ : EReal) ≤ sSup ((fun ν : NormedMonetaryRiskMeasure X ↦ (ν φ : EReal)) '' A)) →
        μ ∈ A :=
  Iff.rfl

/-- On a compact space `X`, a nonempty subset `A` of `NormedMonetaryRiskMeasure X` is $O$-convex
if and only if it is closed and closed under real pointwise `sInf`/`sSup` sandwiches. -/
theorem isOConvex_iff_of_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {A : Set (NormedMonetaryRiskMeasure X)} (hA : A.Nonempty) :
    IsOConvex A ↔
      IsClosed A ∧ ∀ μ : NormedMonetaryRiskMeasure X,
        (∀ φ : C(X, ℝ),
          sInf ((fun ν : NormedMonetaryRiskMeasure X ↦ ν φ) '' A) ≤ μ φ ∧
          μ φ ≤ sSup ((fun ν : NormedMonetaryRiskMeasure X ↦ ν φ) '' A)) →
        μ ∈ A := by
  have hneX : Nonempty X := NormedMonetaryRiskMeasure.nonempty_of_exists ⟨hA.some⟩
  have h_eq : ∀ φ : C(X, ℝ),
      sInf ((fun ν : NormedMonetaryRiskMeasure X ↦ (ν φ : EReal)) '' A) =
        ((sInf ((fun ν : NormedMonetaryRiskMeasure X ↦ ν φ) '' A) : ℝ) : EReal) ∧
      sSup ((fun ν : NormedMonetaryRiskMeasure X ↦ (ν φ : EReal)) '' A) =
        ((sSup ((fun ν : NormedMonetaryRiskMeasure X ↦ ν φ) '' A) : ℝ) : EReal) := by
    intro φ
    obtain ⟨xmin, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty φ.continuous.continuousOn
    obtain ⟨xmax, _, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty φ.continuous.continuousOn
    have hbdd_below : BddBelow ((fun ν : NormedMonetaryRiskMeasure X ↦ ν φ) '' A) :=
      ⟨φ xmin, by
        rintro _ ⟨ν, _, rfl⟩
        exact (NormedMonetaryRiskMeasure.bounds_of_compact ν φ
          (fun x ↦ hmin (Set.mem_univ x)) (fun x ↦ hmax (Set.mem_univ x))).1⟩
    have hbdd_above : BddAbove ((fun ν : NormedMonetaryRiskMeasure X ↦ ν φ) '' A) :=
      ⟨φ xmax, by
        rintro _ ⟨ν, _, rfl⟩
        exact (NormedMonetaryRiskMeasure.bounds_of_compact ν φ
          (fun x ↦ hmin (Set.mem_univ x)) (fun x ↦ hmax (Set.mem_univ x))).2⟩
    have himg : (fun ν : NormedMonetaryRiskMeasure X ↦ (ν φ : EReal)) '' A =
        Real.toEReal '' ((fun ν : NormedMonetaryRiskMeasure X ↦ ν φ) '' A) := by
      ext z
      simp
    rw [himg]
    exact ⟨ereal_sInf_image_coe (hA.image _) hbdd_below,
      ereal_sSup_image_coe (hA.image _) hbdd_above⟩
  simp only [isOConvex_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun μ ↦ imp_congr_left ?_
  refine forall_congr' fun φ ↦ ?_
  rw [(h_eq φ).1, (h_eq φ).2, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]

/-- Every $O$-convex subset of `NormedMonetaryRiskMeasure X` is closed. -/
lemma IsOConvex.isClosed {X : Type*} [TopologicalSpace X]
    {A : Set (NormedMonetaryRiskMeasure X)} (hA : IsOConvex A) : IsClosed A :=
  hA.1

/-- The intersection of two $O$-convex subsets of `NormedMonetaryRiskMeasure X` is $O$-convex. -/
theorem IsOConvex.inter {X : Type*} [TopologicalSpace X]
    {A₁ A₂ : Set (NormedMonetaryRiskMeasure X)} (h₁ : IsOConvex A₁) (h₂ : IsOConvex A₂) :
    IsOConvex (A₁ ∩ A₂) := by
  refine ⟨h₁.1.inter h₂.1, fun μ hμ ↦ ⟨h₁.2 μ fun φ ↦ ?_, h₂.2 μ fun φ ↦ ?_⟩⟩
  · exact ⟨(sInf_le_sInf (Set.image_mono Set.inter_subset_left)).trans (hμ φ).1,
      (hμ φ).2.trans (sSup_le_sSup (Set.image_mono Set.inter_subset_left))⟩
  · exact ⟨(sInf_le_sInf (Set.image_mono Set.inter_subset_right)).trans (hμ φ).1,
      (hμ φ).2.trans (sSup_le_sSup (Set.image_mono Set.inter_subset_right))⟩

end OConvexity

section FunctorMap

/-- Covariant functorial action `O(f) : O(X) → O(Y)` of a continuous map `f : C(X, Y)`,
defined by precomposition `O(f)(μ)(ψ) = μ(ψ ∘ f)`. -/
def functorMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(NormedMonetaryRiskMeasure X, NormedMonetaryRiskMeasure Y) where
  toFun μ :=
    { toFun := fun ψ ↦ μ (ψ.comp f)
      monotone' := fun _ _ hψ ↦ μ.monotone fun x ↦ hψ (f x)
      map_add_const' := fun ψ c ↦ by simp
      map_one' := by simp }
  continuous_toFun := by
    rw [continuous_induced_rng, continuous_pi_iff]
    intro ψ
    exact NormedMonetaryRiskMeasure.continuous_eval (ψ.comp f)

/-- Definitional equality for `functorMap`. -/
lemma functorMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    functorMap f =
      { toFun := fun μ ↦
          { toFun := fun ψ ↦ μ (ψ.comp f)
            monotone' := fun _ _ hψ ↦ μ.monotone fun x ↦ hψ (f x)
            map_add_const' := fun ψ c ↦ by simp
            map_one' := by simp }
        continuous_toFun := by
          rw [continuous_induced_rng, continuous_pi_iff]
          intro ψ
          exact NormedMonetaryRiskMeasure.continuous_eval (ψ.comp f) } :=
  rfl

/-- Pointwise evaluation of `functorMap f μ` at `ψ : C(Y, ℝ)`. -/
@[simp, grind =]
lemma functorMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (μ : NormedMonetaryRiskMeasure X) (ψ : C(Y, ℝ)) :
    functorMap f μ ψ = μ (ψ.comp f) :=
  rfl

/-- `functorMap` preserves the identity continuous map. -/
@[simp]
theorem functorMap_id {X : Type*} [TopologicalSpace X] :
    functorMap (ContinuousMap.id X) = ContinuousMap.id (NormedMonetaryRiskMeasure X) := by
  ext μ ψ
  simp

/-- `functorMap` respects composition of continuous maps. -/
@[simp]
theorem functorMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    functorMap (g.comp f) = (functorMap g).comp (functorMap f) := by
  ext μ ψ
  simp

/-- `functorMap f` maps the Dirac measure `dirac x` to `dirac (f x)`. -/
@[simp]
theorem functorMap_dirac {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) :
    functorMap f (NormedMonetaryRiskMeasure.dirac x) = NormedMonetaryRiskMeasure.dirac (f x) := by
  ext ψ
  simp

/-- For any continuous map `f : C(X, Y)` and `ν : NormedMonetaryRiskMeasure Y`, the point fiber
`functorMap f ⁻¹' {ν}` is an $O$-convex subset of `NormedMonetaryRiskMeasure X`. -/
theorem isOConvex_preimage_functorMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (ν : NormedMonetaryRiskMeasure Y) :
    IsOConvex (functorMap f ⁻¹' {ν}) := by
  refine ⟨isClosed_singleton.preimage (map_continuous (functorMap f)), fun μ hμ ↦ ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  ext ψ
  simp only [NormedMonetaryRiskMeasure.toFun_eq_coe, functorMap_apply]
  have hsand := hμ (ψ.comp f)
  have hle : (ν ψ : EReal) ≤ sInf ((fun ξ : NormedMonetaryRiskMeasure X ↦
      (ξ (ψ.comp f) : EReal)) '' (functorMap f ⁻¹' {ν})) := by
    refine le_sInf ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hξ
    rw [← hξ, functorMap_apply]
  have hge : sSup ((fun ξ : NormedMonetaryRiskMeasure X ↦
      (ξ (ψ.comp f) : EReal)) '' (functorMap f ⁻¹' {ν})) ≤ (ν ψ : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hξ
    rw [← hξ, functorMap_apply]
  exact EReal.coe_injective (le_antisymm (hsand.2.trans hge) (hle.trans hsand.1))

end FunctorMap

end Papers.arxiv_1906_11205
