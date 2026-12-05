module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan S. Ellenberg, Lalit Jain,
   "Convergence rates for ordinal embedding", arXiv:1904.12994 (arXiv:1904.12994v1),
   https://arxiv.org/abs/1904.12994v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.DilationEquiv
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Definitions and Foundational Properties for Ordinal Embedding

This module develops the core metric, geometric, and optimization definitions for ordinal
embedding (non-metric multidimensional scaling) from Ellenberg and Jain,
*Convergence rates for ordinal embedding* (`arXiv:1904.12994v1`), formalized in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_1904_12994.SatisfiesQuadrupleConstraints`,
  `Papers.arxiv_1904_12994.SatisfiesTripletConstraints`: quadruple and triplet distance
  comparison constraints on finite point configurations.
* `Papers.arxiv_1904_12994.IsWeaklyIsotonic`,
  `Papers.arxiv_1904_12994.AreWeaklyIsotonic`: weak isotonicity of maps between metric spaces
  and of indexed point configurations, together with equivalence, dilation invariance, real-line
  betweenness and midpoint preservation, and the induced range-map characterization
  `areWeaklyIsotonic_iff_exists_isWeaklyIsotonic`.
* `Papers.arxiv_1904_12994.IsSimilarityHomeomorph`,
  `Papers.arxiv_1904_12994.affineSimilarity`,
  `Papers.arxiv_1904_12994.exists_affine_of_dilationEquiv_real`: metric similarities via
  `DilationEquiv` (`M ≃ᵈ M`) and the characterization of similarities of `ℝ` as nonzero affine
  maps `z ↦ a * z + b`.
* `Papers.arxiv_1904_12994.maxDisplacement`,
  `Papers.arxiv_1904_12994.lpDisplacement`,
  `Papers.arxiv_1904_12994.lpAvgDisplacement`,
  `Papers.arxiv_1904_12994.l1AvgDisplacement`,
  `Papers.arxiv_1904_12994.l1AvgDisplacement_le_lpAvgDisplacement`,
  `Papers.arxiv_1904_12994.similarityDisplacement`,
  `Papers.arxiv_1904_12994.similarityDisplacement_le_iInf_l2Displacement`: `L^∞`, `L^p`,
  normalized `L^p` and `L^1` average, and similarity-adjusted displacements, together with the
  power-mean and Procrustes upper bounds.
* `Papers.arxiv_1904_12994.hausdorffDist_range_Icc_le_iff`,
  `Papers.arxiv_1904_12994.pos_of_hausdorffDist_range_Icc_le`,
  `Papers.arxiv_1904_12994.unitCube`,
  `Papers.arxiv_1904_12994.isotonicRegion`: Hausdorff distance to `[0, 1]`, the Euclidean unit
  cube `[0, 1]^d`, and the isotonic realization region `P_x`.
* `Papers.arxiv_1904_12994.clusterShift`,
  `Papers.arxiv_1904_12994.areWeaklyIsotonic_clusterShift`,
  `Papers.arxiv_1904_12994.minPosEdgeDiff`,
  `Papers.arxiv_1904_12994.areWeaklyIsotonic_of_lt_half_minPosEdgeDiff`: the two-cluster shift
  construction and the single-point perturbation margin.
* `Papers.arxiv_1904_12994.tripletConstraintSet`,
  `Papers.arxiv_1904_12994.tripletHingeLoss`,
  `Papers.arxiv_1904_12994.equidistantSet`,
  `Papers.arxiv_1904_12994.IsBetaIsosceles`,
  `Papers.arxiv_1904_12994.IsBetaIsosceles.euclidean_iff`,
  `Papers.arxiv_1904_12994.infDist_equidistantSet_euclidean`,
  `Papers.arxiv_1904_12994.not_isBetaIsosceles_zero_scalene`,
  `Papers.arxiv_1904_12994.minIsoscelesFreeHausdorffDist`: empirical squared-norm triplet hinge
  loss and `β`-isosceles triangles in metric and Euclidean spaces.

## Source correspondence

*  (lines 164–212, 248–250, 269): quadruple and triplet comparisons, weak
  isotonicity, Hausdorff distance to `[0, 1]`, metric similarities, `d_∞` and `d_p`
  displacements, single-point perturbation margin, and the isotonic region `P_x`.
*  (lines 226–228): two-cluster arbitrarily large displacement example.
*  (lines 394–405): empirical triplet hinge-loss objective and orthogonal
  Procrustes `d_∞ ≤ d_2` upper bound.
*  (lines 445–450): `β`-isosceles triangles and minimum Hausdorff
  distance of `β`-isosceles-free subsets of `[0, 1]^d`.

## Formalization Notes

None.
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_1904_12994

/-! ### 1. Ordinal embedding constraints and weak isotonicity -/

section WeakIsotonicity

/-- An `n`-tuple `x : Fin n → M` satisfies a set `S` of ordered quadruple constraints if
`dist (x i) (x j) < dist (x k) (x l)` holds for every `(i, j, k, l) ∈ S`. -/
def SatisfiesQuadrupleConstraints {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (S : Set (Fin n × Fin n × Fin n × Fin n)) (x : Fin n → M) : Prop :=
  ∀ q ∈ S, dist (x q.1) (x q.2.1) < dist (x q.2.2.1) (x q.2.2.2)

theorem satisfiesQuadrupleConstraints_def {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (S : Set (Fin n × Fin n × Fin n × Fin n)) (x : Fin n → M) :
    SatisfiesQuadrupleConstraints S x =
      ∀ q ∈ S, dist (x q.1) (x q.2.1) < dist (x q.2.2.1) (x q.2.2.2) := by rfl

@[simp, grind =]
theorem satisfiesQuadrupleConstraints_iff {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {S : Set (Fin n × Fin n × Fin n × Fin n)} {x : Fin n → M} :
    SatisfiesQuadrupleConstraints S x ↔
      ∀ q ∈ S, dist (x q.1) (x q.2.1) < dist (x q.2.2.1) (x q.2.2.2) := by rfl

/-- An `n`-tuple `x : Fin n → M` satisfies a set `T` of ordered triplet constraints if
`dist (x i) (x j) < dist (x i) (x k)` holds for every `(i, j, k) ∈ T`. -/
def SatisfiesTripletConstraints {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (T : Set (Fin n × Fin n × Fin n)) (x : Fin n → M) : Prop :=
  ∀ t ∈ T, dist (x t.1) (x t.2.1) < dist (x t.1) (x t.2.2)

theorem satisfiesTripletConstraints_def {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (T : Set (Fin n × Fin n × Fin n)) (x : Fin n → M) :
    SatisfiesTripletConstraints T x =
      ∀ t ∈ T, dist (x t.1) (x t.2.1) < dist (x t.1) (x t.2.2) := by rfl

@[simp, grind =]
theorem satisfiesTripletConstraints_iff {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {T : Set (Fin n × Fin n × Fin n)} {x : Fin n → M} :
    SatisfiesTripletConstraints T x ↔
      ∀ t ∈ T, dist (x t.1) (x t.2.1) < dist (x t.1) (x t.2.2) := by rfl

/-- Triplet comparison constraints `(i, j, k) ∈ T` coincide with quadruple comparison constraints
of the specialized form `(i, j, i, k)`. -/
theorem satisfiesTripletConstraints_iff_quadruple {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (T : Set (Fin n × Fin n × Fin n)) (x : Fin n → M) :
    SatisfiesTripletConstraints T x ↔
      SatisfiesQuadrupleConstraints ((fun t ↦ (t.1, t.2.1, t.1, t.2.2)) '' T) x := by
  refine ⟨?_, fun h t ht ↦ h (t.1, t.2.1, t.1, t.2.2) ⟨t, ht, rfl⟩⟩
  rintro h _ ⟨t, ht, rfl⟩
  exact h t ht

/-- A map `f : M → N` between pseudometric spaces is weakly isotonic if it preserves and reflects
all strict distance comparisons from every common anchor point `m`. -/
def IsWeaklyIsotonic {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    (f : M → N) : Prop :=
  ∀ m m' m'' : M, dist m m' < dist m m'' ↔ dist (f m) (f m') < dist (f m) (f m'')

theorem isWeaklyIsotonic_def {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    (f : M → N) :
    IsWeaklyIsotonic f =
      ∀ m m' m'' : M, dist m m' < dist m m'' ↔ dist (f m) (f m') < dist (f m) (f m'') := by rfl

@[simp, grind =]
theorem isWeaklyIsotonic_iff {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    {f : M → N} :
    IsWeaklyIsotonic f ↔
      ∀ m m' m'' : M, dist m m' < dist m m'' ↔ dist (f m) (f m') < dist (f m) (f m'') := by rfl

/-- The identity map on any pseudometric space is weakly isotonic. -/
theorem IsWeaklyIsotonic.id {M : Type*} [PseudoMetricSpace M] :
    IsWeaklyIsotonic (id : M → M) := by
  intro _ _ _; rfl

/-- Weakly isotonic maps are closed under composition. -/
theorem IsWeaklyIsotonic.comp {M N P : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    [PseudoMetricSpace P] {g : N → P} {f : M → N}
    (hg : IsWeaklyIsotonic g) (hf : IsWeaklyIsotonic f) :
    IsWeaklyIsotonic (g ∘ f) :=
  fun m m' m'' ↦ (hf m m' m'').trans (hg (f m) (f m') (f m''))

/-- Every metric dilation (including `M →ᵈ N` and `M ≃ᵈ N`) is weakly isotonic. -/
theorem IsWeaklyIsotonic.of_dilation {M N F : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] [FunLike F M N] [DilationClass F M N] (f : F) :
    IsWeaklyIsotonic f := by
  intro m m' m''
  have hr : 0 < (Dilation.ratio f : ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos f)
  simp only [Dilation.dist_eq, mul_lt_mul_iff_right₀ hr]

/-- Any weakly isotonic map out of a metric space is injective. -/
theorem IsWeaklyIsotonic.injective {M N : Type*} [MetricSpace M] [PseudoMetricSpace N]
    {f : M → N} (hf : IsWeaklyIsotonic f) : Function.Injective f := by
  intro a b hab
  by_contra hne
  have hpos : dist a a < dist a b := by simpa [dist_self] using dist_pos.mpr hne
  have hfpos : dist (f a) (f a) < dist (f a) (f b) := (hf a a b).mp hpos
  simp [hab] at hfpos

/-- Two indexed point configurations `x : ι → M` and `y : ι → N` are weakly isotonic if they
agree on all strict triplet distance comparisons `dist (x i) (x j) < dist (x i) (x k)`. -/
def AreWeaklyIsotonic {ι M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    (x : ι → M) (y : ι → N) : Prop :=
  ∀ i j k : ι, dist (x i) (x j) < dist (x i) (x k) ↔ dist (y i) (y j) < dist (y i) (y k)

theorem areWeaklyIsotonic_def {ι M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    (x : ι → M) (y : ι → N) :
    AreWeaklyIsotonic x y =
      ∀ i j k : ι, dist (x i) (x j) < dist (x i) (x k) ↔ dist (y i) (y j) < dist (y i) (y k) := by
  rfl

@[simp, grind =]
theorem areWeaklyIsotonic_iff {ι M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    {x : ι → M} {y : ι → N} :
    AreWeaklyIsotonic x y ↔
      ∀ i j k : ι, dist (x i) (x j) < dist (x i) (x k) ↔ dist (y i) (y j) < dist (y i) (y k) := by
  rfl

/-- Every configuration is weakly isotonic to itself. -/
theorem AreWeaklyIsotonic.refl {ι M : Type*} [PseudoMetricSpace M] (x : ι → M) :
    AreWeaklyIsotonic x x := by
  intro _ _ _; rfl

/-- Weak isotonicity of configurations is symmetric. -/
theorem AreWeaklyIsotonic.symm {ι M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    {x : ι → M} {y : ι → N} (h : AreWeaklyIsotonic x y) : AreWeaklyIsotonic y x :=
  fun i j k ↦ (h i j k).symm

/-- Weak isotonicity of configurations is transitive across three ambient spaces. -/
theorem AreWeaklyIsotonic.trans {ι M N P : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] [PseudoMetricSpace P] {x : ι → M} {y : ι → N} {z : ι → P}
    (hxy : AreWeaklyIsotonic x y) (hyz : AreWeaklyIsotonic y z) :
    AreWeaklyIsotonic x z :=
  fun i j k ↦ (hxy i j k).trans (hyz i j k)

/-- Weakly isotonic configurations agree on non-strict triplet distance inequalities. -/
theorem AreWeaklyIsotonic.dist_le_iff_dist_le {ι M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {x : ι → M} {y : ι → N} (h : AreWeaklyIsotonic x y) (i j k : ι) :
    dist (x i) (x j) ≤ dist (x i) (x k) ↔ dist (y i) (y j) ≤ dist (y i) (y k) := by
  rw [← not_lt, ← not_lt, h i k j]

/-- Weakly isotonic configurations agree on all triplet distance equalities. -/
theorem AreWeaklyIsotonic.dist_eq_iff_dist_eq {ι M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {x : ι → M} {y : ι → N} (h : AreWeaklyIsotonic x y) (i j k : ι) :
    dist (x i) (x j) = dist (x i) (x k) ↔ dist (y i) (y j) = dist (y i) (y k) := by
  rw [le_antisymm_iff, le_antisymm_iff, h.dist_le_iff_dist_le i j k, h.dist_le_iff_dist_le i k j]

/-- Reindexing two configurations by an equivalence preserves weak isotonicity. -/
theorem areWeaklyIsotonic_comp_equiv {ι ι' M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] (x : ι → M) (y : ι → N) (e : ι' ≃ ι) :
    AreWeaklyIsotonic (x ∘ e) (y ∘ e) ↔ AreWeaklyIsotonic x y :=
  ⟨fun h i j k ↦ by simpa using h (e.symm i) (e.symm j) (e.symm k),
    fun h i j k ↦ h (e i) (e j) (e k)⟩

/-- Post-composing the right configuration with a dilation equivalence preserves weak
isotonicity. -/
theorem areWeaklyIsotonic_dilationEquiv_comp_right {ι M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] (x : ι → M) (y : ι → N) (A : N ≃ᵈ N) :
    AreWeaklyIsotonic x (A ∘ y) ↔ AreWeaklyIsotonic x y := by
  have hA := IsWeaklyIsotonic.of_dilation A
  exact ⟨fun h i j k ↦ (h i j k).trans (hA (y i) (y j) (y k)).symm,
    fun h i j k ↦ (h i j k).trans (hA (y i) (y j) (y k))⟩

/-- Post-composing the left configuration with a dilation equivalence preserves weak
isotonicity. -/
theorem areWeaklyIsotonic_dilationEquiv_comp_left {ι M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] (x : ι → M) (y : ι → N) (A : M ≃ᵈ M) :
    AreWeaklyIsotonic (A ∘ x) y ↔ AreWeaklyIsotonic x y := by
  have hA := IsWeaklyIsotonic.of_dilation A
  exact ⟨fun h i j k ↦ (hA (x i) (x j) (x k)).trans (h i j k),
    fun h i j k ↦ (hA (x i) (x j) (x k)).symm.trans (h i j k)⟩

/-- Weakly isotonic configurations in metric spaces have identical index-incidence relations. -/
theorem AreWeaklyIsotonic.eq_iff_eq {ι M N : Type*} [MetricSpace M] [MetricSpace N]
    {x : ι → M} {y : ι → N} (h : AreWeaklyIsotonic x y) (j k : ι) :
    x j = x k ↔ y j = y k := by
  rw [← dist_eq_zero, ← dist_eq_zero (x := y j)]
  simpa only [dist_self, eq_comm] using h.dist_eq_iff_dist_eq j j k

/-- Weakly isotonic configurations in metric spaces are simultaneously injective or
non-injective. -/
theorem AreWeaklyIsotonic.injective_iff {ι M N : Type*} [MetricSpace M] [MetricSpace N]
    {x : ι → M} {y : ι → N} (h : AreWeaklyIsotonic x y) :
    Function.Injective x ↔ Function.Injective y := by
  simp only [Function.Injective, h.eq_iff_eq]

/-- Two configurations `x` and `y` in metric spaces are weakly isotonic if and only if there
exists a weakly isotonic map `f : Set.range x → Set.range y` sending `x i` to `y i` for all `i`. -/
theorem areWeaklyIsotonic_iff_exists_isWeaklyIsotonic {ι M N : Type*}
    [MetricSpace M] [MetricSpace N] (x : ι → M) (y : ι → N) :
    AreWeaklyIsotonic x y ↔
      ∃ f : Set.range x → Set.range y,
        (∀ i : ι, (f ⟨x i, ⟨i, rfl⟩⟩ : N) = y i) ∧ IsWeaklyIsotonic f := by
  constructor
  · intro h
    classical
    let f : Set.range x → Set.range y := fun p ↦ ⟨y p.2.choose, ⟨p.2.choose, rfl⟩⟩
    have hf : ∀ i : ι, (f ⟨x i, ⟨i, rfl⟩⟩ : N) = y i := fun i ↦ by
      have hchoose : x (⟨i, rfl⟩ : ∃ j, x j = x i).choose = x i :=
        (⟨i, rfl⟩ : ∃ j, x j = x i).choose_spec
      exact (h.eq_iff_eq _ i).mp hchoose
    refine ⟨f, hf, ?_⟩
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ ⟨_, k, rfl⟩
    simpa only [Subtype.dist_eq, hf] using h i j k
  · rintro ⟨f, hf, hiso⟩ i j k
    have hij := hiso ⟨x i, ⟨i, rfl⟩⟩ ⟨x j, ⟨j, rfl⟩⟩ ⟨x k, ⟨k, rfl⟩⟩
    simpa only [Subtype.dist_eq, hf] using hij

private lemma real_between_iff_dist (u v w : ℝ) :
    (u ≤ w ∧ w ≤ v) ∨ (v ≤ w ∧ w ≤ u) ↔ dist u w ≤ dist u v ∧ dist v w ≤ dist v u := by
  simp only [Real.dist_eq]
  constructor
  · rintro (⟨huw, hwv⟩ | ⟨hvw, hwu⟩) <;> constructor <;>
      rw [abs_le] <;> constructor <;> cases abs_cases (u - v) <;> cases abs_cases (v - u) <;>
      linarith
  · rintro ⟨h1, h2⟩
    rw [abs_le] at h1 h2
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h2
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr hvu)] at h2
      exact Or.inr ⟨by linarith, by linarith⟩

/-- On `ℝ`, weak isotonicity preserves and reflects collinear betweenness of triples. -/
theorem AreWeaklyIsotonic.real_between_iff {ι : Type*} {x y : ι → ℝ}
    (h : AreWeaklyIsotonic x y) (i j k : ι) :
    (x i ≤ x k ∧ x k ≤ x j) ∨ (x j ≤ x k ∧ x k ≤ x i) ↔
      (y i ≤ y k ∧ y k ≤ y j) ∨ (y j ≤ y k ∧ y k ≤ y i) := by
  rw [real_between_iff_dist, real_between_iff_dist,
    h.dist_le_iff_dist_le i k j, h.dist_le_iff_dist_le j k i]

private lemma dist_lt_dist_iff_midpoint_lt {u v : ℝ} (huv : u < v) (w : ℝ) :
    dist w v < dist w u ↔ (u + v) / 2 < w := by
  rw [Real.dist_eq, Real.dist_eq, ← sq_lt_sq]
  have hident : (w - u) ^ 2 - (w - v) ^ 2 = 2 * (v - u) * (w - (u + v) / 2) := by ring
  constructor <;> intro h <;> nlinarith

/-- On `ℝ`, when `x i < x j` and `y i < y j` have matching orientation, weak isotonicity
preserves and reflects strict comparisons against the midpoint `(x i + x j) / 2`. -/
theorem AreWeaklyIsotonic.midpoint_lt_iff {ι : Type*} {x y : ι → ℝ}
    (h : AreWeaklyIsotonic x y) {i j : ι} (hx : x i < x j) (hy : y i < y j) (k : ι) :
    (x i + x j) / 2 < x k ↔ (y i + y j) / 2 < y k := by
  rw [← dist_lt_dist_iff_midpoint_lt hx, ← dist_lt_dist_iff_midpoint_lt hy]
  exact h k j i

end WeakIsotonicity

/-! ### 2. Metric similarities and affine characterization on `ℝ` -/

section Similarities

/-- A homeomorphism `f : M ≃ₜ M` is a metric similarity if it scales all pairwise distances by a
common real scalar `r`. -/
def IsSimilarityHomeomorph {M : Type*} [PseudoMetricSpace M] (f : M ≃ₜ M) : Prop :=
  ∃ r : ℝ, ∀ x y : M, dist (f x) (f y) = r * dist x y

theorem isSimilarityHomeomorph_def {M : Type*} [PseudoMetricSpace M] (f : M ≃ₜ M) :
    IsSimilarityHomeomorph f = ∃ r : ℝ, ∀ x y : M, dist (f x) (f y) = r * dist x y := by rfl

@[simp, grind =]
theorem isSimilarityHomeomorph_iff {M : Type*} [PseudoMetricSpace M] {f : M ≃ₜ M} :
    IsSimilarityHomeomorph f ↔ ∃ r : ℝ, ∀ x y : M, dist (f x) (f y) = r * dist x y := by rfl

/-- Every `DilationEquiv` (`M ≃ᵈ M`) induces a similarity homeomorphism `M ≃ₜ M`. -/
theorem DilationEquiv.isSimilarityHomeomorph {M : Type*} [PseudoMetricSpace M]
    (A : M ≃ᵈ M) : IsSimilarityHomeomorph A.toHomeomorph :=
  ⟨Dilation.ratio A, fun x y ↦ Dilation.dist_eq A x y⟩

/-- On any nontrivial metric space `M`, every similarity homeomorphism `f : M ≃ₜ M` arises from a
bundled dilation equivalence `A : M ≃ᵈ M`. -/
theorem exists_dilationEquiv_of_isSimilarityHomeomorph {M : Type*} [MetricSpace M]
    [Nontrivial M] {f : M ≃ₜ M} (hf : IsSimilarityHomeomorph f) :
    ∃ A : M ≃ᵈ M, A.toHomeomorph = f := by
  rcases hf with ⟨r, hr⟩
  obtain ⟨x₀, y₀, hne⟩ := exists_pair_ne M
  have hd_pos : 0 < dist x₀ y₀ := dist_pos.mpr hne
  have hfd_pos : 0 < dist (f x₀) (f y₀) := dist_pos.mpr (f.injective.ne hne)
  have hr_pos : 0 < r := by
    rw [hr x₀ y₀] at hfd_pos
    exact pos_of_mul_pos_left hfd_pos hd_pos.le
  have hr_ne : (⟨r, hr_pos.le⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp hr_pos.ne'
  let d : M →ᵈ M := Dilation.mkOfDistEq f ⟨⟨r, hr_pos.le⟩, hr_ne, hr⟩
  exact ⟨{ toEquiv := f.toEquiv, edist_eq' := d.edist_eq' }, Homeomorph.ext fun _ ↦ rfl⟩

/-- The nonzero affine map `z ↦ a * z + b` as a metric similarity (`ℝ ≃ᵈ ℝ`). -/
noncomputable def affineSimilarity (a b : ℝ) (ha : a ≠ 0) : ℝ ≃ᵈ ℝ where
  toEquiv :=
    { toFun := fun z ↦ a * z + b
      invFun := fun w ↦ a⁻¹ * (w - b)
      left_inv := fun z ↦ by field_simp; ring
      right_inv := fun w ↦ by field_simp; ring }
  edist_eq' :=
    (Dilation.mkOfDistEq (fun z ↦ a * z + b)
      ⟨⟨|a|, abs_nonneg a⟩, NNReal.coe_ne_zero.mp (abs_pos.mpr ha).ne', fun x y ↦ by
        change |a * x + b - (a * y + b)| = |a| * |x - y|
        rw [show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul]⟩).edist_eq'

@[simp, grind =]
theorem affineSimilarity_apply (a b : ℝ) (ha : a ≠ 0) (z : ℝ) :
    affineSimilarity a b ha z = a * z + b := by rfl

@[simp, grind =]
theorem affineSimilarity_symm_apply (a b : ℝ) (ha : a ≠ 0) (w : ℝ) :
    (affineSimilarity a b ha).symm w = a⁻¹ * (w - b) := by rfl

/-- The dilation ratio of `affineSimilarity a b ha` equals `|a|`. -/
@[simp]
theorem coe_ratio_affineSimilarity (a b : ℝ) (ha : a ≠ 0) :
    (Dilation.ratio (affineSimilarity a b ha) : ℝ) = |a| := by
  have hd : dist ((affineSimilarity a b ha) 1) ((affineSimilarity a b ha) 0) =
      (Dilation.ratio (affineSimilarity a b ha) : ℝ) * dist (1 : ℝ) 0 :=
    Dilation.dist_eq (affineSimilarity a b ha) 1 0
  simp only [affineSimilarity_apply, Real.dist_eq, mul_one, mul_zero, zero_add, sub_zero,
    abs_one, add_sub_cancel_right] at hd
  exact hd.symm

/-- Every metric similarity `A : ℝ ≃ᵈ ℝ` of the real line is an affine linear map `z ↦ a * z + b`
with `a ≠ 0`. -/
theorem exists_affine_of_dilationEquiv_real (A : ℝ ≃ᵈ ℝ) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ z : ℝ, A z = a * z + b := by
  let b : ℝ := A 0
  let r : ℝ := Dilation.ratio A
  have hr_pos : 0 < r := NNReal.coe_pos.mpr (Dilation.ratio_pos A)
  have hdist : ∀ x y : ℝ, |A x - A y| = r * |x - y| := fun x y ↦ by
    simpa only [Real.dist_eq] using Dilation.dist_eq A x y
  let a : ℝ := A 1 - b
  have ha_abs : |a| = r := by simpa [a, b] using hdist 1 0
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ha_abs; linarith
  have ha_sq : a ^ 2 = r ^ 2 := by rw [← sq_abs a, ha_abs]
  refine ⟨a, b, ha_ne, fun z ↦ ?_⟩
  have hz0 : (A z - b) ^ 2 = a ^ 2 * z ^ 2 := by
    have h0 := hdist z 0
    simp only [sub_zero] at h0
    calc (A z - b) ^ 2 = |A z - b| ^ 2 := (sq_abs _).symm
      _ = (r * |z|) ^ 2 := by rw [h0]
      _ = r ^ 2 * |z| ^ 2 := by ring
      _ = a ^ 2 * z ^ 2 := by rw [ha_sq, sq_abs]
  have hz1 : (A z - b - a) ^ 2 = a ^ 2 * (z - 1) ^ 2 := by
    have h1 := hdist z 1
    have hsub : A z - b - a = A z - A 1 := by ring
    calc (A z - b - a) ^ 2 = |A z - A 1| ^ 2 := by rw [hsub, sq_abs]
      _ = (r * |z - 1|) ^ 2 := by rw [h1]
      _ = r ^ 2 * |z - 1| ^ 2 := by ring
      _ = a ^ 2 * (z - 1) ^ 2 := by rw [ha_sq, sq_abs]
  have hprod : 2 * a * (A z - (a * z + b)) = 0 := by linear_combination hz0 - hz1
  rcases mul_eq_zero.mp hprod with h2a | hlin
  · exact absurd h2a (mul_ne_zero two_ne_zero ha_ne)
  · linarith

/-- Every similarity `A : ℝ ≃ᵈ ℝ` is equal to `affineSimilarity a b ha` for some `a ≠ 0` and `b`. -/
theorem exists_eq_affineSimilarity (A : ℝ ≃ᵈ ℝ) :
    ∃ (a b : ℝ) (ha : a ≠ 0), A = affineSimilarity a b ha := by
  obtain ⟨a, b, ha, hA⟩ := exists_affine_of_dilationEquiv_real A
  exact ⟨a, b, ha, DilationEquiv.ext hA⟩

end Similarities

/-! ### 3. Displacements and the Procrustes upper bound -/

section Displacements

/-- The `L^∞` (maximum pointwise) displacement `d_∞(x, y) = ⨆ i, dist (x i) (y i)` between two
`n`-tuples `x, y : Fin n → M`. -/
noncomputable def maxDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) : ℝ :=
  ⨆ i : Fin n, dist (x i) (y i)

theorem maxDisplacement_def {n : ℕ} {M : Type*} [PseudoMetricSpace M] (x y : Fin n → M) :
    maxDisplacement x y = ⨆ i : Fin n, dist (x i) (y i) := by rfl

@[simp]
theorem maxDisplacement_zero {M : Type*} [PseudoMetricSpace M] (x y : Fin 0 → M) :
    maxDisplacement x y = 0 := by
  simp [maxDisplacement]

/-- The maximum displacement is always nonnegative. -/
theorem maxDisplacement_nonneg {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) : 0 ≤ maxDisplacement x y :=
  Real.iSup_nonneg fun _ ↦ dist_nonneg

/-- Every pointwise distance `dist (x i) (y i)` is bounded above by `maxDisplacement x y`. -/
theorem dist_le_maxDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) (i : Fin n) : dist (x i) (y i) ≤ maxDisplacement x y := by
  rw [maxDisplacement]
  exact le_ciSup (f := fun j ↦ dist (x j) (y j)) (Finite.bddAbove_range _) i

/-- Maximum displacement is symmetric in its two configuration arguments. -/
theorem maxDisplacement_symm {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) : maxDisplacement x y = maxDisplacement y x := by
  simp only [maxDisplacement, dist_comm]

/-- The maximum displacement from any configuration to itself is zero. -/
@[simp]
theorem maxDisplacement_self {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x : Fin n → M) : maxDisplacement x x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    simp [maxDisplacement]

/-- Maximum displacement satisfies the triangle inequality. -/
theorem maxDisplacement_triangle {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y z : Fin n → M) :
    maxDisplacement x z ≤ maxDisplacement x y + maxDisplacement y z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [maxDisplacement]
    refine ciSup_le fun i ↦ (dist_triangle (x i) (y i) (z i)).trans ?_
    exact add_le_add (dist_le_maxDisplacement x y i) (dist_le_maxDisplacement y z i)

/-- Reindexing two configurations by `e : Fin m ≃ Fin n` preserves `maxDisplacement`. -/
@[simp]
theorem maxDisplacement_comp_equiv {m n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) (e : Fin m ≃ Fin n) :
    maxDisplacement (x ∘ e) (y ∘ e) = maxDisplacement x y := by
  simpa only [maxDisplacement, Function.comp_apply] using
    e.iSup_comp (g := fun i ↦ dist (x i) (y i))

/-- For `0 < n`, the supremum in `maxDisplacement x y` is attained at some index `i : Fin n`. -/
theorem exists_dist_eq_maxDisplacement {n : ℕ} (hn : 0 < n) {M : Type*}
    [PseudoMetricSpace M] (x y : Fin n → M) :
    ∃ i : Fin n, dist (x i) (y i) = maxDisplacement x y := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin n ↦ dist (x i) (y i)) Finset.univ_nonempty
  refine ⟨i₀, le_antisymm (dist_le_maxDisplacement x y i₀) ?_⟩
  rw [maxDisplacement]
  exact ciSup_le fun i ↦ hi₀ i (Finset.mem_univ i)

/-- For `0 < n` and any threshold `B : ℝ`, `maxDisplacement x y ≤ B` holds if and only if
`dist (x i) (y i) ≤ B` for every `i : Fin n`. -/
theorem maxDisplacement_le_iff {n : ℕ} (hn : 0 < n) {M : Type*} [PseudoMetricSpace M]
    {x y : Fin n → M} {B : ℝ} :
    maxDisplacement x y ≤ B ↔ ∀ i : Fin n, dist (x i) (y i) ≤ B := by
  obtain ⟨i₀, hi₀⟩ := exists_dist_eq_maxDisplacement hn x y
  exact ⟨fun h i ↦ (dist_le_maxDisplacement x y i).trans h, fun h ↦ by rw [← hi₀]; exact h i₀⟩

/-- For `0 < n` and any threshold `B : ℝ`, `maxDisplacement x y < B` holds if and only if
`dist (x i) (y i) < B` for every `i : Fin n`. -/
theorem maxDisplacement_lt_iff {n : ℕ} (hn : 0 < n) {M : Type*} [PseudoMetricSpace M]
    {x y : Fin n → M} {B : ℝ} :
    maxDisplacement x y < B ↔ ∀ i : Fin n, dist (x i) (y i) < B := by
  obtain ⟨i₀, hi₀⟩ := exists_dist_eq_maxDisplacement hn x y
  exact ⟨fun h i ↦ (dist_le_maxDisplacement x y i).trans_lt h, fun h ↦ by rw [← hi₀]; exact h i₀⟩

/-- For `0 < n` and any threshold `B : ℝ`, `B ≤ maxDisplacement x y` holds if and only if
`B ≤ dist (x i) (y i)` for some `i : Fin n`. -/
theorem le_maxDisplacement_iff {n : ℕ} (hn : 0 < n) {M : Type*} [PseudoMetricSpace M]
    {x y : Fin n → M} {B : ℝ} :
    B ≤ maxDisplacement x y ↔ ∃ i : Fin n, B ≤ dist (x i) (y i) := by
  obtain ⟨i₀, hi₀⟩ := exists_dist_eq_maxDisplacement hn x y
  refine ⟨fun h ↦ ⟨i₀, ?_⟩, fun ⟨i, hi⟩ ↦ hi.trans (dist_le_maxDisplacement x y i)⟩
  rwa [hi₀]

/-- For `0 < n` and any threshold `B : ℝ`, `B < maxDisplacement x y` holds if and only if
`B < dist (x i) (y i)` for some `i : Fin n`. -/
theorem lt_maxDisplacement_iff {n : ℕ} (hn : 0 < n) {M : Type*} [PseudoMetricSpace M]
    {x y : Fin n → M} {B : ℝ} :
    B < maxDisplacement x y ↔ ∃ i : Fin n, B < dist (x i) (y i) := by
  obtain ⟨i₀, hi₀⟩ := exists_dist_eq_maxDisplacement hn x y
  refine ⟨fun h ↦ ⟨i₀, ?_⟩, fun ⟨i, hi⟩ ↦ hi.trans_le (dist_le_maxDisplacement x y i)⟩
  rwa [hi₀]

/-- The `L^p` displacement `d_p(x, y) = (∑ i, dist (x i) (y i) ^ p) ^ (1 / p)` between two
`n`-tuples `x, y : Fin n → M`. -/
noncomputable def lpDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M] (p : ℝ)
    (x y : Fin n → M) : ℝ :=
  (∑ i : Fin n, dist (x i) (y i) ^ p) ^ (1 / p)

theorem lpDisplacement_def {n : ℕ} {M : Type*} [PseudoMetricSpace M] (p : ℝ)
    (x y : Fin n → M) :
    lpDisplacement p x y = (∑ i : Fin n, dist (x i) (y i) ^ p) ^ (1 / p) := by rfl

/-- The `L^p` displacement is always nonnegative. -/
theorem lpDisplacement_nonneg {n : ℕ} {M : Type*} [PseudoMetricSpace M] (p : ℝ)
    (x y : Fin n → M) : 0 ≤ lpDisplacement p x y :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) (1 / p)

/-- The average `L^1` displacement `n⁻¹ * ∑ i, dist (x i) (y i)` between two `n`-tuples. -/
noncomputable def l1AvgDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i) (y i)

theorem l1AvgDisplacement_def {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) :
    l1AvgDisplacement x y = (n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i) (y i) := by rfl

/-- The average `L^1` displacement is nonnegative. -/
theorem l1AvgDisplacement_nonneg {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) : 0 ≤ l1AvgDisplacement x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

/-- The average `L^1` displacement never exceeds the maximum displacement. -/
theorem l1AvgDisplacement_le_maxDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) : l1AvgDisplacement x y ≤ maxDisplacement x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [l1AvgDisplacement]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [l1AvgDisplacement, inv_mul_le_iff₀ hn_pos]
    calc ∑ i : Fin n, dist (x i) (y i)
        ≤ ∑ _i : Fin n, maxDisplacement x y :=
          Finset.sum_le_sum fun i _ ↦ dist_le_maxDisplacement x y i
      _ = (n : ℝ) * maxDisplacement x y := by simp

/-- The normalized (average) `L^p` displacement `((n : ℝ)⁻¹ * ∑ i, dist (x i) (y i) ^ p) ^ (1 / p)`
between two `n`-tuples `x, y : Fin n → M`. -/
noncomputable def lpAvgDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M] (p : ℝ)
    (x y : Fin n → M) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i) (y i) ^ p) ^ (1 / p)

theorem lpAvgDisplacement_def {n : ℕ} {M : Type*} [PseudoMetricSpace M] (p : ℝ)
    (x y : Fin n → M) :
    lpAvgDisplacement p x y = ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i) (y i) ^ p) ^ (1 / p) := by rfl

/-- The normalized `L^p` displacement is always nonnegative. -/
theorem lpAvgDisplacement_nonneg {n : ℕ} {M : Type*} [PseudoMetricSpace M] (p : ℝ)
    (x y : Fin n → M) : 0 ≤ lpAvgDisplacement p x y :=
  Real.rpow_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p))
    (1 / p)

/-- The normalized `L^p` displacement differs from `lpDisplacement p x y` by the factor
`((n : ℝ)⁻¹) ^ (1 / p)`. -/
theorem lpAvgDisplacement_eq_inv_rpow_mul_lpDisplacement {n : ℕ} {M : Type*}
    [PseudoMetricSpace M] (p : ℝ) (x y : Fin n → M) :
    lpAvgDisplacement p x y = ((n : ℝ)⁻¹) ^ (1 / p) * lpDisplacement p x y := by
  rw [lpAvgDisplacement, lpDisplacement,
    Real.mul_rpow (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)]

/-- At exponent `p = 1`, `lpAvgDisplacement 1 x y` coincides with `l1AvgDisplacement x y`. -/
@[simp]
theorem lpAvgDisplacement_one {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) : lpAvgDisplacement 1 x y = l1AvgDisplacement x y := by
  simp [lpAvgDisplacement, l1AvgDisplacement]

/-- For every `0 < p`, the normalized `L^p` displacement never exceeds `maxDisplacement x y`. -/
theorem lpAvgDisplacement_le_maxDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    {p : ℝ} (hp : 0 < p) (x y : Fin n → M) :
    lpAvgDisplacement p x y ≤ maxDisplacement x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lpAvgDisplacement, hp.ne']
  · have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hsum_le :
        (n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i) (y i) ^ p ≤ maxDisplacement x y ^ p := by
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i) (y i) ^ p
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, maxDisplacement x y ^ p :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦
                Real.rpow_le_rpow dist_nonneg (dist_le_maxDisplacement x y i) hp.le)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = (n : ℝ)⁻¹ * ((n : ℝ) * maxDisplacement x y ^ p) := by simp
        _ = maxDisplacement x y ^ p := inv_mul_cancel_left₀ hn_ne _
    calc lpAvgDisplacement p x y
        ≤ (maxDisplacement x y ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p))
            hsum_le (div_nonneg zero_le_one hp.le)
      _ = maxDisplacement x y := by
          rw [← Real.rpow_mul (maxDisplacement_nonneg x y), mul_one_div_cancel hp.ne',
            Real.rpow_one]

/-- Power-mean (Jensen) inequality: for every `1 ≤ p`, the average `L^1` displacement is bounded
above by the normalized `L^p` displacement `lpAvgDisplacement p x y`. -/
theorem l1AvgDisplacement_le_lpAvgDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    {p : ℝ} (hp : 1 ≤ p) (x y : Fin n → M) :
    l1AvgDisplacement x y ≤ lpAvgDisplacement p x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [l1AvgDisplacement] using lpAvgDisplacement_nonneg p x y
  · have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hmean := Real.arith_mean_le_rpow_mean Finset.univ
      (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun i : Fin n ↦ dist (x i) (y i))
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) (by simp [hn_ne])
      (fun _ _ ↦ dist_nonneg) hp
    simpa only [l1AvgDisplacement, lpAvgDisplacement, Finset.mul_sum] using hmean

/-- The similarity-adjusted displacement `⨅ A : M ≃ᵈ M, maxDisplacement x (A ∘ y)`. -/
noncomputable def similarityDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) : ℝ :=
  ⨅ A : M ≃ᵈ M, maxDisplacement x (A ∘ y)

theorem similarityDisplacement_def {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) :
    similarityDisplacement x y = ⨅ A : M ≃ᵈ M, maxDisplacement x (A ∘ y) := by rfl

/-- Similarity-adjusted displacement is nonnegative. -/
theorem similarityDisplacement_nonneg {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x y : Fin n → M) : 0 ≤ similarityDisplacement x y :=
  Real.iInf_nonneg fun A ↦ maxDisplacement_nonneg x (A ∘ y)

/-- For every metric similarity `A : M ≃ᵈ M`, `similarityDisplacement x y` is at most
`maxDisplacement x (A ∘ y)`. -/
theorem similarityDisplacement_le_maxDisplacement {n : ℕ} {M : Type*}
    [PseudoMetricSpace M] (x y : Fin n → M) (A : M ≃ᵈ M) :
    similarityDisplacement x y ≤ maxDisplacement x (A ∘ y) := by
  rw [similarityDisplacement]
  exact ciInf_le ⟨0, by rintro _ ⟨B, rfl⟩; exact maxDisplacement_nonneg x (B ∘ y)⟩ A

/-- A lower bound `B ≤ similarityDisplacement x y` holds if and only if
`B ≤ maxDisplacement x (A ∘ y)` for every similarity `A : M ≃ᵈ M`. -/
theorem le_similarityDisplacement_iff {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    {x y : Fin n → M} {B : ℝ} :
    B ≤ similarityDisplacement x y ↔ ∀ A : M ≃ᵈ M, B ≤ maxDisplacement x (A ∘ y) := by
  have : Nonempty (M ≃ᵈ M) := ⟨DilationEquiv.refl M⟩
  rw [similarityDisplacement]
  exact le_ciInf_iff ⟨0, by rintro _ ⟨A, rfl⟩; exact maxDisplacement_nonneg x (A ∘ y)⟩

/-- For every `p ≥ 1`, the `L^∞` displacement is bounded above by the `L^p` displacement. -/
theorem maxDisplacement_le_lpDisplacement {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    {p : ℝ} (hp : 1 ≤ p) (x y : Fin n → M) :
    maxDisplacement x y ≤ lpDisplacement p x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using lpDisplacement_nonneg p x y
  · obtain ⟨i₀, hi₀⟩ := exists_dist_eq_maxDisplacement hn x y
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hinv_nonneg : 0 ≤ 1 / p := div_nonneg zero_le_one hp_pos.le
    have hle : dist (x i₀) (y i₀) ^ p ≤ ∑ i : Fin n, dist (x i) (y i) ^ p :=
      Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg dist_nonneg p) (Finset.mem_univ i₀)
    calc maxDisplacement x y
        = dist (x i₀) (y i₀) := hi₀.symm
      _ = (dist (x i₀) (y i₀) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (∑ i : Fin n, dist (x i) (y i) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) hle hinv_nonneg

/-- Orthogonal Procrustes inequality: the infimum `L^∞` similarity displacement is bounded above
by the infimum `L^2` similarity displacement. -/
theorem similarityDisplacement_le_iInf_l2Displacement {n : ℕ} {M : Type*}
    [PseudoMetricSpace M] (x y : Fin n → M) :
    similarityDisplacement x y ≤ ⨅ A : M ≃ᵈ M, lpDisplacement 2 x (A ∘ y) := by
  have : Nonempty (M ≃ᵈ M) := ⟨DilationEquiv.refl M⟩
  exact le_ciInf fun A ↦
    (similarityDisplacement_le_maxDisplacement x y A).trans
      (maxDisplacement_le_lpDisplacement (by norm_num : (1 : ℝ) ≤ 2) x (A ∘ y))

end Displacements

/-! ### 4. Hausdorff distance to `[0, 1]`, the unit cube `[0, 1]^d`, and `P_x` -/

section HausdorffAndCube

/-- For a nonempty tuple `x : Fin n → ℝ` contained in `[0, 1]`, the Hausdorff distance from
`Set.range x` to `[0, 1]` is at most `α` if and only if every point of `[0, 1]` lies within `α`
of some `x i`. -/
theorem hausdorffDist_range_Icc_le_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} :
    Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin n, |t - x i| ≤ α := by
  constructor
  · intro hH t ht
    have hne_x : (Set.range x).Nonempty := ⟨x ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
    have hne_I : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    have hfin : Metric.hausdorffEDist (Set.Icc (0 : ℝ) 1) (Set.range x) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_I hne_x
        (Metric.isBounded_Icc (0 : ℝ) 1) (Set.finite_range x).isBounded
    have hinf : Metric.infDist t (Set.range x) ≤ α := by
      calc Metric.infDist t (Set.range x)
          ≤ Metric.hausdorffDist (Set.Icc (0 : ℝ) 1) (Set.range x) :=
            Metric.infDist_le_hausdorffDist_of_mem ht hfin
        _ = Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) :=
            Metric.hausdorffDist_comm
        _ ≤ α := hH
    obtain ⟨u, ⟨i, rfl⟩, hu⟩ := (Set.finite_range x).isCompact.exists_infDist_eq_dist hne_x t
    exact ⟨i, by simpa only [Real.dist_eq, hu] using hinf⟩
  · intro H
    obtain ⟨i₀, hi₀⟩ := H 0 ⟨le_rfl, zero_le_one⟩
    have hα : 0 ≤ α := (abs_nonneg _).trans hi₀
    refine Metric.hausdorffDist_le_of_mem_dist hα ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨x i, hx i, by simp [hα]⟩
    · intro t ht
      obtain ⟨i, hi⟩ := H t ht
      exact ⟨x i, ⟨i, rfl⟩, by simpa only [Real.dist_eq] using hi⟩

/-- Any `n`-point subset of `[0, 1]` (`0 < n`) has Hausdorff distance at least `(2 * n)⁻¹` from
`[0, 1]`. -/
theorem inv_two_mul_le_of_hausdorffDist_range_Icc_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {α : ℝ}
    (hH : Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α) :
    (2 * (n : ℝ))⁻¹ ≤ α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcov := (hausdorffDist_range_Icc_le_iff hn hx).mp hH
  let g : Fin (n + 1) → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hg_mem : ∀ k : Fin (n + 1), g k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    exact ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr hk_le⟩
  choose idx hidx using fun k : Fin (n + 1) ↦ hcov (g k) (hg_mem k)
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hcard
  have hgap : (n : ℝ)⁻¹ ≤ |g k₁ - g k₂| := by
    have hne_nat : (k₁ : ℕ) ≠ (k₂ : ℕ) := Fin.val_ne_of_ne hne
    have hdiff : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hle_r : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle_r : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    calc (n : ℝ)⁻¹ = 1 / (n : ℝ) := (one_div (n : ℝ)).symm
      _ ≤ |(k₁ : ℝ) - (k₂ : ℝ)| / (n : ℝ) := div_le_div_of_nonneg_right hdiff hn_pos.le
      _ = |g k₁ - g k₂| := by simp only [g, ← sub_div, abs_div, abs_of_pos hn_pos]
  have htri : |g k₁ - g k₂| ≤ 2 * α := by
    calc |g k₁ - g k₂|
        = |(g k₁ - x (idx k₁)) - (g k₂ - x (idx k₂))| := by rw [heq]; ring_nf
      _ ≤ |g k₁ - x (idx k₁)| + |g k₂ - x (idx k₂)| := abs_sub _ _
      _ ≤ α + α := add_le_add (hidx k₁) (hidx k₂)
      _ = 2 * α := (two_mul α).symm
  have h2n : (n : ℝ)⁻¹ ≤ 2 * α := hgap.trans htri
  rw [mul_inv_rev]
  linarith

/-- Any `α` upper-bounding the Hausdorff distance from a finite `n`-tuple (`0 < n`) in `[0, 1]`
to `[0, 1]` is strictly positive. -/
theorem pos_of_hausdorffDist_range_Icc_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {α : ℝ}
    (hH : Metric.hausdorffDist (Set.range x) (Set.Icc (0 : ℝ) 1) ≤ α) : 0 < α := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  exact (inv_pos.mpr hn_pos).trans_le (inv_two_mul_le_of_hausdorffDist_range_Icc_le hn hx hH)

/-- The `d`-dimensional Euclidean unit cube `[0, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { v | ∀ j : Fin d, v j ∈ Set.Icc (0 : ℝ) 1 }

theorem unitCube_def (d : ℕ) :
    unitCube d = { v | ∀ j : Fin d, v j ∈ Set.Icc (0 : ℝ) 1 } := by rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ unitCube d ↔ ∀ j : Fin d, v j ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- The origin `0` belongs to `unitCube d` in every dimension `d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- Any two points in `unitCube d` are at Euclidean distance at most `√d`. -/
theorem dist_le_sqrt_of_mem_unitCube {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitCube d) (hv : v ∈ unitCube d) : dist u v ≤ Real.sqrt d := by
  rw [dist_eq_norm]
  have hsq : ‖u - v‖ ^ 2 ≤ (d : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin d, ‖(u - v) j‖ ^ 2
        ≤ ∑ _j : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          obtain ⟨hu0, hu1⟩ := hu j
          obtain ⟨hv0, hv1⟩ := hv j
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          nlinarith
      _ = (d : ℝ) := by simp
  exact Real.le_sqrt_of_sq_le hsq

/-- The Euclidean unit cube `unitCube d` is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have hclosed : IsClosed (unitCube d) := by
    have heq : unitCube d =
        ⋂ j : Fin d, (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) ⁻¹' Set.Icc 0 1 := by
      ext v; simp [unitCube]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
  have hbdd : Bornology.IsBounded (unitCube d) :=
    Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) |>.mpr
      ⟨Real.sqrt d, fun v hv ↦ Metric.mem_closedBall.mpr
        (dist_le_sqrt_of_mem_unitCube hv (zero_mem_unitCube d))⟩
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The region `P_x` of all `n`-tuples `y` in `([0, 1]^d)^n` weakly isotonic to `x`. -/
def isotonicRegion {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  { y | (∀ i, y i ∈ unitCube d) ∧ AreWeaklyIsotonic x y }

theorem isotonicRegion_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    isotonicRegion x = { y | (∀ i, y i ∈ unitCube d) ∧ AreWeaklyIsotonic x y } := by rfl

@[simp, grind =]
theorem mem_isotonicRegion_iff {n d : ℕ} {x y : Fin n → EuclideanSpace ℝ (Fin d)} :
    y ∈ isotonicRegion x ↔ (∀ i, y i ∈ unitCube d) ∧ AreWeaklyIsotonic x y := by rfl

/-- Every tuple `x` in `([0, 1]^d)^n` belongs to its own isotonic region `isotonicRegion x`. -/
theorem self_mem_isotonicRegion {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, x i ∈ unitCube d) : x ∈ isotonicRegion x :=
  ⟨hx, AreWeaklyIsotonic.refl x⟩

end HausdorffAndCube

/-! ### 5. Two-cluster shift, perturbation margin, hinge loss, and `β`-isosceles sets -/

section ExamplesAndProblems

/-- The two-cluster shift sending the first `m` points `x i` (`i < m`) to themselves and
translating the remaining `m` points `x i` (`m ≤ i`) by `S`. -/
def clusterShift (m : ℕ) (S : ℝ) (x : Fin (2 * m) → ℝ) : Fin (2 * m) → ℝ :=
  fun i ↦ if (i : ℕ) < m then x i else x i + S

theorem clusterShift_def (m : ℕ) (S : ℝ) (x : Fin (2 * m) → ℝ) :
    clusterShift m S x = fun i : Fin (2 * m) ↦ if (i : ℕ) < m then x i else x i + S := by rfl

@[simp, grind =]
theorem clusterShift_apply (m : ℕ) (S : ℝ) (x : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    clusterShift m S x i = if (i : ℕ) < m then x i else x i + S := by rfl

/-- Shifting the upper cluster `[9/10, 11/10]` away from the lower cluster `[-1/10, 1/10]` by any
`S ≥ 0` preserves all strict triplet comparisons. -/
theorem areWeaklyIsotonic_clusterShift {m : ℕ} {S : ℝ} (hS : 0 ≤ S) {x : Fin (2 * m) → ℝ}
    (hlo : ∀ i : Fin (2 * m), (i : ℕ) < m → x i ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10))
    (hhi : ∀ i : Fin (2 * m), m ≤ (i : ℕ) → x i ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) :
    AreWeaklyIsotonic x (clusterShift m S x) := by
  intro i j k
  simp only [Real.dist_eq, clusterShift_apply]
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> by_cases hk : (k : ℕ) < m
  · simp only [hi, hj, hk, ↓reduceIte]
  · simp only [hi, hj, hk, ↓reduceIte]
    obtain ⟨hxi0, hxi1⟩ := hlo i hi
    obtain ⟨hxj0, hxj1⟩ := hlo j hj
    obtain ⟨hxk0, hxk1⟩ := hhi k (Nat.le_of_not_lt hk)
    have hij : |x i - x j| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hik : 4 / 5 ≤ |x i - x k| := by rw [abs_of_neg (by linarith)]; linarith
    have hyik : 4 / 5 ≤ |x i - (x k + S)| := by rw [abs_of_neg (by linarith)]; linarith
    exact iff_of_true (by linarith) (by linarith)
  · simp only [hi, hj, hk, ↓reduceIte]
    obtain ⟨hxi0, hxi1⟩ := hlo i hi
    obtain ⟨hxj0, hxj1⟩ := hhi j (Nat.le_of_not_lt hj)
    obtain ⟨hxk0, hxk1⟩ := hlo k hk
    have hij : 4 / 5 ≤ |x i - x j| := by rw [abs_of_neg (by linarith)]; linarith
    have hyij : 4 / 5 ≤ |x i - (x j + S)| := by rw [abs_of_neg (by linarith)]; linarith
    have hik : |x i - x k| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact iff_of_false (by linarith) (by linarith)
  · simp only [hi, hj, hk, ↓reduceIte]
    obtain ⟨hxi0, hxi1⟩ := hlo i hi
    obtain ⟨hxj0, hxj1⟩ := hhi j (Nat.le_of_not_lt hj)
    obtain ⟨hxk0, hxk1⟩ := hhi k (Nat.le_of_not_lt hk)
    rw [abs_of_neg (show x i - x j < 0 by linarith),
      abs_of_neg (show x i - x k < 0 by linarith),
      abs_of_neg (show x i - (x j + S) < 0 by linarith),
      abs_of_neg (show x i - (x k + S) < 0 by linarith)]
    constructor <;> intro h <;> linarith
  · simp only [hi, hj, hk, ↓reduceIte]
    obtain ⟨hxi0, hxi1⟩ := hhi i (Nat.le_of_not_lt hi)
    obtain ⟨hxj0, hxj1⟩ := hlo j hj
    obtain ⟨hxk0, hxk1⟩ := hlo k hk
    rw [abs_of_pos (show 0 < x i - x j by linarith),
      abs_of_pos (show 0 < x i - x k by linarith),
      abs_of_pos (show 0 < x i + S - x j by linarith),
      abs_of_pos (show 0 < x i + S - x k by linarith)]
    constructor <;> intro h <;> linarith
  · simp only [hi, hj, hk, ↓reduceIte]
    obtain ⟨hxi0, hxi1⟩ := hhi i (Nat.le_of_not_lt hi)
    obtain ⟨hxj0, hxj1⟩ := hlo j hj
    obtain ⟨hxk0, hxk1⟩ := hhi k (Nat.le_of_not_lt hk)
    have hij : 4 / 5 ≤ |x i - x j| := by rw [abs_of_pos (by linarith)]; linarith
    have hyij : 4 / 5 ≤ |x i + S - x j| := by rw [abs_of_pos (by linarith)]; linarith
    have hik : |x i - x k| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hyik : |x i + S - (x k + S)| ≤ 1 / 5 := by
      simpa [show x i + S - (x k + S) = x i - x k by ring] using hik
    exact iff_of_false (by linarith) (by linarith)
  · simp only [hi, hj, hk, ↓reduceIte]
    obtain ⟨hxi0, hxi1⟩ := hhi i (Nat.le_of_not_lt hi)
    obtain ⟨hxj0, hxj1⟩ := hhi j (Nat.le_of_not_lt hj)
    obtain ⟨hxk0, hxk1⟩ := hlo k hk
    have hij : |x i - x j| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hyij : |x i + S - (x j + S)| ≤ 1 / 5 := by
      simpa [show x i + S - (x j + S) = x i - x j by ring] using hij
    have hik : 4 / 5 ≤ |x i - x k| := by rw [abs_of_pos (by linarith)]; linarith
    have hyik : 4 / 5 ≤ |x i + S - x k| := by rw [abs_of_pos (by linarith)]; linarith
    exact iff_of_true (by linarith) (by linarith)
  · simp only [hi, hj, hk, ↓reduceIte,
      show x i + S - (x j + S) = x i - x j by ring,
      show x i + S - (x k + S) = x i - x k by ring]

/-- Concrete specialization of `areWeaklyIsotonic_clusterShift` to `S = 1000`. -/
theorem areWeaklyIsotonic_clusterShift_1000 {m : ℕ} {x : Fin (2 * m) → ℝ}
    (hlo : ∀ i : Fin (2 * m), (i : ℕ) < m → x i ∈ Set.Icc (-1 / 10 : ℝ) (1 / 10))
    (hhi : ∀ i : Fin (2 * m), m ≤ (i : ℕ) → x i ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) :
    AreWeaklyIsotonic x (clusterShift m 1000 x) :=
  areWeaklyIsotonic_clusterShift (by norm_num) hlo hhi

/-- For `0 < m` and `0 ≤ S`, the maximum displacement between `x` and `clusterShift m S x` is
exactly `S`. -/
theorem maxDisplacement_clusterShift {m : ℕ} (hm : 0 < m) {S : ℝ} (hS : 0 ≤ S)
    (x : Fin (2 * m) → ℝ) :
    maxDisplacement x (clusterShift m S x) = S := by
  have h2m : 0 < 2 * m := by omega
  refine le_antisymm ((maxDisplacement_le_iff h2m).mpr fun i ↦ ?_) ?_
  · simp only [Real.dist_eq, clusterShift_apply]
    split_ifs
    · simp [hS]
    · rw [show x i - (x i + S) = -S by ring, abs_neg, abs_of_nonneg hS]
  · let i₁ : Fin (2 * m) := ⟨m, by omega⟩
    have hi₁ : dist (x i₁) (clusterShift m S x i₁) = S := by
      simp only [i₁, Real.dist_eq, clusterShift_apply, lt_irrefl, ↓reduceIte]
      rw [show x ⟨m, _⟩ - (x ⟨m, _⟩ + S) = -S by ring, abs_neg, abs_of_nonneg hS]
    calc S = dist (x i₁) (clusterShift m S x i₁) := hi₁.symm
      _ ≤ maxDisplacement x (clusterShift m S x) :=
          dist_le_maxDisplacement x (clusterShift m S x) i₁

/-- Moving a single point `x i₀` to `y i₀` while keeping `y i = x i` for `i ≠ i₀` preserves weak
isotonicity whenever `2 * dist (y i₀) (x i₀)` is strictly smaller than every edge-length
difference `|dist (x a) (x b) - dist (x a) (x c)|` (`b ≠ c`) involving `i₀`. -/
theorem areWeaklyIsotonic_of_single_perturbation {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    {x y : Fin n → M} {i₀ : Fin n} (hy : ∀ i : Fin n, i ≠ i₀ → y i = x i)
    (hmargin : ∀ a b c : Fin n, b ≠ c → (a = i₀ ∨ b = i₀ ∨ c = i₀) →
      2 * dist (y i₀) (x i₀) < |dist (x a) (x b) - dist (x a) (x c)|) :
    AreWeaklyIsotonic x y := by
  have hpair : ∀ u v : Fin n, |dist (y u) (y v) - dist (x u) (x v)| ≤ dist (y i₀) (x i₀) := by
    intro u v
    by_cases hu : u = i₀ <;> by_cases hv : v = i₀
    · subst hu hv; simp [dist_nonneg]
    · subst hu; rw [hy v hv]; exact abs_dist_sub_le (y u) (x u) (x v)
    · subst hv; rw [hy u hu, dist_comm (x u) (y v), dist_comm (x u) (x v)]
      exact abs_dist_sub_le (y v) (x v) (x u)
    · rw [hy u hu, hy v hv, sub_self, abs_zero]; exact dist_nonneg
  intro a b c
  by_cases hbc : b = c
  · subst hbc; simp
  · by_cases hhit : a = i₀ ∨ b = i₀ ∨ c = i₀
    · have hlt := hmargin a b c hbc hhit
      have hab := hpair a b
      have hac := hpair a c
      rw [abs_le] at hab hac
      cases abs_cases (dist (x a) (x b) - dist (x a) (x c)) <;>
        (constructor <;> intro h <;> linarith)
    · push Not at hhit
      rcases hhit with ⟨ha, hb, hc⟩
      rw [hy a ha, hy b hb, hy c hc]

/-- The minimum positive edge-length difference `|dist (x a) (x b) - dist (x a) (x c)|` across all
triples `(a, b, c)` in a configuration `x : Fin n → M`. -/
noncomputable def minPosEdgeDiff {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x : Fin n → M) : ℝ :=
  sInf { d : ℝ | ∃ a b c : Fin n, d = |dist (x a) (x b) - dist (x a) (x c)| ∧ 0 < d }

theorem minPosEdgeDiff_def {n : ℕ} {M : Type*} [PseudoMetricSpace M] (x : Fin n → M) :
    minPosEdgeDiff x =
      sInf { d : ℝ | ∃ a b c : Fin n, d = |dist (x a) (x b) - dist (x a) (x c)| ∧ 0 < d } := by
  rfl

/-- For `2 ≤ n`, if `x` has no distance ties from any center (`b ≠ c → dist (x a) (x b) ≠
dist (x a) (x c)`), then `0 < minPosEdgeDiff x` and `minPosEdgeDiff x` lower-bounds every
distinct-pair edge-length difference. -/
theorem minPosEdgeDiff_pos_and_le {n : ℕ} (hn : 2 ≤ n) {M : Type*} [PseudoMetricSpace M]
    {x : Fin n → M}
    (hties : ∀ a b c : Fin n, b ≠ c → dist (x a) (x b) ≠ dist (x a) (x c)) :
    0 < minPosEdgeDiff x ∧
      ∀ a b c : Fin n, b ≠ c → minPosEdgeDiff x ≤ |dist (x a) (x b) - dist (x a) (x c)| := by
  let S : Set ℝ := { d : ℝ | ∃ a b c : Fin n, d = |dist (x a) (x b) - dist (x a) (x c)| ∧ 0 < d }
  have hsub : S ⊆ Set.range (fun t : Fin n × Fin n × Fin n ↦
      |dist (x t.1) (x t.2.1) - dist (x t.1) (x t.2.2)|) := by
    rintro d ⟨a, b, c, rfl, -⟩; exact ⟨(a, b, c), rfl⟩
  have hfin : S.Finite := (Set.finite_range _).subset hsub
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hne : S.Nonempty :=
    ⟨|dist (x i₀) (x i₀) - dist (x i₀) (x i₁)|, i₀, i₀, i₁, rfl,
      abs_sub_pos.mpr (hties i₀ i₀ i₁ hi₀₁)⟩
  have hpos : 0 < sInf S := by
    rw [hfin.lt_csInf_iff hne]
    rintro d ⟨_, _, _, _, hd⟩; exact hd
  rw [minPosEdgeDiff]
  refine ⟨hpos, fun a b c hbc ↦ csInf_le ⟨0, by rintro _ ⟨_, _, _, _, hd⟩; exact hd.le⟩ ?_⟩
  exact ⟨a, b, c, rfl, abs_sub_pos.mpr (hties a b c hbc)⟩

/-- If `x : Fin n → M` has no distance ties from any center and `y` agrees with `x` everywhere
except at `i₀` where `dist (y i₀) (x i₀) < minPosEdgeDiff x / 2`, then `AreWeaklyIsotonic x y`. -/
theorem areWeaklyIsotonic_of_lt_half_minPosEdgeDiff {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    {x y : Fin n → M} {i₀ : Fin n}
    (hties : ∀ a b c : Fin n, b ≠ c → dist (x a) (x b) ≠ dist (x a) (x c))
    (hy : ∀ i : Fin n, i ≠ i₀ → y i = x i)
    (hdist : dist (y i₀) (x i₀) < minPosEdgeDiff x / 2) :
    AreWeaklyIsotonic x y := by
  by_cases hn : 2 ≤ n
  · obtain ⟨_, hle⟩ := minPosEdgeDiff_pos_and_le hn hties
    refine areWeaklyIsotonic_of_single_perturbation hy fun a b c hbc _ ↦ ?_
    have habc := hle a b c hbc
    linarith
  · intro a b c
    have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    rw [Subsingleton.elim b c]; simp

/-- The finite set `𝒯_x` of ordered triplets `(i, j, k)` for which `x k` is strictly closer to
`x i` than `x j` is (`dist (x i) (x k) < dist (x i) (x j)`). -/
noncomputable def tripletConstraintSet {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x : Fin n → M) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t ↦ dist (x t.1) (x t.2.2) < dist (x t.1) (x t.2.1)

theorem tripletConstraintSet_def {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    (x : Fin n → M) :
    tripletConstraintSet x =
      Finset.univ.filter fun t ↦ dist (x t.1) (x t.2.2) < dist (x t.1) (x t.2.1) := by rfl

@[simp, grind =]
theorem mem_tripletConstraintSet_iff {n : ℕ} {M : Type*} [PseudoMetricSpace M]
    {x : Fin n → M} {t : Fin n × Fin n × Fin n} :
    t ∈ tripletConstraintSet x ↔ dist (x t.1) (x t.2.2) < dist (x t.1) (x t.2.1) := by
  simp [tripletConstraintSet]

/-- The empirical squared-norm triplet hinge loss
`∑ t ∈ tripletConstraintSet x, max 0 (1 - (‖y j - y i‖^2 - ‖y k - y i‖^2))`. -/
noncomputable def tripletHingeLoss {n d : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t ∈ tripletConstraintSet x,
    max 0 (1 - (‖y t.2.1 - y t.1‖ ^ 2 - ‖y t.2.2 - y t.1‖ ^ 2))

theorem tripletHingeLoss_def {n d : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) :
    tripletHingeLoss x y =
      ∑ t ∈ tripletConstraintSet x,
        max 0 (1 - (‖y t.2.1 - y t.1‖ ^ 2 - ‖y t.2.2 - y t.1‖ ^ 2)) := by rfl

/-- The empirical triplet hinge loss is always nonnegative. -/
theorem tripletHingeLoss_nonneg {n d : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ tripletHingeLoss x y :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

/-- Zero hinge loss `tripletHingeLoss x y = 0` implies that `y` preserves every strict triplet
comparison `dist (x i) (x k) < dist (x i) (x j)`. -/
theorem dist_lt_of_tripletHingeLoss_eq_zero {n d : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} (h0 : tripletHingeLoss x y = 0)
    {i j k : Fin n} (h : dist (x i) (x k) < dist (x i) (x j)) :
    dist (y i) (y k) < dist (y i) (y j) := by
  have hmem : (i, j, k) ∈ tripletConstraintSet x := mem_tripletConstraintSet_iff.mpr h
  rw [tripletHingeLoss] at h0
  have hterm : max 0 (1 - (‖y j - y i‖ ^ 2 - ‖y k - y i‖ ^ 2)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_left 0 _).mp h0 (i, j, k) hmem
  have hle : 1 - (‖y j - y i‖ ^ 2 - ‖y k - y i‖ ^ 2) ≤ 0 := (le_max_right 0 _).trans_eq hterm
  have hsq : ‖y k - y i‖ ^ 2 < ‖y j - y i‖ ^ 2 := by linarith
  have hnorm : ‖y k - y i‖ < ‖y j - y i‖ := by
    nlinarith [norm_nonneg (y k - y i), norm_nonneg (y j - y i)]
  simpa only [dist_eq_norm, norm_sub_rev] using hnorm

/-- When `x` has no distance ties from any center, any zero-loss embedding
`tripletHingeLoss x y = 0` is weakly isotonic to `x`. -/
theorem areWeaklyIsotonic_of_tripletHingeLoss_eq_zero {n d : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hties : ∀ a b c : Fin n, b ≠ c → dist (x a) (x b) ≠ dist (x a) (x c))
    (h0 : tripletHingeLoss x y = 0) :
    AreWeaklyIsotonic x y := by
  intro i j k
  refine ⟨fun h ↦ dist_lt_of_tripletHingeLoss_eq_zero h0 h, fun hy ↦ ?_⟩
  have hjk : j ≠ k := by rintro rfl; exact lt_irrefl _ hy
  rcases lt_trichotomy (dist (x i) (x j)) (dist (x i) (x k)) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq (hties i j k hjk)
  · exact absurd (dist_lt_of_tripletHingeLoss_eq_zero h0 hgt) (not_lt.mpr hy.le)

/-- The equidistant locus (perpendicular bisector in Euclidean space) `{ w | dist w u = dist w v }`
between two points `u` and `v`. -/
def equidistantSet {M : Type*} [PseudoMetricSpace M] (u v : M) : Set M :=
  { w | dist w u = dist w v }

theorem equidistantSet_def {M : Type*} [PseudoMetricSpace M] (u v : M) :
    equidistantSet u v = { w | dist w u = dist w v } := by rfl

@[simp, grind =]
theorem mem_equidistantSet_iff {M : Type*} [PseudoMetricSpace M] {u v w : M} :
    w ∈ equidistantSet u v ↔ dist w u = dist w v := by rfl

/-- The equidistant locus is symmetric in `u` and `v`. -/
theorem equidistantSet_comm {M : Type*} [PseudoMetricSpace M] (u v : M) :
    equidistantSet u v = equidistantSet v u := by
  ext w; simp [eq_comm]

/-- A triple `(a, b, c)` is `β`-isosceles if at least one pair of vertices has a nonempty
equidistant locus in `M` within infimum distance `β` of the remaining vertex. -/
def IsBetaIsosceles {M : Type*} [PseudoMetricSpace M] (β : ℝ) (a b c : M) : Prop :=
  ((equidistantSet b c).Nonempty ∧ Metric.infDist a (equidistantSet b c) ≤ β) ∨
    ((equidistantSet a c).Nonempty ∧ Metric.infDist b (equidistantSet a c) ≤ β) ∨
    ((equidistantSet a b).Nonempty ∧ Metric.infDist c (equidistantSet a b) ≤ β)

theorem isBetaIsosceles_def {M : Type*} [PseudoMetricSpace M] (β : ℝ) (a b c : M) :
    IsBetaIsosceles β a b c =
      (((equidistantSet b c).Nonempty ∧ Metric.infDist a (equidistantSet b c) ≤ β) ∨
        ((equidistantSet a c).Nonempty ∧ Metric.infDist b (equidistantSet a c) ≤ β) ∨
        ((equidistantSet a b).Nonempty ∧ Metric.infDist c (equidistantSet a b) ≤ β)) := by rfl

@[simp, grind =]
theorem isBetaIsosceles_iff {M : Type*} [PseudoMetricSpace M] {β : ℝ} {a b c : M} :
    IsBetaIsosceles β a b c ↔
      ((equidistantSet b c).Nonempty ∧ Metric.infDist a (equidistantSet b c) ≤ β) ∨
        ((equidistantSet a c).Nonempty ∧ Metric.infDist b (equidistantSet a c) ≤ β) ∨
        ((equidistantSet a b).Nonempty ∧ Metric.infDist c (equidistantSet a b) ≤ β) := by rfl

/-- In `EuclideanSpace ℝ (Fin d)`, the equidistant locus `equidistantSet u v` of any two points
`u, v` is nonempty, witnessed by their midpoint `(2⁻¹ : ℝ) • (u + v)`. -/
theorem equidistantSet_euclidean_nonempty {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (equidistantSet u v).Nonempty := by
  refine ⟨(2⁻¹ : ℝ) • (u + v), ?_⟩
  rw [mem_equidistantSet_iff, dist_eq_norm, dist_eq_norm]
  have hsub : (2⁻¹ : ℝ) • (u + v) - u = -((2⁻¹ : ℝ) • (u + v) - v) := by
    ext j; simp; ring
  rw [hsub, norm_neg]

/-- In `EuclideanSpace ℝ (Fin d)`, every equidistant locus is nonempty, so `IsBetaIsosceles β a b c`
reduces directly to the three perpendicular-bisector infimum-distance bounds. -/
theorem IsBetaIsosceles.euclidean_iff {d : ℕ} {β : ℝ}
    {a b c : EuclideanSpace ℝ (Fin d)} :
    IsBetaIsosceles β a b c ↔
      Metric.infDist a (equidistantSet b c) ≤ β ∨
        Metric.infDist b (equidistantSet a c) ≤ β ∨
        Metric.infDist c (equidistantSet a b) ≤ β := by
  simp [isBetaIsosceles_iff, equidistantSet_euclidean_nonempty]

/-- In `EuclideanSpace ℝ (Fin d)`, for any `u, v` with `dist u v ≠ 0`, the Euclidean distance from
`w` to the perpendicular bisector `equidistantSet u v` equals
`|‖w - u‖^2 - ‖w - v‖^2| / (2 * ‖u - v‖)`. -/
theorem infDist_equidistantSet_euclidean {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (huv : dist u v ≠ 0) (w : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist w (equidistantSet u v) =
      |‖w - u‖ ^ 2 - ‖w - v‖ ^ 2| / (2 * ‖u - v‖) := by
  let m : EuclideanSpace ℝ (Fin d) := (2⁻¹ : ℝ) • (u + v)
  let e : EuclideanSpace ℝ (Fin d) := u - v
  have he_ne : ‖e‖ ≠ 0 := by simpa only [e, dist_eq_norm] using huv
  have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) he_ne.symm
  have hsq : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - u‖ ^ 2 - ‖z - v‖ ^ 2 = -2 * inner ℝ (z - m) e := fun z ↦ by
    have hzu : z - u = (z - m) - (2⁻¹ : ℝ) • e := by ext j; simp [m, e]; ring
    have hzv : z - v = (z - m) + (2⁻¹ : ℝ) • e := by ext j; simp [m, e]; ring
    rw [hzu, hzv, norm_sub_sq_real, norm_add_sq_real, inner_smul_right]
    ring
  have hmem_iff : ∀ z : EuclideanSpace ℝ (Fin d),
      z ∈ equidistantSet u v ↔ inner ℝ (z - m) e = 0 := fun z ↦ by
    rw [mem_equidistantSet_iff, dist_eq_norm, dist_eq_norm]
    have hnn : ‖z - u‖ = ‖z - v‖ ↔ ‖z - u‖ ^ 2 = ‖z - v‖ ^ 2 := by
      rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [hnn, ← sub_eq_zero, hsq z]
    constructor <;> intro h <;> linarith
  have hm_mem : m ∈ equidistantSet u v := (hmem_iff m).mpr (by simp)
  have hne : (equidistantSet u v).Nonempty := ⟨m, hm_mem⟩
  have hrhs : |‖w - u‖ ^ 2 - ‖w - v‖ ^ 2| / (2 * ‖u - v‖) = |inner ℝ (w - m) e| / ‖e‖ := by
    rw [hsq w, show u - v = e from rfl, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      mul_div_mul_left _ _ two_ne_zero]
  rw [hrhs]
  refine le_antisymm ?_ ?_
  · let t : ℝ := inner ℝ (w - m) e / ‖e‖ ^ 2
    let z₀ : EuclideanSpace ℝ (Fin d) := w - t • e
    have hz₀ : z₀ ∈ equidistantSet u v := by
      rw [hmem_iff, show z₀ - m = (w - m) - t • e from sub_right_comm w (t • e) m,
        inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      simp [t, div_mul_cancel₀ _ (pow_ne_zero 2 he_ne)]
    calc Metric.infDist w (equidistantSet u v)
        ≤ dist w z₀ := Metric.infDist_le_dist_of_mem hz₀
      _ = ‖t • e‖ := by simp [z₀]
      _ = |inner ℝ (w - m) e| / ‖e‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos he_pos), sq]
          field_simp
  · rw [Metric.le_infDist hne]
    intro z hz
    have hz0 : inner ℝ (z - m) e = 0 := (hmem_iff z).mp hz
    have hsplit : inner ℝ (w - m) e = inner ℝ (w - z) e := by
      have hw : w - m = (w - z) + (z - m) := by abel
      rw [hw, inner_add_left, hz0, add_zero]
    rw [div_le_iff₀ he_pos, hsplit, dist_eq_norm]
    exact abs_real_inner_le_norm (w - z) e

/-- On `ℝ`, the equidistant locus of two distinct points `u ≠ v` is the singleton
`{(u + v) / 2}`. -/
theorem equidistantSet_real_of_ne {u v : ℝ} (huv : u ≠ v) :
    equidistantSet u v = {(u + v) / 2} := by
  ext z
  rw [mem_equidistantSet_iff, Set.mem_singleton_iff, Real.dist_eq, Real.dist_eq,
    ← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  have hident : (z - u) ^ 2 - (z - v) ^ 2 = -2 * (u - v) * (z - (u + v) / 2) := by ring
  have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
  constructor
  · intro h
    have h0 : -2 * (u - v) * (z - (u + v) / 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact absurd h1 (mul_ne_zero (by norm_num) hsub_ne)
    · linarith
  · rintro rfl; ring

/-- On `ℝ`, for `u ≠ v`, the distance from `w` to `equidistantSet u v` is `|w - (u + v) / 2|`. -/
theorem infDist_equidistantSet_real {u v : ℝ} (huv : u ≠ v) (w : ℝ) :
    Metric.infDist w (equidistantSet u v) = |w - (u + v) / 2| := by
  rw [equidistantSet_real_of_ne huv, Metric.infDist_singleton, Real.dist_eq]

/-- On `ℝ`, three pairwise distinct points `a, b, c` form a `β`-isosceles triple if and only if
some point lies within `β` of the midpoint of the other two. -/
theorem isBetaIsosceles_real_iff {β a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsBetaIsosceles β a b c ↔
      |a - (b + c) / 2| ≤ β ∨ |b - (a + c) / 2| ≤ β ∨ |c - (a + b) / 2| ≤ β := by
  have hbc_ne : (equidistantSet b c).Nonempty :=
    equidistantSet_real_of_ne hbc ▸ Set.singleton_nonempty _
  have hac_ne : (equidistantSet a c).Nonempty :=
    equidistantSet_real_of_ne hac ▸ Set.singleton_nonempty _
  have hab_ne : (equidistantSet a b).Nonempty :=
    equidistantSet_real_of_ne hab ▸ Set.singleton_nonempty _
  simp [isBetaIsosceles_iff, hbc_ne, hac_ne, hab_ne, infDist_equidistantSet_real hbc,
    infDist_equidistantSet_real hac, infDist_equidistantSet_real hab]

/-- On the scalene three-point metric subspace `{(0 : ℝ), 1, 3} ⊆ ℝ` (whose pairwise distances are
`1, 2, 3` and whose pairwise equidistant loci inside the subspace are all empty), the triple
`(3, 0, 1)` is not `0`-isosceles. -/
theorem not_isBetaIsosceles_zero_scalene :
    ¬ IsBetaIsosceles (M := ({(0 : ℝ), 1, 3} : Set ℝ)) 0
      ⟨3, Or.inr (Or.inr rfl)⟩ ⟨0, Or.inl rfl⟩ ⟨1, Or.inr (Or.inl rfl)⟩ := by
  rw [isBetaIsosceles_iff]
  rintro (⟨⟨⟨w, hw⟩, hm⟩, -⟩ | ⟨⟨⟨w, hw⟩, hm⟩, -⟩ | ⟨⟨⟨w, hw⟩, hm⟩, -⟩) <;>
    simp only [mem_equidistantSet_iff, Subtype.dist_eq, Real.dist_eq] at hm <;>
    rcases hw with rfl | rfl | rfl <;> norm_num at hm

/-- The infimum Hausdorff distance to `unitCube d` over all nonempty subsets `S ⊆ unitCube d`
containing no `β`-isosceles triangle of pairwise distinct points. -/
noncomputable def minIsoscelesFreeHausdorffDist (d : ℕ) (β : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ S : Set (EuclideanSpace ℝ (Fin d)),
    S.Nonempty ∧ S ⊆ unitCube d ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬ IsBetaIsosceles β a b c) ∧
      r = Metric.hausdorffDist S (unitCube d) }

theorem minIsoscelesFreeHausdorffDist_def (d : ℕ) (β : ℝ) :
    minIsoscelesFreeHausdorffDist d β =
      sInf { r : ℝ | ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        S.Nonempty ∧ S ⊆ unitCube d ∧
          (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬ IsBetaIsosceles β a b c) ∧
          r = Metric.hausdorffDist S (unitCube d) } := by rfl

/-- The extremal `β`-isosceles-free Hausdorff distance `minIsoscelesFreeHausdorffDist d β` is
always nonnegative. -/
theorem minIsoscelesFreeHausdorffDist_nonneg (d : ℕ) (β : ℝ) :
    0 ≤ minIsoscelesFreeHausdorffDist d β := by
  rw [minIsoscelesFreeHausdorffDist]
  refine Real.sInf_nonneg ?_
  rintro r ⟨S, -, -, -, rfl⟩
  exact Metric.hausdorffDist_nonneg

/-- Any nonempty `β`-isosceles-free subset `S ⊆ unitCube d` gives an upper bound on
`minIsoscelesFreeHausdorffDist d β`. -/
theorem minIsoscelesFreeHausdorffDist_le_of_isoscelesFree {d : ℕ} {β : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hne : S.Nonempty) (hsub : S ⊆ unitCube d)
    (hfree : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬ IsBetaIsosceles β a b c) :
    minIsoscelesFreeHausdorffDist d β ≤ Metric.hausdorffDist S (unitCube d) := by
  rw [minIsoscelesFreeHausdorffDist]
  refine csInf_le ⟨0, ?_⟩ ⟨S, hne, hsub, hfree, rfl⟩
  rintro r ⟨T, -, -, -, rfl⟩
  exact Metric.hausdorffDist_nonneg

/-- Witnessed by `S = {0}`, the feasible family in `minIsoscelesFreeHausdorffDist d β` is
nonempty for every `d` and `β`, with `minIsoscelesFreeHausdorffDist d β ≤ √d`. -/
theorem minIsoscelesFreeHausdorffDist_le_sqrt (d : ℕ) (β : ℝ) :
    minIsoscelesFreeHausdorffDist d β ≤ Real.sqrt d := by
  have hfree : ∀ a ∈ ({0} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ b ∈ ({0} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ c ∈ ({0} : Set (EuclideanSpace ℝ (Fin d))),
      a ≠ b → b ≠ c → a ≠ c → ¬ IsBetaIsosceles β a b c := by
    rintro a rfl b rfl _ _ hab
    exact absurd rfl hab
  refine (minIsoscelesFreeHausdorffDist_le_of_isoscelesFree
    (Set.singleton_nonempty 0) (Set.singleton_subset_iff.mpr (zero_mem_unitCube d)) hfree).trans ?_
  refine Metric.hausdorffDist_le_of_mem_dist (Real.sqrt_nonneg d) ?_ ?_
  · rintro _ rfl
    exact ⟨0, zero_mem_unitCube d, by simp⟩
  · intro v hv
    exact ⟨0, rfl, dist_le_sqrt_of_mem_unitCube hv (zero_mem_unitCube d)⟩

end ExamplesAndProblems

end Papers.arxiv_1904_12994
