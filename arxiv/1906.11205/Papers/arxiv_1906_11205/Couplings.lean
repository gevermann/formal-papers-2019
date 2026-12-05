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

public import Papers.arxiv_1906_11205.SupportAndExtension
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UrysohnsLemma

/-!
# Product Projections, Admissible Couplings, Gluing, and Support Properties

This module formalizes Section 2 of Sh. A. Ayupov and A. A. Zaitov, "On a metric on the space of
monetary risk measures" (`arXiv:1906.11205v1`), together with a Strassen-type coupling support
theorem, repaired sequential diagonal concentration results, and counterexamples to the literal
diagonal neighborhood proposition (Proposition 2.1):

1. **Canonical product projections**: continuous coordinate projections `proj12_1`, `proj12_2` on
   `X × X` and two-factor projections `proj123_12`, `proj123_23`, `proj123_13` on `X × X × X`.
2. **Admissible couplings**: the set `admissibleRiskMeasures μ₁ μ₂` (`Λ(μ₁, μ₂)`) of normed
   monetary risk measures on `X × X` projecting onto `μ₁` and `μ₂`, proved to be $O$-convex
   (`isOConvex_admissibleRiskMeasures`), closed (`isClosed_admissibleRiskMeasures`), and compact
   when `X` is compact (`isCompact_admissibleRiskMeasures`).
3. **Existence and gluing**: `nonempty_admissibleRiskMeasures` (every pair `(μ₁, μ₂)` on compact
   `X` admits a coupling) and `exists_gluing_riskMeasure` (gluing `μ₁₂` and `μ₂₃` sharing marginal
   `μ₂` to `μ₁₂₃` on `X × X × X`), both proved via $A$-subspace Hahn–Banach extension.
4. **Strassen-type coupling support theorem and diagonal neighborhoods**:
   `exists_admissible_support_subset_dist_le` (constructing an admissible coupling supported in
   `{(x, y) | dist x y ≤ r}` under Strassen order conditions),
   `exists_admissible_support_subset_of_strassen` (repaired diagonal neighborhood concentration
   under sequential Strassen convergence), `strassen_tendsto_of_tendsto_dirac`, and
   `exists_admissible_support_subset_dirac` (Dirac specialization).
5. **Counterexamples**: `not_prop_diagneigh` and `not_prop_diagneigh_constSupport`, refuting the
   claim that pointwise convergence `μ n → μ₀` alone implies eventual existence of admissible
   couplings supported in arbitrarily small open neighborhoods of the diagonal, even when
   `support (μ n) = support μ₀` for all `n`.

## Main declarations

* `Papers.arxiv_1906_11205.proj12_1`, `Papers.arxiv_1906_11205.proj12_2`,
  `Papers.arxiv_1906_11205.proj123_12`, `Papers.arxiv_1906_11205.proj123_23`,
  `Papers.arxiv_1906_11205.proj123_13`: canonical product projections.
* `Papers.arxiv_1906_11205.admissibleRiskMeasures`,
  `Papers.arxiv_1906_11205.isOConvex_admissibleRiskMeasures`,
  `Papers.arxiv_1906_11205.isClosed_admissibleRiskMeasures`,
  `Papers.arxiv_1906_11205.isCompact_admissibleRiskMeasures`,
  `Papers.arxiv_1906_11205.dirac_pair_mem_admissibleRiskMeasures`,
  `Papers.arxiv_1906_11205.proj123_13_mem_admissibleRiskMeasures`: admissible coupling sets and
  their structural properties.
* `Papers.arxiv_1906_11205.nonempty_admissibleRiskMeasures`: nonemptiness of `Λ(μ₁, μ₂)`.
* `Papers.arxiv_1906_11205.exists_gluing_riskMeasure`: triple gluing over a shared marginal.
* `Papers.arxiv_1906_11205.exists_admissible_support_subset_dist_le`,
  `Papers.arxiv_1906_11205.exists_admissible_support_subset_of_strassen`,
  `Papers.arxiv_1906_11205.strassen_tendsto_of_tendsto_dirac`,
  `Papers.arxiv_1906_11205.exists_admissible_support_subset_dirac`: Strassen-type coupling
  support theorem and repaired diagonal neighborhood results.
* `Papers.arxiv_1906_11205.mem_support_of_mem_admissible_dirac_zero`,
  `Papers.arxiv_1906_11205.not_prop_diagneigh`,
  `Papers.arxiv_1906_11205.not_prop_diagneigh_constSupport`: counterexamples to sequential
  diagonal concentration under pointwise convergence.

## Source correspondence

* Section 2 (Theorem 2.1): `nonempty_admissibleRiskMeasures`, `admissibleRiskMeasures`,
  `isOConvex_admissibleRiskMeasures`, `isClosed_admissibleRiskMeasures`,
  `isCompact_admissibleRiskMeasures`.
* Section 2 (Corollary 2.1): `exists_gluing_riskMeasure`,
  `proj123_13_mem_admissibleRiskMeasures`.
* Section 2 (Proposition 2.1): `not_prop_diagneigh`, `not_prop_diagneigh_constSupport`,
  `exists_admissible_support_subset_dist_le`, `exists_admissible_support_subset_of_strassen`,
  `exists_admissible_support_subset_dirac`.

## Formalization notes

A statement discrepancy occurs in Proposition 2.1 of `arXiv:1906.11205v1`, which asserts that if
a sequence `μ n` in `O(X)` converges to `μ₀` in the pointwise convergence topology on a compact
metric space `X`, then for every open neighborhood `U` of the diagonal `{(x, x) | x ∈ X}` there
exists `N` such that for all `n ≥ N`, some `(μ₀, μ n)`-admissible risk measure has support
contained in `U`:

1. **Non-convergence of supports and persistent off-diagonal coupling mass (`not_prop_diagneigh`)**:
   on `X = unitInterval`, the sequence `μ n = (1 - 1/(n + 2)) δ₀ + (1/(n + 2)) δ₁` converges
   pointwise to `μ₀ = δ₀`, yet `(0, 1) ∈ support ξ` for every `ξ ∈ admissibleRiskMeasures μ₀ (μ n)`
   (`mem_support_of_mem_admissible_dirac_zero`), so no coupling is supported in
   `U = {(x, y) | dist x y < 1 / 2}`.
2. **Failure even with constant support (`not_prop_diagneigh_constSupport`)**: on
   `X = unitInterval`, `μ n = (1/2 - 1/(n + 3)) δ₀ + (1/2 + 1/(n + 3)) δ₁` satisfies
   `support (μ n) = {0, 1} = support μ₀` for all `n` (where `μ₀ = (1/2) δ₀ + (1/2) δ₁`) and
   converges pointwise to `μ₀`, yet no `ξ ∈ admissibleRiskMeasures μ₀ (μ n)` has support contained
   in `U = {(x, y) | dist x y < 1 / 2}`. Replacing pointwise convergence with sequential Strassen
   convergence yields a valid theorem (`exists_admissible_support_subset_of_strassen`), and
   pointwise convergence suffices for Dirac sequences (`exists_admissible_support_subset_dirac`).
-/

@[expose] public section

namespace Papers.arxiv_1906_11205

/-! ### Canonical product projections -/

section Projections

/-- First coordinate projection `X × X → X`. -/
def proj12_1 {X : Type*} [TopologicalSpace X] : C(X × X, X) :=
  ContinuousMap.fst

/-- Definitional equality for `proj12_1`. -/
lemma proj12_1_def {X : Type*} [TopologicalSpace X] :
    (proj12_1 : C(X × X, X)) = ContinuousMap.fst :=
  rfl

/-- Pointwise evaluation of `proj12_1`. -/
@[simp, grind =]
lemma proj12_1_apply {X : Type*} [TopologicalSpace X] (p : X × X) :
    proj12_1 p = p.1 :=
  rfl

/-- Second coordinate projection `X × X → X`. -/
def proj12_2 {X : Type*} [TopologicalSpace X] : C(X × X, X) :=
  ContinuousMap.snd

/-- Definitional equality for `proj12_2`. -/
lemma proj12_2_def {X : Type*} [TopologicalSpace X] :
    (proj12_2 : C(X × X, X)) = ContinuousMap.snd :=
  rfl

/-- Pointwise evaluation of `proj12_2`. -/
@[simp, grind =]
lemma proj12_2_apply {X : Type*} [TopologicalSpace X] (p : X × X) :
    proj12_2 p = p.2 :=
  rfl

/-- Projection `(x₁, x₂, x₃) ↦ (x₁, x₂)` from `X × X × X` to `X × X`. -/
def proj123_12 {X : Type*} [TopologicalSpace X] : C(X × X × X, X × X) :=
  ⟨fun p ↦ (p.1, p.2.1), continuous_fst.prodMk (continuous_fst.comp continuous_snd)⟩

/-- Definitional equality for `proj123_12`. -/
lemma proj123_12_def {X : Type*} [TopologicalSpace X] :
    (proj123_12 : C(X × X × X, X × X)) =
      ⟨fun p ↦ (p.1, p.2.1), continuous_fst.prodMk (continuous_fst.comp continuous_snd)⟩ :=
  rfl

/-- Pointwise evaluation of `proj123_12`. -/
@[simp, grind =]
lemma proj123_12_apply {X : Type*} [TopologicalSpace X] (p : X × X × X) :
    proj123_12 p = (p.1, p.2.1) :=
  rfl

/-- Projection `(x₁, x₂, x₃) ↦ (x₂, x₃)` from `X × X × X` to `X × X`. -/
def proj123_23 {X : Type*} [TopologicalSpace X] : C(X × X × X, X × X) :=
  ⟨fun p ↦ (p.2.1, p.2.2),
    (continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)⟩

/-- Definitional equality for `proj123_23`. -/
lemma proj123_23_def {X : Type*} [TopologicalSpace X] :
    (proj123_23 : C(X × X × X, X × X)) =
      ⟨fun p ↦ (p.2.1, p.2.2),
        (continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)⟩ :=
  rfl

/-- Pointwise evaluation of `proj123_23`. -/
@[simp, grind =]
lemma proj123_23_apply {X : Type*} [TopologicalSpace X] (p : X × X × X) :
    proj123_23 p = (p.2.1, p.2.2) :=
  rfl

/-- Projection `(x₁, x₂, x₃) ↦ (x₁, x₃)` from `X × X × X` to `X × X`. -/
def proj123_13 {X : Type*} [TopologicalSpace X] : C(X × X × X, X × X) :=
  ⟨fun p ↦ (p.1, p.2.2), continuous_fst.prodMk (continuous_snd.comp continuous_snd)⟩

/-- Definitional equality for `proj123_13`. -/
lemma proj123_13_def {X : Type*} [TopologicalSpace X] :
    (proj123_13 : C(X × X × X, X × X)) =
      ⟨fun p ↦ (p.1, p.2.2), continuous_fst.prodMk (continuous_snd.comp continuous_snd)⟩ :=
  rfl

/-- Pointwise evaluation of `proj123_13`. -/
@[simp, grind =]
lemma proj123_13_apply {X : Type*} [TopologicalSpace X] (p : X × X × X) :
    proj123_13 p = (p.1, p.2.2) :=
  rfl

end Projections

/-! ### Admissible couplings -/

section AdmissibleCouplings

/-- The set `Λ(μ₁, μ₂)` of `(μ₁, μ₂)`-admissible normed monetary risk measures on `X × X`,
consisting of couplings whose marginals under `proj12_1` and `proj12_2` equal `μ₁` and `μ₂`. -/
def admissibleRiskMeasures {X : Type*} [TopologicalSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) : Set (NormedMonetaryRiskMeasure (X × X)) :=
  {ξ | functorMap proj12_1 ξ = μ₁ ∧ functorMap proj12_2 ξ = μ₂}

/-- Definitional equality for `admissibleRiskMeasures`. -/
lemma admissibleRiskMeasures_def {X : Type*} [TopologicalSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) :
    admissibleRiskMeasures μ₁ μ₂ =
      {ξ | functorMap proj12_1 ξ = μ₁ ∧ functorMap proj12_2 ξ = μ₂} :=
  rfl

/-- Membership characterization for `admissibleRiskMeasures`. -/
@[simp, grind =]
lemma mem_admissibleRiskMeasures_iff {X : Type*} [TopologicalSpace X]
    {μ₁ μ₂ : NormedMonetaryRiskMeasure X} {ξ : NormedMonetaryRiskMeasure (X × X)} :
    ξ ∈ admissibleRiskMeasures μ₁ μ₂ ↔
      functorMap proj12_1 ξ = μ₁ ∧ functorMap proj12_2 ξ = μ₂ :=
  Iff.rfl

/-- The set `admissibleRiskMeasures μ₁ μ₂` of admissible couplings is $O$-convex. -/
theorem isOConvex_admissibleRiskMeasures {X : Type*} [TopologicalSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) :
    IsOConvex (admissibleRiskMeasures μ₁ μ₂) := by
  have heq : admissibleRiskMeasures μ₁ μ₂ =
      (functorMap proj12_1 ⁻¹' {μ₁}) ∩ (functorMap proj12_2 ⁻¹' {μ₂}) := by
    ext ξ
    simp only [mem_admissibleRiskMeasures_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [heq]
  exact (isOConvex_preimage_functorMap proj12_1 μ₁).inter
    (isOConvex_preimage_functorMap proj12_2 μ₂)

/-- The set `admissibleRiskMeasures μ₁ μ₂` of admissible couplings is closed. -/
theorem isClosed_admissibleRiskMeasures {X : Type*} [TopologicalSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) :
    IsClosed (admissibleRiskMeasures μ₁ μ₂) :=
  (isOConvex_admissibleRiskMeasures μ₁ μ₂).isClosed

/-- On a compact space `X`, the set `admissibleRiskMeasures μ₁ μ₂` of admissible couplings is
compact. -/
theorem isCompact_admissibleRiskMeasures {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) :
    IsCompact (admissibleRiskMeasures μ₁ μ₂) :=
  (isClosed_admissibleRiskMeasures μ₁ μ₂).isCompact

/-- The product Dirac measure `dirac (x, y)` is an admissible coupling of `dirac x` and
`dirac y`. -/
theorem dirac_pair_mem_admissibleRiskMeasures {X : Type*} [TopologicalSpace X] (x y : X) :
    NormedMonetaryRiskMeasure.dirac (x, y) ∈
      admissibleRiskMeasures (NormedMonetaryRiskMeasure.dirac x)
        (NormedMonetaryRiskMeasure.dirac y) := by
  rw [mem_admissibleRiskMeasures_iff, functorMap_dirac, functorMap_dirac]
  exact ⟨rfl, rfl⟩

/-- Pushing forward a triple gluing `μ₁₂₃` along `proj123_13` produces an admissible coupling
between the first marginal of `μ₁₂` and the second marginal of `μ₂₃`. -/
theorem proj123_13_mem_admissibleRiskMeasures {X : Type*} [TopologicalSpace X]
    {μ₁₂ μ₂₃ : NormedMonetaryRiskMeasure (X × X)}
    {μ₁₂₃ : NormedMonetaryRiskMeasure (X × X × X)}
    (h₁₂ : functorMap proj123_12 μ₁₂₃ = μ₁₂) (h₂₃ : functorMap proj123_23 μ₁₂₃ = μ₂₃) :
    functorMap proj123_13 μ₁₂₃ ∈
      admissibleRiskMeasures (functorMap proj12_1 μ₁₂) (functorMap proj12_2 μ₂₃) := by
  rw [mem_admissibleRiskMeasures_iff]
  have hcomp₁ : (proj12_1 : C(X × X, X)).comp proj123_13 = proj12_1.comp proj123_12 := rfl
  have hcomp₂ : (proj12_2 : C(X × X, X)).comp proj123_13 = proj12_2.comp proj123_23 := rfl
  refine ⟨?_, ?_⟩
  · rw [← ContinuousMap.comp_apply (functorMap proj12_1) (functorMap proj123_13) μ₁₂₃,
      ← functorMap_comp, hcomp₁, functorMap_comp, ContinuousMap.comp_apply, h₁₂]
  · rw [← ContinuousMap.comp_apply (functorMap proj12_2) (functorMap proj123_13) μ₁₂₃,
      ← functorMap_comp, hcomp₂, functorMap_comp, ContinuousMap.comp_apply, h₂₃]

end AdmissibleCouplings

/-! ### Existence of admissible couplings and gluing -/

section ExistenceAndGluing

private lemma exists_joint_preimage_riskMeasure
    {Z Y₁ Y₂ : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f₁ : C(Z, Y₁)} {f₂ : C(Z, Y₂)}
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂)
    (ν₁ : NormedMonetaryRiskMeasure Y₁) (ν₂ : NormedMonetaryRiskMeasure Y₂)
    (h12 : ∀ (φ : C(Y₁, ℝ)) (ψ : C(Y₂, ℝ)), φ.comp f₁ ≤ ψ.comp f₂ → ν₁ φ ≤ ν₂ ψ)
    (h21 : ∀ (φ : C(Y₁, ℝ)) (ψ : C(Y₂, ℝ)), ψ.comp f₂ ≤ φ.comp f₁ → ν₂ ψ ≤ ν₁ φ) :
    ∃ ξ : NormedMonetaryRiskMeasure Z, functorMap f₁ ξ = ν₁ ∧ functorMap f₂ ξ = ν₂ := by
  classical
  let L : Set C(Z, ℝ) :=
    {g : C(Z, ℝ) | (∃ φ : C(Y₁, ℝ), g = φ.comp f₁) ∨ (∃ ψ : C(Y₂, ℝ), g = ψ.comp f₂)}
  have hL : IsASubspace L := by
    rw [isASubspace_iff]
    refine ⟨Or.inl ⟨0, by ext z; simp⟩, fun g hg c ↦ ?_⟩
    rcases hg with ⟨φ, rfl⟩ | ⟨ψ, rfl⟩
    · exact Or.inl ⟨φ + ContinuousMap.const Y₁ c, by ext z; simp⟩
    · exact Or.inr ⟨ψ + ContinuousMap.const Y₂ c, by ext z; simp⟩
  have hcomp1_le : ∀ φ₁ φ₂ : C(Y₁, ℝ), φ₁.comp f₁ ≤ φ₂.comp f₁ → φ₁ ≤ φ₂ := by
    intro φ₁ φ₂ hle y₁
    obtain ⟨z, rfl⟩ := hf₁ y₁
    exact hle z
  have hcomp2_le : ∀ ψ₁ ψ₂ : C(Y₂, ℝ), ψ₁.comp f₂ ≤ ψ₂.comp f₂ → ψ₁ ≤ ψ₂ := by
    intro ψ₁ ψ₂ hle y₂
    obtain ⟨z, rfl⟩ := hf₂ y₂
    exact hle z
  have hcomp1_inj : ∀ φ₁ φ₂ : C(Y₁, ℝ), φ₁.comp f₁ = φ₂.comp f₁ → φ₁ = φ₂ :=
    fun φ₁ φ₂ h ↦ le_antisymm (hcomp1_le φ₁ φ₂ h.le) (hcomp1_le φ₂ φ₁ h.symm.le)
  have hcomp2_inj : ∀ ψ₁ ψ₂ : C(Y₂, ℝ), ψ₁.comp f₂ = ψ₂.comp f₂ → ψ₁ = ψ₂ :=
    fun ψ₁ ψ₂ h ↦ le_antisymm (hcomp2_le ψ₁ ψ₂ h.le) (hcomp2_le ψ₂ ψ₁ h.symm.le)
  have hcompat : ∀ (φ : C(Y₁, ℝ)) (ψ : C(Y₂, ℝ)), φ.comp f₁ = ψ.comp f₂ → ν₁ φ = ν₂ ψ :=
    fun φ ψ h ↦ le_antisymm (h12 φ ψ h.le) (h21 φ ψ h.symm.le)
  let μ₀ : L → ℝ := fun g ↦
    if h : ∃ φ : C(Y₁, ℝ), g.1 = φ.comp f₁ then ν₁ h.choose
    else ν₂ (g.2.resolve_left h).choose
  have hμ₀_left : ∀ (φ : C(Y₁, ℝ)) (h : φ.comp f₁ ∈ L), μ₀ ⟨φ.comp f₁, h⟩ = ν₁ φ := by
    intro φ h
    dsimp only [μ₀]
    split_ifs with hex
    · exact congrArg ν₁ (hcomp1_inj _ _ hex.choose_spec.symm)
    · exact (hex ⟨φ, rfl⟩).elim
  have hμ₀_right : ∀ (ψ : C(Y₂, ℝ)) (h : ψ.comp f₂ ∈ L), μ₀ ⟨ψ.comp f₂, h⟩ = ν₂ ψ := by
    intro ψ h
    dsimp only [μ₀]
    split_ifs with hex
    · exact hcompat _ _ hex.choose_spec.symm
    · exact congrArg ν₂ (hcomp2_inj _ _ (h.resolve_left hex).choose_spec.symm)
  have hmono : ∀ g₁ g₂ : L, (g₁ : C(Z, ℝ)) ≤ g₂ → μ₀ g₁ ≤ μ₀ g₂ := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hle
    rcases hg₁ with ⟨φ₁, rfl⟩ | ⟨ψ₁, rfl⟩ <;> rcases hg₂ with ⟨φ₂, rfl⟩ | ⟨ψ₂, rfl⟩
    · rw [hμ₀_left, hμ₀_left]
      exact ν₁.monotone (hcomp1_le φ₁ φ₂ hle)
    · rw [hμ₀_left, hμ₀_right]
      exact h12 φ₁ ψ₂ hle
    · rw [hμ₀_right, hμ₀_left]
      exact h21 φ₂ ψ₁ hle
    · rw [hμ₀_right, hμ₀_right]
      exact ν₂.monotone (hcomp2_le ψ₁ ψ₂ hle)
  have hadd : ∀ (g : L) (c : ℝ),
      μ₀ ⟨g.1 + ContinuousMap.const Z c, hL.add_const g.2 c⟩ = μ₀ g + c := by
    rintro ⟨g, hg⟩ c
    rcases hg with ⟨φ, rfl⟩ | ⟨ψ, rfl⟩
    · have hsub : (⟨φ.comp f₁ + ContinuousMap.const Z c,
          hL.add_const (Or.inl ⟨φ, rfl⟩) c⟩ : L) =
          ⟨(φ + ContinuousMap.const Y₁ c).comp f₁,
            Or.inl ⟨φ + ContinuousMap.const Y₁ c, rfl⟩⟩ :=
        Subtype.ext (DFunLike.ext _ _ fun z ↦ by simp)
      rw [hsub, hμ₀_left, hμ₀_left, ν₁.map_add_const]
    · have hsub : (⟨ψ.comp f₂ + ContinuousMap.const Z c,
          hL.add_const (Or.inr ⟨ψ, rfl⟩) c⟩ : L) =
          ⟨(ψ + ContinuousMap.const Y₂ c).comp f₂,
            Or.inr ⟨ψ + ContinuousMap.const Y₂ c, rfl⟩⟩ :=
        Subtype.ext (DFunLike.ext _ _ fun z ↦ by simp)
      rw [hsub, hμ₀_right, hμ₀_right, ν₂.map_add_const]
  have h1 : μ₀ ⟨1, hL.one_mem⟩ = 1 := by
    have hsub : (⟨1, hL.one_mem⟩ : L) = ⟨(1 : C(Y₁, ℝ)).comp f₁, Or.inl ⟨1, rfl⟩⟩ :=
      Subtype.ext (DFunLike.ext _ _ fun z ↦ by simp)
    rw [hsub, hμ₀_left, ν₁.map_one]
  refine ⟨hahnBanachExtension hL μ₀ hmono hadd h1, DFunLike.ext _ _ fun φ ↦ ?_,
    DFunLike.ext _ _ fun ψ ↦ ?_⟩
  · rw [functorMap_apply, hahnBanachExtension_apply_of_mem _ _ _ _ _ (Or.inl ⟨φ, rfl⟩), hμ₀_left]
  · rw [functorMap_apply, hahnBanachExtension_apply_of_mem _ _ _ _ _ (Or.inr ⟨ψ, rfl⟩), hμ₀_right]

/-- Every pair `(μ₁, μ₂)` of normed monetary risk measures on a compact space `X` admits at least
one `(μ₁, μ₂)`-admissible coupling on `X × X`. -/
theorem nonempty_admissibleRiskMeasures {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) :
    (admissibleRiskMeasures μ₁ μ₂).Nonempty := by
  have hneX : Nonempty X := NormedMonetaryRiskMeasure.nonempty_of_exists ⟨μ₁⟩
  let x₀ : X := hneX.some
  have hf₁ : Function.Surjective (proj12_1 : C(X × X, X)) := fun x ↦ ⟨(x, x₀), rfl⟩
  have hf₂ : Function.Surjective (proj12_2 : C(X × X, X)) := fun y ↦ ⟨(x₀, y), rfl⟩
  have h12 : ∀ φ ψ : C(X, ℝ), φ.comp proj12_1 ≤ ψ.comp proj12_2 → μ₁ φ ≤ μ₂ ψ := by
    intro φ ψ hle
    have hconst : ContinuousMap.const X (μ₁ φ) ≤ ψ := fun y ↦ by
      have hφ : φ ≤ ContinuousMap.const X (ψ y) := fun x ↦ hle (x, y)
      simpa using μ₁.monotone hφ
    simpa using μ₂.monotone hconst
  have h21 : ∀ φ ψ : C(X, ℝ), ψ.comp proj12_2 ≤ φ.comp proj12_1 → μ₂ ψ ≤ μ₁ φ := by
    intro φ ψ hle
    have hconst : ψ ≤ ContinuousMap.const X (μ₁ φ) := fun y ↦ by
      have hφ : ContinuousMap.const X (ψ y) ≤ φ := fun x ↦ hle (x, y)
      simpa using μ₁.monotone hφ
    simpa using μ₂.monotone hconst
  obtain ⟨ξ, hξ₁, hξ₂⟩ := exists_joint_preimage_riskMeasure hf₁ hf₂ μ₁ μ₂ h12 h21
  exact ⟨ξ, mem_admissibleRiskMeasures_iff.mpr ⟨hξ₁, hξ₂⟩⟩

private lemma continuous_sSup_fst {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X × X, ℝ)) :
    Continuous fun y : X ↦ sSup ((fun x₁ : X ↦ φ (x₁, y)) '' Set.univ) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  dsimp only [ContinuousAt]
  rw [(nhds_basis_Ioo_pos _).tendsto_right_iff]
  intro ε hε
  set M : ℝ := sSup ((fun x₁ : X ↦ φ (x₁, y₀)) '' Set.univ)
  have hbdd₀ : BddAbove ((fun x₁ : X ↦ φ (x₁, y₀)) '' Set.univ) :=
    (isCompact_univ.image (φ.continuous.comp (continuous_id.prodMk continuous_const))).bddAbove
  have hW_open : IsOpen (φ ⁻¹' Set.Iio (M + ε / 2)) :=
    isOpen_Iio.preimage φ.continuous
  have hW_cov : ∀ x₁ : X, (x₁, y₀) ∈ φ ⁻¹' Set.Iio (M + ε / 2) := fun x₁ ↦
    (le_csSup hbdd₀ ⟨x₁, Set.mem_univ x₁, rfl⟩).trans_lt (by linarith)
  choose U V hU hV hxU hyV hUV using fun x₁ : X ↦ isOpen_prod_iff.mp hW_open x₁ y₀ (hW_cov x₁)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x₁ _ ↦
    Set.mem_iUnion.mpr ⟨x₁, hxU x₁⟩
  let V₁ : Set X := ⋂ x₁ ∈ t, V x₁
  have hV₁_open : IsOpen V₁ := isOpen_biInter_finset fun x₁ _ ↦ hV x₁
  have hyV₁ : y₀ ∈ V₁ := Set.mem_iInter₂.mpr fun x₁ _ ↦ hyV x₁
  have hne₀ : ((fun x₁ : X ↦ φ (x₁, y₀)) '' Set.univ).Nonempty :=
    ⟨φ (y₀, y₀), y₀, Set.mem_univ y₀, rfl⟩
  obtain ⟨_, ⟨x₀, _, rfl⟩, hx₀⟩ := exists_lt_of_lt_csSup hne₀ (by linarith : M - ε < M)
  let V₂ : Set X := {y : X | M - ε < φ (x₀, y)}
  have hV₂_open : IsOpen V₂ :=
    isOpen_lt continuous_const (φ.continuous.comp (continuous_const.prodMk continuous_id))
  have hyV₂ : y₀ ∈ V₂ := hx₀
  filter_upwards [(hV₁_open.inter hV₂_open).mem_nhds ⟨hyV₁, hyV₂⟩] with y ⟨hy₁, hy₂⟩
  refine ⟨?_, ?_⟩
  · have hbdd : BddAbove ((fun x₁ : X ↦ φ (x₁, y)) '' Set.univ) :=
      (isCompact_univ.image (φ.continuous.comp (continuous_id.prodMk continuous_const))).bddAbove
    exact lt_of_lt_of_le hy₂ (le_csSup hbdd ⟨x₀, Set.mem_univ x₀, rfl⟩)
  · have hne : ((fun x₁ : X ↦ φ (x₁, y)) '' Set.univ).Nonempty :=
      ⟨φ (y₀, y), y₀, Set.mem_univ y₀, rfl⟩
    have hle : sSup ((fun x₁ : X ↦ φ (x₁, y)) '' Set.univ) ≤ M + ε / 2 := by
      refine csSup_le hne ?_
      rintro _ ⟨x₁, _, rfl⟩
      obtain ⟨x₁', hx₁'t, hx₁U⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x₁))
      exact (hUV x₁' ⟨hx₁U, Set.mem_iInter₂.mp hy₁ x₁' hx₁'t⟩).le
    linarith

/-- Gluing lemma: given couplings `μ₁₂` on `X × X` and `μ₂₃` on `X × X` whose second and first
marginals coincide with `μ₂`, there exists a normed monetary risk measure `μ₁₂₃` on `X × X × X`
projecting onto `μ₁₂` and `μ₂₃`. -/
theorem exists_gluing_riskMeasure {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {μ₂ : NormedMonetaryRiskMeasure X} {μ₁₂ μ₂₃ : NormedMonetaryRiskMeasure (X × X)}
    (h₁₂ : functorMap proj12_2 μ₁₂ = μ₂) (h₂₃ : functorMap proj12_1 μ₂₃ = μ₂) :
    ∃ μ₁₂₃ : NormedMonetaryRiskMeasure (X × X × X),
      functorMap proj123_12 μ₁₂₃ = μ₁₂ ∧ functorMap proj123_23 μ₁₂₃ = μ₂₃ := by
  have hneX : Nonempty X := NormedMonetaryRiskMeasure.nonempty_of_exists ⟨μ₂⟩
  let x₀ : X := hneX.some
  have hf₁ : Function.Surjective (proj123_12 : C(X × X × X, X × X)) :=
    fun p ↦ ⟨(p.1, p.2, x₀), rfl⟩
  have hf₂ : Function.Surjective (proj123_23 : C(X × X × X, X × X)) :=
    fun p ↦ ⟨(x₀, p.1, p.2), rfl⟩
  have h12_mono : ∀ φ ψ : C(X × X, ℝ),
      φ.comp proj123_12 ≤ ψ.comp proj123_23 → μ₁₂ φ ≤ μ₂₃ ψ := by
    intro φ ψ hle
    let g : C(X, ℝ) :=
      ⟨fun y ↦ sSup ((fun x₁ : X ↦ φ (x₁, y)) '' Set.univ), continuous_sSup_fst φ⟩
    have hφg : φ ≤ g.comp proj12_2 := by
      intro p
      have hbdd : BddAbove ((fun x₁ : X ↦ φ (x₁, p.2)) '' Set.univ) :=
        (isCompact_univ.image
          (φ.continuous.comp (continuous_id.prodMk continuous_const))).bddAbove
      exact le_csSup hbdd ⟨p.1, Set.mem_univ p.1, rfl⟩
    have hgψ : g.comp proj12_1 ≤ ψ := by
      intro q
      refine csSup_le ⟨φ (x₀, q.1), x₀, Set.mem_univ x₀, rfl⟩ ?_
      rintro _ ⟨x₁, _, rfl⟩
      exact hle (x₁, q.1, q.2)
    calc
      μ₁₂ φ ≤ μ₁₂ (g.comp proj12_2) := μ₁₂.monotone hφg
      _ = functorMap proj12_2 μ₁₂ g := (functorMap_apply proj12_2 μ₁₂ g).symm
      _ = μ₂ g := by rw [h₁₂]
      _ = functorMap proj12_1 μ₂₃ g := by rw [h₂₃]
      _ = μ₂₃ (g.comp proj12_1) := functorMap_apply proj12_1 μ₂₃ g
      _ ≤ μ₂₃ ψ := μ₂₃.monotone hgψ
  have h21_mono : ∀ φ ψ : C(X × X, ℝ),
      ψ.comp proj123_23 ≤ φ.comp proj123_12 → μ₂₃ ψ ≤ μ₁₂ φ := by
    intro φ ψ hle
    let h : C(X, ℝ) :=
      ⟨fun y ↦ -sSup ((fun x₁ : X ↦ (-φ) (x₁, y)) '' Set.univ), (continuous_sSup_fst (-φ)).neg⟩
    have hψh : ψ ≤ h.comp proj12_1 := by
      intro q
      have hsup : sSup ((fun x₁ : X ↦ (-φ) (x₁, q.1)) '' Set.univ) ≤ -ψ q := by
        refine csSup_le ⟨(-φ) (x₀, q.1), x₀, Set.mem_univ x₀, rfl⟩ ?_
        rintro _ ⟨x₁, _, rfl⟩
        exact neg_le_neg (hle (x₁, q.1, q.2))
      change ψ q ≤ -sSup ((fun x₁ : X ↦ (-φ) (x₁, q.1)) '' Set.univ)
      linarith
    have hhφ : h.comp proj12_2 ≤ φ := by
      intro p
      have hbdd : BddAbove ((fun x₁ : X ↦ (-φ) (x₁, p.2)) '' Set.univ) :=
        (isCompact_univ.image
          ((-φ).continuous.comp (continuous_id.prodMk continuous_const))).bddAbove
      have hle' : (-φ) p ≤ sSup ((fun x₁ : X ↦ (-φ) (x₁, p.2)) '' Set.univ) :=
        le_csSup hbdd ⟨p.1, Set.mem_univ p.1, rfl⟩
      change -sSup ((fun x₁ : X ↦ (-φ) (x₁, p.2)) '' Set.univ) ≤ φ p
      have hneg : (-φ) p = -φ p := rfl
      linarith
    calc
      μ₂₃ ψ ≤ μ₂₃ (h.comp proj12_1) := μ₂₃.monotone hψh
      _ = functorMap proj12_1 μ₂₃ h := (functorMap_apply proj12_1 μ₂₃ h).symm
      _ = μ₂ h := by rw [h₂₃]
      _ = functorMap proj12_2 μ₁₂ h := by rw [h₁₂]
      _ = μ₁₂ (h.comp proj12_2) := functorMap_apply proj12_2 μ₁₂ h
      _ ≤ μ₁₂ φ := μ₁₂.monotone hhφ
  exact exists_joint_preimage_riskMeasure hf₁ hf₂ μ₁₂ μ₂₃ h12_mono h21_mono

end ExistenceAndGluing

/-! ### Strassen-type coupling support theorem and diagonal neighborhoods -/

section StrassenAndDiagonal

/-- Strassen-type coupling support theorem: on a compact metric space `X`, if `μ₁` and `μ₂`
satisfy the order-comparison conditions at radius `r ≥ 0`, then there exists an admissible
coupling `ξ ∈ admissibleRiskMeasures μ₁ μ₂` whose support lies in
`{p : X × X | dist p.1 p.2 ≤ r}`. -/
theorem exists_admissible_support_subset_dist_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ₁ μ₂ : NormedMonetaryRiskMeasure X) {r : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ φ ψ : C(X, ℝ), (∀ x y : X, dist x y ≤ r → φ x ≤ ψ y) → μ₁ φ ≤ μ₂ ψ)
    (h2 : ∀ φ ψ : C(X, ℝ), (∀ x y : X, dist x y ≤ r → ψ y ≤ φ x) → μ₂ ψ ≤ μ₁ φ) :
    ∃ ξ ∈ admissibleRiskMeasures μ₁ μ₂, ∀ p ∈ support ξ, dist p.1 p.2 ≤ r := by
  let K : Set (X × X) := {p : X × X | dist p.1 p.2 ≤ r}
  have hK_closed : IsClosed K := isClosed_le (continuous_fst.dist continuous_snd) continuous_const
  have hK_inst : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  let ι : C(K, X × X) := ⟨Subtype.val, continuous_subtype_val⟩
  let π₁ : C(K, X) := proj12_1.comp ι
  let π₂ : C(K, X) := proj12_2.comp ι
  have hπ₁ : Function.Surjective π₁ :=
    fun x ↦ ⟨⟨(x, x), by simp [K, hr]⟩, rfl⟩
  have hπ₂ : Function.Surjective π₂ :=
    fun y ↦ ⟨⟨(y, y), by simp [K, hr]⟩, rfl⟩
  have h1' : ∀ φ ψ : C(X, ℝ), φ.comp π₁ ≤ ψ.comp π₂ → μ₁ φ ≤ μ₂ ψ :=
    fun φ ψ hle ↦ h1 φ ψ fun x y hxy ↦ hle ⟨(x, y), hxy⟩
  have h2' : ∀ φ ψ : C(X, ℝ), ψ.comp π₂ ≤ φ.comp π₁ → μ₂ ψ ≤ μ₁ φ :=
    fun φ ψ hle ↦ h2 φ ψ fun x y hxy ↦ hle ⟨(x, y), hxy⟩
  obtain ⟨ν, hν₁, hν₂⟩ := exists_joint_preimage_riskMeasure hπ₁ hπ₂ μ₁ μ₂ h1' h2'
  refine ⟨functorMap ι ν, mem_admissibleRiskMeasures_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [← ContinuousMap.comp_apply (functorMap proj12_1) (functorMap ι) ν, ← functorMap_comp]
    exact hν₁
  · rw [← ContinuousMap.comp_apply (functorMap proj12_2) (functorMap ι) ν, ← functorMap_comp]
    exact hν₂
  · have hsubK : support (functorMap ι ν) ⊆ K :=
      (support_subset_iff hK_closed).mpr ⟨hK_closed, ν, rfl⟩
    exact fun p hp ↦ hsubK hp

private lemma exists_pos_dist_le_subset {X : Type*} [MetricSpace X] [CompactSpace X]
    {U : Set (X × X)} (hU : IsOpen U) (hdiag : {p : X × X | p.1 = p.2} ⊆ U) :
    ∃ r > 0, {p : X × X | dist p.1 p.2 ≤ r} ⊆ U := by
  rcases Set.eq_empty_or_nonempty Uᶜ with hUc | hUc
  · have hUuniv : U = Set.univ := Set.compl_empty_iff.mp hUc
    exact ⟨1, zero_lt_one, fun p _ ↦ hUuniv ▸ Set.mem_univ p⟩
  · obtain ⟨p₀, hp₀, hmin⟩ :=
      hU.isClosed_compl.isCompact.exists_isMinOn hUc
        (continuous_fst.dist continuous_snd).continuousOn
    have hpos : 0 < dist p₀.1 p₀.2 :=
      dist_pos.mpr fun heq ↦ hp₀ (hdiag heq)
    refine ⟨dist p₀.1 p₀.2 / 2, half_pos hpos, fun p hp ↦ ?_⟩
    by_contra hpU
    have hle : dist p₀.1 p₀.2 ≤ dist p.1 p.2 := hmin hpU
    have hp' : dist p.1 p.2 ≤ dist p₀.1 p₀.2 / 2 := hp
    linarith

/-- Sequential diagonal neighborhood concentration under Strassen convergence: if `μ n` converges
to `μ₀` in the Strassen sense on a compact metric space `X`, then for every open neighborhood `U`
of the diagonal `{p : X × X | p.1 = p.2}`, eventually there exist `(μ₀, μ n)`-admissible
couplings supported inside `U`. -/
theorem exists_admissible_support_subset_of_strassen {X : Type*} [MetricSpace X] [CompactSpace X]
    (μ : ℕ → NormedMonetaryRiskMeasure X) (μ₀ : NormedMonetaryRiskMeasure X)
    (hstrassen : ∀ r > 0, ∃ N : ℕ, ∀ n ≥ N,
      (∀ φ ψ : C(X, ℝ), (∀ x y : X, dist x y ≤ r → φ x ≤ ψ y) → μ₀ φ ≤ μ n ψ) ∧
      (∀ φ ψ : C(X, ℝ), (∀ x y : X, dist x y ≤ r → ψ y ≤ φ x) → μ n ψ ≤ μ₀ φ))
    {U : Set (X × X)} (hU : IsOpen U) (hdiag : {p : X × X | p.1 = p.2} ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ ξ ∈ admissibleRiskMeasures μ₀ (μ n), support ξ ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := exists_pos_dist_le_subset hU hdiag
  obtain ⟨N, hN⟩ := hstrassen r hr
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  obtain ⟨ξ, hξmem, hξdist⟩ := exists_admissible_support_subset_dist_le μ₀ (μ n) hr.le h1 h2
  exact ⟨ξ, hξmem, fun p hp ↦ hrU (hξdist p hp)⟩

/-- Convergent sequences in a metric space induce Strassen convergence of the corresponding Dirac
normed monetary risk measures. -/
theorem strassen_tendsto_of_tendsto_dirac {X : Type*} [MetricSpace X]
    {x : ℕ → X} {x₀ : X} (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    ∀ r > 0, ∃ N : ℕ, ∀ n ≥ N,
      (∀ φ ψ : C(X, ℝ), (∀ a b : X, dist a b ≤ r → φ a ≤ ψ b) →
        NormedMonetaryRiskMeasure.dirac x₀ φ ≤ NormedMonetaryRiskMeasure.dirac (x n) ψ) ∧
      (∀ φ ψ : C(X, ℝ), (∀ a b : X, dist a b ≤ r → ψ b ≤ φ a) →
        NormedMonetaryRiskMeasure.dirac (x n) ψ ≤ NormedMonetaryRiskMeasure.dirac x₀ φ) := by
  intro r hr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx r hr
  refine ⟨N, fun n hn ↦ ⟨fun φ ψ hφψ ↦ ?_, fun φ ψ hψφ ↦ ?_⟩⟩
  · exact hφψ x₀ (x n) (by rw [dist_comm]; exact (hN n hn).le)
  · exact hψφ x₀ (x n) (by rw [dist_comm]; exact (hN n hn).le)

/-- Dirac specialization of sequential diagonal concentration: if `x n → x₀` in a compact
Hausdorff space `X`, then for every open neighborhood `U` of the diagonal `{p : X × X | p.1 = p.2}`,
eventually `support (NormedMonetaryRiskMeasure.dirac (x₀, x n)) ⊆ U`. -/
theorem exists_admissible_support_subset_dirac {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {x : ℕ → X} {x₀ : X}
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀))
    {U : Set (X × X)} (hU : IsOpen U) (hdiag : {p : X × X | p.1 = p.2} ⊆ U) :
    ∀ᶠ n in Filter.atTop, support (NormedMonetaryRiskMeasure.dirac (x₀, x n)) ⊆ U := by
  have htend : Filter.Tendsto (fun n ↦ (x₀, x n)) Filter.atTop (nhds (x₀, x₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.comp hx
  filter_upwards [htend (hU.mem_nhds (hdiag rfl))] with n hn
  rw [support_dirac]
  exact Set.singleton_subset_iff.mpr hn

end StrassenAndDiagonal

/-! ### Counterexamples to sequential diagonal concentration -/

section Counterexamples

private lemma support_convexComb_dirac {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x₀ x₁ : X) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    support (NormedMonetaryRiskMeasure.convexComb t ht0.le ht1.le
      (NormedMonetaryRiskMeasure.dirac x₀) (NormedMonetaryRiskMeasure.dirac x₁)) =
      {x₀, x₁} := by
  let ν := NormedMonetaryRiskMeasure.convexComb t ht0.le ht1.le
    (NormedMonetaryRiskMeasure.dirac x₀) (NormedMonetaryRiskMeasure.dirac x₁)
  refine le_antisymm ?_ ?_
  · have hclosed : IsClosed ({x₀, x₁} : Set X) :=
      Set.insert_eq x₀ {x₁} ▸ isClosed_singleton.union isClosed_singleton
    rw [support_subset_iff_eqOn hclosed]
    intro φ ψ hEq
    have h0 : φ x₀ = ψ x₀ := hEq (Set.mem_insert x₀ {x₁})
    have h1 : φ x₁ = ψ x₁ := hEq (Set.mem_insert_of_mem x₀ (Set.mem_singleton x₁))
    simp only [NormedMonetaryRiskMeasure.convexComb_apply,
      NormedMonetaryRiskMeasure.dirac_apply, h0, h1]
  · intro x hx
    by_contra hxsupp
    obtain ⟨φ, hφ_supp, hφ_x, hφ_icc⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_support ν) isClosed_singleton (Set.disjoint_singleton_right.mpr hxsupp)
    have hzero : ν φ = 0 := by
      have hν0 := (support_subset_iff_eqOn (isClosed_support ν)).mp le_rfl φ 0 hφ_supp
      rwa [ν.map_zero] at hν0
    have hφx_eq : φ x = 1 := hφ_x (Set.mem_singleton x)
    simp only [ν, NormedMonetaryRiskMeasure.convexComb_apply,
      NormedMonetaryRiskMeasure.dirac_apply] at hzero
    rcases hx with rfl | rfl
    · rw [hφx_eq] at hzero
      have hnonneg : 0 ≤ φ x₁ := (hφ_icc x₁).1
      nlinarith
    · rw [hφx_eq] at hzero
      have hnonneg : 0 ≤ φ x₀ := (hφ_icc x₀).1
      nlinarith

/-- For every `n : ℕ` and every coupling `ξ` between `dirac 0` and
`(1 - 1/(n + 2)) * dirac 0 + (1/(n + 2)) * dirac 1` on `unitInterval`, the off-diagonal point
`(0, 1)` belongs to `support ξ`. -/
theorem mem_support_of_mem_admissible_dirac_zero (n : ℕ)
    (ht0 : 0 ≤ (1 / (n + 2 : ℝ))) (ht1 : (1 / (n + 2 : ℝ)) ≤ 1)
    {ξ : NormedMonetaryRiskMeasure (unitInterval × unitInterval)}
    (hξ : ξ ∈ admissibleRiskMeasures (NormedMonetaryRiskMeasure.dirac 0)
      (NormedMonetaryRiskMeasure.convexComb (1 / (n + 2 : ℝ)) ht0 ht1
        (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac 1))) :
    ((0 : unitInterval), (1 : unitInterval)) ∈ support ξ := by
  by_contra hnot
  obtain ⟨V₀, V₁, hV₀, hV₁, h0V₀, h1V₁, hdisj⟩ :=
    isOpen_prod_iff.mp (isClosed_support ξ).isOpen_compl _ _ hnot
  obtain ⟨φ, hφ0, hφ1, hφ_icc⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton hV₀.isClosed_compl (Set.disjoint_singleton_left.mpr (by simpa using h0V₀))
  obtain ⟨ψ, hψ0, hψ1, hψ_icc⟩ := exists_continuous_zero_one_of_isClosed
    hV₁.isClosed_compl isClosed_singleton (Set.disjoint_singleton_right.mpr (by simpa using h1V₁))
  have hleOn : ∀ p ∈ support ξ, (ψ.comp proj12_2) p ≤ (φ.comp proj12_1) p := by
    intro p hp
    simp only [ContinuousMap.comp_apply, proj12_2_apply, proj12_1_apply]
    by_cases hp0 : p.1 ∈ V₀
    · have hp1 : p.2 ∉ V₁ := fun hp1 ↦ hdisj ⟨hp0, hp1⟩ hp
      rw [hψ0 hp1]
      exact (hφ_icc p.1).1
    · rw [hφ1 hp0]
      exact (hψ_icc p.2).2
  have hmono := le_of_leOn_support ξ hleOn
  rw [mem_admissibleRiskMeasures_iff] at hξ
  have hψ1_val : ψ 1 = 1 := hψ1 (Set.mem_singleton (1 : unitInterval))
  have hφ0_val : φ 0 = 0 := hφ0 (Set.mem_singleton (0 : unitInterval))
  have hL : ξ (ψ.comp proj12_2) =
      (1 - 1 / (n + 2 : ℝ)) * ψ 0 + (1 / (n + 2 : ℝ)) * 1 := by
    have hmap : ξ (ψ.comp proj12_2) = functorMap proj12_2 ξ ψ := rfl
    rw [hmap, hξ.2, NormedMonetaryRiskMeasure.convexComb_apply,
      NormedMonetaryRiskMeasure.dirac_apply, NormedMonetaryRiskMeasure.dirac_apply, hψ1_val]
  have hR : ξ (φ.comp proj12_1) = 0 := by
    have hmap : ξ (φ.comp proj12_1) = functorMap proj12_1 ξ φ := rfl
    rw [hmap, hξ.1, NormedMonetaryRiskMeasure.dirac_apply, hφ0_val]
  have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
  have hψ_nonneg : 0 ≤ ψ 0 := (hψ_icc 0).1
  have h1t_nonneg : 0 ≤ 1 - 1 / (n + 2 : ℝ) := sub_nonneg.mpr ht1
  nlinarith

/-- Counterexample refuting sequential diagonal concentration under pointwise convergence alone:
on `unitInterval`, `μ n = (1 - 1/(n + 2)) * dirac 0 + (1/(n + 2)) * dirac 1` converges pointwise
to `dirac 0`, yet every `(dirac 0, μ n)`-admissible coupling contains `(0, 1)` in its support
and hence fails to be supported inside `{p | dist p.1 p.2 < 1 / 2}`. -/
theorem not_prop_diagneigh :
    ¬ (∀ (X : Type) [MetricSpace X] [CompactSpace X]
      (μ : ℕ → NormedMonetaryRiskMeasure X) (μ₀ : NormedMonetaryRiskMeasure X),
      Filter.Tendsto μ Filter.atTop (nhds μ₀) →
      ∀ U : Set (X × X), IsOpen U → (∀ x : X, (x, x) ∈ U) →
      ∃ N : ℕ, ∀ n ≥ N, ∃ ξ ∈ admissibleRiskMeasures μ₀ (μ n), support ξ ⊆ U) := by
  intro hprop
  have ht0 : ∀ n : ℕ, 0 ≤ (1 / (n + 2 : ℝ)) := fun _ ↦ by positivity
  have ht1 : ∀ n : ℕ, (1 / (n + 2 : ℝ)) ≤ 1 := fun n ↦ by
    have hle : (1 : ℝ) ≤ n + 2 := by linarith
    exact div_le_one_of_le₀ hle (by positivity)
  let μ₀ : NormedMonetaryRiskMeasure unitInterval := NormedMonetaryRiskMeasure.dirac 0
  let μ : ℕ → NormedMonetaryRiskMeasure unitInterval := fun n ↦
    NormedMonetaryRiskMeasure.convexComb (1 / (n + 2 : ℝ)) (ht0 n) (ht1 n)
      (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac 1)
  have hlim : Filter.Tendsto μ Filter.atTop (nhds μ₀) := by
    rw [NormedMonetaryRiskMeasure.tendsto_iff_forall_eval]
    intro φ
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hconv : Filter.Tendsto
        (fun n : ℕ ↦ (1 - 1 / (n + 2 : ℝ)) * φ 0 + (1 / (n + 2 : ℝ)) * φ 1)
        Filter.atTop (nhds ((1 - 0) * φ 0 + 0 * φ 1)) :=
      ((tendsto_const_nhds.sub hinv).mul tendsto_const_nhds).add
        (hinv.mul tendsto_const_nhds)
    simpa [μ, μ₀] using hconv
  let U : Set (unitInterval × unitInterval) := {p | dist p.1 p.2 < 1 / 2}
  have hU : IsOpen U := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  have hdiag : ∀ x : unitInterval, (x, x) ∈ U := fun x ↦ by simp [U]
  obtain ⟨N, hN⟩ := hprop unitInterval μ μ₀ hlim U hU hdiag
  obtain ⟨ξ, hξmem, hξsub⟩ := hN N le_rfl
  have h01 : ((0 : unitInterval), (1 : unitInterval)) ∈ support ξ :=
    mem_support_of_mem_admissible_dirac_zero N (ht0 N) (ht1 N) hξmem
  have hdist : dist (0 : unitInterval) (1 : unitInterval) < 1 / 2 := hξsub h01
  rw [Subtype.dist_eq, Real.dist_eq] at hdist
  change |(0 : ℝ) - 1| < 1 / 2 at hdist
  norm_num at hdist

/-- Stronger counterexample refuting sequential diagonal concentration even when all measures in
the sequence have identical support: on `unitInterval`,
`μ n = (1/2 - 1/(n + 3)) * dirac 0 + (1/2 + 1/(n + 3)) * dirac 1` satisfies
`support (μ n) = {0, 1} = support μ₀` for all `n` (with `μ₀ = (1/2) * dirac 0 + (1/2) * dirac 1`)
and converges pointwise to `μ₀`, yet no `(μ₀, μ n)`-admissible coupling is supported inside
`{p | dist p.1 p.2 < 1 / 2}`. -/
theorem not_prop_diagneigh_constSupport :
    ¬ (∀ (X : Type) [MetricSpace X] [CompactSpace X]
      (μ : ℕ → NormedMonetaryRiskMeasure X) (μ₀ : NormedMonetaryRiskMeasure X),
      Filter.Tendsto μ Filter.atTop (nhds μ₀) →
      (∀ n : ℕ, support (μ n) = support μ₀) →
      ∀ U : Set (X × X), IsOpen U → (∀ x : X, (x, x) ∈ U) →
      ∃ N : ℕ, ∀ n ≥ N, ∃ ξ ∈ admissibleRiskMeasures μ₀ (μ n), support ξ ⊆ U) := by
  intro hprop
  have ht0_pos : ∀ n : ℕ, (0 : ℝ) < 1 / 2 + 1 / (n + 3 : ℝ) := fun _ ↦ by positivity
  have ht1_lt : ∀ n : ℕ, 1 / 2 + 1 / (n + 3 : ℝ) < 1 := fun n ↦ by
    have hle : (3 : ℝ) ≤ n + 3 := by linarith
    have hdiv : (1 : ℝ) / (n + 3 : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hle
    linarith
  let μ₀ : NormedMonetaryRiskMeasure unitInterval :=
    NormedMonetaryRiskMeasure.convexComb (1 / 2) (by norm_num) (by norm_num)
      (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac 1)
  let μ : ℕ → NormedMonetaryRiskMeasure unitInterval := fun n ↦
    NormedMonetaryRiskMeasure.convexComb (1 / 2 + 1 / (n + 3 : ℝ))
      (ht0_pos n).le (ht1_lt n).le
      (NormedMonetaryRiskMeasure.dirac 0) (NormedMonetaryRiskMeasure.dirac 1)
  have hlim : Filter.Tendsto μ Filter.atTop (nhds μ₀) := by
    rw [NormedMonetaryRiskMeasure.tendsto_iff_forall_eval]
    intro φ
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 3 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hconv : Filter.Tendsto
        (fun n : ℕ ↦
          (1 - (1 / 2 + 1 / (n + 3 : ℝ))) * φ 0 + (1 / 2 + 1 / (n + 3 : ℝ)) * φ 1)
        Filter.atTop (nhds ((1 - (1 / 2 + 0)) * φ 0 + (1 / 2 + 0) * φ 1)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.add hinv)).mul tendsto_const_nhds).add
        ((tendsto_const_nhds.add hinv).mul tendsto_const_nhds)
    simpa [μ, μ₀] using hconv
  have hsupp : ∀ n : ℕ, support (μ n) = support μ₀ := fun n ↦ by
    rw [support_convexComb_dirac (0 : unitInterval) 1 (ht0_pos n) (ht1_lt n),
      support_convexComb_dirac (0 : unitInterval) 1 (by norm_num) (by norm_num)]
  let U : Set (unitInterval × unitInterval) := {p | dist p.1 p.2 < 1 / 2}
  have hU : IsOpen U := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  have hdiag : ∀ x : unitInterval, (x, x) ∈ U := fun x ↦ by simp [U]
  obtain ⟨N, hN⟩ := hprop unitInterval μ μ₀ hlim hsupp U hU hdiag
  obtain ⟨ξ, hξmem, hξsub⟩ := hN N le_rfl
  let φ : C(unitInterval, ℝ) :=
    ⟨fun x ↦ min 1 (4 * (x : ℝ)),
      continuous_const.min (continuous_const.mul continuous_subtype_val)⟩
  let ψ : C(unitInterval, ℝ) :=
    ⟨fun y ↦ max 0 (4 * ((y : ℝ) - 3 / 4)),
      continuous_const.max (continuous_const.mul (continuous_subtype_val.sub continuous_const))⟩
  have hleOn : ∀ p ∈ support ξ, (ψ.comp proj12_2) p ≤ (φ.comp proj12_1) p := by
    intro p hp
    have hdist : dist p.1 p.2 < 1 / 2 := hξsub hp
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    have hlt := (abs_sub_lt_iff.mp hdist).2
    simp only [ContinuousMap.comp_apply, proj12_2_apply, proj12_1_apply, ContinuousMap.coe_mk, ψ, φ]
    refine max_le (le_min zero_le_one ?_) (le_min ?_ ?_)
    · exact mul_nonneg (by norm_num) (unitInterval.nonneg p.1)
    · linarith [unitInterval.le_one p.2]
    · linarith
  have hmono := le_of_leOn_support ξ hleOn
  rw [mem_admissibleRiskMeasures_iff] at hξmem
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ]
  have hψ0 : ψ 0 = 0 := by simp [ψ]; norm_num
  have hψ1 : ψ 1 = 1 := by simp [ψ]; norm_num
  have hL : ξ (ψ.comp proj12_2) = 1 / 2 + 1 / (N + 3 : ℝ) := by
    have hmap : ξ (ψ.comp proj12_2) = functorMap proj12_2 ξ ψ := rfl
    rw [hmap, hξmem.2, NormedMonetaryRiskMeasure.convexComb_apply,
      NormedMonetaryRiskMeasure.dirac_apply, NormedMonetaryRiskMeasure.dirac_apply, hψ0, hψ1]
    ring
  have hR : ξ (φ.comp proj12_1) = 1 / 2 := by
    have hmap : ξ (φ.comp proj12_1) = functorMap proj12_1 ξ φ := rfl
    rw [hmap, hξmem.1, NormedMonetaryRiskMeasure.convexComb_apply,
      NormedMonetaryRiskMeasure.dirac_apply, NormedMonetaryRiskMeasure.dirac_apply, hφ0, hφ1]
    ring
  have hpos : (0 : ℝ) < 1 / (N + 3 : ℝ) := by positivity
  linarith

end Counterexamples

end Papers.arxiv_1906_11205
