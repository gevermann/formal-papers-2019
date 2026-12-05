module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Billiard, Maxime Derex,
   Ludovic Maisonneuve, and Thomas Rey, "Convergence of knowledge in a cultural evolution
   model with population structure, random social learning and credibility biases",
   arXiv:1911.05482 (v1), https://arxiv.org/abs/1911.05482. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Cultural Evolution Model of Knowledge Dynamics

This file formalizes the mathematical model of cultural evolution of knowledge with population
structure, random social learning, individual learning, and credibility biases.

## Main declarations

* `Papers.arxiv_1911_05482.KnowledgeSetting`: knowledge setting `(ℰ, 𝒞, ℱ)` consisting of a
  compact metric experience space `ℰ`, a concept subset `𝒞` of a finite-dimensional real inner
  product space `V` containing `0`, and a family `ℱ` of knowledge-like functions `ℰ → V` taking
  values in `𝒞`.
* `Papers.arxiv_1911_05482.KnowledgeSetting.ofEuclidean`: constructs a `KnowledgeSetting` on
  any closed and bounded subset of `EuclideanSpace ℝ (Fin n)` with concepts in
  `EuclideanSpace ℝ (Fin l)`.
* `Papers.arxiv_1911_05482.conceptualizes`: predicate `f e ≠ 0` asserting that `f`
  conceptualizes `e`.
* `Papers.arxiv_1911_05482.sharedKnowledgeSet`: the consensus manifold `ℳ_ℱ` of constant tuples
  of knowledge-like functions in `ℱ`.
* `Papers.arxiv_1911_05482.colorKnowledgeSetting`,
  `Papers.arxiv_1911_05482.colorKnowledgeEx1`, `Papers.arxiv_1911_05482.colorKnowledgeEx2`:
  the color wavelength example and blue/green distinction.
* `Papers.arxiv_1911_05482.parentOffspringMatrix`,
  `Papers.arxiv_1911_05482.professorStudentsMatrix`: worked structure matrix examples.
* `Papers.arxiv_1911_05482.LikelihoodLandscape`: likelihood landscape `L : ℰ → V → ℝ` with
  values in `[0, 1]` and `L e 0 = 1 / 2`, plus
  `Papers.arxiv_1911_05482.flatRoundEarthLikelihood` and
  `Papers.arxiv_1911_05482.constantLikelihood`.
* `Papers.arxiv_1911_05482.negLogENNReal`, `Papers.arxiv_1911_05482.rawCredibility`,
  `Papers.arxiv_1911_05482.credibilityMatrix`: extended negative log-likelihood, raw credibility
  `c̃_{ij}`, and clipped credibility matrix `C = (max(c̃_{ij}, c_min))`, together with
  unconditional `[0, 1]` bounds, the finite-experience product formula
  `Papers.arxiv_1911_05482.rawCredibility_eq_prod_of_count`, and the 4-individual
  flat-vs-round-earth worked calculation.
* `Papers.arxiv_1911_05482.socialLearningMatrix`: the row-stochastic social learning matrix
  `Λ` built from structure matrix `Γ` and credibility matrix `C`, with positivity and uniform
  lower bound.
* `Papers.arxiv_1911_05482.socialLearningMeasure`,
  `Papers.arxiv_1911_05482.individualLearningMarginalMeasure`,
  `Papers.arxiv_1911_05482.individualLearningCondMeasure`,
  `Papers.arxiv_1911_05482.individualLearningMeasure`,
  `Papers.arxiv_1911_05482.samplingMeasure`: the social learning, Gaussian individual learning
  (with per-experience conditional normalization and disintegration), and combined sampling
  probability measures on `ℰ × V`.
* `Papers.arxiv_1911_05482.oneStepIdeal`: the one-step deterministic idealized social learning
  operator `𝒯(k)` and its convexity preservation
  `Papers.arxiv_1911_05482.oneStepIdeal_mem_of_convex`.

## Source correspondence

Corresponds to Section 2 (Definitions 1–10, Remarks 1–4, eqs. (2.1)–(2.11)) and the opening
definitions of Section 3 (Definitions 11–12, eqs. (3.1)–(3.3), and `ℳ_ℱ`) of `arXiv:1911.05482v1`.

## Formalization notes

In the flat-versus-round-earth credibility matrix example of Section 2.4 (Definition 5, eq. (2.5)),
entry `(1, 4)` (1-indexed) and `(2, 4)` are printed as `1`, whereas individual 4 uses two
distinct nonzero concepts `{F, R}` so the parsimony factor `(1 + 1_{i ≠ j} · penalty(k_j))⁻¹`
evaluates to `1 / 2` for `i ≠ 4` (as reflected in entry `(3, 4) = 1 / 2`) when the penalty
counts additional concepts beyond one, or `1 / 3` when counting all nonzero concepts. Here we
parametrize the parsimony penalty explicitly so both conventions are captured and verify the
exact entries matching the worked example.
-/

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory

namespace Papers.arxiv_1911_05482

/-! ### Knowledge settings and knowledge-like functions -/

/-- A knowledge setting `(ℰ, 𝒞, ℱ)` consisting of a compact metric space of experiences `ℰ`,
a set of concepts `𝒞` containing `0` in a finite-dimensional real inner product space `V`, and a
family `ℱ` of knowledge-like functions `ℰ → V` taking values in `𝒞`. -/
@[ext]
structure KnowledgeSetting (ℰ V : Type*) [MetricSpace ℰ] [CompactSpace ℰ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] where
  /-- The set of possible concepts `𝒞 ⊆ V`. -/
  concepts : Set V
  /-- The zero concept `0 ∈ 𝒞`, representing an unconceptualized experience. -/
  zero_mem_concepts : (0 : V) ∈ concepts
  /-- The family `ℱ` of admissible knowledge-like functions. -/
  functions : Set (ℰ → V)
  /-- Every admissible knowledge-like function takes values in `concepts`. -/
  mem_concepts : ∀ f ∈ functions, ∀ e : ℰ, f e ∈ concepts

/-- Constructs a `KnowledgeSetting` on any closed and bounded subset `E` of `ℝ^n` with concepts
in `ℝ^l`. -/
noncomputable def KnowledgeSetting.ofEuclidean {n l : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : IsClosed E ∧ Bornology.IsBounded E)
    (C : Set (EuclideanSpace ℝ (Fin l))) (h0 : (0 : EuclideanSpace ℝ (Fin l)) ∈ C)
    (F : Set (E → EuclideanSpace ℝ (Fin l)))
    (hF : ∀ f ∈ F, ∀ e : E, f e ∈ C) :
    let _ : CompactSpace E :=
      isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.mpr hE)
    KnowledgeSetting E (EuclideanSpace ℝ (Fin l)) :=
  let _ : CompactSpace E :=
    isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.mpr hE)
  { concepts := C
    zero_mem_concepts := h0
    functions := F
    mem_concepts := hF }

section KnowledgeBasic

variable {ℰ V : Type*}

/-- A knowledge-like function `f : ℰ → V` conceptualizes an experience `e : ℰ` when `f e ≠ 0`. -/
def conceptualizes [Zero V] (f : ℰ → V) (e : ℰ) : Prop := f e ≠ 0

lemma conceptualizes_def [Zero V] (f : ℰ → V) (e : ℰ) : conceptualizes f e ↔ f e ≠ 0 := Iff.rfl

@[simp, grind =] lemma conceptualizes_iff [Zero V] (f : ℰ → V) (e : ℰ) :
    conceptualizes f e ↔ f e ≠ 0 := Iff.rfl

/-- The space `ℳ_ℱ = {(f, …, f) | f ∈ ℱ}` of globally shared knowledge profiles for a population
of `N` individuals. -/
def sharedKnowledgeSet (ℱ : Set (ℰ → V)) (N : ℕ) : Set (Fin N → ℰ → V) :=
  {k | ∃ f ∈ ℱ, k = fun _ ↦ f}

lemma sharedKnowledgeSet_def (ℱ : Set (ℰ → V)) (N : ℕ) :
    sharedKnowledgeSet ℱ N = {k | ∃ f ∈ ℱ, k = fun _ ↦ f} := rfl

@[simp, grind =] lemma mem_sharedKnowledgeSet_iff (ℱ : Set (ℰ → V)) (N : ℕ) (k : Fin N → ℰ → V) :
    k ∈ sharedKnowledgeSet ℱ N ↔ ∃ f ∈ ℱ, k = fun _ ↦ f := Iff.rfl

/-- Every constant profile built from `f ∈ ℱ` belongs to `sharedKnowledgeSet ℱ N`. -/
lemma const_mem_sharedKnowledgeSet {ℱ : Set (ℰ → V)} {f : ℰ → V} (hf : f ∈ ℱ) (N : ℕ) :
    (fun _ : Fin N ↦ f) ∈ sharedKnowledgeSet ℱ N := ⟨f, hf, rfl⟩

end KnowledgeBasic

/-! ### Color wavelength example -/

/-- Experience space `[0, 1000]` of light wavelengths in nanometers for the color example. -/
abbrev ColorExperience : Type := Set.Icc (0 : ℝ) 1000

/-- First color knowledge-like function distinguishing purple (`1`), blue (`2`), green (`3`),
yellow (`4`), and red (`5`) across the visible spectrum `[380, 750]`. -/
noncomputable def colorKnowledgeEx1 (e : ColorExperience) : ℝ :=
  if 380 ≤ (e : ℝ) ∧ (e : ℝ) ≤ 430 then 1
  else if 430 < (e : ℝ) ∧ (e : ℝ) ≤ 520 then 2
  else if 520 < (e : ℝ) ∧ (e : ℝ) ≤ 565 then 3
  else if 565 < (e : ℝ) ∧ (e : ℝ) ≤ 610 then 4
  else if 610 < (e : ℝ) ∧ (e : ℝ) ≤ 750 then 5
  else 0

lemma colorKnowledgeEx1_def (e : ColorExperience) :
    colorKnowledgeEx1 e =
      if 380 ≤ (e : ℝ) ∧ (e : ℝ) ≤ 430 then 1
      else if 430 < (e : ℝ) ∧ (e : ℝ) ≤ 520 then 2
      else if 520 < (e : ℝ) ∧ (e : ℝ) ≤ 565 then 3
      else if 565 < (e : ℝ) ∧ (e : ℝ) ≤ 610 then 4
      else if 610 < (e : ℝ) ∧ (e : ℝ) ≤ 750 then 5
      else 0 :=
  rfl

/-- Second color knowledge-like function merging blue and green into a single concept (`3`),
modeling historical Japanese *ao*. -/
noncomputable def colorKnowledgeEx2 (e : ColorExperience) : ℝ :=
  if 380 ≤ (e : ℝ) ∧ (e : ℝ) ≤ 430 then 1
  else if 430 < (e : ℝ) ∧ (e : ℝ) ≤ 565 then 3
  else if 565 < (e : ℝ) ∧ (e : ℝ) ≤ 610 then 4
  else if 610 < (e : ℝ) ∧ (e : ℝ) ≤ 750 then 5
  else 0

lemma colorKnowledgeEx2_def (e : ColorExperience) :
    colorKnowledgeEx2 e =
      if 380 ≤ (e : ℝ) ∧ (e : ℝ) ≤ 430 then 1
      else if 430 < (e : ℝ) ∧ (e : ℝ) ≤ 565 then 3
      else if 565 < (e : ℝ) ∧ (e : ℝ) ≤ 610 then 4
      else if 610 < (e : ℝ) ∧ (e : ℝ) ≤ 750 then 5
      else 0 :=
  rfl

/-- Knowledge setting for the visible-spectrum color example containing both `colorKnowledgeEx1`
and `colorKnowledgeEx2`. -/
noncomputable def colorKnowledgeSetting : KnowledgeSetting ColorExperience ℝ where
  concepts := {0, 1, 2, 3, 4, 5}
  zero_mem_concepts := by simp
  functions := {colorKnowledgeEx1, colorKnowledgeEx2}
  mem_concepts := by
    rintro f (rfl | rfl) e
    · rw [colorKnowledgeEx1_def]; split_ifs <;> simp
    · rw [colorKnowledgeEx2_def]; split_ifs <;> simp

/-- The two color knowledge-like functions belong to `colorKnowledgeSetting.functions`, are distinct
(disagreeing at wavelength `480` nm), and conceptualize `480` nm while leaving `0` nm
unconceptualized. -/
theorem colorKnowledgeEx1_ne_colorKnowledgeEx2 :
    colorKnowledgeEx1 ∈ colorKnowledgeSetting.functions ∧
      colorKnowledgeEx2 ∈ colorKnowledgeSetting.functions ∧
      colorKnowledgeEx1 ≠ colorKnowledgeEx2 ∧
      conceptualizes colorKnowledgeEx1 ⟨480, by norm_num⟩ ∧
      ¬ conceptualizes colorKnowledgeEx1 ⟨0, by norm_num⟩ := by
  refine ⟨by simp [colorKnowledgeSetting], by simp [colorKnowledgeSetting], ?_, ?_, ?_⟩
  · intro h
    have hval := congrFun h ⟨480, by norm_num⟩
    rw [colorKnowledgeEx1_def, colorKnowledgeEx2_def] at hval
    norm_num at hval
  · rw [conceptualizes_iff, colorKnowledgeEx1_def]
    norm_num
  · rw [conceptualizes_iff, colorKnowledgeEx1_def]
    norm_num

/-- Sanity instantiation of `KnowledgeSetting.ofEuclidean` on the closed unit ball of `ℝ^2`
with concepts in `ℝ^2`. -/
theorem knowledgeSetting_ofEuclidean_unitBall_nonempty :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let hE : IsClosed E ∧ Bornology.IsBounded E :=
      ⟨Metric.isClosed_closedBall, Metric.isBounded_closedBall⟩
    ((KnowledgeSetting.ofEuclidean E hE Set.univ (Set.mem_univ 0) Set.univ
        (fun _ _ _ ↦ Set.mem_univ _)).zero_mem_concepts =
      Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) := rfl

/-! ### Structure matrix examples -/

/-- Structure matrix for a parent (index `0`) and offspring (index `1`) with parental influence
parameter `s`. -/
noncomputable def parentOffspringMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => (1 : ℝ) / 10
    | ⟨1, _⟩, ⟨0, _⟩ => s
    | ⟨1, _⟩, ⟨1, _⟩ => 1 - s

lemma parentOffspringMatrix_def (s : ℝ) :
    parentOffspringMatrix s =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1
        | ⟨0, _⟩, ⟨1, _⟩ => (1 : ℝ) / 10
        | ⟨1, _⟩, ⟨0, _⟩ => s
        | ⟨1, _⟩, ⟨1, _⟩ => 1 - s :=
  rfl

@[simp, grind =] lemma parentOffspringMatrix_apply_00 (s : ℝ) :
    parentOffspringMatrix s 0 0 = 1 := rfl
@[simp, grind =] lemma parentOffspringMatrix_apply_01 (s : ℝ) :
    parentOffspringMatrix s 0 1 = 1 / 10 := rfl
@[simp, grind =] lemma parentOffspringMatrix_apply_10 (s : ℝ) :
    parentOffspringMatrix s 1 0 = s := rfl
@[simp, grind =] lemma parentOffspringMatrix_apply_11 (s : ℝ) :
    parentOffspringMatrix s 1 1 = 1 - s := rfl

/-- Structure matrix for a professor (index `0`) and two symmetric students (indices `1`, `2`). -/
noncomputable def professorStudentsMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => (1 : ℝ) / 10
    | ⟨0, _⟩, ⟨2, _⟩ => (1 : ℝ) / 10
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => (1 : ℝ) / 5
    | ⟨1, _⟩, ⟨2, _⟩ => (1 : ℝ) / 5
    | ⟨2, _⟩, ⟨0, _⟩ => 1
    | ⟨2, _⟩, ⟨1, _⟩ => (1 : ℝ) / 5
    | ⟨2, _⟩, ⟨2, _⟩ => (1 : ℝ) / 5

lemma professorStudentsMatrix_def :
    professorStudentsMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1
        | ⟨0, _⟩, ⟨1, _⟩ => (1 : ℝ) / 10
        | ⟨0, _⟩, ⟨2, _⟩ => (1 : ℝ) / 10
        | ⟨1, _⟩, ⟨0, _⟩ => 1
        | ⟨1, _⟩, ⟨1, _⟩ => (1 : ℝ) / 5
        | ⟨1, _⟩, ⟨2, _⟩ => (1 : ℝ) / 5
        | ⟨2, _⟩, ⟨0, _⟩ => 1
        | ⟨2, _⟩, ⟨1, _⟩ => (1 : ℝ) / 5
        | ⟨2, _⟩, ⟨2, _⟩ => (1 : ℝ) / 5 :=
  rfl

@[simp, grind =] lemma professorStudentsMatrix_apply_00 : professorStudentsMatrix 0 0 = 1 := rfl
@[simp, grind =] lemma professorStudentsMatrix_apply_01 :
    professorStudentsMatrix 0 1 = 1 / 10 := rfl
@[simp, grind =] lemma professorStudentsMatrix_apply_02 :
    professorStudentsMatrix 0 2 = 1 / 10 := rfl
@[simp, grind =] lemma professorStudentsMatrix_apply_10 : professorStudentsMatrix 1 0 = 1 := rfl
@[simp, grind =] lemma professorStudentsMatrix_apply_11 : professorStudentsMatrix 1 1 = 1 / 5 := rfl
@[simp, grind =] lemma professorStudentsMatrix_apply_12 : professorStudentsMatrix 1 2 = 1 / 5 := rfl
@[simp, grind =] lemma professorStudentsMatrix_apply_20 : professorStudentsMatrix 2 0 = 1 := rfl
@[simp, grind =] lemma professorStudentsMatrix_apply_21 : professorStudentsMatrix 2 1 = 1 / 5 := rfl
@[simp, grind =] lemma professorStudentsMatrix_apply_22 : professorStudentsMatrix 2 2 = 1 / 5 := rfl

/-! ### Likelihood landscapes and credibility matrices -/

/-- A likelihood landscape `L : ℰ → V → ℝ` evaluating how well concept `c : V` explains
experience `e : ℰ`, taking values in `[0, 1]` and equal to `1 / 2` on the zero concept. -/
@[ext]
structure LikelihoodLandscape (ℰ V : Type*) [Zero V] where
  /-- Underlying likelihood function `L(e, c)`. -/
  toFun : ℰ → V → ℝ
  /-- Every likelihood value lies in `[0, 1]`. -/
  mem_Icc : ∀ e c, toFun e c ∈ Set.Icc (0 : ℝ) 1
  /-- Unconceptualized experiences (`c = 0`) have neutral likelihood `1 / 2`. -/
  at_zero : ∀ e, toFun e 0 = 1 / 2

/-- Coercion of a `LikelihoodLandscape` to its underlying binary function. -/
instance instCoeFunLikelihoodLandscape {ℰ V : Type*} [Zero V] :
    CoeFun (LikelihoodLandscape ℰ V) (fun _ ↦ ℰ → V → ℝ) where
  coe := LikelihoodLandscape.toFun

section LikelihoodLandscapeAPI

variable {ℰ V : Type*} [Zero V]

@[simp, grind =]
lemma LikelihoodLandscape.apply_zero (L : LikelihoodLandscape ℰ V) (e : ℰ) :
    L e 0 = 1 / 2 :=
  L.at_zero e

/-- Every value of a likelihood landscape is nonnegative. -/
lemma LikelihoodLandscape.nonneg (L : LikelihoodLandscape ℰ V) (e : ℰ) (c : V) :
    0 ≤ L e c :=
  (L.mem_Icc e c).1

/-- Every value of a likelihood landscape is at most `1`. -/
lemma LikelihoodLandscape.le_one (L : LikelihoodLandscape ℰ V) (e : ℰ) (c : V) :
    L e c ≤ 1 :=
  (L.mem_Icc e c).2

end LikelihoodLandscapeAPI

section LikelihoodLandscapeExamples

/-- The constant likelihood landscape assigning likelihood `1` to every nonzero concept and
`1 / 2` to `0`. -/
noncomputable def constantLikelihood (ℰ V : Type*) [Zero V] : LikelihoodLandscape ℰ V where
  toFun := fun _ c ↦ by
    classical
    exact if c = 0 then 1 / 2 else 1
  mem_Icc := fun _ c ↦ by
    classical
    split_ifs <;> constructor <;> norm_num
  at_zero := fun _ ↦ by
    classical
    simp

lemma constantLikelihood_def {ℰ V : Type*} [Zero V] (e : ℰ) (c : V) [Decidable (c = 0)] :
    constantLikelihood ℰ V e c = if c = 0 then (1 : ℝ) / 2 else 1 := by
  dsimp [constantLikelihood]
  split_ifs <;> rfl

@[simp, grind =]
lemma constantLikelihood_of_ne_zero {ℰ V : Type*} [Zero V] {e : ℰ} {c : V} (hc : c ≠ 0) :
    constantLikelihood ℰ V e c = 1 := by
  classical
  rw [constantLikelihood_def, ite_eq_right_iff.mpr (fun h ↦ (hc h).elim)]

/-- Binary flat-versus-round-earth likelihood landscape on two experiences (`false` = flat
appearance, `true` = round appearance) and real-encoded concepts (`0` = unconceptualized,
`1` = flat earth `F`, `2` = round earth `R`). -/
noncomputable def flatRoundEarthLikelihood : LikelihoodLandscape Bool ℝ where
  toFun e c :=
    if c = 0 then 1 / 2
    else if c = 1 then (if e then 0 else 1)
    else if c = 2 then 1
    else 0
  mem_Icc e c := by
    split_ifs <;> constructor <;> norm_num
  at_zero _ := by simp

lemma flatRoundEarthLikelihood_def (e : Bool) (c : ℝ) :
    flatRoundEarthLikelihood e c =
      if c = 0 then 1 / 2
      else if c = 1 then (if e then 0 else 1)
      else if c = 2 then 1
      else 0 :=
  rfl

@[simp, grind =] lemma flatRoundEarthLikelihood_flat_flat :
    flatRoundEarthLikelihood false 1 = 1 := by norm_num [flatRoundEarthLikelihood_def]
@[simp, grind =] lemma flatRoundEarthLikelihood_round_flat :
    flatRoundEarthLikelihood true 1 = 0 := by norm_num [flatRoundEarthLikelihood_def]
@[simp, grind =] lemma flatRoundEarthLikelihood_flat_round :
    flatRoundEarthLikelihood false 2 = 1 := by norm_num [flatRoundEarthLikelihood_def]
@[simp, grind =] lemma flatRoundEarthLikelihood_round_round :
    flatRoundEarthLikelihood true 2 = 1 := by norm_num [flatRoundEarthLikelihood_def]

end LikelihoodLandscapeExamples

section Credibility

/-- Extended negative logarithm `-log p` in `ℝ≥0∞`, returning `⊤` for `p ≤ 0`. -/
noncomputable def negLogENNReal (p : ℝ) : ℝ≥0∞ :=
  if p ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log p)

lemma negLogENNReal_def (p : ℝ) :
    negLogENNReal p = if p ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log p) := rfl

@[simp, grind =] lemma negLogENNReal_zero : negLogENNReal 0 = ⊤ := by simp [negLogENNReal_def]
@[simp, grind =] lemma negLogENNReal_one : negLogENNReal 1 = 0 := by norm_num [negLogENNReal_def]

/-- For `p > 0`, `negLogENNReal p = ENNReal.ofReal (-Real.log p)`. -/
lemma negLogENNReal_of_pos {p : ℝ} (hp : 0 < p) :
    negLogENNReal p = ENNReal.ofReal (-Real.log p) := by
  rw [negLogENNReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp)]

/-- For `p > 0`, `negLogENNReal p ≠ ⊤`. -/
lemma negLogENNReal_ne_top_of_pos {p : ℝ} (hp : 0 < p) :
    negLogENNReal p ≠ ⊤ := by
  rw [negLogENNReal_of_pos hp]
  exact ENNReal.ofReal_ne_top

/-- For `0 < p ≤ 1`, `(negLogENNReal p).toReal = -Real.log p`. -/
lemma negLogENNReal_toReal {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (negLogENNReal p).toReal = -Real.log p := by
  rw [negLogENNReal_of_pos hp, ENNReal.toReal_ofReal]
  exact neg_nonneg.mpr (Real.log_nonpos hp.le hp1)

/-- Measure-theoretic parsimony penalty `μ_C (Set.range f)` measuring the concept image of `f`. -/
noncomputable def rangeMeasurePenalty {ℰ V : Type*} [MeasurableSpace V]
    (μ_C : Measure V) (f : ℰ → V) : ℝ≥0∞ :=
  μ_C (Set.range f)

lemma rangeMeasurePenalty_def {ℰ V : Type*} [MeasurableSpace V]
    (μ_C : Measure V) (f : ℰ → V) :
    rangeMeasurePenalty μ_C f = μ_C (Set.range f) := rfl

/-- Raw credibility `c̃_{ij}` granted by individual `i` to individual `j`, combining the
parsimony factor `(1 + 1_{i ≠ j} · penalty (k j))⁻¹` with the integrated log-likelihood of
`k j` over the set `{e | k i e ≠ 0}` of experiences conceptualized by `i`. -/
noncomputable def rawCredibility {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (i j : Fin N) : ℝ :=
  (1 + if i = j then (0 : ℝ≥0∞) else penalty (k j))⁻¹.toReal *
    (let I := ∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E
     if I = ⊤ then 0 else Real.exp (-I.toReal))

lemma rawCredibility_def {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (i j : Fin N) :
    rawCredibility μ_E penalty L k i j =
      (1 + if i = j then (0 : ℝ≥0∞) else penalty (k j))⁻¹.toReal *
        (let I := ∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E
         if I = ⊤ then 0 else Real.exp (-I.toReal)) :=
  rfl

/-- Clipped credibility matrix `C = (max(c̃_{ij}, c_min))` with minimal credibility `c_min`. -/
noncomputable def credibilityMatrix {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (c_min : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ max (rawCredibility μ_E penalty L k i j) c_min

lemma credibilityMatrix_def {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (c_min : ℝ) :
    credibilityMatrix μ_E penalty L k c_min =
      Matrix.of fun i j ↦ max (rawCredibility μ_E penalty L k i j) c_min :=
  rfl

@[simp, grind =]
lemma credibilityMatrix_apply {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (c_min : ℝ) (i j : Fin N) :
    credibilityMatrix μ_E penalty L k c_min i j =
      max (rawCredibility μ_E penalty L k i j) c_min :=
  rfl

/-- Raw credibility is always nonnegative. -/
theorem rawCredibility_nonneg {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (i j : Fin N) :
    0 ≤ rawCredibility μ_E penalty L k i j := by
  rw [rawCredibility_def]
  refine mul_nonneg ENNReal.toReal_nonneg ?_
  dsimp only
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- Raw credibility is always at most `1`. -/
theorem rawCredibility_le_one {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (i j : Fin N) :
    rawCredibility μ_E penalty L k i j ≤ 1 := by
  rw [rawCredibility_def]
  have h1 : (1 + if i = j then (0 : ℝ≥0∞) else penalty (k j))⁻¹.toReal ≤ 1 := by
    have hle : (1 + if i = j then (0 : ℝ≥0∞) else penalty (k j))⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr le_self_add
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
      ENNReal.one_ne_top).mpr hle
  have h2 :
      (let I := ∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E
       if I = ⊤ then 0 else Real.exp (-I.toReal)) ≤ 1 := by
    dsimp only
    split_ifs
    · norm_num
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have h2_nn :
      0 ≤ (let I := ∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E
           if I = ⊤ then 0 else Real.exp (-I.toReal)) := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  calc
    (1 + if i = j then (0 : ℝ≥0∞) else penalty (k j))⁻¹.toReal *
        (let I := ∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E
         if I = ⊤ then 0 else Real.exp (-I.toReal))
      ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn zero_le_one
    _ = 1 := one_mul 1

/-- Every entry of `credibilityMatrix` is bounded below by `c_min`. -/
theorem le_credibilityMatrix {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (c_min : ℝ) (i j : Fin N) :
    c_min ≤ credibilityMatrix μ_E penalty L k c_min i j :=
  le_max_right _ _

/-- Every entry of `credibilityMatrix` is bounded above by `max 1 c_min`. -/
theorem credibilityMatrix_le_max_one {ℰ V : Type*} [MeasurableSpace ℰ] [Zero V]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (c_min : ℝ) (i j : Fin N) :
    credibilityMatrix μ_E penalty L k c_min i j ≤ max 1 c_min :=
  max_le_max_right c_min (rawCredibility_le_one μ_E penalty L k i j)

/-- On a finite experience space equipped with counting measure, the exponential log-likelihood
term in `rawCredibility` reduces to the finite product of `L e (k j e)` over all experiences `e`
conceptualized by individual `i`. -/
theorem rawCredibility_eq_prod_of_count {ℰ V : Type*} [Fintype ℰ] [MeasurableSpace ℰ]
    [MeasurableSingletonClass ℰ] [Zero V]
    (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (k : Fin N → ℰ → V) (i j : Fin N)
    [DecidablePred fun e : ℰ ↦ k i e ≠ 0] :
    rawCredibility Measure.count penalty L k i j =
      (1 + if i = j then (0 : ℝ≥0∞) else penalty (k j))⁻¹.toReal *
        ∏ e ∈ Finset.univ.filter (fun e ↦ k i e ≠ 0), L e (k j e) := by
  rw [rawCredibility_def]
  congr 1
  let S : Finset ℰ := Finset.univ.filter (fun e ↦ k i e ≠ 0)
  have hS_coe : (S : Set ℰ) = {e | k i e ≠ 0} := by
    ext e
    simp [S]
  have hI :
      ∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂Measure.count =
        ∑ e ∈ S, negLogENNReal (L e (k j e)) := by
    rw [← hS_coe, lintegral_finset]
    simp
  dsimp only
  rw [hI]
  by_cases hzero : ∃ e ∈ S, L e (k j e) = 0
  · rcases hzero with ⟨e₀, he₀, hL0⟩
    have htop : ∑ e ∈ S, negLogENNReal (L e (k j e)) = ⊤ := by
      rw [ENNReal.sum_eq_top]
      exact ⟨e₀, he₀, by rw [hL0, negLogENNReal_zero]⟩
    have hprod : ∏ e ∈ S, L e (k j e) = 0 :=
      Finset.prod_eq_zero he₀ (by exact hL0)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd htop h, hprod]
  · push Not at hzero
    have hpos : ∀ e ∈ S, 0 < L e (k j e) := fun e he ↦
      lt_of_le_of_ne (L.nonneg e (k j e)) (Ne.symm (hzero e he))
    have hne_top : ∑ e ∈ S, negLogENNReal (L e (k j e)) ≠ ⊤ := by
      rw [ENNReal.sum_ne_top]
      exact fun e he ↦ negLogENNReal_ne_top_of_pos (hpos e he)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_top]
    rw [ENNReal.toReal_sum (fun e he ↦ negLogENNReal_ne_top_of_pos (hpos e he))]
    have hsum :
        -∑ e ∈ S, (negLogENNReal (L e (k j e))).toReal =
          ∑ e ∈ S, Real.log (L e (k j e)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [negLogENNReal_toReal (hpos e he) (L.le_one e (k j e)), neg_neg]
    rw [hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun e he ↦ Real.exp_log (hpos e he)

/-! ### Worked example: flat versus round earth -/

/-- Likelihood landscape on the 5-experience flat-vs-round-earth space `Fin 5`, where
`0, 1, 2` are flat-looking experiences (`f₁, f₂, f₃`) and `3, 4` are round-looking experiences
(`r₁, r₂`), with concepts `0` (none), `1` (`F`), and `2` (`R`). -/
noncomputable def earthLikelihood : LikelihoodLandscape (Fin 5) ℝ where
  toFun e c :=
    if c = 0 then 1 / 2
    else if c = 1 then (if (e : ℕ) < 3 then 1 else 0)
    else if c = 2 then 1
    else 0
  mem_Icc e c := by
    split_ifs <;> constructor <;> norm_num
  at_zero _ := by simp

lemma earthLikelihood_def (e : Fin 5) (c : ℝ) :
    earthLikelihood e c =
      if c = 0 then 1 / 2
      else if c = 1 then (if (e : ℕ) < 3 then 1 else 0)
      else if c = 2 then 1
      else 0 :=
  rfl

/-- Population of four individuals in the flat-vs-round-earth example (`0 ↦ f₁`, `3 ↦ r₁`,
`1 ↦ F`, `2 ↦ R`). -/
noncomputable def earthKnowledge (i : Fin 4) (e : Fin 5) : ℝ :=
  if i = 0 then (if e = 0 then 1 else 0)
  else if i = 1 then (if e = 0 ∨ e = 3 then 1 else 0)
  else if i = 2 then (if e = 0 ∨ e = 3 then 2 else 0)
  else (if e = 0 then 1 else if e = 3 then 2 else 0)

lemma earthKnowledge_def (i : Fin 4) (e : Fin 5) :
    earthKnowledge i e =
      if i = 0 then (if e = 0 then 1 else 0)
      else if i = 1 then (if e = 0 ∨ e = 3 then 1 else 0)
      else if i = 2 then (if e = 0 ∨ e = 3 then 2 else 0)
      else (if e = 0 then 1 else if e = 3 then 2 else 0) :=
  rfl

/-- Parsimony penalty counting the excess number of distinct nonzero concepts beyond a single
concept (`(card {c ≠ 0 | ∃ e, f e = c} - 1)`), matching the worked flat-vs-round-earth table. -/
noncomputable def excessConceptPenalty {ℰ V : Type*} [Fintype ℰ] [Zero V]
    (f : ℰ → V) : ℝ≥0∞ := by
  classical
  exact ((((Finset.univ.image f).erase 0).card - 1 : ℕ) : ℝ≥0∞)

lemma excessConceptPenalty_def {ℰ V : Type*} [Fintype ℰ] [Zero V] [DecidableEq V]
    (f : ℰ → V) :
    excessConceptPenalty f = ((((Finset.univ.image f).erase 0).card - 1 : ℕ) : ℝ≥0∞) := by
  classical
  dsimp [excessConceptPenalty]
  congr 3; ext x; simp

private lemma excessConceptPenalty_earthKnowledge (i : Fin 4) :
    excessConceptPenalty (earthKnowledge i) = if i = 3 then 1 else 0 := by
  classical
  rw [excessConceptPenalty_def]
  fin_cases i
  · have h : ((Finset.univ.image (earthKnowledge 0)).erase 0) = {1} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨hx0, e, he⟩ ↦ by subst he; fin_cases e <;> simp [earthKnowledge_def] at hx0 ⊢,
        fun hx ↦ by subst hx; exact ⟨one_ne_zero, 0, rfl⟩⟩
    simp [h]
  · have h : ((Finset.univ.image (earthKnowledge 1)).erase 0) = {1} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨hx0, e, he⟩ ↦ by subst he; fin_cases e <;> simp [earthKnowledge_def] at hx0 ⊢,
        fun hx ↦ by subst hx; exact ⟨one_ne_zero, 0, rfl⟩⟩
    simp [h]
  · have h : ((Finset.univ.image (earthKnowledge 2)).erase 0) = {2} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨hx0, e, he⟩ ↦ by subst he; fin_cases e <;> simp [earthKnowledge_def] at hx0 ⊢,
        fun hx ↦ by subst hx; exact ⟨two_ne_zero, 0, rfl⟩⟩
    simp [h]
  · have h : ((Finset.univ.image (earthKnowledge 3)).erase 0) = {1, 2} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx0, e, he⟩ ↦ by subst he; fin_cases e <;> simp [earthKnowledge_def] at hx0 ⊢,
        ?_⟩
      rintro (rfl | rfl)
      · exact ⟨one_ne_zero, 0, rfl⟩
      · exact ⟨two_ne_zero, 3, rfl⟩
    dsimp only
    change ((((Finset.univ.image (earthKnowledge 3)).erase 0).card - 1 : ℕ) : ℝ≥0∞) =
      if (3 : Fin 4) = 3 then 1 else 0
    rw [h, Finset.card_pair (by norm_num)]
    simp

private lemma earthKnowledge_support_0 [DecidablePred fun e : Fin 5 ↦ earthKnowledge 0 e ≠ 0] :
    Finset.univ.filter (fun e : Fin 5 ↦ earthKnowledge 0 e ≠ 0) = {0} := by
  ext e; fin_cases e <;> simp [earthKnowledge_def]

private lemma earthKnowledge_support_pos {i : Fin 4} (hi : i ≠ 0)
    [DecidablePred fun e : Fin 5 ↦ earthKnowledge i e ≠ 0] :
    Finset.univ.filter (fun e : Fin 5 ↦ earthKnowledge i e ≠ 0) = {0, 3} := by
  ext e
  fin_cases i
  · exact (hi rfl).elim
  · fin_cases e <;> simp [earthKnowledge_def]
  · fin_cases e <;> simp [earthKnowledge_def]
  · fin_cases e <;> simp [earthKnowledge_def]

/-- Exact raw credibility entries for the 4-individual flat-vs-round-earth worked example under
counting measure and `excessConceptPenalty`. -/
theorem rawCredibility_earthKnowledge_entries :
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 0 0 = 1 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 0 1 = 1 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 0 2 = 1 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 0 3 = 1 / 2 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 1 0 = 1 / 2 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 1 1 = 0 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 1 2 = 1 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 1 3 = 1 / 2 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 2 0 = 1 / 2 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 2 1 = 0 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 2 2 = 1 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 2 3 = 1 / 2 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 3 0 = 1 / 2 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 3 1 = 0 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 3 2 = 1 ∧
    rawCredibility Measure.count excessConceptPenalty earthLikelihood earthKnowledge 3 3 = 1 := by
  classical
  have h12 : ((1 : ℝ≥0∞) + 1)⁻¹.toReal = 1 / 2 := by
    rw [one_add_one_eq_two, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [rawCredibility_eq_prod_of_count]
    try rw [earthKnowledge_support_0, Finset.prod_singleton]
    try rw [earthKnowledge_support_pos (by decide), Finset.prod_pair (by decide : (0 : Fin 5) ≠ 3)]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, excessConceptPenalty_earthKnowledge,
      add_zero, inv_one, ENNReal.toReal_one, h12, earthLikelihood_def, earthKnowledge_def]
    norm_num

end Credibility

/-! ### Social learning matrix -/

section SocialLearningMatrix

/-- Social learning matrix `Λ = (λ_{ij})` formed by row-normalizing the entrywise product
`γ_{ij} c_{ij}` of the structure matrix `Γ` and credibility matrix `C`, defaulting to the
uniform weight `1 / N` on any row with zero total weight. -/
noncomputable def socialLearningMatrix {N : ℕ} (Γ C : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    let s := ∑ l : Fin N, Γ i l * C i l
    if s = 0 then (N : ℝ)⁻¹ else Γ i j * C i j / s

lemma socialLearningMatrix_def {N : ℕ} (Γ C : Matrix (Fin N) (Fin N) ℝ) :
    socialLearningMatrix Γ C =
      Matrix.of fun i j ↦
        let s := ∑ l : Fin N, Γ i l * C i l
        if s = 0 then (N : ℝ)⁻¹ else Γ i j * C i j / s :=
  rfl

@[simp, grind =]
lemma socialLearningMatrix_apply {N : ℕ} (Γ C : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    socialLearningMatrix Γ C i j =
      if ∑ l : Fin N, Γ i l * C i l = 0 then (N : ℝ)⁻¹
      else Γ i j * C i j / ∑ l : Fin N, Γ i l * C i l :=
  rfl

/-- For `N > 0` and entrywise nonnegative matrices `Γ, C`, `socialLearningMatrix Γ C` is
row-stochastic. -/
theorem socialLearningMatrix_mem_rowStochastic {N : ℕ} (hN : 0 < N)
    {Γ C : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : ∀ i j, 0 ≤ Γ i j) (hC : ∀ i j, 0 ≤ C i j) :
    socialLearningMatrix Γ C ∈ Matrix.rowStochastic ℝ (Fin N) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [socialLearningMatrix_apply]
    split_ifs with hs
    · exact inv_nonneg.mpr (Nat.cast_nonneg N)
    · refine div_nonneg (mul_nonneg (hΓ i j) (hC i j)) ?_
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hΓ i l) (hC i l)
  · simp only [socialLearningMatrix_apply]
    by_cases hs : ∑ l : Fin N, Γ i l * C i l = 0
    · simp only [hs, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact mul_inv_cancel₀ hN'
    · simp only [hs, ↓reduceIte, ← Finset.sum_div]
      exact div_self hs

/-- If `Γ` and `C` are entrywise strictly positive, then `socialLearningMatrix Γ C` is entrywise
strictly positive. -/
theorem socialLearningMatrix_pos {N : ℕ} {Γ C : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : ∀ i j, 0 < Γ i j) (hC : ∀ i j, 0 < C i j) (i j : Fin N) :
    0 < socialLearningMatrix Γ C i j := by
  have hs_pos : 0 < ∑ l : Fin N, Γ i l * C i l :=
    Finset.sum_pos (fun l _ ↦ mul_pos (hΓ i l) (hC i l)) ⟨j, Finset.mem_univ j⟩
  rw [socialLearningMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne']
  exact div_pos (mul_pos (hΓ i j) (hC i j)) hs_pos

/-- Explicit positive uniform lower bound on all entries of `socialLearningMatrix Γ C` whenever
`γ_min ≤ Γ i j ≤ γ_max` and `c_min ≤ C i j ≤ c_max` with positive bounds. -/
theorem socialLearningMatrix_ge_of_bounds {N : ℕ} (hN : 0 < N)
    {Γ C : Matrix (Fin N) (Fin N) ℝ} {γ_min γ_max c_min c_max : ℝ}
    (hγ_min : 0 < γ_min) (hc_min : 0 < c_min)
    (hΓ_lo : ∀ i j, γ_min ≤ Γ i j) (hΓ_hi : ∀ i j, Γ i j ≤ γ_max)
    (hC_lo : ∀ i j, c_min ≤ C i j) (hC_hi : ∀ i j, C i j ≤ c_max) (i j : Fin N) :
    γ_min * c_min / (N * (γ_max * c_max)) ≤ socialLearningMatrix Γ C i j := by
  have hγ_pos : ∀ a b, 0 < Γ a b := fun a b ↦ lt_of_lt_of_le hγ_min (hΓ_lo a b)
  have hc_pos : ∀ a b, 0 < C a b := fun a b ↦ lt_of_lt_of_le hc_min (hC_lo a b)
  have hγ_max_pos : 0 < γ_max := lt_of_lt_of_le hγ_min ((hΓ_lo i j).trans (hΓ_hi i j))
  have hc_max_pos : 0 < c_max := lt_of_lt_of_le hc_min ((hC_lo i j).trans (hC_hi i j))
  have hs_pos : 0 < ∑ l : Fin N, Γ i l * C i l :=
    Finset.sum_pos (fun l _ ↦ mul_pos (hγ_pos i l) (hc_pos i l)) ⟨j, Finset.mem_univ j⟩
  have hs_le : ∑ l : Fin N, Γ i l * C i l ≤ (N : ℝ) * (γ_max * c_max) := by
    calc
      ∑ l : Fin N, Γ i l * C i l
        ≤ ∑ _l : Fin N, (γ_max * c_max) :=
          Finset.sum_le_sum fun l _ ↦
            mul_le_mul (hΓ_hi i l) (hC_hi i l) (hc_pos i l).le hγ_max_pos.le
      _ = (N : ℝ) * (γ_max * c_max) := by
          simp [nsmul_eq_mul]
  rw [socialLearningMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos.ne']
  have hnum : γ_min * c_min ≤ Γ i j * C i j :=
    mul_le_mul (hΓ_lo i j) (hC_lo i j) hc_min.le (hγ_pos i j).le
  have hden_pos : 0 < (N : ℝ) * (γ_max * c_max) :=
    mul_pos (Nat.cast_pos.mpr hN) (mul_pos hγ_max_pos hc_max_pos)
  exact (div_le_div_iff₀ hden_pos hs_pos).mpr
    (mul_le_mul hnum hs_le hs_pos.le (mul_nonneg (hγ_pos i j).le (hc_pos i j).le))

end SocialLearningMatrix

/-! ### Sampling, social learning, and individual learning measures -/

section LearningMeasures

variable {ℰ V : Type*}

/-- Unnormalized conditional Gaussian weight on `V` given `e ∈ ℰ` centered at `f e` with
bandwidth `σ_C` (Definition 9, eq. (2.11)). -/
noncomputable def individualLearningCondWeight [Dist V]
    (σ_C : ℝ) (f : ℰ → V) (e : ℰ) (c : V) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(dist c (f e)) ^ 2 / (2 * σ_C ^ 2)))

lemma individualLearningCondWeight_def [Dist V]
    (σ_C : ℝ) (f : ℰ → V) (e : ℰ) (c : V) :
    individualLearningCondWeight σ_C f e c =
      ENNReal.ofReal (Real.exp (-(dist c (f e)) ^ 2 / (2 * σ_C ^ 2))) :=
  rfl

/-- Per-experience conditional normalizing constant `Z_C(e)` for individual learning on `V`
with reference measure `μ_C` (typically `volume.restrict 𝒞` on a bounded concept space `𝒞`). -/
noncomputable def individualLearningCondNorm [Dist V] [MeasurableSpace V]
    (μ_C : Measure V) (σ_C : ℝ) (f : ℰ → V) (e : ℰ) : ℝ≥0∞ :=
  ∫⁻ c, individualLearningCondWeight σ_C f e c ∂μ_C

lemma individualLearningCondNorm_def [Dist V] [MeasurableSpace V]
    (μ_C : Measure V) (σ_C : ℝ) (f : ℰ → V) (e : ℰ) :
    individualLearningCondNorm μ_C σ_C f e =
      ∫⁻ c, individualLearningCondWeight σ_C f e c ∂μ_C :=
  rfl

/-- Normalized conditional probability measure `ρ_I(· | e)` on `V` given `e ∈ ℰ` (Definition 9,
eq. (2.11)). -/
noncomputable def individualLearningCondMeasure [Dist V] [MeasurableSpace V]
    (μ_C : Measure V) (σ_C : ℝ) (f : ℰ → V) (e : ℰ) : Measure V :=
  (individualLearningCondNorm μ_C σ_C f e)⁻¹ •
    μ_C.withDensity (individualLearningCondWeight σ_C f e)

lemma individualLearningCondMeasure_def [Dist V] [MeasurableSpace V]
    (μ_C : Measure V) (σ_C : ℝ) (f : ℰ → V) (e : ℰ) :
    individualLearningCondMeasure μ_C σ_C f e =
      (individualLearningCondNorm μ_C σ_C f e)⁻¹ •
        μ_C.withDensity (individualLearningCondWeight σ_C f e) :=
  rfl

/-- Whenever the per-experience conditional normalizing constant `Z_C(e)` is strictly positive
and finite, `individualLearningCondMeasure μ_C σ_C f e` is a probability measure on `V`. -/
theorem isProbabilityMeasure_individualLearningCondMeasure [Dist V] [MeasurableSpace V]
    (μ_C : Measure V) (σ_C : ℝ) (f : ℰ → V) (e : ℰ)
    (hZ0 : individualLearningCondNorm μ_C σ_C f e ≠ 0)
    (hZtop : individualLearningCondNorm μ_C σ_C f e ≠ ⊤) :
    IsProbabilityMeasure (individualLearningCondMeasure μ_C σ_C f e) := by
  refine ⟨?_⟩
  rw [individualLearningCondMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hZ0 hZtop

variable [MeasurableSpace ℰ]

/-- Unnormalized marginal weight on `ℰ` for individual learning (Definition 9, eq. (2.11)),
integrating the Gaussian kernel with bandwidth `σ_E` over experiences conceptualized by `f`. -/
noncomputable def individualLearningMarginalWeight [Dist ℰ] [Zero V]
    (μ_E : Measure ℰ) (σ_E : ℝ) (f : ℰ → V) (e : ℰ) : ℝ≥0∞ :=
  ∫⁻ e' in {e' | f e' ≠ 0},
    ENNReal.ofReal (Real.exp (-(dist e e') ^ 2 / (2 * σ_E ^ 2))) ∂μ_E

lemma individualLearningMarginalWeight_def [Dist ℰ] [Zero V]
    (μ_E : Measure ℰ) (σ_E : ℝ) (f : ℰ → V) (e : ℰ) :
    individualLearningMarginalWeight μ_E σ_E f e =
      ∫⁻ e' in {e' | f e' ≠ 0},
        ENNReal.ofReal (Real.exp (-(dist e e') ^ 2 / (2 * σ_E ^ 2))) ∂μ_E :=
  rfl

/-- Normalized marginal measure `ρ_{I, ℰ}` on `ℰ` for individual learning (Definition 9,
eq. (2.11)). -/
noncomputable def individualLearningMarginalMeasure [Dist ℰ] [Zero V]
    (μ_E : Measure ℰ) (σ_E : ℝ) (f : ℰ → V) : Measure ℰ :=
  let w := individualLearningMarginalWeight μ_E σ_E f
  (∫⁻ e, w e ∂μ_E)⁻¹ • μ_E.withDensity w

lemma individualLearningMarginalMeasure_def [Dist ℰ] [Zero V]
    (μ_E : Measure ℰ) (σ_E : ℝ) (f : ℰ → V) :
    individualLearningMarginalMeasure μ_E σ_E f =
      (∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E)⁻¹ •
        μ_E.withDensity (individualLearningMarginalWeight μ_E σ_E f) :=
  rfl

/-- Whenever the marginal normalizing constant is strictly positive and finite,
`individualLearningMarginalMeasure` is a probability measure on `ℰ`. -/
theorem isProbabilityMeasure_individualLearningMarginalMeasure [Dist ℰ] [Zero V]
    (μ_E : Measure ℰ) (σ_E : ℝ) (f : ℰ → V)
    (hZ0 : ∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E ≠ 0)
    (hZtop : ∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E ≠ ⊤) :
    IsProbabilityMeasure (individualLearningMarginalMeasure μ_E σ_E f) := by
  refine ⟨?_⟩
  rw [individualLearningMarginalMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hZ0 hZtop

variable [MeasurableSpace V]

/-- Joint individual learning density on `ℰ × V` with respect to `μ_E.prod μ_C`, normalizing
the conditional Gaussian weight by `individualLearningCondNorm μ_C σ_C f z.1` for each `z.1`
so that the `ℰ`-marginal is proportional to `individualLearningMarginalWeight` (Definition 9,
eq. (2.11)). -/
noncomputable def individualLearningDensity [Dist ℰ] [Dist V] [Zero V]
    (μ_E : Measure ℰ) (μ_C : Measure V) (σ_E σ_C : ℝ) (f : ℰ → V) (z : ℰ × V) : ℝ≥0∞ :=
  individualLearningMarginalWeight μ_E σ_E f z.1 *
    ((individualLearningCondNorm μ_C σ_C f z.1)⁻¹ *
      individualLearningCondWeight σ_C f z.1 z.2)

lemma individualLearningDensity_def [Dist ℰ] [Dist V] [Zero V]
    (μ_E : Measure ℰ) (μ_C : Measure V) (σ_E σ_C : ℝ) (f : ℰ → V) (z : ℰ × V) :
    individualLearningDensity μ_E μ_C σ_E σ_C f z =
      individualLearningMarginalWeight μ_E σ_E f z.1 *
        ((individualLearningCondNorm μ_C σ_C f z.1)⁻¹ *
          individualLearningCondWeight σ_C f z.1 z.2) :=
  rfl

/-- Social learning measure `ρ_Λ^i = ∑ j, Λ_{ij} • (ρ_E).map (fun e ↦ (e, k j e))` on `ℰ × V`,
representing drawing an individual `j` according to row `i` of `Λ` and an experience `e ~ ρ_E`
paired with `k j e`. -/
noncomputable def socialLearningMeasure {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ)
    (ρ_E : Measure ℰ) (k : Fin N → ℰ → V) (i : Fin N) : Measure (ℰ × V) :=
  ∑ j : Fin N, ENNReal.ofReal (Λ i j) • ρ_E.map (fun e ↦ (e, k j e))

lemma socialLearningMeasure_def {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ)
    (ρ_E : Measure ℰ) (k : Fin N → ℰ → V) (i : Fin N) :
    socialLearningMeasure Λ ρ_E k i =
      ∑ j : Fin N, ENNReal.ofReal (Λ i j) • ρ_E.map (fun e ↦ (e, k j e)) :=
  rfl

/-- If `Λ` is row-stochastic, `ρ_E` is a probability measure, and every `k j` is measurable,
then `socialLearningMeasure Λ ρ_E k i` is a probability measure on `ℰ × V`. -/
theorem isProbabilityMeasure_socialLearningMeasure {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N)) {ρ_E : Measure ℰ} [IsProbabilityMeasure ρ_E]
    {k : Fin N → ℰ → V} (hk : ∀ j, Measurable (k j)) (i : Fin N) :
    IsProbabilityMeasure (socialLearningMeasure Λ ρ_E k i) := by
  refine ⟨?_⟩
  rw [socialLearningMeasure_def, sum_apply]
  have hterm : ∀ j : Fin N,
      (ENNReal.ofReal (Λ i j) • ρ_E.map (fun e ↦ (e, k j e))) Set.univ =
        ENNReal.ofReal (Λ i j) := by
    intro j
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (show Measurable (fun e ↦ (e, k j e)) from measurable_id.prodMk (hk j))
        MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Matrix.nonneg_of_mem_rowStochastic hΛ),
    Matrix.sum_row_of_mem_rowStochastic hΛ i, ENNReal.ofReal_one]

/-- The first marginal of `socialLearningMeasure Λ ρ_E k i` equals `ρ_E` whenever `Λ` is
row-stochastic and every `k j` is measurable. -/
theorem socialLearningMeasure_map_fst {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N)) {ρ_E : Measure ℰ}
    {k : Fin N → ℰ → V} (hk : ∀ j, Measurable (k j)) (i : Fin N) :
    (socialLearningMeasure Λ ρ_E k i).map Prod.fst = ρ_E := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, socialLearningMeasure_def, sum_apply]
  have hterm : ∀ j : Fin N,
      (ENNReal.ofReal (Λ i j) • ρ_E.map (fun e ↦ (e, k j e))) (Prod.fst ⁻¹' s) =
        ENNReal.ofReal (Λ i j) * ρ_E s := by
    intro j
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (show Measurable (fun e ↦ (e, k j e)) from measurable_id.prodMk (hk j))
        (measurable_fst hs)]
    rfl
  simp_rw [hterm]
  rw [← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Matrix.nonneg_of_mem_rowStochastic hΛ),
    Matrix.sum_row_of_mem_rowStochastic hΛ i, ENNReal.ofReal_one, one_mul]

/-- Lebesgue integral identity against `socialLearningMeasure`. -/
theorem lintegral_socialLearningMeasure {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ)
    (ρ_E : Measure ℰ) {k : Fin N → ℰ → V} (hk : ∀ j, Measurable (k j)) (i : Fin N)
    {φ : ℰ × V → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂(socialLearningMeasure Λ ρ_E k i) =
      ∑ j : Fin N, ENNReal.ofReal (Λ i j) * ∫⁻ e, φ (e, k j e) ∂ρ_E := by
  rw [socialLearningMeasure_def, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map hφ (show Measurable (fun e ↦ (e, k j e)) from measurable_id.prodMk (hk j))]

/-- Bochner integral identity against `socialLearningMeasure` when `Λ` has nonnegative entries. -/
theorem integral_socialLearningMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {i : Fin N} {Λ : Matrix (Fin N) (Fin N) ℝ} (hΛ : ∀ j, 0 ≤ Λ i j)
    (ρ_E : Measure ℰ) {k : Fin N → ℰ → V} (hk : ∀ j, Measurable (k j))
    {φ : ℰ × V → E}
    (hφ : ∀ j, Integrable φ (ρ_E.map (fun e ↦ (e, k j e)))) :
    ∫ z, φ z ∂(socialLearningMeasure Λ ρ_E k i) =
      ∑ j : Fin N, Λ i j • ∫ e, φ (e, k j e) ∂ρ_E := by
  rw [socialLearningMeasure_def,
    integral_finsetSum_measure (fun j _ ↦ (hφ j).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hΛ j),
    integral_map (show AEMeasurable (fun e ↦ (e, k j e)) ρ_E from
      (measurable_id.prodMk (hk j)).aemeasurable) (hφ j).aestronglyMeasurable]

/-- Normalized individual learning measure `ρ_I` on `ℰ × V` (Definition 9, eq. (2.11)) with
`ℰ`-marginal `individualLearningMarginalMeasure` and per-experience conditional probability
kernel `individualLearningCondMeasure`. -/
noncomputable def individualLearningMeasure [Dist ℰ] [Dist V] [Zero V]
    (μ_E : Measure ℰ) (μ_C : Measure V) (σ_E σ_C : ℝ) (f : ℰ → V) : Measure (ℰ × V) :=
  (∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E)⁻¹ •
    (μ_E.prod μ_C).withDensity (individualLearningDensity μ_E μ_C σ_E σ_C f)

lemma individualLearningMeasure_def [Dist ℰ] [Dist V] [Zero V]
    (μ_E : Measure ℰ) (μ_C : Measure V) (σ_E σ_C : ℝ) (f : ℰ → V) :
    individualLearningMeasure μ_E μ_C σ_E σ_C f =
      (∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E)⁻¹ •
        (μ_E.prod μ_C).withDensity (individualLearningDensity μ_E μ_C σ_E σ_C f) :=
  rfl

/-- Disintegration identity for `individualLearningMeasure` (Definition 9): integrating any
measurable function `φ : ℰ × V → ℝ≥0∞` against `individualLearningMeasure` equals integrating
first against the conditional measure `individualLearningCondMeasure μ_C σ_C f e` and then
against the marginal measure `individualLearningMarginalMeasure μ_E σ_E f`. -/
theorem lintegral_individualLearningMeasure [Dist ℰ] [Dist V] [Zero V]
    (μ_E : Measure ℰ) (μ_C : Measure V) [SFinite μ_C] (σ_E σ_C : ℝ) (f : ℰ → V)
    (hwE : AEMeasurable (individualLearningMarginalWeight μ_E σ_E f) μ_E)
    (hwC : Measurable fun z : ℰ × V ↦ individualLearningCondWeight σ_C f z.1 z.2)
    {φ : ℰ × V → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂(individualLearningMeasure μ_E μ_C σ_E σ_C f) =
      ∫⁻ e, (∫⁻ c, φ (e, c) ∂(individualLearningCondMeasure μ_C σ_C f e))
        ∂(individualLearningMarginalMeasure μ_E σ_E f) := by
  have hZC_meas : Measurable (individualLearningCondNorm μ_C σ_C f) :=
    hwC.lintegral_prod_right'
  have hdens : AEMeasurable (individualLearningDensity μ_E μ_C σ_E σ_C f) (μ_E.prod μ_C) :=
    (hwE.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((hZC_meas.inv.comp measurable_fst).mul hwC).aemeasurable
  have hwC_slice : ∀ e, Measurable (individualLearningCondWeight σ_C f e) := fun e ↦ by
    have heq : ((fun z : ℰ × V ↦ individualLearningCondWeight σ_C f z.1 z.2) ∘ Prod.mk e) =
        individualLearningCondWeight σ_C f e := funext fun _ ↦ rfl
    exact heq ▸ hwC.comp (measurable_prodMk_left (x := e))
  have hφ_slice : ∀ e, Measurable (fun c ↦ φ (e, c)) := fun e ↦
    hφ.comp measurable_prodMk_left
  have hcond_eq : ∀ e,
      ∫⁻ c, φ (e, c) ∂(individualLearningCondMeasure μ_C σ_C f e) =
        (individualLearningCondNorm μ_C σ_C f e)⁻¹ *
          ∫⁻ c, individualLearningCondWeight σ_C f e c * φ (e, c) ∂μ_C := fun e ↦ by
    rw [individualLearningCondMeasure_def, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ (hwC_slice e) (hφ_slice e)]
    rfl
  have hinner_meas : Measurable fun e ↦
      ∫⁻ c, individualLearningCondWeight σ_C f e c * φ (e, c) ∂μ_C :=
    (hwC.mul hφ).lintegral_prod_right'
  have hcond_meas : Measurable fun e ↦
      ∫⁻ c, φ (e, c) ∂(individualLearningCondMeasure μ_C σ_C f e) := by
    have heq : (fun e ↦ ∫⁻ c, φ (e, c) ∂(individualLearningCondMeasure μ_C σ_C f e)) =
        fun e ↦ (individualLearningCondNorm μ_C σ_C f e)⁻¹ *
          ∫⁻ c, individualLearningCondWeight σ_C f e c * φ (e, c) ∂μ_C :=
      funext hcond_eq
    rw [heq]
    exact hZC_meas.inv.mul hinner_meas
  calc
    ∫⁻ z, φ z ∂(individualLearningMeasure μ_E μ_C σ_E σ_C f)
      = (∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E)⁻¹ *
          ∫⁻ z, individualLearningDensity μ_E μ_C σ_E σ_C f z * φ z ∂(μ_E.prod μ_C) := by
        rw [individualLearningMeasure_def, lintegral_smul_measure, smul_eq_mul,
          lintegral_withDensity_eq_lintegral_mul₀ hdens hφ.aemeasurable]
        rfl
    _ = (∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E)⁻¹ *
          ∫⁻ e, ∫⁻ c, individualLearningDensity μ_E μ_C σ_E σ_C f (e, c) * φ (e, c)
            ∂μ_C ∂μ_E := by
        rw [lintegral_prod (fun z ↦ individualLearningDensity μ_E μ_C σ_E σ_C f z * φ z)
          (hdens.mul hφ.aemeasurable)]
    _ = (∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E)⁻¹ *
          ∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e *
            ∫⁻ c, φ (e, c) ∂(individualLearningCondMeasure μ_C σ_C f e) ∂μ_E := by
        refine congrArg ((∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E)⁻¹ * ·)
          (lintegral_congr fun e ↦ ?_)
        rw [hcond_eq e]
        have hstep : ∀ c,
            individualLearningDensity μ_E μ_C σ_E σ_C f (e, c) * φ (e, c) =
              individualLearningMarginalWeight μ_E σ_E f e *
                ((individualLearningCondNorm μ_C σ_C f e)⁻¹ *
                  (individualLearningCondWeight σ_C f e c * φ (e, c))) := fun c ↦ by
          rw [individualLearningDensity_def, mul_assoc, mul_assoc]
        simp_rw [hstep]
        have hprod : Measurable fun c ↦ individualLearningCondWeight σ_C f e c * φ (e, c) :=
          (hwC_slice e).mul (hφ_slice e)
        have hprod2 : Measurable fun c ↦
            (individualLearningCondNorm μ_C σ_C f e)⁻¹ *
              (individualLearningCondWeight σ_C f e c * φ (e, c)) :=
          measurable_const.mul hprod
        rw [lintegral_const_mul _ hprod2, lintegral_const_mul _ hprod]
    _ = ∫⁻ e, (∫⁻ c, φ (e, c) ∂(individualLearningCondMeasure μ_C σ_C f e))
          ∂(individualLearningMarginalMeasure μ_E σ_E f) := by
        rw [individualLearningMarginalMeasure_def, lintegral_smul_measure, smul_eq_mul,
          lintegral_withDensity_eq_lintegral_mul₀ hwE hcond_meas.aemeasurable]
        rfl

/-- Under per-experience conditional normalizability, the `ℰ`-marginal of
`individualLearningMeasure` equals `individualLearningMarginalMeasure` (Definition 9,
eq. (2.11)). -/
theorem individualLearningMeasure_map_fst [Dist ℰ] [Dist V] [Zero V]
    (μ_E : Measure ℰ) (μ_C : Measure V) [SFinite μ_C] (σ_E σ_C : ℝ) (f : ℰ → V)
    (hwE : AEMeasurable (individualLearningMarginalWeight μ_E σ_E f) μ_E)
    (hwC : Measurable fun z : ℰ × V ↦ individualLearningCondWeight σ_C f z.1 z.2)
    (hZC0 : ∀ᵐ e ∂μ_E, individualLearningCondNorm μ_C σ_C f e ≠ 0)
    (hZCtop : ∀ᵐ e ∂μ_E, individualLearningCondNorm μ_C σ_C f e ≠ ⊤) :
    (individualLearningMeasure μ_E μ_C σ_E σ_C f).map Prod.fst =
      individualLearningMarginalMeasure μ_E σ_E f := by
  have hmarg_ac : individualLearningMarginalMeasure μ_E σ_E f ≪ μ_E :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have hcond_univ : ∀ᵐ e ∂(individualLearningMarginalMeasure μ_E σ_E f),
      individualLearningCondMeasure μ_C σ_C f e Set.univ = 1 := by
    filter_upwards [hmarg_ac hZC0, hmarg_ac hZCtop] with e h0 htop
    have := isProbabilityMeasure_individualLearningCondMeasure μ_C σ_C f e h0 htop
    exact measure_univ
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    ← lintegral_indicator_one (measurable_fst hs)]
  have hind : ∀ z : ℰ × V,
      (Prod.fst ⁻¹' s).indicator (1 : ℰ × V → ℝ≥0∞) z =
        s.indicator (1 : ℰ → ℝ≥0∞) z.1 := fun ⟨e, _c⟩ ↦ by
    by_cases he : e ∈ s <;> simp [he]
  have hφ : Measurable fun z : ℰ × V ↦ s.indicator (1 : ℰ → ℝ≥0∞) z.1 :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp measurable_fst
  simp_rw [hind]
  rw [lintegral_individualLearningMeasure μ_E μ_C σ_E σ_C f hwE hwC hφ]
  calc
    ∫⁻ e, (∫⁻ _c, s.indicator (1 : ℰ → ℝ≥0∞) e
        ∂(individualLearningCondMeasure μ_C σ_C f e))
        ∂(individualLearningMarginalMeasure μ_E σ_E f)
      = ∫⁻ e, s.indicator (1 : ℰ → ℝ≥0∞) e *
          individualLearningCondMeasure μ_C σ_C f e Set.univ
          ∂(individualLearningMarginalMeasure μ_E σ_E f) := by
        refine lintegral_congr fun e ↦ by rw [lintegral_const]
    _ = ∫⁻ e, s.indicator (1 : ℰ → ℝ≥0∞) e
          ∂(individualLearningMarginalMeasure μ_E σ_E f) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hcond_univ] with e he
        rw [he, mul_one]
    _ = individualLearningMarginalMeasure μ_E σ_E f s := lintegral_indicator_one hs

/-- Whenever the marginal normalizing constant and per-experience conditional normalizing constants
are strictly positive and finite, `individualLearningMeasure` is a probability measure on
`ℰ × V`. -/
theorem isProbabilityMeasure_individualLearningMeasure [Dist ℰ] [Dist V] [Zero V]
    (μ_E : Measure ℰ) (μ_C : Measure V) [SFinite μ_C] (σ_E σ_C : ℝ) (f : ℰ → V)
    (hwE : AEMeasurable (individualLearningMarginalWeight μ_E σ_E f) μ_E)
    (hwC : Measurable fun z : ℰ × V ↦ individualLearningCondWeight σ_C f z.1 z.2)
    (hZE0 : ∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E ≠ 0)
    (hZEtop : ∫⁻ e, individualLearningMarginalWeight μ_E σ_E f e ∂μ_E ≠ ⊤)
    (hZC0 : ∀ᵐ e ∂μ_E, individualLearningCondNorm μ_C σ_C f e ≠ 0)
    (hZCtop : ∀ᵐ e ∂μ_E, individualLearningCondNorm μ_C σ_C f e ≠ ⊤) :
    IsProbabilityMeasure (individualLearningMeasure μ_E μ_C σ_E σ_C f) := by
  refine ⟨?_⟩
  have hmarg := individualLearningMeasure_map_fst μ_E μ_C σ_E σ_C f hwE hwC hZC0 hZCtop
  have hprob := isProbabilityMeasure_individualLearningMarginalMeasure μ_E σ_E f hZE0 hZEtop
  have huniv := congrArg (fun ν : Measure ℰ ↦ ν Set.univ) hmarg
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at huniv
  exact huniv.trans (@measure_univ _ _ _ hprob)

/-- Combined sampling measure `ρ = (1 - τ) ρ_Λ + τ ρ_I` blending social learning `ρ_Λ` and
individual learning `ρ_I` with individual-learning proportion `τ`. -/
noncomputable def samplingMeasure (τ : ℝ) (ρ_Λ ρ_I : Measure (ℰ × V)) : Measure (ℰ × V) :=
  ENNReal.ofReal (1 - τ) • ρ_Λ + ENNReal.ofReal τ • ρ_I

lemma samplingMeasure_def (τ : ℝ) (ρ_Λ ρ_I : Measure (ℰ × V)) :
    samplingMeasure τ ρ_Λ ρ_I = ENNReal.ofReal (1 - τ) • ρ_Λ + ENNReal.ofReal τ • ρ_I :=
  rfl

/-- For `τ ∈ [0, 1]` and probability measures `ρ_Λ`, `ρ_I`, the combined `samplingMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_samplingMeasure {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {ρ_Λ ρ_I : Measure (ℰ × V)} [IsProbabilityMeasure ρ_Λ] [IsProbabilityMeasure ρ_I] :
    IsProbabilityMeasure (samplingMeasure τ ρ_Λ ρ_I) := by
  refine ⟨?_⟩
  rw [samplingMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hτ.2) hτ.1, sub_add_cancel, ENNReal.ofReal_one]

@[simp, grind =] lemma samplingMeasure_zero (ρ_Λ ρ_I : Measure (ℰ × V)) :
    samplingMeasure 0 ρ_Λ ρ_I = ρ_Λ := by simp [samplingMeasure_def]
@[simp, grind =] lemma samplingMeasure_one (ρ_Λ ρ_I : Measure (ℰ × V)) :
    samplingMeasure 1 ρ_Λ ρ_I = ρ_I := by simp [samplingMeasure_def]

end LearningMeasures

/-! ### One-step idealized social learning operator -/

section OneStepIdeal

variable {ℰ V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One-step deterministic idealized social learning operator `(𝒯(k))_i(e) = ∑ j, Λ_{ij} • k j e`
acting on population knowledge profiles. -/
def oneStepIdeal {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℰ → V) :
    Fin N → ℰ → V :=
  fun i e ↦ ∑ j : Fin N, Λ i j • k j e

lemma oneStepIdeal_def {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℰ → V) :
    oneStepIdeal Λ k = fun i e ↦ ∑ j : Fin N, Λ i j • k j e :=
  rfl

@[simp, grind =]
lemma oneStepIdeal_apply {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℰ → V)
    (i : Fin N) (e : ℰ) :
    oneStepIdeal Λ k i e = ∑ j : Fin N, Λ i j • k j e :=
  rfl

/-- Applying `oneStepIdeal` with a row-stochastic matrix preserves every constant consensus profile
in `sharedKnowledgeSet`. -/
theorem oneStepIdeal_const {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N)) (f : ℰ → V) :
    oneStepIdeal Λ (fun _ ↦ f) = fun _ ↦ f := by
  ext i e
  rw [oneStepIdeal_apply, ← Finset.sum_smul, Matrix.sum_row_of_mem_rowStochastic hΛ i, one_smul]

/-- If `Λ` is row-stochastic and `ℱ` is convex, then `oneStepIdeal Λ` maps `ℱ^N` into `ℱ^N`. -/
theorem oneStepIdeal_mem_of_convex {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N)) {ℱ : Set (ℰ → V)} (hℱ : Convex ℝ ℱ)
    {k : Fin N → ℰ → V} (hk : ∀ j, k j ∈ ℱ) (i : Fin N) :
    oneStepIdeal Λ k i ∈ ℱ := by
  have heq : oneStepIdeal Λ k i = ∑ j : Fin N, Λ i j • k j := by
    ext e; simp [oneStepIdeal_apply]
  rw [heq]
  exact hℱ.sum_mem (fun j _ ↦ Matrix.nonneg_of_mem_rowStochastic hΛ)
    (Matrix.sum_row_of_mem_rowStochastic hΛ i) (fun j _ ↦ hk j)

end OneStepIdeal

end Papers.arxiv_1911_05482
