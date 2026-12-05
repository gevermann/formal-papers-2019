module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_1904_12503.MultiplicativeChernoff

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Hyperbolic Random Graphs, Pathwidth, Interval Width, and Dominance

This module defines the hyperbolic plane in polar coordinates, the hyperbolic random graph
model `G(n, α, κ̄)` of Krioukov et al. and Bläsius–Fischbeck–Friedrich–Katzmann
(`arXiv:1904.12503`, Section 2), circular-arc supergraphs `G^S`, pathwidth, interval width,
the dominance reduction rule for `VertexCover`, and recalls the Chernoff bound
(Theorem `thm:chernoff`, `hyperbolic_vertex_cover_arxiv.tex:354-361`).

## Main definitions

* `Papers.arxiv_1904_12503.PolarPoint`: point `(r, φ)` in polar coordinates on the hyperbolic
  plane, equipped with its canonical Borel `MeasurableSpace`.
* `Papers.arxiv_1904_12503.angularDist`, `hypDist`, `hypBall`, `maxAngle`, `domArea`:
  angular distance `Δ_φ`, hyperbolic distance `dist`, hyperbolic disk `B_p(R)`, maximum
  connection angle `θ(r₁, r₂)`, and dominance area `D(u)`.
* `Papers.arxiv_1904_12503.hrgRadius`, `hrgDensity`, `hrgPointMeasure`, `hrgMeasure`,
  `hrgGraph`, `outerBandGraph`, `degLeSubgraph`, `circularArcSupergraph`,
  `outerBandSupergraph`, `intersectingArcsArea`, `HoldsWhp`: the hyperbolic random graph model
  and its induced subgraphs and circular-arc supergraphs.
* `Papers.arxiv_1904_12503.IsPathDecomposition`, `HasPathwidthLe`, `pathwidth`,
  `IsIntervalGraph`, `intervalWidth`: path decompositions, pathwidth, and interval width.
* `Papers.arxiv_1904_12503.Dominates`, `StrictlyDominates`, `IsDominant`,
  `orderedDominantSet`: the dominance reduction rule for minimum vertex cover.

## Main results

* `Papers.arxiv_1904_12503.chernoff_bound`: formalization of Theorem `thm:chernoff`
  (`hyperbolic_vertex_cover_arxiv.tex:354-361`).
-/

public section

namespace Papers.arxiv_1904_12503

open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped MeasureTheory ProbabilityTheory ENNReal

/-! ### Polar Coordinates and Hyperbolic Geometry -/

/-- A point in the two-dimensional hyperbolic plane in polar coordinates `(r, φ)`. -/
@[ext]
structure PolarPoint where
  /-- Radial coordinate (hyperbolic distance from the origin `O`). -/
  r : ℝ
  /-- Angular coordinate `φ` (interpreted modulo `2π`). -/
  φ : ℝ

/-- Equivalence between `PolarPoint` and `ℝ × ℝ`. -/
@[expose]
def polarEquivProd : PolarPoint ≃ ℝ × ℝ where
  toFun p := (p.r, p.φ)
  invFun x := ⟨x.1, x.2⟩
  left_inv p := by cases p; rfl
  right_inv x := by cases x; rfl

instance instMeasurableSpacePolarPoint : MeasurableSpace PolarPoint :=
  MeasurableSpace.comap polarEquivProd inferInstance

/-- Measurable equivalence between `PolarPoint` and `ℝ × ℝ`. -/
@[expose]
def polarMeasurableEquiv : PolarPoint ≃ᵐ ℝ × ℝ where
  toEquiv := polarEquivProd
  measurable_toFun := comap_measurable polarEquivProd
  measurable_invFun := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    have heq : polarEquivProd.symm ⁻¹' (polarEquivProd ⁻¹' t) = t := by
      ext ⟨a, b⟩; rfl
    rw [heq]
    exact ht

@[simp]
lemma polarEquivProd_fst (p : PolarPoint) : (polarEquivProd p).1 = p.r := rfl

@[simp]
lemma polarEquivProd_snd (p : PolarPoint) : (polarEquivProd p).2 = p.φ := rfl

@[simp]
lemma polarEquivProd_symm_r (x : ℝ × ℝ) : (polarEquivProd.symm x).r = x.1 := rfl

@[simp]
lemma polarEquivProd_symm_φ (x : ℝ × ℝ) : (polarEquivProd.symm x).φ = x.2 := rfl

@[simp]
lemma polarMeasurableEquiv_fst (p : PolarPoint) : (polarMeasurableEquiv p).1 = p.r := rfl

@[simp]
lemma polarMeasurableEquiv_snd (p : PolarPoint) : (polarMeasurableEquiv p).2 = p.φ := rfl

@[simp]
lemma polarMeasurableEquiv_symm_r (x : ℝ × ℝ) : (polarMeasurableEquiv.symm x).r = x.1 := rfl

@[simp]
lemma polarMeasurableEquiv_symm_φ (x : ℝ × ℝ) : (polarMeasurableEquiv.symm x).φ = x.2 := rfl

@[fun_prop]
lemma measurable_polarPoint_r : Measurable PolarPoint.r :=
  measurable_fst.comp polarMeasurableEquiv.measurable

@[fun_prop]
lemma measurable_polarPoint_φ : Measurable PolarPoint.φ :=
  measurable_snd.comp polarMeasurableEquiv.measurable

@[fun_prop]
lemma measurable_polarPoint_mk {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => (⟨f a, g a⟩ : PolarPoint) :=
  polarMeasurableEquiv.symm.measurable.comp (hf.prodMk hg)

/-- The designated origin `O` of the hyperbolic plane (`r = 0`, `φ = 0`). -/
@[expose]
def origin : PolarPoint := ⟨0, 0⟩

/-- Angular distance `Δ_φ(φ₁, φ₂) ∈ [0, π]` modulo `2π`, defined as `arccos (cos (φ₁ - φ₂))`,
which equals `π - |π - |φ₁ - φ₂||` for `φ₁, φ₂ ∈ [0, 2π]`. -/
@[expose]
noncomputable def angularDist (φ₁ φ₂ : ℝ) : ℝ :=
  Real.arccos (Real.cos (φ₁ - φ₂))

lemma angularDist_eq_arccos_cos (φ₁ φ₂ : ℝ) :
    angularDist φ₁ φ₂ = Real.arccos (Real.cos (φ₁ - φ₂)) := rfl

lemma continuous_angularDist : Continuous (fun p : ℝ × ℝ => angularDist p.1 p.2) := by
  unfold angularDist
  fun_prop

lemma measurable_angularDist {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => angularDist (f a) (g a) :=
  Real.continuous_arccos.measurable.comp (Real.continuous_cos.measurable.comp (hf.sub hg))

lemma angularDist_nonneg (φ₁ φ₂ : ℝ) : 0 ≤ angularDist φ₁ φ₂ :=
  Real.arccos_nonneg _

lemma angularDist_le_pi (φ₁ φ₂ : ℝ) : angularDist φ₁ φ₂ ≤ Real.pi :=
  Real.arccos_le_pi _

lemma angularDist_comm (φ₁ φ₂ : ℝ) : angularDist φ₁ φ₂ = angularDist φ₂ φ₁ := by
  simp only [angularDist, ← Real.cos_neg (φ₁ - φ₂), neg_sub]

lemma angularDist_self (φ : ℝ) : angularDist φ φ = 0 := by
  simp [angularDist]

lemma cos_angularDist (φ₁ φ₂ : ℝ) :
    Real.cos (angularDist φ₁ φ₂) = Real.cos (φ₁ - φ₂) :=
  Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)

lemma angularDist_eq_abs_angle_toReal (φ₁ φ₂ : ℝ) :
    angularDist φ₁ φ₂ = |((φ₁ - φ₂ : ℝ) : Real.Angle).toReal| := by
  rw [angularDist]
  have hcos : Real.cos (φ₁ - φ₂) = Real.cos |((φ₁ - φ₂ : ℝ) : Real.Angle).toReal| := by
    rw [Real.cos_abs, Real.Angle.cos_toReal, Real.Angle.cos_coe]
  rw [hcos, Real.arccos_cos (abs_nonneg _) (Real.Angle.abs_toReal_le_pi _)]

lemma angularDist_eq_self_of_mem_Icc {φ : ℝ} (h0 : 0 ≤ φ) (hpi : φ ≤ Real.pi) :
    angularDist 0 φ = φ := by
  rw [angularDist, zero_sub, Real.cos_neg, Real.arccos_cos h0 hpi]

lemma angularDist_triangle (φ₁ φ₂ φ₃ : ℝ) :
    angularDist φ₁ φ₃ ≤ angularDist φ₁ φ₂ + angularDist φ₂ φ₃ := by
  rw [angularDist_eq_abs_angle_toReal, angularDist_eq_abs_angle_toReal,
    angularDist_eq_abs_angle_toReal]
  set a : Real.Angle := ((φ₁ - φ₂ : ℝ) : Real.Angle)
  set b : Real.Angle := ((φ₂ - φ₃ : ℝ) : Real.Angle)
  have hab : ((φ₁ - φ₃ : ℝ) : Real.Angle) = a + b := by
    simp only [a, b, ← Real.Angle.coe_add]
    congr 1; ring
  rw [hab]
  by_cases hsum : |a.toReal + b.toReal| ≤ Real.pi
  · have h1 : (a + b).toReal = a.toReal + b.toReal ∨
        |(a + b).toReal| ≤ Real.pi := Or.inr (Real.Angle.abs_toReal_le_pi _)
    have hmem : a.toReal + b.toReal ∈ Set.Icc (-Real.pi) Real.pi := abs_le.mp hsum
    by_cases hneg : a.toReal + b.toReal = -Real.pi
    · have hcoe : a + b = (Real.pi : Real.Angle) := by
        rw [← Real.Angle.coe_toReal a, ← Real.Angle.coe_toReal b, ← Real.Angle.coe_add, hneg]
        simp
      rw [hcoe, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]
      have : |a.toReal + b.toReal| = Real.pi := by rw [hneg, abs_neg, abs_of_pos Real.pi_pos]
      linarith [abs_add_le a.toReal b.toReal]
    · have hgt : -Real.pi < a.toReal + b.toReal := lt_of_le_of_ne hmem.1 (Ne.symm hneg)
      have heq : (a + b).toReal = a.toReal + b.toReal := by
        conv_lhs => rw [← Real.Angle.coe_toReal a, ← Real.Angle.coe_toReal b, ← Real.Angle.coe_add]
        exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hgt, hmem.2⟩
      rw [heq]
      exact abs_add_le a.toReal b.toReal
  · push Not at hsum
    exact (Real.Angle.abs_toReal_le_pi _).trans (hsum.le.trans (abs_add_le a.toReal b.toReal))

lemma angularDist_eq_paper {φ₁ φ₂ : ℝ}
    (h₁ : φ₁ ∈ Set.Icc 0 (2 * Real.pi)) (h₂ : φ₂ ∈ Set.Icc 0 (2 * Real.pi)) :
    angularDist φ₁ φ₂ = Real.pi - abs (Real.pi - |φ₁ - φ₂|) := by
  have habs_nonneg : 0 ≤ |φ₁ - φ₂| := abs_nonneg _
  have habs_le : |φ₁ - φ₂| ≤ 2 * Real.pi := by
    rw [abs_le]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rw [angularDist, ← Real.cos_abs (φ₁ - φ₂)]
  by_cases h : |φ₁ - φ₂| ≤ Real.pi
  · rw [Real.arccos_cos habs_nonneg h, abs_of_nonneg (show 0 ≤ Real.pi - |φ₁ - φ₂| by linarith)]
    ring
  · push Not at h
    have hcos : Real.cos |φ₁ - φ₂| = Real.cos (2 * Real.pi - |φ₁ - φ₂|) := by
      rw [Real.cos_two_pi_sub]
    rw [hcos, Real.arccos_cos (by linarith) (by linarith),
      abs_of_neg (show Real.pi - |φ₁ - φ₂| < 0 by linarith)]
    ring

/-- Hyperbolic distance `dist(p, q)` between two polar points `p` and `q` in the hyperbolic
plane (Section 2). -/
@[expose]
noncomputable def hypDist (p q : PolarPoint) : ℝ :=
  Real.arcosh (Real.cosh p.r * Real.cosh q.r -
    Real.sinh p.r * Real.sinh q.r * Real.cos (angularDist p.φ q.φ))

lemma hypDist_eq_arcosh (p q : PolarPoint) :
    hypDist p q = Real.arcosh (Real.cosh p.r * Real.cosh q.r -
      Real.sinh p.r * Real.sinh q.r * Real.cos (angularDist p.φ q.φ)) := rfl

lemma hypDist_comm (p q : PolarPoint) : hypDist p q = hypDist q p := by
  simp only [hypDist, angularDist_comm p.φ q.φ, mul_comm (Real.cosh p.r),
    mul_comm (Real.sinh p.r)]

@[simp]
lemma hypDist_self (p : PolarPoint) : hypDist p p = 0 := by
  have h1 : Real.cosh p.r ^ 2 - Real.sinh p.r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq p.r
  simp [hypDist, angularDist_self, ← sq, h1, Real.arcosh]

/-- Hyperbolic disk `B_p(R)` of radius `R` centered at `p`. -/
@[expose]
def hypBall (p : PolarPoint) (R : ℝ) : Set PolarPoint :=
  {q | hypDist p q ≤ R}

@[simp]
lemma mem_hypBall_iff {p q : PolarPoint} {R : ℝ} : q ∈ hypBall p R ↔ hypDist p q ≤ R := Iff.rfl

/-- Predicate stating that `p` lies in the disk `B_O(R)` with canonical polar coordinates
`0 ≤ p.r ≤ R` and `0 ≤ p.φ ≤ 2π`. -/
@[expose]
def InDisk (R : ℝ) (p : PolarPoint) : Prop :=
  0 ≤ p.r ∧ p.r ≤ R ∧ 0 ≤ p.φ ∧ p.φ ≤ 2 * Real.pi

lemma inDisk_iff {R : ℝ} {p : PolarPoint} :
    InDisk R p ↔ 0 ≤ p.r ∧ p.r ≤ R ∧ 0 ≤ p.φ ∧ p.φ ≤ 2 * Real.pi := Iff.rfl

/-- Maximum angular distance `θ(r₁, r₂)` between two vertices of radii `r₁, r₂ ∈ [0, R]` such
that their hyperbolic distance is at most `R` (`eq:maximum-angular-distance`). Returns `π` when
`r₁ + r₂ ≤ R` (in which case every angle yields hyperbolic distance at most `R`). -/
@[expose]
noncomputable def maxAngle (R r₁ r₂ : ℝ) : ℝ :=
  if r₁ + r₂ ≤ R then Real.pi
  else Real.arccos ((Real.cosh r₁ * Real.cosh r₂ - Real.cosh R) /
    (Real.sinh r₁ * Real.sinh r₂))

lemma maxAngle_eq_ite (R r₁ r₂ : ℝ) :
    maxAngle R r₁ r₂ =
      if r₁ + r₂ ≤ R then Real.pi
      else Real.arccos ((Real.cosh r₁ * Real.cosh r₂ - Real.cosh R) /
        (Real.sinh r₁ * Real.sinh r₂)) := rfl

lemma maxAngle_of_add_le {R r₁ r₂ : ℝ} (h : r₁ + r₂ ≤ R) :
    maxAngle R r₁ r₂ = Real.pi := ite_eq_left h

lemma maxAngle_of_lt_add {R r₁ r₂ : ℝ} (h : R < r₁ + r₂) :
    maxAngle R r₁ r₂ = Real.arccos ((Real.cosh r₁ * Real.cosh r₂ - Real.cosh R) /
      (Real.sinh r₁ * Real.sinh r₂)) := ite_eq_right (not_le.mpr h)

/-- The dominance area `D(u) = {p ∈ B_O(R) | B_p(R) ∩ B_O(R) ⊆ B_u(R) ∩ B_O(R)}`
(Section 3.1). -/
@[expose]
def domArea (R : ℝ) (u : PolarPoint) : Set PolarPoint :=
  {p | InDisk R p ∧ ∀ q, InDisk R q → hypDist p q ≤ R → hypDist u q ≤ R}

lemma mem_domArea_iff_forall {R : ℝ} {u p : PolarPoint} :
    p ∈ domArea R u ↔ InDisk R p ∧ ∀ q, InDisk R q → hypDist p q ≤ R → hypDist u q ≤ R := Iff.rfl

/-! ### Hyperbolic Random Graph Model -/

/-- Disk radius / connection threshold `R = 2 * log (8 * n / (π * κ̄))` of an `n`-vertex
hyperbolic random graph with average degree parameter `κ̄`. -/
@[expose]
noncomputable def hrgRadius (kbar : ℝ) (n : ℕ) : ℝ :=
  2 * Real.log (8 * (n : ℝ) / (Real.pi * kbar))

lemma hrgRadius_eq_two_mul_log (kbar : ℝ) (n : ℕ) :
    hrgRadius kbar n = 2 * Real.log (8 * (n : ℝ) / (Real.pi * kbar)) := rfl

/-- Radial probability density `α * sinh(α * r) / (cosh(α * R) - 1)` on `[0, R]`. -/
@[expose]
noncomputable def hrgRadialDensity (R α r : ℝ) : ℝ :=
  α * Real.sinh (α * r) / (Real.cosh (α * R) - 1)

lemma hrgRadialDensity_eq_div (R α r : ℝ) :
    hrgRadialDensity R α r = α * Real.sinh (α * r) / (Real.cosh (α * R) - 1) := rfl

@[fun_prop]
lemma continuous_hrgRadialDensity (R α : ℝ) : Continuous (hrgRadialDensity R α) := by
  unfold hrgRadialDensity; fun_prop

/-- Joint probability density `f(r) = (1 / (2π)) * α * sinh(α * r) / (cosh(α * R) - 1)`
(`eq:probability-density-function`). -/
@[expose]
noncomputable def hrgDensity (R α r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * hrgRadialDensity R α r

lemma hrgDensity_eq_mul (R α r : ℝ) :
    hrgDensity R α r = (1 / (2 * Real.pi)) * hrgRadialDensity R α r := rfl

lemma hrgDensity_eq_div (R α r : ℝ) :
    hrgDensity R α r =
      (1 / (2 * Real.pi)) * (α * Real.sinh (α * r) / (Real.cosh (α * R) - 1)) := rfl

@[fun_prop]
lemma continuous_hrgDensity (R α : ℝ) : Continuous (hrgDensity R α) := by
  unfold hrgDensity hrgRadialDensity; fun_prop

/-- Radial probability measure on `ℝ` supported on `[0, R]` with density `hrgRadialDensity`. -/
@[expose]
noncomputable def hrgRadialMeasure (R α : ℝ) : Measure ℝ :=
  volume.withDensity fun r => ENNReal.ofReal (Set.indicator (Set.Icc 0 R) (hrgRadialDensity R α) r)

lemma hrgRadialMeasure_eq_withDensity (R α : ℝ) :
    hrgRadialMeasure R α = volume.withDensity fun r =>
      ENNReal.ofReal (Set.indicator (Set.Icc 0 R) (hrgRadialDensity R α) r) := rfl

/-- Uniform angular probability measure on `[0, 2π]`. -/
@[expose]
noncomputable def hrgAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal (1 / (2 * Real.pi))) • volume.restrict (Set.Icc 0 (2 * Real.pi))

lemma hrgAngleMeasure_eq_smul :
    hrgAngleMeasure =
      (ENNReal.ofReal (1 / (2 * Real.pi))) • volume.restrict (Set.Icc 0 (2 * Real.pi)) := rfl

/-- Single-vertex probability measure `μ` on `PolarPoint` for a hyperbolic random graph with
radius `R` and radial exponent `α`. -/
@[expose]
noncomputable def hrgPointMeasure (R α : ℝ) : Measure PolarPoint :=
  ((hrgRadialMeasure R α).prod hrgAngleMeasure).map polarMeasurableEquiv.symm

lemma hrgPointMeasure_eq_map (R α : ℝ) :
    hrgPointMeasure R α =
      ((hrgRadialMeasure R α).prod hrgAngleMeasure).map polarMeasurableEquiv.symm := rfl

/-- Joint product probability measure on `Fin n → PolarPoint` for an `n`-vertex hyperbolic
random graph with parameters `κ̄` and `α`. -/
@[expose]
noncomputable def hrgMeasure (kbar α : ℝ) (n : ℕ) : Measure (Fin n → PolarPoint) :=
  Measure.pi fun _ : Fin n => hrgPointMeasure (hrgRadius kbar n) α

lemma hrgMeasure_eq_pi (kbar α : ℝ) (n : ℕ) :
    hrgMeasure kbar α n = Measure.pi fun _ : Fin n => hrgPointMeasure (hrgRadius kbar n) α := rfl

/-- A property of `n`-vertex hyperbolic random graphs holds *with high probability* (`whp.`)
if it fails with probability `O(n⁻¹)` (Section 2). -/
@[expose]
def HoldsWhp (kbar α : ℝ) (P : ∀ n : ℕ, (Fin n → PolarPoint) → Prop) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    (hrgMeasure kbar α n).real {ω | ¬ P n ω} ≤ C / (n : ℝ)

lemma isProbabilityMeasure_hrgAngleMeasure : IsProbabilityMeasure hrgAngleMeasure := by
  constructor
  rw [hrgAngleMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hpi, ENNReal.ofReal_one]

lemma isProbabilityMeasure_hrgRadialMeasure {R α : ℝ} (hR : 0 < R) (hα : 0 < α) :
    IsProbabilityMeasure (hrgRadialMeasure R α) := by
  constructor
  rw [hrgRadialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hden : 0 < Real.cosh (α * R) - 1 := by
    have hαR : α * R ≠ 0 := (mul_pos hα hR).ne'
    linarith [Real.one_lt_cosh.mpr hαR]
  have hnonneg : ∀ r ∈ Set.Icc (0 : ℝ) R, 0 ≤ hrgRadialDensity R α r := by
    intro r hr
    unfold hrgRadialDensity
    exact div_nonneg (mul_nonneg hα.le (Real.sinh_nonneg_iff.mpr (mul_nonneg hα.le hr.1)))
      hden.le
  have hcont : Continuous (hrgRadialDensity R α) := by
    unfold hrgRadialDensity; fun_prop
  have hint_eq : ∫ r in Set.Icc 0 R, hrgRadialDensity R α r = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le]
    have hderiv : ∀ x ∈ Set.uIcc 0 R,
        HasDerivAt (fun t : ℝ => (Real.cosh (α * t) - 1) / (Real.cosh (α * R) - 1))
          (hrgRadialDensity R α x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => Real.cosh (α * t)) (α * Real.sinh (α * x)) x := by
        convert (Real.hasDerivAt_cosh (α * x)).comp x ((hasDerivAt_id x).const_mul α) using 1
        · rfl
        · ring
      have hd2 : HasDerivAt (fun t : ℝ => Real.cosh (α * t) - 1) (α * Real.sinh (α * x)) x :=
        hd1.sub_const (1 : ℝ)
      simpa [hrgRadialDensity] using hd2.div_const (Real.cosh (α * R) - 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)]
    simp [mul_zero, Real.cosh_zero, sub_self, zero_div, div_self hden.ne']
  have hcomp : (fun r => ENNReal.ofReal (Set.indicator (Set.Icc 0 R) (hrgRadialDensity R α) r)) =
      Set.indicator (Set.Icc 0 R) (fun r => ENNReal.ofReal (hrgRadialDensity R α r)) := by
    ext r; by_cases h : r ∈ Set.Icc 0 R <;> simp [h]
  rw [hcomp, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc hnonneg),
    hint_eq, ENNReal.ofReal_one]

lemma isProbabilityMeasure_hrgPointMeasure {R α : ℝ} (hR : 0 < R) (hα : 0 < α) :
    IsProbabilityMeasure (hrgPointMeasure R α) := by
  have := isProbabilityMeasure_hrgRadialMeasure hR hα
  have := isProbabilityMeasure_hrgAngleMeasure
  exact ⟨by
    rw [hrgPointMeasure, Measure.map_apply polarMeasurableEquiv.symm.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

lemma isProbabilityMeasure_hrgMeasure {kbar α : ℝ} {n : ℕ}
    (hR : 0 < hrgRadius kbar n) (hα : 0 < α) :
    IsProbabilityMeasure (hrgMeasure kbar α n) := by
  have := isProbabilityMeasure_hrgPointMeasure hR hα
  unfold hrgMeasure
  infer_instance

/-- The hyperbolic random graph `G` determined by vertex coordinates `coords : Fin n → PolarPoint`
and connection threshold `R`. -/
@[expose]
def hrgGraph (R : ℝ) {n : ℕ} (coords : Fin n → PolarPoint) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ hypDist (coords u) (coords v) ≤ R
  symm := ⟨fun u v ⟨hne, hdist⟩ => ⟨hne.symm, by
    have hcomm : hypDist (coords v) (coords u) = hypDist (coords u) (coords v) := by
      unfold hypDist
      rw [mul_comm (Real.cosh _), mul_comm (Real.sinh _), angularDist_comm]
    rwa [hcomm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance instDecidableRelHrgGraphAdj (R : ℝ) {n : ℕ}
    (coords : Fin n → PolarPoint) : DecidableRel (hrgGraph R coords).Adj :=
  Classical.decRel _

noncomputable instance instDecidablePredInDisk (R : ℝ) : DecidablePred (InDisk R) :=
  Classical.decPred _

lemma hrgGraph_adj {R : ℝ} {n : ℕ} {coords : Fin n → PolarPoint} {u v : Fin n} :
    (hrgGraph R coords).Adj u v ↔ u ≠ v ∧ hypDist (coords u) (coords v) ≤ R := Iff.rfl

/-- Induced subgraph `G_r` on vertices of radius at least `r` (Section 3.2). -/
@[expose]
def outerBandGraph (R r : ℝ) {n : ℕ} (coords : Fin n → PolarPoint) :
    SimpleGraph {v : Fin n // r ≤ (coords v).r} :=
  (hrgGraph R coords).induce {v : Fin n | r ≤ (coords v).r}

/-- Induced subgraph `G_{≤ d}` on vertices of degree at most `d` (Section 2). -/
@[expose]
def degLeSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) :
    SimpleGraph {v : V // (G.degree v : ℝ) ≤ d} :=
  G.induce {v : V | (G.degree v : ℝ) ≤ d}

/-- Angular interval `I_v = {ψ | Δ_φ(ψ, φ(v)) ≤ θ(r(v), r(v))}` associated to vertex `v`
(Section 3.2). -/
@[expose]
def vertexArc (R : ℝ) (p : PolarPoint) : Set ℝ :=
  {ψ | angularDist ψ p.φ ≤ maxAngle R p.r p.r}

@[simp]
lemma mem_vertexArc_iff {R : ℝ} {p : PolarPoint} {ψ : ℝ} :
    ψ ∈ vertexArc R p ↔ angularDist ψ p.φ ≤ maxAngle R p.r p.r := Iff.rfl

/-- Circular-arc supergraph `G^S` of a hyperbolic random graph (Section 3.2): two distinct
vertices `u` and `v` are adjacent iff their circular arcs `I_u` and `I_v` intersect. -/
@[expose]
def circularArcSupergraph (R : ℝ) {n : ℕ} (coords : Fin n → PolarPoint) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (vertexArc R (coords u) ∩ vertexArc R (coords v)).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, Set.inter_comm _ _ ▸ h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma circularArcSupergraph_adj {R : ℝ} {n : ℕ} {coords : Fin n → PolarPoint} {u v : Fin n} :
    (circularArcSupergraph R coords).Adj u v ↔
      u ≠ v ∧ (vertexArc R (coords u) ∩ vertexArc R (coords v)).Nonempty := Iff.rfl

/-- Induced circular-arc supergraph `G_r^S` on vertices of radius at least `r`. -/
@[expose]
def outerBandSupergraph (R r : ℝ) {n : ℕ} (coords : Fin n → PolarPoint) :
    SimpleGraph {v : Fin n // r ≤ (coords v).r} :=
  (circularArcSupergraph R coords).induce {v : Fin n | r ≤ (coords v).r}

lemma outerBandSupergraph_adj {R r : ℝ} {n : ℕ} {coords : Fin n → PolarPoint}
    {u v : {w : Fin n // r ≤ (coords w).r}} :
    (outerBandSupergraph R r coords).Adj u v ↔ (circularArcSupergraph R coords).Adj u.1 v.1 :=
  Iff.rfl

/-- Area `A_r` of points in `B_O(R)` with radius at least `r` whose arc `I_v` covers angle `0`
(Section 3.2). -/
@[expose]
def intersectingArcsArea (R r : ℝ) : Set PolarPoint :=
  {p | InDisk R p ∧ r ≤ p.r ∧ (0 : ℝ) ∈ vertexArc R p}

/-! ### Pathwidth and Interval Width -/

/-- A sequence of bags `X : Fin m → Set V` is a *path decomposition* of `G` (Section 2). -/
@[expose]
def IsPathDecomposition {V : Type*} (G : SimpleGraph V) {m : ℕ} (X : Fin m → Set V) : Prop :=
  1 ≤ m ∧ (⋃ i, X i) = Set.univ ∧
    (∀ ⦃u v : V⦄, G.Adj u v → ∃ i : Fin m, u ∈ X i ∧ v ∈ X i) ∧
    (∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → X i ∩ X l ⊆ X j)

/-- A path decomposition of width at most `k` (maximum bag cardinality at most `k + 1`). -/
@[expose]
def IsPathDecompositionOfWidthLe {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (X : Fin m → Set V) (k : ℕ) : Prop :=
  IsPathDecomposition G X ∧ ∀ i : Fin m, (X i).Finite ∧ (X i).ncard ≤ k + 1

/-- `G` has pathwidth at most `k`. -/
@[expose]
def HasPathwidthLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (X : Fin m → Set V), IsPathDecompositionOfWidthLe G X k

/-- Pathwidth `pw(G)` of a simple graph `G` (Section 2; takes value `0` if no finite-width path
decomposition exists). -/
@[expose]
noncomputable def pathwidth {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasPathwidthLe G k}

lemma pathwidth_eq_sInf {V : Type*} (G : SimpleGraph V) :
    pathwidth G = sInf {k : ℕ | HasPathwidthLe G k} := rfl

/-- `H` is an *interval graph* represented by closed real intervals `a v ≤ b v` whose pairwise
intersections define adjacency. -/
@[expose]
def IsIntervalGraph {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ a b : V → ℝ, (∀ v, a v ≤ b v) ∧
    ∀ u v, H.Adj u v ↔ u ≠ v ∧ max (a u) (a v) ≤ min (b u) (b v)

/-- `G` has interval width at most `k` if it is a spanning subgraph of an interval graph `H`
whose maximum clique size is at most `k` (Section 2). -/
@[expose]
def HasIntervalWidthLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ IsIntervalGraph H ∧
    ∀ K : Finset V, H.IsClique (K : Set V) → K.card ≤ k

/-- Interval width `iw(G)` of a simple graph `G` (Section 2): the minimum over all
interval supergraphs `H` of the maximum clique size of `H` (`0` if none exists). -/
@[expose]
noncomputable def intervalWidth {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasIntervalWidthLe G k}

/-! ### Dominance Reduction Rule for Vertex Cover -/

/-- Vertex `u` *dominates* vertex `v` in `G` if `v ∈ N(u)` and `N(v) \ {u} ⊆ N(u)`
(Section 3). -/
@[expose]
def Dominates {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w : V, G.Adj v w → w ≠ u → G.Adj u w

lemma dominates_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    Dominates G u v ↔ G.Adj u v ∧ ∀ w : V, G.Adj v w → w ≠ u → G.Adj u w := Iff.rfl

/-- Vertex `u` *strictly dominates* vertex `v` in `G` if `u` dominates `v` and `v` does not
dominate `u` (equivalently `deg(v) < deg(u)` on finite graphs). -/
@[expose]
def StrictlyDominates {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  Dominates G u v ∧ ¬ Dominates G v u

/-- Vertex `u` is *dominant* in `G` if it dominates at least one vertex. -/
@[expose]
def IsDominant {V : Type*} (G : SimpleGraph V) (u : V) : Prop :=
  ∃ v : V, Dominates G u v

/-- Degree-ordered dominance set `S_dom(G)`: vertices `u` dominating some neighbor `v` of
strictly smaller degree, or of equal degree with smaller index (breaking twin ties cleanly). -/
@[expose]
def orderedDominantSet {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun u =>
    ∃ v : V, G.Adj u v ∧ (∀ w : V, G.Adj v w → w ≠ u → G.Adj u w) ∧
      (G.degree v < G.degree u ∨ (G.degree v = G.degree u ∧ u < v))

lemma mem_orderedDominantSet_iff {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} :
    u ∈ orderedDominantSet G ↔
      ∃ v : V, G.Adj u v ∧ (∀ w : V, G.Adj v w → w ≠ u → G.Adj u w) ∧
        (G.degree v < G.degree u ∨ (G.degree v = G.degree u ∧ u < v)) := by
  simp [orderedDominantSet]

/-! ### Theorem 1 (Chernoff Bound, `thm:chernoff`) -/

/-- **Theorem 1 (Chernoff Bound, `thm:chernoff`, `hyperbolic_vertex_cover_arxiv.tex:354-361`)**:
for independent `{0, 1}`-valued random variables `X_1, …, X_n` with `∑ X_i` having expectation
bounded by `f(n) = Ω(log n)`, for every constant `c` there exists `c'` such that
`∑ X_i ≤ c' * f(n)` holds with probability `1 - O(n ^ (-c))`. -/
theorem chernoff_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hmeas : ∀ n i, AEMeasurable (X n i) (P n))
    (h01 : ∀ n i, ∀ᵐ ω ∂(P n), X n i ω = 0 ∨ X n i ω = 1)
    (f : ℕ → ℝ) (hf_log : ∃ κ > 0, ∀ᶠ n : ℕ in atTop, κ * Real.log (n : ℝ) ≤ f n)
    (hf_mean : ∀ᶠ n : ℕ in atTop, ∑ i : Fin n, ∫ ω, X n i ω ∂(P n) ≤ f n)
    (c : ℝ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      (P n).real {ω | ¬ (∑ i : Fin n, X n i ω ≤ c' * f n)} ≤ (n : ℝ) ^ (-c) := by
  have hbound : ∀ n, ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ ω ∂(P n), X n i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro n i _
    filter_upwards [h01 n i] with ω hω
    rcases hω with h | h <;> simp [h]
  obtain ⟨c', hc', hev⟩ := measureReal_sum_ge_mul_eventually_le_rpow
    P X (fun n => Finset.univ) hindep hmeas hbound f hf_log hf_mean c
  refine ⟨c', hc', ?_⟩
  filter_upwards [hev] with n hn
  have hsub : {ω | ¬ (∑ i : Fin n, X n i ω ≤ c' * f n)} ⊆
      {ω | c' * f n ≤ ∑ i : Fin n, X n i ω} := fun ω hω => le_of_lt (not_le.mp hω)
  exact (measureReal_mono hsub).trans hn

end Papers.arxiv_1904_12503
