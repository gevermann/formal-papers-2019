module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Yi-Bin Xiao, and
   Ta Quang Son, "On AKKT optimality conditions for cone-constrained vector optimization
   problems", arXiv:1902.07416 (v1), https://arxiv.org/abs/1902.07416v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1902_07416.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# AKKT-Regularity as the Weakest Strict Constraint Qualification

This module formalizes the perturbation multifunction `K(x, r)`, Painlevé–Kuratowski outer
semicontinuity (AKKT-regularity), the characterization of AKKT-regularity as the weakest strict
constraint qualification for smooth cone-constrained vector optimization problems, and the planar
example separating AKKT-regularity from the Robinson constraint qualification interiority condition.

## Main declarations

- **Perturbation multifunction `K(x, r)`**:
  `Optimization.akktPerturbSet`, `Optimization.akktPerturbSet_def`,
  `Optimization.mem_akktPerturbSet_iff`, `Optimization.zero_mem_akktPerturbSet`,
  `Optimization.nonempty_akktPerturbSet`, `Optimization.nonneg_of_nonempty_akktPerturbSet`,
  `Optimization.nonempty_akktPerturbSet_iff`, `Optimization.convex_akktPerturbSet`,
  `Optimization.akktPerturbSet_mono`, `Optimization.akktPerturbSet_mul_pos`,
  `Optimization.satisfiesKKT_iff_mem_akktPerturbSet_zero`.
- **Sequential outer limit and AKKT-regularity**:
  `Optimization.akktOuterLimsup`, `Optimization.akktOuterLimsup_def`,
  `Optimization.mem_akktOuterLimsup_iff`, `Optimization.mem_akktOuterLimsup_iff_exists_seq`,
  `Optimization.akktPerturbSet_zero_subset_akktOuterLimsup`,
  `Optimization.IsAKKTRegular`, `Optimization.isAKKTRegular_def`,
  `Optimization.isAKKTRegular_iff`, `Optimization.IsAKKTRegular.akktOuterLimsup_eq`.
- **Characterization as the weakest strict constraint qualification**:
  `Optimization.IsAKKTRegular.satisfiesKKT_of_satisfiesAKKT`,
  `Optimization.IsAKKTRegular.isStrictCQ`,
  `Optimization.isAKKTRegular_iff_forall_contDiff_kkt`,
  `Optimization.isAKKTRegular_iff_forall_dim_contDiff_kkt`,
  `Optimization.isAKKTRegular_of_forall_contDiff_isStrictCQ`.
- **Planar separation witness (`g(x₁, x₂) = (x₁, x₁²)`, `Θ = {0} × ℝ₊`)**:
  `Optimization.example316Cone`, `Optimization.example316Con`,
  `Optimization.contDiff_example316Con`, `Optimization.zero_mem_ccvpFeasibleSet_example316`,
  `Optimization.mem_strongDual_example316Cone_iff`,
  `Optimization.example316_linearizedCone_eq`,
  `Optimization.example316_zero_notMem_interior_linearizedCone`,
  `Optimization.example316_akktPerturbSet_eq`,
  `Optimization.example316_line523_cubic_counterexample`,
  `Optimization.example316_line523_cubic_display_ne`,
  `Optimization.example316_akktPerturbSet_zero`,
  `Optimization.example316_akktPerturbSet_subset_zero`,
  `Optimization.isAKKTRegular_example316`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1902.07416v1`, Section 3,
`\label{Section3}`, lines 450–529):
- Lines 450–452: perturbation set `K(x, r)` (`Optimization.akktPerturbSet`), nonemptiness for
  `0 ≤ r` (`Optimization.nonempty_akktPerturbSet`), convexity
  (`Optimization.convex_akktPerturbSet`), monotonicity (`Optimization.akktPerturbSet_mono`),
  positive homogeneity `K(x, α r) = α K(x, r)` (`Optimization.akktPerturbSet_mul_pos`), and KKT
  characterization via `K(x̄, 0)` (`Optimization.satisfiesKKT_iff_mem_akktPerturbSet_zero`).
- Lines 453–463 (`\label{AKKT-regular}`, Definition 3.14): sequential Painlevé–Kuratowski outer
  limit (`Optimization.akktOuterLimsup`) and AKKT-regularity (`Optimization.IsAKKTRegular`).
- Lines 466–498 (`\label{AKKT-regular-1}`, `\label{AKKT-regular-2}`, Theorem 3.15): equivalence
  between AKKT-regularity at a feasible point and `AKKT → KKT` across continuously differentiable
  objectives (`Optimization.isAKKTRegular_iff_forall_contDiff_kkt`,
  `Optimization.isAKKTRegular_iff_forall_dim_contDiff_kkt`,
  `Optimization.IsAKKTRegular.isStrictCQ`,
  `Optimization.isAKKTRegular_of_forall_contDiff_isStrictCQ`).
- Lines 502–529 (`\label{not-RCQ}`, Example 3.16): `Optimization.example316Cone`,
  `Optimization.example316Con`, dual-cone characterization
  (`Optimization.mem_strongDual_example316Cone_iff`), failure of the Robinson constraint
  qualification interiority condition at `(0, 0)` (`Optimization.example316_linearizedCone_eq`,
  `Optimization.example316_zero_notMem_interior_linearizedCone`), repaired perturbation-set formula
  (`Optimization.example316_akktPerturbSet_eq`), zero-perturbation slice and uniform inclusion
  (`Optimization.example316_akktPerturbSet_zero`,
  `Optimization.example316_akktPerturbSet_subset_zero`), and verification of AKKT-regularity at
  `(0, 0)` (`Optimization.isAKKTRegular_example316`).

## Formalization Notes

- **Typographical exponent in Example 3.16 (`main.tex`, line 523)**: Line 509 defines
  `g(x₁, x₂) = (x₁, x₁²)`, so for `μ = (μ₁, μ₂)` one has `⟨μ, g(x)⟩ = μ₁ x₁ + μ₂ x₁²`. The
  displayed formula for `K(x, r)` on line 523 prints `|μ₁ x₁ + μ₂ x₁³| ≤ r` instead of
  `|μ₁ x₁ + μ₂ x₁²| ≤ r`. `Optimization.example316_akktPerturbSet_eq` establishes the exact
  quadratic formula, while `Optimization.example316_line523_cubic_counterexample` and
  `Optimization.example316_line523_cubic_display_ne` verify that at `x = (3, 0)` and `r = 1` the
  vector `(-1, 0)` belongs to the literal cubic set (via `μ₁ = -3`, `μ₂ = 1/3`) but not to
  `K((3, 0), 1)`. Because the second coordinate vanishes in either expression, the inclusion
  `K(x, r) ⊆ K((0, 0), 0) = ℝ × {0}` and `IsAKKTRegular` at `(0, 0)` remain unaffected.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_1902_07416

namespace Optimization

/-! ### Perturbation multifunction `K(x, r)` -/

/-- The AKKT perturbation set `K(x, r) = {∇g(x)* μ | μ ∈ Θ.strongDual, |μ (g x)| ≤ r}` in
`EuclideanSpace ℝ (Fin n)` associated with constraint map `g` and cone `Θ`. -/
def akktPerturbSet {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ μ ∈ Θ.strongDual, |μ (g x)| ≤ r ∧ fderivAdj g x μ = w}

/-- Definitional unfolding of `Optimization.akktPerturbSet`. -/
theorem akktPerturbSet_def {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    akktPerturbSet g Θ x r =
      {w | ∃ μ ∈ Θ.strongDual, |μ (g x)| ≤ r ∧ fderivAdj g x μ = w} := rfl

@[simp, grind =]
theorem mem_akktPerturbSet_iff {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ akktPerturbSet g Θ x r ↔
      ∃ μ ∈ Θ.strongDual, |μ (g x)| ≤ r ∧ fderivAdj g x μ = w := Iff.rfl

/-- For every `0 ≤ r`, the zero vector belongs to `akktPerturbSet g Θ x r` via `μ = 0`. -/
theorem zero_mem_akktPerturbSet {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    0 ∈ akktPerturbSet g Θ x r :=
  ⟨0, Θ.strongDual.zero_mem, by simpa using hr, map_zero (fderivAdj g x)⟩

/-- For every `0 ≤ r`, `akktPerturbSet g Θ x r` is nonempty. -/
theorem nonempty_akktPerturbSet {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    (akktPerturbSet g Θ x r).Nonempty :=
  ⟨0, zero_mem_akktPerturbSet hr⟩

/-- If `akktPerturbSet g Θ x r` is nonempty, then the slack bound `r` is nonnegative. -/
theorem nonneg_of_nonempty_akktPerturbSet {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hne : (akktPerturbSet g Θ x r).Nonempty) : 0 ≤ r := by
  obtain ⟨_, μ, _, hr, _⟩ := hne
  exact (abs_nonneg (μ (g x))).trans hr

/-- `akktPerturbSet g Θ x r` is nonempty if and only if `0 ≤ r`. -/
@[simp]
theorem nonempty_akktPerturbSet_iff {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    (akktPerturbSet g Θ x r).Nonempty ↔ 0 ≤ r :=
  ⟨nonneg_of_nonempty_akktPerturbSet, nonempty_akktPerturbSet⟩

/-- The perturbation set `akktPerturbSet g Θ x r` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_akktPerturbSet {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Convex ℝ (akktPerturbSet g Θ x r) := by
  rintro w₁ ⟨μ₁, hμ₁, hr₁, rfl⟩ w₂ ⟨μ₂, hμ₂, hr₂, rfl⟩ a b ha hb hab
  refine ⟨a • μ₁ + b • μ₂,
    Θ.strongDual.add_mem (Θ.strongDual.smul_mem hμ₁ ha) (Θ.strongDual.smul_mem hμ₂ hb), ?_, ?_⟩
  · calc
      |(a • μ₁ + b • μ₂) (g x)|
        = |a * μ₁ (g x) + b * μ₂ (g x)| := by simp
      _ ≤ |a * μ₁ (g x)| + |b * μ₂ (g x)| := abs_add_le _ _
      _ = a * |μ₁ (g x)| + b * |μ₂ (g x)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * r + b * r := add_le_add
        (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
      _ = (a + b) * r := (add_mul a b r).symm
      _ = r := by rw [hab, one_mul]
  · rw [map_add, map_smul, map_smul]

/-- Monotonicity of `akktPerturbSet` in the slack radius `r`. -/
theorem akktPerturbSet_mono {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {x : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    akktPerturbSet g Θ x r₁ ⊆ akktPerturbSet g Θ x r₂ := by
  rintro w ⟨μ, hμ, hle, rfl⟩
  exact ⟨μ, hμ, hle.trans hr, rfl⟩

/-- Positive homogeneity of `akktPerturbSet` with respect to positive rescaling of `r`:
`akktPerturbSet g Θ x (α * r) = α • akktPerturbSet g Θ x r` for `0 < α`. -/
theorem akktPerturbSet_mul_pos {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) {α : ℝ} (hα : 0 < α) :
    akktPerturbSet g Θ x (α * r) = α • akktPerturbSet g Θ x r := by
  ext w
  constructor
  · rintro ⟨μ, hμ, hr, rfl⟩
    refine Set.mem_smul_set.mpr ⟨fderivAdj g x (α⁻¹ • μ), ?_, ?_⟩
    · refine ⟨α⁻¹ • μ, Θ.strongDual.smul_mem hμ (inv_nonneg.mpr hα.le), ?_, rfl⟩
      calc
        |(α⁻¹ • μ) (g x)|
          = α⁻¹ * |μ (g x)| := by
            rw [smul_apply, smul_eq_mul, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr hα.le)]
        _ ≤ α⁻¹ * (α * r) := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hα.le)
        _ = r := inv_mul_cancel_left₀ hα.ne' r
    · rw [← map_smul, smul_inv_smul₀ hα.ne']
  · rintro ⟨_, ⟨μ, hμ, hr, rfl⟩, rfl⟩
    refine ⟨α • μ, Θ.strongDual.smul_mem hμ hα.le, ?_, map_smul (fderivAdj g x) α μ⟩
    calc
      |(α • μ) (g x)|
        = α * |μ (g x)| := by
          rw [smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hα.le]
      _ ≤ α * r := mul_le_mul_of_nonneg_left hr hα.le

/-- At a feasible point `xBar`, `SatisfiesKKT f g Θ xBar` holds if and only if there exist
convex-combination weights `lam` such that the negated weighted objective gradient belongs to the
unperturbed set `akktPerturbSet g Θ xBar 0`. -/
theorem satisfiesKKT_iff_mem_akktPerturbSet_zero {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ ccvpFeasibleSet g Θ) :
    SatisfiesKKT f g Θ xBar ↔
      ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
        -(∑ i, lam i • gradient (fun x ↦ f x i) xBar) ∈ akktPerturbSet g Θ xBar 0 := by
  rw [satisfiesKKT_iff]
  constructor
  · rintro ⟨_, lam, μ, hlam, hμ, hsum, hstat, hcomp⟩
    refine ⟨lam, hlam, hsum, μ, hμ, by simp [hcomp], ?_⟩
    exact eq_neg_iff_add_eq_zero.mpr hstat
  · rintro ⟨lam, hlam, hsum, μ, hμ, hcomp, hstat⟩
    refine ⟨hxBar, lam, μ, hlam, hμ, hsum, eq_neg_iff_add_eq_zero.mp hstat, ?_⟩
    exact abs_nonpos_iff.mp hcomp

/-! ### Sequential outer limit and AKKT-regularity -/

/-- The sequential Painlevé–Kuratowski outer limit `Limsup_{(x, r) → (xBar, 0)} K(x, r)` of
`akktPerturbSet g Θ` at `(xBar, 0)`. -/
def akktOuterLimsup {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (xBar : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {wBar | ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (rSeq : ℕ → ℝ)
      (wSeq : ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ k, 0 ≤ rSeq k) ∧ (∀ k, wSeq k ∈ akktPerturbSet g Θ (xSeq k) (rSeq k)) ∧
      Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto rSeq atTop (𝓝 0) ∧
      Tendsto wSeq atTop (𝓝 wBar)}

/-- Definitional unfolding of `Optimization.akktOuterLimsup`. -/
theorem akktOuterLimsup_def {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    akktOuterLimsup g Θ xBar =
      {wBar | ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (rSeq : ℕ → ℝ)
          (wSeq : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, 0 ≤ rSeq k) ∧ (∀ k, wSeq k ∈ akktPerturbSet g Θ (xSeq k) (rSeq k)) ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto rSeq atTop (𝓝 0) ∧
          Tendsto wSeq atTop (𝓝 wBar)} := rfl

@[simp, grind =]
theorem mem_akktOuterLimsup_iff {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar wBar : EuclideanSpace ℝ (Fin n)} :
    wBar ∈ akktOuterLimsup g Θ xBar ↔
      ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (rSeq : ℕ → ℝ)
        (wSeq : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, 0 ≤ rSeq k) ∧ (∀ k, wSeq k ∈ akktPerturbSet g Θ (xSeq k) (rSeq k)) ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto rSeq atTop (𝓝 0) ∧
          Tendsto wSeq atTop (𝓝 wBar) := Iff.rfl

/-- Characterization of `akktOuterLimsup` omitting the explicit sign condition `0 ≤ rSeq k`, since
membership in `akktPerturbSet g Θ (xSeq k) (rSeq k)` already implies `0 ≤ rSeq k`. -/
theorem mem_akktOuterLimsup_iff_exists_seq {n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar wBar : EuclideanSpace ℝ (Fin n)} :
    wBar ∈ akktOuterLimsup g Θ xBar ↔
      ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (rSeq : ℕ → ℝ)
        (wSeq : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, wSeq k ∈ akktPerturbSet g Θ (xSeq k) (rSeq k)) ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto rSeq atTop (𝓝 0) ∧
          Tendsto wSeq atTop (𝓝 wBar) := by
  constructor
  · rintro ⟨xSeq, rSeq, wSeq, _, hw, hx, hr, hwLim⟩
    exact ⟨xSeq, rSeq, wSeq, hw, hx, hr, hwLim⟩
  · rintro ⟨xSeq, rSeq, wSeq, hw, hx, hr, hwLim⟩
    exact ⟨xSeq, rSeq, wSeq,
      fun k ↦ nonneg_of_nonempty_akktPerturbSet ⟨wSeq k, hw k⟩, hw, hx, hr, hwLim⟩

/-- The zero-perturbation slice `akktPerturbSet g Θ xBar 0` is always contained in
`akktOuterLimsup g Θ xBar` via constant sequences. -/
theorem akktPerturbSet_zero_subset_akktOuterLimsup {n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    akktPerturbSet g Θ xBar 0 ⊆ akktOuterLimsup g Θ xBar := fun w hw ↦
  ⟨fun _ ↦ xBar, fun _ ↦ 0, fun _ ↦ w, fun _ ↦ le_rfl, fun _ ↦ hw,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- A feasible point `xBar` satisfies AKKT-regularity for `(g, Θ)` if the perturbation
multifunction `akktPerturbSet g Θ` is outer semicontinuous at `(xBar, 0)`, i.e.,
`akktOuterLimsup g Θ xBar ⊆ akktPerturbSet g Θ xBar 0`. -/
def IsAKKTRegular {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ ccvpFeasibleSet g Θ ∧
    akktOuterLimsup g Θ xBar ⊆ akktPerturbSet g Θ xBar 0

/-- Definitional unfolding of `Optimization.IsAKKTRegular`. -/
theorem isAKKTRegular_def {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    IsAKKTRegular g Θ xBar =
      (xBar ∈ ccvpFeasibleSet g Θ ∧
        akktOuterLimsup g Θ xBar ⊆ akktPerturbSet g Θ xBar 0) := rfl

@[simp, grind =]
theorem isAKKTRegular_iff {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    IsAKKTRegular g Θ xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        akktOuterLimsup g Θ xBar ⊆ akktPerturbSet g Θ xBar 0 := Iff.rfl

/-- Feasibility projection for `Optimization.IsAKKTRegular`. -/
theorem IsAKKTRegular.mem_feasible {n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : IsAKKTRegular g Θ xBar) :
    xBar ∈ ccvpFeasibleSet g Θ := h.1

/-- Outer-limit inclusion projection for `Optimization.IsAKKTRegular`. -/
theorem IsAKKTRegular.akktOuterLimsup_subset {n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : IsAKKTRegular g Θ xBar) :
    akktOuterLimsup g Θ xBar ⊆ akktPerturbSet g Θ xBar 0 := h.2

/-- Under `IsAKKTRegular g Θ xBar`, the outer limit `akktOuterLimsup g Θ xBar` coincides with
`akktPerturbSet g Θ xBar 0`. -/
theorem IsAKKTRegular.akktOuterLimsup_eq {n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : IsAKKTRegular g Θ xBar) :
    akktOuterLimsup g Θ xBar = akktPerturbSet g Θ xBar 0 :=
  Set.Subset.antisymm h.2 (akktPerturbSet_zero_subset_akktOuterLimsup g Θ xBar)

/-! ### Characterization of AKKT-regularity as the weakest strict constraint qualification -/

/-- If `xBar` is AKKT-regular for `(g, Θ)` and satisfies the AKKT condition for `(f, g, Θ)`, then
`xBar` satisfies the KKT condition for `(f, g, Θ)`. -/
theorem IsAKKTRegular.satisfiesKKT_of_satisfiesAKKT {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hreg : IsAKKTRegular g Θ xBar) (hakkt : SatisfiesAKKT f g Θ xBar) :
    SatisfiesKKT f g Θ xBar := by
  obtain ⟨hxBar, lam, xSeq, μSeq, hlam, hsum, hμ, hxTend, hstatTend, hcompTend⟩ :=
    satisfiesAKKT_iff.mp hakkt
  refine (satisfiesKKT_iff_mem_akktPerturbSet_zero hxBar).mpr ⟨lam, hlam, hsum, hreg.2 ?_⟩
  let c : EuclideanSpace ℝ (Fin n) := ∑ i, lam i • gradient (fun x ↦ f x i) xBar
  refine ⟨xSeq, fun k ↦ |μSeq k (g (xSeq k))|, fun k ↦ fderivAdj g (xSeq k) (μSeq k),
    fun k ↦ abs_nonneg _, fun k ↦ ⟨μSeq k, hμ k, le_rfl, rfl⟩, hxTend, ?_, ?_⟩
  · simpa using hcompTend.abs
  · have hsub := hstatTend.sub (tendsto_const_nhds (x := c))
    simpa [c, add_sub_cancel_right] using hsub

/-- `IsAKKTRegular g Θ` is a strict constraint qualification for every objective `f`. -/
theorem IsAKKTRegular.isStrictCQ {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) :
    IsStrictCQ f g Θ (IsAKKTRegular g Θ) :=
  isStrictCQ_iff.mpr fun _ _ hakkt hreg ↦ hreg.satisfiesKKT_of_satisfiesAKKT hakkt

/-- For any fixed positive objective dimension `m` (`[NeZero m]`), a feasible point `xBar`
satisfies `IsAKKTRegular g Θ xBar` if and only if every continuously differentiable objective
`f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)` satisfying `SatisfiesAKKT f g Θ xBar` also satisfies
`SatisfiesKKT f g Θ xBar`. -/
theorem isAKKTRegular_iff_forall_contDiff_kkt {n : ℕ} (m : ℕ) [NeZero m] {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ ccvpFeasibleSet g Θ) :
    IsAKKTRegular g Θ xBar ↔
      ∀ f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ),
        ContDiff ℝ 1 f → SatisfiesAKKT f g Θ xBar → SatisfiesKKT f g Θ xBar := by
  constructor
  · exact fun hreg _ _ hakkt ↦ hreg.satisfiesKKT_of_satisfiesAKKT hakkt
  · intro hImp
    refine ⟨hxBar, fun wBar hwBar ↦ ?_⟩
    obtain ⟨xSeq, rSeq, wSeq, hrSeq, hwSeq, hxTend, hrTend, hwTend⟩ :=
      mem_akktOuterLimsup_iff.mp hwBar
    let μSeq : ℕ → StrongDual ℝ Y := fun k ↦ (hwSeq k).choose
    have hμ : ∀ k, μSeq k ∈ Θ.strongDual := fun k ↦ (hwSeq k).choose_spec.1
    have hrBound : ∀ k, |μSeq k (g (xSeq k))| ≤ rSeq k := fun k ↦ (hwSeq k).choose_spec.2.1
    have hwEq : ∀ k, fderivAdj g (xSeq k) (μSeq k) = wSeq k := fun k ↦ (hwSeq k).choose_spec.2.2
    let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-wBar)
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin m → ℝ) :=
      ContinuousLinearMap.pi fun _ : Fin m ↦ φ
    let f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) := L
    have hfGrad : ∀ i : Fin m, gradient (fun x ↦ f x i) xBar = -wBar := fun i ↦ by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [toDual_gradient]
      exact φ.hasFDerivAt.fderiv
    have hsumGrad : ∀ lam : Fin m → ℝ, ∑ i, lam i = 1 →
        ∑ i, lam i • gradient (fun x ↦ f x i) xBar = -wBar := fun lam hsum ↦ by
      simp_rw [hfGrad, ← Finset.sum_smul, hsum, one_smul]
    let i₀ : Fin m := 0
    let lam₀ : Fin m → ℝ := Pi.single i₀ 1
    have hlam₀_nonneg : ∀ i, 0 ≤ lam₀ i := fun i ↦ by
      by_cases hi : i = i₀ <;> simp [lam₀, hi]
    have hlam₀_sum : ∑ i, lam₀ i = 1 := by simp [lam₀]
    have hakkt : SatisfiesAKKT f g Θ xBar := by
      refine satisfiesAKKT_iff.mpr
        ⟨hxBar, lam₀, xSeq, μSeq, hlam₀_nonneg, hlam₀_sum, hμ, hxTend, ?_, ?_⟩
      · rw [hsumGrad lam₀ hlam₀_sum]
        simp_rw [hwEq]
        simpa [sub_eq_add_neg] using hwTend.sub (tendsto_const_nhds (x := wBar))
      · exact squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hrBound k) hrTend
    have hkkt := hImp f L.contDiff hakkt
    obtain ⟨lam', _, hsum', hmem⟩ := (satisfiesKKT_iff_mem_akktPerturbSet_zero hxBar).mp hkkt
    rwa [hsumGrad lam' hsum', neg_neg] at hmem

/-- Dimension-polymorphic characterization of `IsAKKTRegular` at a feasible point `xBar` across all
positive objective dimensions `m` (`[NeZero m]`) and continuously differentiable objectives `f`. -/
theorem isAKKTRegular_iff_forall_dim_contDiff_kkt {n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ ccvpFeasibleSet g Θ) :
    IsAKKTRegular g Θ xBar ↔
      ∀ (m : ℕ) [NeZero m] (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)),
        ContDiff ℝ 1 f → SatisfiesAKKT f g Θ xBar → SatisfiesKKT f g Θ xBar :=
  ⟨fun hreg _ _ _ _ hakkt ↦ hreg.satisfiesKKT_of_satisfiesAKKT hakkt,
    fun h ↦ (isAKKTRegular_iff_forall_contDiff_kkt 1 hxBar).mpr (h 1)⟩

/-- Minimality of AKKT-regularity among strict constraint qualifications: if a property `P` is a
strict constraint qualification for `(f, g, Θ)` across all continuously differentiable objectives
`f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)` (`[NeZero m]`), then `P xBar` implies
`IsAKKTRegular g Θ xBar` at every feasible point `xBar`. -/
theorem isAKKTRegular_of_forall_contDiff_isStrictCQ {n : ℕ} (m : ℕ) [NeZero m] {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hSCQ : ∀ f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ), ContDiff ℝ 1 f → IsStrictCQ f g Θ P)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ ccvpFeasibleSet g Θ) (hP : P xBar) :
    IsAKKTRegular g Θ xBar :=
  (isAKKTRegular_iff_forall_contDiff_kkt m hxBar).mpr fun f hf hakkt ↦
    isStrictCQ_iff.mp (hSCQ f hf) hxBar hakkt hP

/-! ### Planar separation witness (`g(x₁, x₂) = (x₁, x₁²)`, `Θ = {0} × ℝ₊`) -/

/-- The closed vertical ray `{y ∈ EuclideanSpace ℝ (Fin 2) | y 0 = 0 ∧ 0 ≤ y 1}` (`{0} × ℝ₊`). -/
def example316Cone : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {y | y 0 = 0 ∧ 0 ≤ y 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢
    exact ⟨by linarith, add_nonneg ha.2 hb.2⟩
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply] at ha ⊢
    exact ⟨by simp [ha.1], mul_nonneg c.2 ha.2⟩
  isClosed' :=
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 1))

/-- Definitional carrier equality for `Optimization.example316Cone`. -/
theorem example316Cone_def :
    (example316Cone : Set (EuclideanSpace ℝ (Fin 2))) = {y | y 0 = 0 ∧ 0 ≤ y 1} := rfl

@[simp, grind =]
theorem mem_example316Cone_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ example316Cone ↔ y 0 = 0 ∧ 0 ≤ y 1 := Iff.rfl

/-- The planar constraint mapping `g(x₁, x₂) = (x₁, x₁²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def example316Con (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, (x 0) ^ 2]

/-- Definitional unfolding of `Optimization.example316Con`. -/
theorem example316Con_def :
    example316Con = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, (x 0) ^ 2] := rfl

/-- Pointwise formula for `Optimization.example316Con`. -/
theorem example316Con_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example316Con x = WithLp.toLp 2 ![x 0, (x 0) ^ 2] := rfl

@[simp, grind =]
theorem example316Con_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example316Con x 0 = x 0 := by
  simp [example316Con]

@[simp, grind =]
theorem example316Con_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    example316Con x 1 = (x 0) ^ 2 := by
  simp [example316Con]

@[simp]
theorem example316Con_zero : example316Con 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- `example316Con` is continuously Fréchet differentiable of class `C¹`. -/
theorem contDiff_example316Con : ContDiff ℝ 1 example316Con := by
  refine contDiff_euclidean.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp_rw [example316Con_apply_zero]
    exact (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  · simp_rw [example316Con_apply_one]
    exact ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2

/-- Exact feasible-set characterization for `(example316Con, example316Cone)`: a point `x` is
feasible if and only if `x 0 = 0`. -/
theorem mem_ccvpFeasibleSet_example316_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ccvpFeasibleSet example316Con example316Cone ↔ x 0 = 0 := by
  rw [mem_ccvpFeasibleSet_iff, mem_example316Cone_iff]
  simp only [PiLp.neg_apply, example316Con_apply_zero, example316Con_apply_one, neg_eq_zero,
    Left.nonneg_neg_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- The origin `0` is feasible for `(example316Con, example316Cone)`. -/
theorem zero_mem_ccvpFeasibleSet_example316 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ ccvpFeasibleSet example316Con example316Cone := by
  simp

private lemma hasFDerivAt_example316Con_zero (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ example316Con y 0)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
  simp_rw [example316Con_apply_zero]
  exact (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_example316Con_one (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ example316Con y 1)
      ((2 * x 0) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  simp_rw [example316Con_apply_one]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p₀ y ^ 2)
      ((2 • p₀ x ^ (2 - 1)) • p₀) x := (p₀.hasFDerivAt (x := x)).pow 2
  have hEq : ((2 • p₀ x ^ (2 - 1)) • p₀) = (2 * x 0) • p₀ := by
    ext d
    simp [p₀]
  rwa [hEq] at hp

/-- First coordinate gradient of `example316Con`: `∇g₁(x) = (1, 0)`. -/
theorem gradient_example316Con_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ example316Con y 0) x = WithLp.toLp 2 ![1, 0] := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, (hasFDerivAt_example316Con_zero x).fderiv]
  ext d
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]

/-- Second coordinate gradient of `example316Con`: `∇g₂(x) = (2 x₁, 0)`. -/
theorem gradient_example316Con_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ example316Con y 1) x = WithLp.toLp 2 ![2 * x 0, 0] := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, (hasFDerivAt_example316Con_one x).fderiv]
  ext d
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Pointwise formula for the Fréchet derivative `fderiv ℝ example316Con x`. -/
theorem fderiv_example316Con_apply (x d : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ example316Con x d = WithLp.toLp 2 ![d 0, 2 * x 0 * d 0] := by
  have hg : DifferentiableAt ℝ example316Con x :=
    contDiff_example316Con.differentiable one_ne_zero x
  ext i
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have hcomp :
        fderiv ℝ (fun y ↦ example316Con y 0) x =
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (fderiv ℝ example316Con x) :=
      (hasFDerivWithinAt_univ.mp
        (hasFDerivWithinAt_euclidean.mp hg.hasFDerivAt.hasFDerivWithinAt 0)).fderiv
    have hi : (fderiv ℝ example316Con x d) 0 = fderiv ℝ (fun y ↦ example316Con y 0) x d := by
      rw [hcomp, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    rw [hi, (hasFDerivAt_example316Con_zero x).fderiv]
    simp
  · have hcomp :
        fderiv ℝ (fun y ↦ example316Con y 1) x =
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).comp (fderiv ℝ example316Con x) :=
      (hasFDerivWithinAt_univ.mp
        (hasFDerivWithinAt_euclidean.mp hg.hasFDerivAt.hasFDerivWithinAt 1)).fderiv
    have hi : (fderiv ℝ example316Con x d) 1 = fderiv ℝ (fun y ↦ example316Con y 1) x d := by
      rw [hcomp, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    rw [hi, (hasFDerivAt_example316Con_one x).fderiv]
    simp

/-- Strong dual cone characterization of `example316Cone` via the Fréchet–Riesz isomorphism:
`μ ∈ example316Cone.strongDual` if and only if the Riesz representative of `μ` has nonnegative
second coordinate (`Θ_+ = ℝ × ℝ_+`). -/
theorem mem_strongDual_example316Cone_iff
    (μ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    μ ∈ example316Cone.strongDual ↔
      0 ≤ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm μ) 1 := by
  rw [_root_.ProperCone.mem_strongDual]
  set v : EuclideanSpace ℝ (Fin 2) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm μ
  have hμv : ∀ y : EuclideanSpace ℝ (Fin 2), μ y = v 0 * y 0 + v 1 * y 1 := fun y ↦ by
    have happ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).apply_symm_apply μ
    calc
      μ y = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v y :=
        DFunLike.congr_fun happ.symm y
      _ = ⟪v, y⟫_ℝ := InnerProductSpace.toDual_apply_apply
      _ = v 0 * y 0 + v 1 * y 1 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  constructor
  · intro h
    have he₂ : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ example316Cone := by
      simp
    have h0 := h he₂
    rw [hμv] at h0
    simpa using h0
  · intro hv1 y hy
    obtain ⟨hy0, hy1⟩ := mem_example316Cone_iff.mp hy
    rw [hμv, hy0, mul_zero, zero_add]
    exact mul_nonneg hv1 hy1

/-- Riesz-vector form of `mem_strongDual_example316Cone_iff`: `toDual v ∈ example316Cone.strongDual`
if and only if `0 ≤ v 1`. -/
theorem toDual_mem_strongDual_example316Cone_iff (v : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v ∈ example316Cone.strongDual ↔
      0 ≤ v 1 := by
  rw [mem_strongDual_example316Cone_iff, LinearIsometryEquiv.symm_apply_apply]

/-- At the origin `0`, the linearized constraint-plus-cone set
`{g(0)} + range (∇g(0)) + Θ` equals the closed upper half-plane `{y | 0 ≤ y 1}` (`ℝ × ℝ₊`). -/
theorem example316_linearizedCone_eq :
    ({example316Con 0} + Set.range (fderiv ℝ example316Con 0) +
      (example316Cone : Set (EuclideanSpace ℝ (Fin 2)))) =
      {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 1} := by
  ext y
  constructor
  · rintro ⟨_, ⟨u, hu, z, ⟨d, rfl⟩, rfl⟩, θ, hθ, rfl⟩
    obtain rfl : u = 0 := by simpa using hu
    obtain ⟨_, hθ1⟩ := mem_example316Cone_iff.mp hθ
    have h1 : (0 + fderiv ℝ example316Con 0 d + θ) 1 = θ 1 := by
      simp [fderiv_example316Con_apply]
    change 0 ≤ (0 + fderiv ℝ example316Con 0 d + θ) 1
    rwa [h1]
  · intro hy1
    refine ⟨0 + fderiv ℝ example316Con 0 (WithLp.toLp 2 ![y 0, 0]),
      ⟨0, by simp, fderiv ℝ example316Con 0 (WithLp.toLp 2 ![y 0, 0]), ⟨_, rfl⟩, rfl⟩,
      WithLp.toLp 2 ![0, y 1], ?_, ?_⟩
    · simpa using Set.mem_ofPred_eq.mp hy1
    · ext i
      fin_cases i <;> simp [fderiv_example316Con_apply]

/-- The origin `0` does not belong to the topological interior of
`{example316Con 0} + Set.range (fderiv ℝ example316Con 0) + example316Cone`, so the Robinson
constraint qualification interiority condition fails at `0`. -/
theorem example316_zero_notMem_interior_linearizedCone :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      interior ({example316Con 0} + Set.range (fderiv ℝ example316Con 0) +
        (example316Cone : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [example316_linearizedCone_eq, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  rintro ⟨ε, hε, hball⟩
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (-(ε / 2))
  have hyBall : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
      abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hyNonneg : 0 ≤ y 1 := hball hyBall
  have hy1 : y 1 = -(ε / 2) := by simp [y]
  linarith

/-- Explicit coordinate formula for the perturbation multifunction
`akktPerturbSet example316Con example316Cone x r` (with the quadratic term `(x 0) ^ 2` matching
`g(x₁, x₂) = (x₁, x₁²)`). -/
theorem example316_akktPerturbSet_eq (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    akktPerturbSet example316Con example316Cone x r =
      {w : EuclideanSpace ℝ (Fin 2) |
        ∃ (μ₁ μ₂ : ℝ), 0 ≤ μ₂ ∧ |μ₁ * x 0 + μ₂ * (x 0) ^ 2| ≤ r ∧
          w = WithLp.toLp 2 ![μ₁ + 2 * x 0 * μ₂, 0]} := by
  have hg : DifferentiableAt ℝ example316Con x :=
    contDiff_example316Con.differentiable one_ne_zero x
  have hadj : ∀ v : EuclideanSpace ℝ (Fin 2),
      fderivAdj example316Con x
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v) =
        WithLp.toLp 2 ![v 0 + 2 * x 0 * v 1, 0] := fun v ↦ by
    rw [fderivAdj_toDual_eq_sum_smul_gradient hg v, Fin.sum_univ_two,
      gradient_example316Con_zero, gradient_example316Con_one]
    ext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one]
      ring
    · simp
  have hpair : ∀ v : EuclideanSpace ℝ (Fin 2),
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v (example316Con x) =
        v 0 * x 0 + v 1 * (x 0) ^ 2 := fun v ↦ by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  ext w
  constructor
  · rintro ⟨μ, hμ, hr, rfl⟩
    let v : EuclideanSpace ℝ (Fin 2) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm μ
    have hvμ : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v = μ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).apply_symm_apply μ
    refine ⟨v 0, v 1, (mem_strongDual_example316Cone_iff μ).mp hμ, ?_, ?_⟩
    · rwa [← hvμ, hpair v] at hr
    · rw [← hvμ, hadj v]
  · rintro ⟨μ₁, μ₂, hμ₂, hr, rfl⟩
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₁, μ₂]
    refine ⟨InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v,
      (toDual_mem_strongDual_example316Cone_iff v).mpr (by simpa [v] using hμ₂), ?_, ?_⟩
    · rw [hpair v]
      simpa [v] using hr
    · rw [hadj v]
      ext i
      fin_cases i <;> simp [v]

/-- Concrete separation witness at `x = (3, 0)` and `r = 1` between the literal cubic inequality
`|μ₁ x₁ + μ₂ x₁³| ≤ r` and the true perturbation set `akktPerturbSet`: `(-1, 0)` satisfies the
cubic formula (with `μ₁ = -3`, `μ₂ = 1/3`) but does not belong to
`akktPerturbSet example316Con example316Cone (WithLp.toLp 2 ![3, 0]) 1`. -/
theorem example316_line523_cubic_counterexample :
    WithLp.toLp 2 ![-1, 0] ∈
      {w : EuclideanSpace ℝ (Fin 2) |
        ∃ (μ₁ μ₂ : ℝ), 0 ≤ μ₂ ∧ |μ₁ * (3 : ℝ) + μ₂ * (3 : ℝ) ^ 3| ≤ 1 ∧
          w = WithLp.toLp 2 ![μ₁ + 2 * (3 : ℝ) * μ₂, 0]} ∧
    WithLp.toLp 2 ![-1, 0] ∉
      akktPerturbSet example316Con example316Cone (WithLp.toLp 2 ![3, 0]) 1 := by
  constructor
  · refine ⟨-3, 1 / 3, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num
  · rw [example316_akktPerturbSet_eq]
    rintro ⟨μ₁, μ₂, hμ₂, hr, hw⟩
    have h0 : (-1 : ℝ) = μ₁ + 2 * 3 * μ₂ := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw
    have hr' : -1 ≤ μ₁ * 3 + μ₂ * 3 ^ 2 := by
      simpa using (abs_le.mp hr).1
    linarith

/-- At `x = (3, 0)` and `r = 1`, `akktPerturbSet example316Con example316Cone x r` is strictly
distinct from the set defined with the cubic exponent `(x 0) ^ 3`. -/
theorem example316_line523_cubic_display_ne :
    akktPerturbSet example316Con example316Cone (WithLp.toLp 2 ![3, 0]) 1 ≠
      {w : EuclideanSpace ℝ (Fin 2) |
        ∃ (μ₁ μ₂ : ℝ), 0 ≤ μ₂ ∧ |μ₁ * (3 : ℝ) + μ₂ * (3 : ℝ) ^ 3| ≤ 1 ∧
          w = WithLp.toLp 2 ![μ₁ + 2 * (3 : ℝ) * μ₂, 0]} := by
  intro hEq
  obtain ⟨hmem, hnotMem⟩ := example316_line523_cubic_counterexample
  exact hnotMem (hEq ▸ hmem)

/-- At `xBar = 0` and `r = 0`, `akktPerturbSet example316Con example316Cone 0 0` is the horizontal
axis `{w | w 1 = 0}` (`ℝ × {0}`). -/
theorem example316_akktPerturbSet_zero :
    akktPerturbSet example316Con example316Cone 0 0 =
      {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} := by
  rw [example316_akktPerturbSet_eq]
  ext w
  constructor
  · rintro ⟨μ₁, μ₂, _, _, rfl⟩
    simp
  · intro hw1
    refine ⟨w 0, 0, le_rfl, by simp, ?_⟩
    ext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp
    · simpa using Set.mem_ofPred_eq.mp hw1

/-- For every `x` and `r`, `akktPerturbSet example316Con example316Cone x r` is contained in the
horizontal axis `akktPerturbSet example316Con example316Cone 0 0`. -/
theorem example316_akktPerturbSet_subset_zero (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    akktPerturbSet example316Con example316Cone x r ⊆
      akktPerturbSet example316Con example316Cone 0 0 := by
  rw [example316_akktPerturbSet_eq, example316_akktPerturbSet_zero]
  rintro _ ⟨μ₁, μ₂, _, _, rfl⟩
  simp

/-- The origin `0` satisfies `IsAKKTRegular` for `(example316Con, example316Cone)` even though the
Robinson constraint qualification interiority condition fails at `0`. -/
theorem isAKKTRegular_example316 :
    IsAKKTRegular example316Con example316Cone 0 := by
  refine ⟨zero_mem_ccvpFeasibleSet_example316, fun wBar hwBar ↦ ?_⟩
  obtain ⟨xSeq, rSeq, wSeq, _, hwSeq, _, _, hwTend⟩ := mem_akktOuterLimsup_iff.mp hwBar
  rw [example316_akktPerturbSet_zero]
  have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} :=
    isClosed_singleton.preimage (PiLp.continuous_apply 2 _ 1)
  refine hclosed.mem_of_tendsto hwTend (Filter.Eventually.of_forall fun k ↦ ?_)
  have hmem0 := example316_akktPerturbSet_subset_zero (xSeq k) (rSeq k) (hwSeq k)
  rwa [example316_akktPerturbSet_zero] at hmem0

end Optimization

end Papers.arxiv_1902_07416
