module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_1904_02626.BoxAlgebra
public import Papers.arxiv_1904_02626.GradedHomology
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Burghelea–Haller Homology Submodules, Box Quotients, and Pointwise Multiplicities

This module formalizes the refined homology invariants associated to a real-valued function
$f : X \to \mathbb{R}$ on a topological space $X$ with coefficients in a ring or division ring $k$,
following Dan Burghelea (`arXiv:1904.02626v2`).

Given $f : X \to \mathbb{R}$ and an integer degree $r \in \mathbb{Z}$:
1. We define the closed sublevel sets $f^{-1}(-\infty, a]$ (`sublevelSet`) and
   closed superlevel sets $f^{-1}[a, \infty)$ (`superlevelSet`), together with the
   functorial maps induced on $\mathbb{Z}$-graded singular homology
   (`sublevelHomologyMap` and `superlevelHomologyMap`).
2. We construct the ambient homology image submodules $\mathbb{I}_a(r)$
   (`bhSublevelImage`) and $\mathbb{I}^a(r)$
   (`bhSuperlevelImage`), their pairwise intersections
   $\mathbb{F}_r(a, b) = \mathbb{I}_a(r) \cap \mathbb{I}^b(r)$ (`bhFSubmodule`),
   and their dimensions $F_r(a, b) = \dim_k \mathbb{F}_r(a, b)$ (`bhFDim`).
3. We construct the sublevel transition kernels $\mathbb{T}_r(a, b)$ for $a \le b$
   (`bhSublevelKer`), the superlevel transition kernels $\mathbb{T}_r(a, b)$ for
   $b \le a$ (`bhSuperlevelKer`), and the unified kernel-dimension function
   $T_r(a, b)$ (`bhTDim`).
4. For planar boxes $B = (a, b] \times [c, d)$, above-diagonal boxes
   $B' = (a, b] \times (c, d]$ ($a \le b \le c \le d$), and below-diagonal boxes
   $B'' = [c, d) \times [a, b)$ ($a \le b \le c \le d$), we define the box-quotient vector spaces
   $\mathbb{F}_r(B)$ (`bhFBoxQuot`), $\mathbb{T}_r(B')$
   (`bhTUpperBoxQuot`), and $\mathbb{T}_r(B'')$
   (`bhTLowerBoxQuot`), together with the induced kernel transition maps $j'$
   (`bhTUpperTransition`) and $j''$ (`bhTLowerTransition`), and
   establish their four-term alternating dimension formulas.
5. We define the pointwise germ quotient vector spaces $\hat{\delta}^f_r(a, b)$
   (`bhDeltaSpace`) and $\hat{\gamma}^f_r(a, b)$
   (`bhGammaUpperSpace`, `bhGammaLowerSpace`) and their
   pointwise multiplicities $\delta^f_r$ (`bhDelta`) and $\gamma^f_r$
   (`bhGamma`), proving that the dimensions of shrinking box quotients stabilize
   to $\delta^f_r(a, b)$ and $\gamma^f_r(a, b)$ as the box radius $\varepsilon \to 0^+$.

## Main declarations

* `sublevelSet`, `superlevelSet`: closed sublevel and
  superlevel sets $f^{-1}(-\infty, a]$ and $f^{-1}[a, \infty)$.
* `sublevelHomologyMap`, `superlevelHomologyMap`: homology maps
  induced by sublevel and superlevel inclusions.
* `bhSublevelImage`, `bhSuperlevelImage`,
  `bhFSubmodule`, `bhFDim`: image submodules $\mathbb{I}_a(r)$,
  $\mathbb{I}^a(r)$, their intersection $\mathbb{F}_r(a, b)$, and dimension $F_r(a, b)$.
* `bhSublevelKer`, `bhSuperlevelKer`,
  `bhTDim`: transition-kernel submodules $\mathbb{T}_r(a, b)$ and their dimension
  $T_r(a, b)$.
* `bhFBoxQuot`, `finrank_bhFBoxQuot_add`,
  `cast_finrank_bhFBoxQuot`: intersection box vector space $\mathbb{F}_r(B)$ and
  its four-term dimension identities.
* `bhTUpperTransition`, `bhTLowerTransition`,
  `bhTUpperBoxQuot`, `finrank_bhTUpperBoxQuot_add`,
  `cast_finrank_bhTUpperBoxQuot`, `bhTLowerBoxQuot`,
  `finrank_bhTLowerBoxQuot_add`,
  `cast_finrank_bhTLowerBoxQuot`: kernel transition maps, above-diagonal and
  below-diagonal kernel box vector spaces $\mathbb{T}_r(B')$ and $\mathbb{T}_r(B'')$, and their
  four-term dimension identities.
* `bhDeltaSpace`, `bhDelta`,
  `eventually_finrank_bhFBoxQuot_eq_bhDelta`: pointwise germ space
  $\hat{\delta}^f_r(a, b)$, multiplicity $\delta^f_r(a, b)$, and shrinking-box stabilization.
* `bhGammaUpperSpace`, `bhGammaLowerSpace`,
  `bhGamma`, `eventually_finrank_bhTUpperBoxQuot_eq_bhGamma`,
  `eventually_finrank_bhTLowerBoxQuot_eq_bhGamma`: off-diagonal pointwise germ
  spaces $\hat{\gamma}^f_r(a, b)$, multiplicity $\gamma^f_r(a, b)$, and shrinking-box stabilization
  above and below the diagonal.

## Source correspondence

* Pointwise vector spaces $\hat{\delta}^f_r$ (also written $\hat{\rho}^f_r$ in Section 1),
  $\hat{\gamma}^f_r$, multiplicities $\delta^f_r$ (written $\rho^f_r$ in Section 1 and Proposition
  1.1, and $\delta^f_r$ in Footnote 1, line 137, and Equations `(7)` and `(9)` of Subsection 2.2),
  and $\gamma^f_r$ as densities of $\dim \mathbb{F}_r$ and $\dim \mathbb{T}_r$ in
  `main.tex` (Section 1, lines 128–137):
  `bhDeltaSpace`, `bhDelta`,
  `bhGammaUpperSpace`, `bhGammaLowerSpace`,
  `bhGamma`, `eventually_finrank_bhFBoxQuot_eq_bhDelta`,
  `eventually_finrank_bhTUpperBoxQuot_eq_bhGamma`, and
  `eventually_finrank_bhTLowerBoxQuot_eq_bhGamma`.
* Sublevel and superlevel homology images $\mathbb{I}_a(r)$, $\mathbb{I}^a(r)$, intersections
  $\mathbb{F}_r(a, b)$, kernels $\mathbb{T}_r(a, b)$, and dimensions $F_r(a, b)$, $T_r(a, b)$ in
  `main.tex` (Subsection 2.2, lines 229–240):
  `bhSublevelImage`, `bhSuperlevelImage`,
  `bhFSubmodule`, `bhFDim`,
  `bhSublevelKer`, `bhSuperlevelKer`, and
  `bhTDim`.
* Box vector spaces $\mathbb{F}_r(B)$, $\mathbb{T}_r(B')$, $\mathbb{T}_r(B'')$ and Equations `(3)`,
  `(4)`, and `(5)` in `main.tex` (Subsection 2.2, lines 245–268):
  `bhFBoxQuot`, `finrank_bhFBoxQuot_add`,
  `cast_finrank_bhFBoxQuot`, `bhTUpperTransition`,
  `bhTLowerTransition`, `bhTUpperBoxQuot`,
  `finrank_bhTUpperBoxQuot_add`, `cast_finrank_bhTUpperBoxQuot`,
  `bhTLowerBoxQuot`, `finrank_bhTLowerBoxQuot_add`, and
  `cast_finrank_bhTLowerBoxQuot`.

* Notational remark: Section 1 writes $\rho^f_r$ and Subsection 2.2 writes $\delta^f_r$ for the
  same first multiplicity invariant `bhDelta`; proposition-level formula adjustments are documented
  in `Comparison.lean`, `Counterexamples.lean`, and `README.md`.
-/

public noncomputable section

universe u

namespace Papers.arxiv_1904_02626

/-! ### 1. Sublevel and superlevel sets and induced homology maps -/

section LevelSets

variable {X : Type u}

/-- The closed sublevel set $f^{-1}(-\infty, a] = \{x \in X \mid f(x) \le a\}$ of a real-valued
function $f : X \to \mathbb{R}$ at threshold $a \in \mathbb{R}$. -/
@[expose]
def sublevelSet (f : X → ℝ) (a : ℝ) : Set X :=
  f ⁻¹' Set.Iic a

/-- Unfolding identity for `sublevelSet`. -/
theorem sublevelSet_def (f : X → ℝ) (a : ℝ) : sublevelSet f a = f ⁻¹' Set.Iic a := by
  rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {f : X → ℝ} {a : ℝ} {x : X} :
    x ∈ sublevelSet f a ↔ f x ≤ a := by
  rfl

/-- Closed sublevel sets are monotone with respect to the threshold $a \le b$. -/
theorem sublevelSet_mono (f : X → ℝ) {a b : ℝ} (hab : a ≤ b) :
    sublevelSet f a ⊆ sublevelSet f b :=
  Set.preimage_mono (Set.Iic_subset_Iic.mpr hab)

/-- The closed superlevel set $f^{-1}[a, \infty) = \{x \in X \mid a \le f(x)\}$ of a real-valued
function $f : X \to \mathbb{R}$ at threshold $a \in \mathbb{R}$. -/
@[expose]
def superlevelSet (f : X → ℝ) (a : ℝ) : Set X :=
  f ⁻¹' Set.Ici a

/-- Unfolding identity for `superlevelSet`. -/
theorem superlevelSet_def (f : X → ℝ) (a : ℝ) : superlevelSet f a = f ⁻¹' Set.Ici a := by
  rfl

@[simp, grind =]
theorem mem_superlevelSet_iff {f : X → ℝ} {a : ℝ} {x : X} :
    x ∈ superlevelSet f a ↔ a ≤ f x := by
  rfl

/-- Closed superlevel sets are antitone with respect to the threshold $b \le a$. -/
theorem superlevelSet_anti (f : X → ℝ) {a b : ℝ} (hba : b ≤ a) :
    superlevelSet f a ⊆ superlevelSet f b :=
  Set.preimage_mono (Set.Ici_subset_Ici.mpr hba)

end LevelSets

section LevelHomologyMaps

variable {X : Type u} [TopologicalSpace X]

/-- The $k$-linear map $H_r(f^{-1}(-\infty, a]; k) \to H_r(f^{-1}(-\infty, b]; k)$ on
$\mathbb{Z}$-graded singular homology induced by the sublevel inclusion for $a \le b$. -/
def sublevelHomologyMap (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    (zSingularHomology k ↥(sublevelSet f a) r : Type u) →ₗ[k]
      (zSingularHomology k ↥(sublevelSet f b) r : Type u) :=
  zSingularInclusion k (sublevelSet_mono f hab) r

/-- Unfolding identity for `sublevelHomologyMap`. -/
theorem sublevelHomologyMap_def (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b : ℝ}
    (hab : a ≤ b) :
    sublevelHomologyMap f k r hab = zSingularInclusion k (sublevelSet_mono f hab) r := by
  rfl

@[simp]
theorem sublevelHomologyMap_refl (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a : ℝ} (haa : a ≤ a) :
    sublevelHomologyMap f k r haa = LinearMap.id := by
  rw [sublevelHomologyMap_def, zSingularInclusion_refl]

@[simp]
theorem sublevelHomologyMap_trans (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (sublevelHomologyMap f k r hbc).comp (sublevelHomologyMap f k r hab) =
      sublevelHomologyMap f k r (hab.trans hbc) := by
  rw [sublevelHomologyMap_def, sublevelHomologyMap_def, sublevelHomologyMap_def,
    zSingularInclusion_trans]

@[simp]
theorem zSingularSubtype_comp_sublevelHomologyMap (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ)
    {a b : ℝ} (hab : a ≤ b) :
    (zSingularSubtype k (sublevelSet f b) r).comp (sublevelHomologyMap f k r hab) =
      zSingularSubtype k (sublevelSet f a) r := by
  rw [sublevelHomologyMap_def, zSingularSubtype_comp_inclusion]

/-- The $k$-linear map $H_r(f^{-1}[a, \infty); k) \to H_r(f^{-1}[b, \infty); k)$ on
$\mathbb{Z}$-graded singular homology induced by the superlevel inclusion for $b \le a$. -/
def superlevelHomologyMap (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b : ℝ} (hba : b ≤ a) :
    (zSingularHomology k ↥(superlevelSet f a) r : Type u) →ₗ[k]
      (zSingularHomology k ↥(superlevelSet f b) r : Type u) :=
  zSingularInclusion k (superlevelSet_anti f hba) r

/-- Unfolding identity for `superlevelHomologyMap`. -/
theorem superlevelHomologyMap_def (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b : ℝ}
    (hba : b ≤ a) :
    superlevelHomologyMap f k r hba = zSingularInclusion k (superlevelSet_anti f hba) r := by
  rfl

@[simp]
theorem superlevelHomologyMap_refl (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a : ℝ}
    (haa : a ≤ a) :
    superlevelHomologyMap f k r haa = LinearMap.id := by
  rw [superlevelHomologyMap_def, zSingularInclusion_refl]

@[simp]
theorem superlevelHomologyMap_trans (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b c : ℝ}
    (hba : b ≤ a) (hcb : c ≤ b) :
    (superlevelHomologyMap f k r hcb).comp (superlevelHomologyMap f k r hba) =
      superlevelHomologyMap f k r (hcb.trans hba) := by
  rw [superlevelHomologyMap_def, superlevelHomologyMap_def, superlevelHomologyMap_def,
    zSingularInclusion_trans]

@[simp]
theorem zSingularSubtype_comp_superlevelHomologyMap (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ)
    {a b : ℝ} (hba : b ≤ a) :
    (zSingularSubtype k (superlevelSet f b) r).comp (superlevelHomologyMap f k r hba) =
      zSingularSubtype k (superlevelSet f a) r := by
  rw [superlevelHomologyMap_def, zSingularSubtype_comp_inclusion]

end LevelHomologyMaps

/-! ### 2. Sublevel and superlevel homology images and intersection submodules -/

section SublevelSuperlevelImages

variable {X : Type u} [TopologicalSpace X]

/-- The image submodule $\mathbb{I}_a(r) = \mathrm{im}(H_r(f^{-1}(-\infty, a]; k) \to H_r(X; k))$
inside ambient $\mathbb{Z}$-graded singular homology $H_r(X; k)$. -/
@[expose]
def bhSublevelImage (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a : ℝ) :
    Submodule k (zSingularHomology k X r) :=
  LinearMap.range (zSingularSubtype k (sublevelSet f a) r)

/-- Unfolding identity for `bhSublevelImage`. -/
theorem bhSublevelImage_def (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a : ℝ) :
    bhSublevelImage f k r a = LinearMap.range (zSingularSubtype k (sublevelSet f a) r) := by
  rfl

@[simp, grind =]
theorem mem_bhSublevelImage_iff {f : X → ℝ} {k : Type u} [Ring k] {r : ℤ} {a : ℝ}
    {x : zSingularHomology k X r} :
    x ∈ bhSublevelImage f k r a ↔
      ∃ y : zSingularHomology k ↥(sublevelSet f a) r,
        zSingularSubtype k (sublevelSet f a) r y = x := by
  rfl

/-- Sublevel homology images $\mathbb{I}_a(r)$ are monotone in $a$. -/
theorem bhSublevelImage_mono (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    bhSublevelImage f k r a ≤ bhSublevelImage f k r b := by
  rw [bhSublevelImage_def, bhSublevelImage_def,
    ← zSingularSubtype_comp_sublevelHomologyMap f k r hab]
  exact LinearMap.range_comp_le_range _ _

/-- The image submodule $\mathbb{I}^a(r) = \mathrm{im}(H_r(f^{-1}[a, \infty); k) \to H_r(X; k))$
inside ambient $\mathbb{Z}$-graded singular homology $H_r(X; k)$. -/
@[expose]
def bhSuperlevelImage (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a : ℝ) :
    Submodule k (zSingularHomology k X r) :=
  LinearMap.range (zSingularSubtype k (superlevelSet f a) r)

/-- Unfolding identity for `bhSuperlevelImage`. -/
theorem bhSuperlevelImage_def (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a : ℝ) :
    bhSuperlevelImage f k r a = LinearMap.range (zSingularSubtype k (superlevelSet f a) r) := by
  rfl

@[simp, grind =]
theorem mem_bhSuperlevelImage_iff {f : X → ℝ} {k : Type u} [Ring k] {r : ℤ} {a : ℝ}
    {x : zSingularHomology k X r} :
    x ∈ bhSuperlevelImage f k r a ↔
      ∃ y : zSingularHomology k ↥(superlevelSet f a) r,
        zSingularSubtype k (superlevelSet f a) r y = x := by
  rfl

/-- Superlevel homology images $\mathbb{I}^a(r)$ are antitone in $a$. -/
theorem bhSuperlevelImage_anti (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b : ℝ} (hba : b ≤ a) :
    bhSuperlevelImage f k r a ≤ bhSuperlevelImage f k r b := by
  rw [bhSuperlevelImage_def, bhSuperlevelImage_def,
    ← zSingularSubtype_comp_superlevelHomologyMap f k r hba]
  exact LinearMap.range_comp_le_range _ _

/-- The Burghelea–Haller intersection submodule
$\mathbb{F}_r(a, b) = \mathbb{I}_a(r) \cap \mathbb{I}^b(r)$ inside $H_r(X; k)$. -/
@[expose]
def bhFSubmodule (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a b : ℝ) :
    Submodule k (zSingularHomology k X r) :=
  bhSublevelImage f k r a ⊓ bhSuperlevelImage f k r b

/-- Unfolding identity for `bhFSubmodule`. -/
theorem bhFSubmodule_def (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a b : ℝ) :
    bhFSubmodule f k r a b = bhSublevelImage f k r a ⊓ bhSuperlevelImage f k r b := by
  rfl

@[simp, grind =]
theorem mem_bhFSubmodule_iff {f : X → ℝ} {k : Type u} [Ring k] {r : ℤ} {a b : ℝ}
    {x : zSingularHomology k X r} :
    x ∈ bhFSubmodule f k r a b ↔
      x ∈ bhSublevelImage f k r a ∧ x ∈ bhSuperlevelImage f k r b := by
  rfl

/-- `bhFSubmodule` is monotone in its first real argument. -/
theorem bhFSubmodule_mono_left (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a₁ a₂ : ℝ}
    (ha : a₁ ≤ a₂) (b : ℝ) :
    bhFSubmodule f k r a₁ b ≤ bhFSubmodule f k r a₂ b :=
  inf_le_inf_right _ (bhSublevelImage_mono f k r ha)

/-- `bhFSubmodule` is antitone in its second real argument. -/
theorem bhFSubmodule_anti_right (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a : ℝ) {b₁ b₂ : ℝ}
    (hb : b₂ ≤ b₁) :
    bhFSubmodule f k r a b₁ ≤ bhFSubmodule f k r a b₂ :=
  inf_le_inf_left _ (bhSuperlevelImage_anti f k r hb)

@[simp]
theorem bhFSubmodule_of_lt_zero (f : X → ℝ) (k : Type u) [Ring k] {r : ℤ} (hr : r < 0)
    (a b : ℝ) :
    bhFSubmodule f k r a b = ⊥ := by
  have := subsingleton_zSingularHomology_of_lt_zero k X hr
  exact Subsingleton.elim _ _

/-- The dimension $F_r(a, b) = \dim_k \mathbb{F}_r(a, b)$ of the intersection submodule over a
division ring $k$. -/
@[expose]
def bhFDim (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a b : ℝ) : ℕ :=
  Module.finrank k ↥(bhFSubmodule f k r a b)

/-- Unfolding identity for `bhFDim`. -/
theorem bhFDim_def (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a b : ℝ) :
    bhFDim f k r a b = Module.finrank k ↥(bhFSubmodule f k r a b) := by
  rfl

@[simp]
theorem bhFDim_of_lt_zero (f : X → ℝ) (k : Type u) [DivisionRing k] {r : ℤ} (hr : r < 0)
    (a b : ℝ) :
    bhFDim f k r a b = 0 := by
  rw [bhFDim_def, bhFSubmodule_of_lt_zero f k hr, finrank_bot]

end SublevelSuperlevelImages

/-! ### 3. Kernel submodules and their dimensions -/

section KernelSubmodules

variable {X : Type u} [TopologicalSpace X]

/-- For $a \le b$, the kernel $\mathbb{T}_r(a, b) = \ker(H_r(f^{-1}(-\infty, a]; k) \to
H_r(f^{-1}(-\infty, b]; k))$ inside $H_r(f^{-1}(-\infty, a]; k)$, extended by $\bot$ when
$b < a$. -/
@[expose]
def bhSublevelKer (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a b : ℝ) :
    Submodule k (zSingularHomology k ↥(sublevelSet f a) r) :=
  if h : a ≤ b then LinearMap.ker (sublevelHomologyMap f k r h) else ⊥

/-- Unfolding identity for `bhSublevelKer`. -/
theorem bhSublevelKer_def (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a b : ℝ) :
    bhSublevelKer f k r a b =
      if h : a ≤ b then LinearMap.ker (sublevelHomologyMap f k r h) else ⊥ := by
  rfl

/-- Evaluation of `bhSublevelKer` when $a \le b$. -/
theorem bhSublevelKer_of_le (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    bhSublevelKer f k r a b = LinearMap.ker (sublevelHomologyMap f k r hab) := by
  rw [bhSublevelKer_def, dite_eq_left hab]

@[simp]
theorem bhSublevelKer_self (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a : ℝ) :
    bhSublevelKer f k r a a = ⊥ := by
  rw [bhSublevelKer_of_le f k r le_rfl, sublevelHomologyMap_refl, LinearMap.ker_id]

/-- `bhSublevelKer f k r a b` is monotone in its right endpoint $b$. -/
theorem bhSublevelKer_mono_right (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) :
    bhSublevelKer f k r a b₁ ≤ bhSublevelKer f k r a b₂ := by
  by_cases hab₁ : a ≤ b₁
  · rw [bhSublevelKer_of_le f k r hab₁, bhSublevelKer_of_le f k r (hab₁.trans hb),
      ← sublevelHomologyMap_trans f k r hab₁ hb]
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    rw [LinearMap.mem_ker.mp hx, map_zero]
  · rw [bhSublevelKer_def, dite_eq_right hab₁]
    exact bot_le

/-- For $b \le a$, the kernel $\mathbb{T}_r(a, b) = \ker(H_r(f^{-1}[a, \infty); k) \to
H_r(f^{-1}[b, \infty); k))$ inside $H_r(f^{-1}[a, \infty); k)$, extended by $\bot$ when $a < b$. -/
@[expose]
def bhSuperlevelKer (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a b : ℝ) :
    Submodule k (zSingularHomology k ↥(superlevelSet f a) r) :=
  if h : b ≤ a then LinearMap.ker (superlevelHomologyMap f k r h) else ⊥

/-- Unfolding identity for `bhSuperlevelKer`. -/
theorem bhSuperlevelKer_def (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a b : ℝ) :
    bhSuperlevelKer f k r a b =
      if h : b ≤ a then LinearMap.ker (superlevelHomologyMap f k r h) else ⊥ := by
  rfl

/-- Evaluation of `bhSuperlevelKer` when $b \le a$. -/
theorem bhSuperlevelKer_of_ge (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) {a b : ℝ} (hba : b ≤ a) :
    bhSuperlevelKer f k r a b = LinearMap.ker (superlevelHomologyMap f k r hba) := by
  rw [bhSuperlevelKer_def, dite_eq_left hba]

@[simp]
theorem bhSuperlevelKer_self (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a : ℝ) :
    bhSuperlevelKer f k r a a = ⊥ := by
  rw [bhSuperlevelKer_of_ge f k r le_rfl, superlevelHomologyMap_refl, LinearMap.ker_id]

/-- `bhSuperlevelKer f k r a b` is antitone in its right endpoint $b$. -/
theorem bhSuperlevelKer_anti_right (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ) (a : ℝ) {b₁ b₂ : ℝ}
    (hb : b₂ ≤ b₁) :
    bhSuperlevelKer f k r a b₁ ≤ bhSuperlevelKer f k r a b₂ := by
  by_cases hb₁a : b₁ ≤ a
  · rw [bhSuperlevelKer_of_ge f k r hb₁a, bhSuperlevelKer_of_ge f k r (hb.trans hb₁a),
      ← superlevelHomologyMap_trans f k r hb₁a hb]
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    rw [LinearMap.mem_ker.mp hx, map_zero]
  · rw [bhSuperlevelKer_def, dite_eq_right hb₁a]
    exact bot_le

/-- The kernel dimension $T_r(a, b) = \dim_k \mathbb{T}_r(a, b)$ over a division ring $k$, equal to
the dimension of `bhSublevelKer f k r a b` when $a < b$, the dimension of
`bhSuperlevelKer f k r a b` when $b < a$, and $0$ on the diagonal $a = b$. -/
@[expose]
def bhTDim (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a b : ℝ) : ℕ :=
  if a < b then Module.finrank k ↥(bhSublevelKer f k r a b)
  else if b < a then Module.finrank k ↥(bhSuperlevelKer f k r a b)
  else 0

/-- Unfolding identity for `bhTDim`. -/
theorem bhTDim_def (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a b : ℝ) :
    bhTDim f k r a b =
      if a < b then Module.finrank k ↥(bhSublevelKer f k r a b)
      else if b < a then Module.finrank k ↥(bhSuperlevelKer f k r a b)
      else 0 := by
  rfl

/-- Above the diagonal ($a < b$), `bhTDim` is the `finrank` of
`bhSublevelKer`. -/
theorem bhTDim_of_lt (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a b : ℝ} (hab : a < b) :
    bhTDim f k r a b = Module.finrank k ↥(bhSublevelKer f k r a b) := by
  rw [bhTDim_def, ite_eq_left hab]

/-- Below the diagonal ($b < a$), `bhTDim` is the `finrank` of
`bhSuperlevelKer`. -/
theorem bhTDim_of_gt (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a b : ℝ} (hba : b < a) :
    bhTDim f k r a b = Module.finrank k ↥(bhSuperlevelKer f k r a b) := by
  rw [bhTDim_def, ite_eq_right (lt_asymm hba), ite_eq_left hba]

@[simp]
theorem bhTDim_self (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a : ℝ) :
    bhTDim f k r a a = 0 := by
  rw [bhTDim_def, ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)]

/-- For all $a \le b$ (including $a = b$), `bhTDim f k r a b` agrees with the
`finrank` of `bhSublevelKer f k r a b`. -/
theorem bhTDim_eq_finrank_bhSublevelKer_of_le (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a b : ℝ} (hab : a ≤ b) :
    bhTDim f k r a b = Module.finrank k ↥(bhSublevelKer f k r a b) := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact bhTDim_of_lt f k r hlt
  · rw [bhTDim_self, bhSublevelKer_self, finrank_bot]

/-- For all $b \le a$ (including $a = b$), `bhTDim f k r a b` agrees with the
`finrank` of `bhSuperlevelKer f k r a b`. -/
theorem bhTDim_eq_finrank_bhSuperlevelKer_of_ge (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a b : ℝ} (hba : b ≤ a) :
    bhTDim f k r a b = Module.finrank k ↥(bhSuperlevelKer f k r a b) := by
  rcases hba.lt_or_eq with hlt | rfl
  · exact bhTDim_of_gt f k r hlt
  · rw [bhTDim_self, bhSuperlevelKer_self, finrank_bot]

@[simp]
theorem bhTDim_of_lt_zero (f : X → ℝ) (k : Type u) [DivisionRing k] {r : ℤ} (hr : r < 0)
    (a b : ℝ) :
    bhTDim f k r a b = 0 := by
  rw [bhTDim_def]
  split_ifs
  · have := subsingleton_zSingularHomology_of_lt_zero k ↥(sublevelSet f a) hr
    exact Module.finrank_zero_of_subsingleton
  · have := subsingleton_zSingularHomology_of_lt_zero k ↥(superlevelSet f a) hr
    exact Module.finrank_zero_of_subsingleton
  · rfl

end KernelSubmodules

/-! ### 4. Box-quotient vector spaces and four-term alternating dimension formulas -/

section BoxQuotients

variable {X : Type u} [TopologicalSpace X]

/-- For a box $B = (a, b] \times [c, d)$, the Burghelea–Haller intersection box vector space
$\mathbb{F}_r(B) = \mathbb{F}_r(b, c) / (\mathbb{F}_r(a, c) + \mathbb{F}_r(b, d))$. -/
abbrev bhFBoxQuot (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a b c d : ℝ) : Type u :=
  intersectionBoxQuot (bhSublevelImage f k r a) (bhSublevelImage f k r b)
    (bhSuperlevelImage f k r c) (bhSuperlevelImage f k r d)

/-- Additive four-term dimension identity for `bhFBoxQuot` when $a \le b$,
$c \le d$, and $\mathbb{F}_r(b, c)$ is finite-dimensional over $k$. -/
theorem finrank_bhFBoxQuot_add (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a b c d : ℝ}
    [Module.Finite k ↥(bhFSubmodule f k r b c)] (hab : a ≤ b) (hcd : c ≤ d) :
    Module.finrank k (bhFBoxQuot f k r a b c d) + bhFDim f k r a c + bhFDim f k r b d =
      bhFDim f k r b c + bhFDim f k r a d := by
  have : Module.Finite k ↥(bhSublevelImage f k r b ⊓ bhSuperlevelImage f k r c) :=
    ‹Module.Finite k ↥(bhFSubmodule f k r b c)›
  exact finrank_intersectionBoxQuot_add (bhSublevelImage_mono f k r hab)
    (bhSuperlevelImage_anti f k r hcd)

/-- Integer-cast alternating dimension identity for `bhFBoxQuot` when $a \le b$,
$c \le d$, and $\mathbb{F}_r(b, c)$ is finite-dimensional over $k$:
$\dim_k \mathbb{F}_r(B) = F_r(b, c) + F_r(a, d) - F_r(a, c) - F_r(b, d)$. -/
theorem cast_finrank_bhFBoxQuot (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a b c d : ℝ}
    [Module.Finite k ↥(bhFSubmodule f k r b c)] (hab : a ≤ b) (hcd : c ≤ d) :
    (Module.finrank k (bhFBoxQuot f k r a b c d) : ℤ) =
      (bhFDim f k r b c : ℤ) + bhFDim f k r a d - bhFDim f k r a c - bhFDim f k r b d := by
  have h := finrank_bhFBoxQuot_add f k r hab hcd
  omega

/-- Above-diagonal transition map $j' : \mathbb{T}_r(a, d) \to \mathbb{T}_r(b, d)$ induced by the
sublevel inclusion $f^{-1}(-\infty, a] \subseteq f^{-1}(-\infty, b]$ for $a \le b \le d$. -/
def bhTUpperTransition (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a b d : ℝ}
    (hab : a ≤ b) (hbd : b ≤ d) :
    ↥(bhSublevelKer f k r a d) →ₗ[k] ↥(bhSublevelKer f k r b d) :=
  (Submodule.inclusion (le_of_eq (bhSublevelKer_of_le f k r hbd).symm)).comp
    ((kernelTransitionMap (sublevelHomologyMap f k r hab) (sublevelHomologyMap f k r hbd)).comp
      (Submodule.inclusion (le_of_eq ((bhSublevelKer_of_le f k r (hab.trans hbd)).trans
        (congrArg LinearMap.ker (sublevelHomologyMap_trans f k r hab hbd).symm)))))

/-- Unfolding identity for `bhTUpperTransition`. -/
theorem bhTUpperTransition_def (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a b d : ℝ}
    (hab : a ≤ b) (hbd : b ≤ d) :
    bhTUpperTransition f k r hab hbd =
      (Submodule.inclusion (le_of_eq (bhSublevelKer_of_le f k r hbd).symm)).comp
        ((kernelTransitionMap (sublevelHomologyMap f k r hab) (sublevelHomologyMap f k r hbd)).comp
          (Submodule.inclusion (le_of_eq ((bhSublevelKer_of_le f k r (hab.trans hbd)).trans
            (congrArg LinearMap.ker (sublevelHomologyMap_trans f k r hab hbd).symm))))) := by
  rfl

@[simp, grind =]
theorem coe_bhTUpperTransition_apply (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) (x : ↥(bhSublevelKer f k r a d)) :
    (bhTUpperTransition f k r hab hbd x : zSingularHomology k ↥(sublevelSet f b) r) =
      sublevelHomologyMap f k r hab x := by
  rw [bhTUpperTransition_def]
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_inclusion,
    coe_kernelTransitionMap_apply]

/-- Mapping the range of `bhTUpperTransition` into $H_r(f^{-1}(-\infty, b]; k)$
recovers the image of $\mathbb{T}_r(a, d)$ under `sublevelHomologyMap f k r hab`. -/
theorem map_subtype_range_bhTUpperTransition (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) :
    (LinearMap.range (bhTUpperTransition f k r hab hbd)).map (bhSublevelKer f k r b d).subtype =
      (bhSublevelKer f k r a d).map (sublevelHomologyMap f k r hab) := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x.1, x.2, (coe_bhTUpperTransition_apply f k r hab hbd x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨bhTUpperTransition f k r hab hbd ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩,
      coe_bhTUpperTransition_apply f k r hab hbd ⟨x, hx⟩⟩

/-- Below-diagonal transition map $j'' : \mathbb{T}_r(d, a) \to \mathbb{T}_r(c, a)$ induced by the
superlevel inclusion $f^{-1}[d, \infty) \subseteq f^{-1}[c, \infty)$ for $a \le c \le d$. -/
def bhTLowerTransition (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) :
    ↥(bhSuperlevelKer f k r d a) →ₗ[k] ↥(bhSuperlevelKer f k r c a) :=
  (Submodule.inclusion (le_of_eq (bhSuperlevelKer_of_ge f k r hac).symm)).comp
    ((kernelTransitionMap (superlevelHomologyMap f k r hcd) (superlevelHomologyMap f k r hac)).comp
      (Submodule.inclusion (le_of_eq ((bhSuperlevelKer_of_ge f k r (hac.trans hcd)).trans
        (congrArg LinearMap.ker (superlevelHomologyMap_trans f k r hcd hac).symm)))))

/-- Unfolding identity for `bhTLowerTransition`. -/
theorem bhTLowerTransition_def (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) :
    bhTLowerTransition f k r hac hcd =
      (Submodule.inclusion (le_of_eq (bhSuperlevelKer_of_ge f k r hac).symm)).comp
        ((kernelTransitionMap (superlevelHomologyMap f k r hcd)
          (superlevelHomologyMap f k r hac)).comp
          (Submodule.inclusion (le_of_eq ((bhSuperlevelKer_of_ge f k r (hac.trans hcd)).trans
            (congrArg LinearMap.ker (superlevelHomologyMap_trans f k r hcd hac).symm))))) := by
  rfl

@[simp, grind =]
theorem coe_bhTLowerTransition_apply (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (x : ↥(bhSuperlevelKer f k r d a)) :
    (bhTLowerTransition f k r hac hcd x : zSingularHomology k ↥(superlevelSet f c) r) =
      superlevelHomologyMap f k r hcd x := by
  rw [bhTLowerTransition_def]
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_inclusion,
    coe_kernelTransitionMap_apply]

/-- Mapping the range of `bhTLowerTransition` into $H_r(f^{-1}[c, \infty); k)$
recovers the image of $\mathbb{T}_r(d, a)$ under `superlevelHomologyMap f k r hcd`. -/
theorem map_subtype_range_bhTLowerTransition (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) :
    (LinearMap.range (bhTLowerTransition f k r hac hcd)).map (bhSuperlevelKer f k r c a).subtype =
      (bhSuperlevelKer f k r d a).map (superlevelHomologyMap f k r hcd) := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x.1, x.2, (coe_bhTLowerTransition_apply f k r hac hcd x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨bhTLowerTransition f k r hac hcd ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩,
      coe_bhTLowerTransition_apply f k r hac hcd ⟨x, hx⟩⟩

/-- For an above-diagonal box $B' = (a, b] \times (c, d]$ with $a \le b \le c \le d$, the kernel
box vector space $\mathbb{T}_r(B') = \mathbb{T}_r(b, d) / (j'\mathbb{T}_r(a, d) +
\mathbb{T}_r(b, c))$. -/
abbrev bhTUpperBoxQuot (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : Type u :=
  kernelBoxQuot (sublevelHomologyMap f k r hab) (sublevelHomologyMap f k r hbc)
    (sublevelHomologyMap f k r hcd)

private lemma finrank_submodule_congr {k W : Type*} [DivisionRing k] [AddCommGroup W] [Module k W]
    {S₁ S₂ : Submodule k W} (h : S₁ = S₂) :
    Module.finrank k ↥S₁ = Module.finrank k ↥S₂ := by
  subst h
  rfl

/-- Additive four-term dimension identity for `bhTUpperBoxQuot` when $a \le b \le
c \le d$, $H_r(f^{-1}(-\infty, a]; k)$ is finite-dimensional, and $\mathbb{T}_r(b, d)$ is
finite-dimensional. -/
theorem finrank_bhTUpperBoxQuot_add (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    [Module.Finite k (zSingularHomology k ↥(sublevelSet f a) r)]
    [Module.Finite k ↥(bhSublevelKer f k r b d)] :
    Module.finrank k (bhTUpperBoxQuot f k r hab hbc hcd) + bhTDim f k r a d + bhTDim f k r b c =
      bhTDim f k r b d + bhTDim f k r a c := by
  have hbd_eq :
      LinearMap.ker ((sublevelHomologyMap f k r hcd).comp (sublevelHomologyMap f k r hbc)) =
        bhSublevelKer f k r b d := by
    rw [sublevelHomologyMap_trans, bhSublevelKer_of_le f k r (hbc.trans hcd)]
  have had_eq :
      LinearMap.ker
          ((sublevelHomologyMap f k r hcd).comp
            ((sublevelHomologyMap f k r hbc).comp (sublevelHomologyMap f k r hab))) =
        bhSublevelKer f k r a d := by
    rw [sublevelHomologyMap_trans, sublevelHomologyMap_trans,
      bhSublevelKer_of_le f k r (hab.trans (hbc.trans hcd))]
  have hac_eq :
      LinearMap.ker ((sublevelHomologyMap f k r hbc).comp (sublevelHomologyMap f k r hab)) =
        bhSublevelKer f k r a c := by
    rw [sublevelHomologyMap_trans, bhSublevelKer_of_le f k r (hab.trans hbc)]
  have hbc_eq : LinearMap.ker (sublevelHomologyMap f k r hbc) = bhSublevelKer f k r b c :=
    (bhSublevelKer_of_le f k r hbc).symm
  have hfin_bd :
      Module.Finite k
        ↥(LinearMap.ker ((sublevelHomologyMap f k r hcd).comp (sublevelHomologyMap f k r hbc))) :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ hbd_eq.symm)
  have h := finrank_kernelBoxQuot_add (sublevelHomologyMap f k r hab)
    (sublevelHomologyMap f k r hbc) (sublevelHomologyMap f k r hcd)
  rw [finrank_submodule_congr had_eq, finrank_submodule_congr hbc_eq,
    finrank_submodule_congr hbd_eq, finrank_submodule_congr hac_eq,
    ← bhTDim_eq_finrank_bhSublevelKer_of_le f k r (hab.trans (hbc.trans hcd)),
    ← bhTDim_eq_finrank_bhSublevelKer_of_le f k r hbc,
    ← bhTDim_eq_finrank_bhSublevelKer_of_le f k r (hbc.trans hcd),
    ← bhTDim_eq_finrank_bhSublevelKer_of_le f k r (hab.trans hbc)] at h
  exact h

/-- Integer-cast alternating dimension identity for `bhTUpperBoxQuot` when
$a \le b \le c \le d$, $H_r(f^{-1}(-\infty, a]; k)$ is finite-dimensional, and $\mathbb{T}_r(b, d)$
is finite-dimensional:
$\dim_k \mathbb{T}_r(B') = T_r(b, d) + T_r(a, c) - T_r(a, d) - T_r(b, c)$. -/
theorem cast_finrank_bhTUpperBoxQuot (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    [Module.Finite k (zSingularHomology k ↥(sublevelSet f a) r)]
    [Module.Finite k ↥(bhSublevelKer f k r b d)] :
    (Module.finrank k (bhTUpperBoxQuot f k r hab hbc hcd) : ℤ) =
      (bhTDim f k r b d : ℤ) + bhTDim f k r a c - bhTDim f k r a d - bhTDim f k r b c := by
  have h := finrank_bhTUpperBoxQuot_add f k r hab hbc hcd
  omega

/-- For a below-diagonal box $B'' = [c, d) \times [a, b)$ with $a \le b \le c \le d$, the kernel
box vector space $\mathbb{T}_r(B'') = \mathbb{T}_r(c, a) / (j''\mathbb{T}_r(d, a) +
\mathbb{T}_r(c, b))$. -/
abbrev bhTLowerBoxQuot (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : Type u :=
  kernelBoxQuot (superlevelHomologyMap f k r hcd) (superlevelHomologyMap f k r hbc)
    (superlevelHomologyMap f k r hab)

/-- Additive four-term dimension identity for `bhTLowerBoxQuot` when $a \le b \le
c \le d$, $H_r(f^{-1}[d, \infty); k)$ is finite-dimensional, and $\mathbb{T}_r(c, a)$ is
finite-dimensional. -/
theorem finrank_bhTLowerBoxQuot_add (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    [Module.Finite k (zSingularHomology k ↥(superlevelSet f d) r)]
    [Module.Finite k ↥(bhSuperlevelKer f k r c a)] :
    Module.finrank k (bhTLowerBoxQuot f k r hab hbc hcd) + bhTDim f k r d a + bhTDim f k r c b =
      bhTDim f k r c a + bhTDim f k r d b := by
  have hca_eq :
      LinearMap.ker ((superlevelHomologyMap f k r hab).comp (superlevelHomologyMap f k r hbc)) =
        bhSuperlevelKer f k r c a := by
    rw [superlevelHomologyMap_trans, bhSuperlevelKer_of_ge f k r (hab.trans hbc)]
  have hda_eq :
      LinearMap.ker
          ((superlevelHomologyMap f k r hab).comp
            ((superlevelHomologyMap f k r hbc).comp (superlevelHomologyMap f k r hcd))) =
        bhSuperlevelKer f k r d a := by
    rw [superlevelHomologyMap_trans, superlevelHomologyMap_trans,
      bhSuperlevelKer_of_ge f k r (hab.trans (hbc.trans hcd))]
  have hdb_eq :
      LinearMap.ker ((superlevelHomologyMap f k r hbc).comp (superlevelHomologyMap f k r hcd)) =
        bhSuperlevelKer f k r d b := by
    rw [superlevelHomologyMap_trans, bhSuperlevelKer_of_ge f k r (hbc.trans hcd)]
  have hcb_eq : LinearMap.ker (superlevelHomologyMap f k r hbc) = bhSuperlevelKer f k r c b :=
    (bhSuperlevelKer_of_ge f k r hbc).symm
  have hfin_ca :
      Module.Finite k
        ↥(LinearMap.ker
          ((superlevelHomologyMap f k r hab).comp (superlevelHomologyMap f k r hbc))) :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ hca_eq.symm)
  have h := finrank_kernelBoxQuot_add (superlevelHomologyMap f k r hcd)
    (superlevelHomologyMap f k r hbc) (superlevelHomologyMap f k r hab)
  rw [finrank_submodule_congr hda_eq, finrank_submodule_congr hcb_eq,
    finrank_submodule_congr hca_eq, finrank_submodule_congr hdb_eq,
    ← bhTDim_eq_finrank_bhSuperlevelKer_of_ge f k r (hab.trans (hbc.trans hcd)),
    ← bhTDim_eq_finrank_bhSuperlevelKer_of_ge f k r hbc,
    ← bhTDim_eq_finrank_bhSuperlevelKer_of_ge f k r (hab.trans hbc),
    ← bhTDim_eq_finrank_bhSuperlevelKer_of_ge f k r (hbc.trans hcd)] at h
  exact h

/-- Integer-cast alternating dimension identity for `bhTLowerBoxQuot` when
$a \le b \le c \le d$, $H_r(f^{-1}[d, \infty); k)$ is finite-dimensional, and $\mathbb{T}_r(c, a)$
is finite-dimensional:
$\dim_k \mathbb{T}_r(B'') = T_r(c, a) + T_r(d, b) - T_r(c, b) - T_r(d, a)$. -/
theorem cast_finrank_bhTLowerBoxQuot (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ)
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    [Module.Finite k (zSingularHomology k ↥(superlevelSet f d) r)]
    [Module.Finite k ↥(bhSuperlevelKer f k r c a)] :
    (Module.finrank k (bhTLowerBoxQuot f k r hab hbc hcd) : ℤ) =
      (bhTDim f k r c a : ℤ) + bhTDim f k r d b - bhTDim f k r c b - bhTDim f k r d a := by
  have h := finrank_bhTLowerBoxQuot_add f k r hab hbc hcd
  omega

end BoxQuotients

/-! ### 5. Pointwise germ vector spaces, multiplicities, and shrinking-box stabilization -/

section PointwiseMultiplicities

variable {X : Type u} [TopologicalSpace X]

private lemma finrank_quotient_comap_congr {k W : Type*} [DivisionRing k] [AddCommGroup W]
    [Module k W] {M₁ M₂ N₁ N₂ : Submodule k W} (hM : M₁ = M₂) (hN : N₁ = N₂) :
    Module.finrank k (↥M₁ ⧸ N₁.comap M₁.subtype) =
      Module.finrank k (↥M₂ ⧸ N₂.comap M₂.subtype) := by
  subst hM hN
  rfl

/-- The pointwise germ quotient vector space
$\hat{\delta}^f_r(a, b) = \mathbb{F}_r(a, b) /
(\sup_{a' < a} \mathbb{F}_r(a', b) + \sup_{b' > b} \mathbb{F}_r(a, b'))$ at $(a, b) \in
\mathbb{R}^2$. -/
abbrev bhDeltaSpace (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a b : ℝ) : Type u :=
  ↥(bhFSubmodule f k r a b) ⧸
    ((⨆ a' < a, bhFSubmodule f k r a' b) ⊔ (⨆ b' > b, bhFSubmodule f k r a b')).comap
      (bhFSubmodule f k r a b).subtype

/-- The Burghelea–Haller pointwise multiplicity $\delta^f_r(p) = \dim_k \hat{\delta}^f_r(p.1, p.2)$
at $p \in \mathbb{R} \times \mathbb{R}$. -/
@[expose]
def bhDelta (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (p : ℝ × ℝ) : ℕ :=
  Module.finrank k (bhDeltaSpace f k r p.1 p.2)

/-- Unfolding identity for `bhDelta`. -/
theorem bhDelta_def (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (p : ℝ × ℝ) :
    bhDelta f k r p = Module.finrank k (bhDeltaSpace f k r p.1 p.2) := by
  rfl

@[simp]
theorem bhDelta_of_lt_zero (f : X → ℝ) (k : Type u) [DivisionRing k] {r : ℤ} (hr : r < 0)
    (p : ℝ × ℝ) :
    bhDelta f k r p = 0 := by
  rw [bhDelta_def]
  have := subsingleton_zSingularHomology_of_lt_zero k X hr
  exact Module.finrank_zero_of_subsingleton

/-- When $\mathbb{F}_r(a, b)$ is finite-dimensional over $k$, the dimension of the shrinking
intersection box $\mathbb{F}_r((a - \varepsilon, a] \times [b, b + \varepsilon))$ stabilizes to
$\delta^f_r(a, b)$ for all sufficiently small $\varepsilon > 0$. -/
theorem eventually_finrank_bhFBoxQuot_eq_bhDelta (f : X → ℝ) (k : Type u) [DivisionRing k]
    (r : ℤ) (a b : ℝ) [Module.Finite k ↥(bhFSubmodule f k r a b)] :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Module.finrank k (bhFBoxQuot f k r (a - ε) a b (b + ε)) = bhDelta f k r (a, b) := by
  let D : ℝ → Submodule k (zSingularHomology k X r) := fun ε ↦
    bhFSubmodule f k r (a - ε) b ⊔ bhFSubmodule f k r a (b + ε)
  have hD : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → D ε₂ ≤ D ε₁ := fun ε₁ ε₂ _ hle ↦
    sup_le_sup (bhFSubmodule_mono_left f k r (by linarith) b)
      (bhFSubmodule_anti_right f k r a (by linarith))
  have hsup :
      (⨆ δ > (0 : ℝ), D δ) =
        (⨆ a' < a, bhFSubmodule f k r a' b) ⊔ (⨆ b' > b, bhFSubmodule f k r a b') := by
    refine le_antisymm (iSup₂_le fun δ hδ ↦ sup_le_sup ?_ ?_) (sup_le ?_ ?_)
    · exact le_iSup₂_of_le (a - δ) (sub_lt_self a hδ) le_rfl
    · exact le_iSup₂_of_le (b + δ) (lt_add_of_pos_right b hδ) le_rfl
    · refine iSup₂_le fun a' ha' ↦ le_iSup₂_of_le (a - a') (sub_pos.mpr ha') ?_
      have heq : a - (a - a') = a' := sub_sub_cancel a a'
      exact le_trans (le_of_eq (by rw [heq])) le_sup_left
    · refine iSup₂_le fun b' hb' ↦ le_iSup₂_of_le (b' - b) (sub_pos.mpr hb') ?_
      have heq : b + (b' - b) = b' := add_sub_cancel b b'
      exact le_trans (le_of_eq (by rw [heq])) le_sup_right
  have hev := eventually_nhdsWithin_pos_finrank_quotient_eq (bhFSubmodule f k r a b) hD
  rw [hsup] at hev
  exact hev

/-- For $a < b$, the above-diagonal pointwise germ quotient vector space $\hat{\gamma}^f_r(a, b)$
inside $\mathbb{T}_r(a, b)$. -/
abbrev bhGammaUpperSpace (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a b : ℝ) : Type u :=
  ↥(bhSublevelKer f k r a b) ⧸
    ((⨆ (a' : ℝ) (h : a' < a),
        (bhSublevelKer f k r a' b).map (sublevelHomologyMap f k r h.le)) ⊔
      (⨆ (b' : ℝ) (_ : a ≤ b') (_ : b' < b), bhSublevelKer f k r a b')).comap
      (bhSublevelKer f k r a b).subtype

/-- For $b < a$, the below-diagonal pointwise germ quotient vector space $\hat{\gamma}^f_r(a, b)$
inside $\mathbb{T}_r(a, b)$. -/
abbrev bhGammaLowerSpace (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a b : ℝ) : Type u :=
  ↥(bhSuperlevelKer f k r a b) ⧸
    ((⨆ (a' : ℝ) (h : a < a'),
        (bhSuperlevelKer f k r a' b).map (superlevelHomologyMap f k r h.le)) ⊔
      (⨆ (b' : ℝ) (_ : b < b') (_ : b' ≤ a), bhSuperlevelKer f k r a b')).comap
      (bhSuperlevelKer f k r a b).subtype

/-- The Burghelea–Haller off-diagonal pointwise multiplicity $\gamma^f_r(p)$ at
$p \in \mathbb{R} \times \mathbb{R}$, equal to $\dim_k \hat{\gamma}^f_r(p.1, p.2)$ off the diagonal
and extended by $0$ on the diagonal $p.1 = p.2$. -/
@[expose]
def bhGamma (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (p : ℝ × ℝ) : ℕ :=
  if p.1 < p.2 then Module.finrank k (bhGammaUpperSpace f k r p.1 p.2)
  else if p.2 < p.1 then Module.finrank k (bhGammaLowerSpace f k r p.1 p.2)
  else 0

/-- Unfolding identity for `bhGamma`. -/
theorem bhGamma_def (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (p : ℝ × ℝ) :
    bhGamma f k r p =
      if p.1 < p.2 then Module.finrank k (bhGammaUpperSpace f k r p.1 p.2)
      else if p.2 < p.1 then Module.finrank k (bhGammaLowerSpace f k r p.1 p.2)
      else 0 := by
  rfl

/-- Evaluation of `bhGamma` strictly above the diagonal ($p.1 < p.2$). -/
theorem bhGamma_of_lt (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {p : ℝ × ℝ}
    (hp : p.1 < p.2) :
    bhGamma f k r p = Module.finrank k (bhGammaUpperSpace f k r p.1 p.2) := by
  rw [bhGamma_def, ite_eq_left hp]

/-- Evaluation of `bhGamma` strictly below the diagonal ($p.2 < p.1$). -/
theorem bhGamma_of_gt (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) {p : ℝ × ℝ}
    (hp : p.2 < p.1) :
    bhGamma f k r p = Module.finrank k (bhGammaLowerSpace f k r p.1 p.2) := by
  rw [bhGamma_def, ite_eq_right (lt_asymm hp), ite_eq_left hp]

@[simp]
theorem bhGamma_diag (f : X → ℝ) (k : Type u) [DivisionRing k] (r : ℤ) (a : ℝ) :
    bhGamma f k r (a, a) = 0 := by
  rw [bhGamma_def, ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)]

@[simp]
theorem bhGamma_of_lt_zero (f : X → ℝ) (k : Type u) [DivisionRing k] {r : ℤ} (hr : r < 0)
    (p : ℝ × ℝ) :
    bhGamma f k r p = 0 := by
  rw [bhGamma_def]
  split_ifs
  · have := subsingleton_zSingularHomology_of_lt_zero k ↥(sublevelSet f p.1) hr
    exact Module.finrank_zero_of_subsingleton
  · have := subsingleton_zSingularHomology_of_lt_zero k ↥(superlevelSet f p.1) hr
    exact Module.finrank_zero_of_subsingleton
  · rfl

private lemma map_bhSublevelKer_mono_left (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ)
    {a₁ a₂ a b : ℝ} (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ a) (hab : a ≤ b) :
    (bhSublevelKer f k r a₁ b).map (sublevelHomologyMap f k r (ha₁₂.trans ha₂)) ≤
      (bhSublevelKer f k r a₂ b).map (sublevelHomologyMap f k r ha₂) := by
  rw [← sublevelHomologyMap_trans f k r ha₁₂ ha₂, Submodule.map_comp]
  refine Submodule.map_mono ?_
  rw [bhSublevelKer_of_le f k r (ha₁₂.trans (ha₂.trans hab)),
    bhSublevelKer_of_le f k r (ha₂.trans hab),
    ← sublevelHomologyMap_trans f k r ha₁₂ (ha₂.trans hab)]
  rintro _ ⟨x, hx, rfl⟩
  exact hx

private lemma map_bhSuperlevelKer_anti_left (f : X → ℝ) (k : Type u) [Ring k] (r : ℤ)
    {a a₁ a₂ b : ℝ} (hba : b ≤ a) (ha₁ : a ≤ a₁) (ha₁₂ : a₁ ≤ a₂) :
    (bhSuperlevelKer f k r a₂ b).map (superlevelHomologyMap f k r (ha₁.trans ha₁₂)) ≤
      (bhSuperlevelKer f k r a₁ b).map (superlevelHomologyMap f k r ha₁) := by
  rw [← superlevelHomologyMap_trans f k r ha₁₂ ha₁, Submodule.map_comp]
  refine Submodule.map_mono ?_
  rw [bhSuperlevelKer_of_ge f k r (hba.trans (ha₁.trans ha₁₂)),
    bhSuperlevelKer_of_ge f k r (hba.trans ha₁),
    ← superlevelHomologyMap_trans f k r ha₁₂ (hba.trans ha₁)]
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- Above the diagonal ($a < b$), when $\mathbb{T}_r(a, b)$ is finite-dimensional over $k$, there
exists a threshold $\varepsilon_0 \in (0, b - a]$ such that for all $\varepsilon \in
(0, \varepsilon_0)$, the dimension of the shrinking box
$\mathbb{T}_r((a - \varepsilon, a] \times (b - \varepsilon, b])$ equals $\gamma^f_r(a, b)$. -/
theorem eventually_finrank_bhTUpperBoxQuot_eq_bhGamma (f : X → ℝ) (k : Type u) [DivisionRing k]
    (r : ℤ) {a b : ℝ} [Module.Finite k ↥(bhSublevelKer f k r a b)] (hab : a < b) :
    ∃ (ε₀ : ℝ) (_ : 0 < ε₀) (hε₀ : ε₀ ≤ b - a), ∀ ⦃ε : ℝ⦄ (hε : ε ∈ Set.Ioo 0 ε₀),
      Module.finrank k
          (bhTUpperBoxQuot f k r (sub_le_self a hε.1.le) (by linarith [hε.2] : a ≤ b - ε)
            (sub_le_self b hε.1.le)) =
        bhGamma f k r (a, b) := by
  let D : ℝ → Submodule k (zSingularHomology k ↥(sublevelSet f a) r) := fun ε ↦
    if h : 0 < ε ∧ ε ≤ b - a then
      (bhSublevelKer f k r (a - ε) b).map (sublevelHomologyMap f k r (sub_le_self a h.1.le)) ⊔
        bhSublevelKer f k r a (b - ε)
    else ⊥
  have hD : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → D ε₂ ≤ D ε₁ := by
    intro ε₁ ε₂ hε₁ hle
    by_cases h₂ : 0 < ε₂ ∧ ε₂ ≤ b - a
    · have h₁ : 0 < ε₁ ∧ ε₁ ≤ b - a := ⟨hε₁, hle.trans h₂.2⟩
      simp only [D, dite_eq_left h₁, dite_eq_left h₂]
      exact sup_le_sup
        (map_bhSublevelKer_mono_left f k r (by linarith) (sub_le_self a h₁.1.le) hab.le)
        (bhSublevelKer_mono_right f k r a (by linarith))
    · simp only [D, dite_eq_right h₂, bot_le]
  have hsup :
      (⨆ δ > (0 : ℝ), D δ) =
        (⨆ (a' : ℝ) (h : a' < a),
          (bhSublevelKer f k r a' b).map (sublevelHomologyMap f k r h.le)) ⊔
          (⨆ (b' : ℝ) (_ : a ≤ b') (_ : b' < b), bhSublevelKer f k r a b') := by
    refine le_antisymm (iSup₂_le fun δ hδ ↦ ?_) (sup_le ?_ ?_)
    · by_cases h : 0 < δ ∧ δ ≤ b - a
      · simp only [D, dite_eq_left h]
        refine sup_le_sup ?_ ?_
        · exact le_iSup₂_of_le (a - δ) (sub_lt_self a h.1) le_rfl
        · exact le_iSup₂_of_le (b - δ) (by linarith [h.2])
            (le_iSup_of_le (sub_lt_self b h.1) le_rfl)
      · simp only [D, dite_eq_right h, bot_le]
    · refine iSup₂_le fun a' ha' ↦ ?_
      let δ := min (a - a') (b - a)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ha') (sub_pos.mpr hab)
      have hδ : 0 < δ ∧ δ ≤ b - a := ⟨hδ_pos, min_le_right _ _⟩
      have ha'_le : a' ≤ a - δ := by
        have : δ ≤ a - a' := min_le_left _ _
        linarith
      refine le_iSup₂_of_le δ hδ_pos ?_
      simp only [D, dite_eq_left hδ]
      exact (map_bhSublevelKer_mono_left f k r ha'_le (sub_le_self a hδ_pos.le) hab.le).trans
        le_sup_left
    · refine iSup₂_le fun b' hb'₁ ↦ iSup_le fun hb'₂ ↦ ?_
      let δ := b - b'
      have hδ_pos : 0 < δ := sub_pos.mpr hb'₂
      have hδ : 0 < δ ∧ δ ≤ b - a := ⟨hδ_pos, by linarith⟩
      refine le_iSup₂_of_le δ hδ_pos ?_
      simp only [D, dite_eq_left hδ]
      have heq : b - δ = b' := sub_sub_cancel b b'
      exact (le_of_eq (by rw [heq])).trans le_sup_right
  have hev := eventually_nhdsWithin_pos_finrank_quotient_eq (bhSublevelKer f k r a b) hD
  rw [hsup] at hev
  obtain ⟨ε₀, hε₀_mem, hsub⟩ :=
    (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (sub_pos.mpr hab)).mp hev
  refine ⟨ε₀, hε₀_mem.1, hε₀_mem.2, fun ε hε ↦ ?_⟩
  have hε_cond : 0 < ε ∧ ε ≤ b - a := ⟨hε.1, hε.2.le.trans hε₀_mem.2⟩
  have h₁ : a - ε ≤ a := sub_le_self a hε.1.le
  have h₂ : a ≤ b - ε := by linarith [hε.2, hε₀_mem.2]
  have h₃ : b - ε ≤ b := sub_le_self b hε.1.le
  have hM :
      LinearMap.ker ((sublevelHomologyMap f k r h₃).comp (sublevelHomologyMap f k r h₂)) =
        bhSublevelKer f k r a b := by
    rw [sublevelHomologyMap_trans, bhSublevelKer_of_le f k r (h₂.trans h₃)]
  have hN :
      (LinearMap.ker
          ((sublevelHomologyMap f k r h₃).comp
            ((sublevelHomologyMap f k r h₂).comp (sublevelHomologyMap f k r h₁)))).map
          (sublevelHomologyMap f k r h₁) ⊔
        LinearMap.ker (sublevelHomologyMap f k r h₂) = D ε := by
    simp only [D, dite_eq_left hε_cond]
    rw [sublevelHomologyMap_trans, sublevelHomologyMap_trans,
      bhSublevelKer_of_le f k r (h₁.trans (h₂.trans h₃)), bhSublevelKer_of_le f k r h₂]
  rw [bhGamma_of_lt f k r hab, ← hsub hε]
  exact finrank_quotient_comap_congr hM hN

/-- Below the diagonal ($b < a$), when $\mathbb{T}_r(a, b)$ is finite-dimensional over $k$, there
exists a threshold $\varepsilon_0 \in (0, a - b]$ such that for all $\varepsilon \in
(0, \varepsilon_0)$, the dimension of the shrinking box
$\mathbb{T}_r([a, a + \varepsilon) \times [b, b + \varepsilon))$ equals $\gamma^f_r(a, b)$. -/
theorem eventually_finrank_bhTLowerBoxQuot_eq_bhGamma (f : X → ℝ) (k : Type u) [DivisionRing k]
    (r : ℤ) {a b : ℝ} [Module.Finite k ↥(bhSuperlevelKer f k r a b)] (hba : b < a) :
    ∃ (ε₀ : ℝ) (_ : 0 < ε₀) (hε₀ : ε₀ ≤ a - b), ∀ ⦃ε : ℝ⦄ (hε : ε ∈ Set.Ioo 0 ε₀),
      Module.finrank k
          (bhTLowerBoxQuot f k r (le_add_of_nonneg_right (a := b) hε.1.le)
            (by linarith [hε.2] : b + ε ≤ a)
            (le_add_of_nonneg_right (a := a) hε.1.le)) =
        bhGamma f k r (a, b) := by
  let D : ℝ → Submodule k (zSingularHomology k ↥(superlevelSet f a) r) := fun ε ↦
    if h : 0 < ε ∧ ε ≤ a - b then
      (bhSuperlevelKer f k r (a + ε) b).map
          (superlevelHomologyMap f k r (le_add_of_nonneg_right (a := a) h.1.le)) ⊔
        bhSuperlevelKer f k r a (b + ε)
    else ⊥
  have hD : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → D ε₂ ≤ D ε₁ := by
    intro ε₁ ε₂ hε₁ hle
    by_cases h₂ : 0 < ε₂ ∧ ε₂ ≤ a - b
    · have h₁ : 0 < ε₁ ∧ ε₁ ≤ a - b := ⟨hε₁, hle.trans h₂.2⟩
      simp only [D, dite_eq_left h₁, dite_eq_left h₂]
      exact sup_le_sup
        (map_bhSuperlevelKer_anti_left f k r hba.le
          (le_add_of_nonneg_right (a := a) h₁.1.le) (by linarith))
        (bhSuperlevelKer_anti_right f k r a (by linarith))
    · simp only [D, dite_eq_right h₂, bot_le]
  have hsup :
      (⨆ δ > (0 : ℝ), D δ) =
        (⨆ (a' : ℝ) (h : a < a'),
          (bhSuperlevelKer f k r a' b).map (superlevelHomologyMap f k r h.le)) ⊔
          (⨆ (b' : ℝ) (_ : b < b') (_ : b' ≤ a), bhSuperlevelKer f k r a b') := by
    refine le_antisymm (iSup₂_le fun δ hδ ↦ ?_) (sup_le ?_ ?_)
    · by_cases h : 0 < δ ∧ δ ≤ a - b
      · simp only [D, dite_eq_left h]
        refine sup_le_sup ?_ ?_
        · exact le_iSup₂_of_le (a + δ) (lt_add_of_pos_right a h.1) le_rfl
        · exact le_iSup₂_of_le (b + δ) (lt_add_of_pos_right b h.1)
            (le_iSup_of_le (by linarith [h.2]) le_rfl)
      · simp only [D, dite_eq_right h, bot_le]
    · refine iSup₂_le fun a' ha' ↦ ?_
      let δ := min (a' - a) (a - b)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ha') (sub_pos.mpr hba)
      have hδ : 0 < δ ∧ δ ≤ a - b := ⟨hδ_pos, min_le_right _ _⟩
      have ha'_ge : a + δ ≤ a' := by
        have : δ ≤ a' - a := min_le_left _ _
        linarith
      refine le_iSup₂_of_le δ hδ_pos ?_
      simp only [D, dite_eq_left hδ]
      exact (map_bhSuperlevelKer_anti_left f k r hba.le
        (le_add_of_nonneg_right (a := a) hδ_pos.le) ha'_ge).trans le_sup_left
    · refine iSup₂_le fun b' hb'₁ ↦ iSup_le fun hb'₂ ↦ ?_
      let δ := b' - b
      have hδ_pos : 0 < δ := sub_pos.mpr hb'₁
      have hδ : 0 < δ ∧ δ ≤ a - b := ⟨hδ_pos, by linarith⟩
      refine le_iSup₂_of_le δ hδ_pos ?_
      simp only [D, dite_eq_left hδ]
      have heq : b + δ = b' := add_sub_cancel b b'
      exact (le_of_eq (by rw [heq])).trans le_sup_right
  have hev := eventually_nhdsWithin_pos_finrank_quotient_eq (bhSuperlevelKer f k r a b) hD
  rw [hsup] at hev
  obtain ⟨ε₀, hε₀_mem, hsub⟩ :=
    (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (sub_pos.mpr hba)).mp hev
  refine ⟨ε₀, hε₀_mem.1, hε₀_mem.2, fun ε hε ↦ ?_⟩
  have hε_cond : 0 < ε ∧ ε ≤ a - b := ⟨hε.1, hε.2.le.trans hε₀_mem.2⟩
  have h₁ : b ≤ b + ε := le_add_of_nonneg_right (a := b) hε.1.le
  have h₂ : b + ε ≤ a := by linarith [hε.2, hε₀_mem.2]
  have h₃ : a ≤ a + ε := le_add_of_nonneg_right (a := a) hε.1.le
  have hM :
      LinearMap.ker ((superlevelHomologyMap f k r h₁).comp (superlevelHomologyMap f k r h₂)) =
        bhSuperlevelKer f k r a b := by
    rw [superlevelHomologyMap_trans, bhSuperlevelKer_of_ge f k r (h₁.trans h₂)]
  have hN :
      (LinearMap.ker
          ((superlevelHomologyMap f k r h₁).comp
            ((superlevelHomologyMap f k r h₂).comp (superlevelHomologyMap f k r h₃)))).map
          (superlevelHomologyMap f k r h₃) ⊔
        LinearMap.ker (superlevelHomologyMap f k r h₂) = D ε := by
    simp only [D, dite_eq_left hε_cond]
    rw [superlevelHomologyMap_trans, superlevelHomologyMap_trans,
      bhSuperlevelKer_of_ge f k r (h₁.trans (h₂.trans h₃)), bhSuperlevelKer_of_ge f k r h₂]
  rw [bhGamma_of_gt f k r hba, ← hsub hε]
  exact finrank_quotient_comap_congr hM hN

end PointwiseMultiplicities

end Papers.arxiv_1904_02626
