module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Kumar Acharyya, Rakesh Bharati, and
   A. Deb Ray, "Rings and subrings of continuous functions with countable range",
   arXiv:1912.01826 (v1), https://arxiv.org/abs/1912.01826v1. Original paper copyright (c) 2019
   Sudip Kumar Acharyya, Rakesh Bharati, and A. Deb Ray, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.ZZeroIdeal
public import PaperLib.Topology.ContinuousMap.IntermediateRing
public import Mathlib.Topology.InductiveDimension.Classes

import Mathlib.Analysis.Real.Cardinality

/-!
# Rings and Subrings of Continuous Functions with Countable Range: Foundations

Foundational API for the countable-range continuous function rings $C_c(X)$ and $C_c^*(X)$,
countable-range intermediate rings $A_c(X) \in \Sigma_c(X)$, and countable-range zero sets
$\mathcal{Z}_c(X)$:

1. **Countable-range rings**: $C_c(X)$ (`countableRangeSubring`), $C_c^*(X) = C_c(X) \cap C^*(X)$
   (`countableBoundedSubring`), and `IsCountableIntermediateRing` ($\Sigma_c(X)$), with lattice,
   division, and pullback closure, reducedness, and separation witnesses on $\mathbb{N}$ and
   $\mathbb{R}$.
2. **Absolute convexity, lattice structure, and Byun--Watson convexity**: absolute convexity of
   $A \in \Sigma_c(X)$ in $C_c(X)$, closure under $|\cdot|$, $\sqcup$, $\sqcap$, and
   $\sqrt{|\cdot|}$, canonical `DistribLattice` and `IsOrderedAddMonoid` instances, and absolute
   convexity of prime, maximal, and ring $z$-ideals.
3. **Idempotent multiple splitting and Gelfand property**: for every $f \in A$ ($A \in \Sigma_c(X)$)
   on any topological space $X$, existence of an idempotent $e \in A$ with $f \mid e$ and
   $(1 - f) \mid (1 - e)$, yielding `Ring.IsGelfandRing A` and `T2Space (MaximalSpectrum A)`.
4. **Countable-range zero sets $\mathcal{Z}_c(X)$ and zero-dimensional separation
   (`countableZeroSets`)**: finite and countable intersection closure, invariance
   $\{Z(f) \mid f \in A\} = \mathcal{Z}_c(X)$, clopen separation of disjoint sets in
   $\mathcal{Z}_c(X)$, neighborhood divisibility in $C_c(X)$, cozero bases, and `{0, 1}`-valued
   compact-open separation on zero-dimensional spaces.

## Main declarations

- `Papers.arxiv_1912_01826.countableRangeSubring`,
  `Papers.arxiv_1912_01826.countableBoundedSubring`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing`,
  `Papers.arxiv_1912_01826.comp_mem_countableBoundedSubring_of_compactSpace`.
- `Papers.arxiv_1912_01826.IsCountableIntermediateRing.mem_of_forall_abs_le`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.coe_mem_of_forall_abs_le`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.instDistribLattice`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.instIsOrderedAddMonoid`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.isAbsolutelyConvex_of_isPrime`.
- `Papers.arxiv_1912_01826.IsCountableIntermediateRing.exists_isIdempotentElem_dvd`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.instIsGelfandRing`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.instT2SpaceMaximalSpectrum`.
- `Papers.arxiv_1912_01826.countableZeroSets`,
  `Papers.arxiv_1912_01826.iInter_mem_countableZeroSets`,
  `Papers.arxiv_1912_01826.exists_isClopen_subset_disjoint_of_mem_countableZeroSets`,
  `Papers.arxiv_1912_01826.dvd_of_zeroSet_subset_interior_zeroSet`,
  `Papers.arxiv_1912_01826.isTopologicalBasis_compl_countableZeroSets`,
  `Papers.arxiv_1912_01826.exists_mem_countableBoundedSubring_eq_zero_eq_one_of_isCompact`,
  `Papers.arxiv_1912_01826.exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isOpen`.

## Source correspondence

Source paper: `arXiv:1912.01826v1` (*Rings and subrings of continuous functions with countable
range*, by S. K. Acharyya, R. Bharati, and A. Deb Ray).

- Section 1 ($C_c(X)$, $C_c^*(X)$, $\Sigma_c(X)$, reducedness on line 251):
  `countableRangeSubring`, `countableBoundedSubring`, `IsCountableIntermediateRing`,
  `isReduced_subring`.
- Theorem 2.1 (`\label{t-2.1}`): `IsCountableIntermediateRing.instIsGelfandRing`,
  `IsCountableIntermediateRing.instT2SpaceMaximalSpectrum`.
- Section 2, line 110 ($\mathcal{Z}_c(X)$, cozero basis):
  `countableZeroSets`, `IsCountableIntermediateRing.image_zeroSet_eq_countableZeroSets`,
  `isTopologicalBasis_compl_countableZeroSets`.
- Theorem 2.6 (`\label{t-2.6}`): `IsCountableIntermediateRing.exists_isIdempotentElem_dvd`
  (formalized for arbitrary topological spaces, matching the proof on line 150).
- Section 2, Theorem 2.7 proof, line 159 (compact pullback):
  `comp_mem_countableBoundedSubring_of_compactSpace`.
- Section 3, Theorem 3.5 proof, line 203: `dvd_of_zeroSet_subset_interior_zeroSet`.
- Theorem 3.15 (`\label{t-3.16}`):
  `IsCountableIntermediateRing.mem_of_forall_abs_le`,
  `IsCountableIntermediateRing.coe_mem_of_forall_abs_le`,
  `IsCountableIntermediateRing.instDistribLattice`,
  `IsCountableIntermediateRing.instIsOrderedAddMonoid`.
-/

@[expose] public section

namespace Papers.arxiv_1912_01826

open Filter Set Topology

/-! ### 1. Countable-range rings $C_c(X)$, $C_c^*(X)$, and intermediate rings $\Sigma_c(X)$ -/

private lemma countable_range_comp₂ {X α β γ : Type*} {f : X → α} {g : X → β}
    (hf : (Set.range f).Countable) (hg : (Set.range g).Countable) (op : α → β → γ) :
    (Set.range fun x ↦ op (f x) (g x)).Countable :=
  (hf.image2 hg op).mono <| by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, g x, ⟨x, rfl⟩, rfl⟩

private lemma countable_range_comp₁ {X α β : Type*} {f : X → α} (hf : (Set.range f).Countable)
    (op : α → β) : (Set.range fun x ↦ op (f x)).Countable :=
  (hf.image op).mono <| by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, rfl⟩

section CountableRangeSubring

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- The subring $C_c(X) \le C(X, \mathbb{R})$ of continuous functions with countable range. -/
def countableRangeSubring : Subring C(X, ℝ) where
  carrier := {f : C(X, ℝ) | (Set.range f).Countable}
  one_mem' := (Set.countable_singleton 1).mono <| by rintro _ ⟨_, rfl⟩; rfl
  mul_mem' {f g} hf hg :=
    (hf.image2 hg (· * ·)).mono <| by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, g x, ⟨x, rfl⟩, rfl⟩
  zero_mem' := (Set.countable_singleton 0).mono <| by rintro _ ⟨_, rfl⟩; rfl
  add_mem' {f g} hf hg :=
    (hf.image2 hg (· + ·)).mono <| by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, g x, ⟨x, rfl⟩, rfl⟩
  neg_mem' {f} hf :=
    (hf.image Neg.neg).mono <| by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, rfl⟩

variable (X) in
lemma countableRangeSubring_def :
    (countableRangeSubring X : Set C(X, ℝ)) = {f : C(X, ℝ) | (Set.range f).Countable} := rfl

@[simp, grind =] theorem mem_countableRangeSubring_iff {f : C(X, ℝ)} :
    f ∈ countableRangeSubring X ↔ (Set.range f).Countable := Iff.rfl

/-- Every constant continuous function belongs to `countableRangeSubring X`. -/
theorem const_mem_countableRangeSubring (c : ℝ) :
    ContinuousMap.const X c ∈ countableRangeSubring X :=
  (Set.countable_singleton c).mono <| by rintro _ ⟨_, rfl⟩; rfl

/-- `countableRangeSubring X` is closed under pointwise absolute value. -/
theorem abs_mem_countableRangeSubring {f : C(X, ℝ)} (hf : f ∈ countableRangeSubring X) :
    |f| ∈ countableRangeSubring X := countable_range_comp₁ hf abs

/-- `countableRangeSubring X` is closed under pointwise binary suprema. -/
theorem sup_mem_countableRangeSubring {f g : C(X, ℝ)} (hf : f ∈ countableRangeSubring X)
    (hg : g ∈ countableRangeSubring X) : f ⊔ g ∈ countableRangeSubring X :=
  countable_range_comp₂ hf hg max

/-- `countableRangeSubring X` is closed under pointwise binary infima. -/
theorem inf_mem_countableRangeSubring {f g : C(X, ℝ)} (hf : f ∈ countableRangeSubring X)
    (hg : g ∈ countableRangeSubring X) : f ⊓ g ∈ countableRangeSubring X :=
  countable_range_comp₂ hf hg min

/-- Precomposition with any continuous map $\varphi \colon X \to Y$ carries $C_c(Y)$ into
$C_c(X)$. -/
theorem comp_mem_countableRangeSubring {g : C(Y, ℝ)} (hg : g ∈ countableRangeSubring Y)
    (φ : C(X, Y)) : g.comp φ ∈ countableRangeSubring X :=
  hg.mono <| by rintro _ ⟨x, rfl⟩; exact ⟨φ x, rfl⟩

/-- Pointwise quotient of two functions in $C_c(X)$ with nowhere-vanishing denominator lies in
$C_c(X)$. -/
theorem div_mem_countableRangeSubring_of_forall_ne_zero {f g : C(X, ℝ)}
    (hf : f ∈ countableRangeSubring X) (hg : g ∈ countableRangeSubring X) (hne : ∀ x : X, g x ≠ 0) :
    (⟨fun x ↦ f x / g x, f.continuous.div g.continuous hne⟩ : C(X, ℝ)) ∈
      countableRangeSubring X := countable_range_comp₂ hf hg (· / ·)

variable (X) in
/-- The subring $C_c^*(X) := C_c(X) \cap C^*(X) \le C(X, \mathbb{R})$ of bounded continuous
real-valued functions on $X$ with countable range. -/
def countableBoundedSubring : Subring C(X, ℝ) :=
  countableRangeSubring X ⊓ ContinuousMap.boundedSubring X

variable (X) in
lemma countableBoundedSubring_def :
    countableBoundedSubring X = countableRangeSubring X ⊓ ContinuousMap.boundedSubring X := rfl

@[simp, grind =] theorem mem_countableBoundedSubring_iff {f : C(X, ℝ)} :
    f ∈ countableBoundedSubring X ↔
      f ∈ countableRangeSubring X ∧ f ∈ ContinuousMap.boundedSubring X := Iff.rfl

variable (X) in
/-- Inclusion $C_c^*(X) \le C_c(X)$. -/
theorem countableBoundedSubring_le_countableRangeSubring :
    countableBoundedSubring X ≤ countableRangeSubring X := inf_le_left

variable (X) in
/-- Inclusion $C_c^*(X) \le C^*(X)$. -/
theorem countableBoundedSubring_le_boundedSubring :
    countableBoundedSubring X ≤ ContinuousMap.boundedSubring X := inf_le_right

/-- Every constant continuous function belongs to `countableBoundedSubring X`. -/
theorem const_mem_countableBoundedSubring (c : ℝ) :
    ContinuousMap.const X c ∈ countableBoundedSubring X :=
  ⟨const_mem_countableRangeSubring c, ContinuousMap.const_mem_boundedSubring c⟩

/-- For every $f \in C_c(X)$, $(1 + f^2)^{-1}$ belongs to $C_c^*(X)$. -/
theorem inv_one_add_sq_mem_countableBoundedSubring {f : C(X, ℝ)}
    (hf : f ∈ countableRangeSubring X) :
    (⟨fun x ↦ (1 + (f x) ^ 2)⁻¹, (continuous_const.add (f.continuous.pow 2)).inv₀
      fun x ↦ (by positivity : (0 : ℝ) < 1 + (f x) ^ 2).ne'⟩ : C(X, ℝ)) ∈
      countableBoundedSubring X :=
  ⟨countable_range_comp₁ hf fun r : ℝ ↦ (1 + r ^ 2)⁻¹,
    ContinuousMap.IsIntermediateRing.inv_one_add_sq_mem f⟩

/-- For every $f \in C_c(X)$, $(1 + |f|)^{-1}$ belongs to $C_c^*(X)$. -/
theorem inv_one_add_abs_mem_countableBoundedSubring {f : C(X, ℝ)}
    (hf : f ∈ countableRangeSubring X) :
    (⟨fun x ↦ (1 + |f x|)⁻¹, (continuous_const.add f.continuous.abs).inv₀
      fun x ↦ (by positivity : (0 : ℝ) < 1 + |f x|).ne'⟩ : C(X, ℝ)) ∈
      countableBoundedSubring X := by
  refine ⟨countable_range_comp₁ hf fun r : ℝ ↦ (1 + |r|)⁻¹,
    ContinuousMap.mem_boundedSubring_iff.mpr ⟨1, fun x ↦ ?_⟩⟩
  have hpos : (1 : ℝ) ≤ 1 + |f x| := le_add_of_nonneg_right (abs_nonneg (f x))
  rw [ContinuousMap.coe_mk, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hpos))]
  exact inv_le_one_of_one_le₀ hpos

/-- If $Y$ is compact, $g \in C_c(Y)$, and $\varphi \colon X \to Y$ is continuous, then
$g \circ \varphi \in C_c^*(X)$. -/
theorem comp_mem_countableBoundedSubring_of_compactSpace [CompactSpace Y] {g : C(Y, ℝ)}
    (hg : g ∈ countableRangeSubring Y) (φ : C(X, Y)) : g.comp φ ∈ countableBoundedSubring X :=
  ⟨comp_mem_countableRangeSubring hg φ,
    ContinuousMap.mem_boundedSubring_iff_isBounded_range.mpr <|
      (isCompact_univ.image g.continuous).isBounded.subset fun _ ⟨x, hx⟩ ↦
        ⟨φ x, Set.mem_univ _, hx⟩⟩

/-- Every subring $A \le C(X, \mathbb{R})$ (in particular every $A \in \Sigma_c(X)$) is reduced. -/
theorem isReduced_subring (A : Subring C(X, ℝ)) : IsReduced A :=
  ⟨fun f ⟨n, hn⟩ ↦ Subtype.ext <|
    eq_zero_of_pow_eq_zero (n := n) (by simpa using congrArg Subtype.val hn)⟩

end CountableRangeSubring

section CountableIntermediateRing

variable {X : Type*} [TopologicalSpace X]

/-- A subring $A \le C(X, \mathbb{R})$ is a *countable-range intermediate ring*
($A \in \Sigma_c(X)$) if $C_c^*(X) \le A \le C_c(X)$. -/
class IsCountableIntermediateRing (A : Subring C(X, ℝ)) : Prop where
  /-- Every bounded continuous function with countable range belongs to $A$. -/
  countableBoundedSubring_le : countableBoundedSubring X ≤ A
  /-- Every function in $A$ has countable range. -/
  le_countableRangeSubring : A ≤ countableRangeSubring X

@[simp, grind =] theorem isCountableIntermediateRing_iff {A : Subring C(X, ℝ)} :
    IsCountableIntermediateRing A ↔
      countableBoundedSubring X ≤ A ∧ A ≤ countableRangeSubring X :=
  ⟨fun h ↦ ⟨h.countableBoundedSubring_le, h.le_countableRangeSubring⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsCountableIntermediateRing

/-- The bounded countable-range subring $C_c^*(X)$ belongs to $\Sigma_c(X)$. -/
instance instCountableBoundedSubring :
    IsCountableIntermediateRing (countableBoundedSubring X) :=
  ⟨le_rfl, countableBoundedSubring_le_countableRangeSubring X⟩

/-- The full countable-range subring $C_c(X)$ belongs to $\Sigma_c(X)$. -/
instance instCountableRangeSubring :
    IsCountableIntermediateRing (countableRangeSubring X) :=
  ⟨countableBoundedSubring_le_countableRangeSubring X, le_rfl⟩

variable {A : Subring C(X, ℝ)} [hA : IsCountableIntermediateRing A]

/-- Every member of $C_c^*(X)$ belongs to any $A \in \Sigma_c(X)$. -/
theorem mem_of_mem_countableBoundedSubring {f : C(X, ℝ)}
    (hf : f ∈ Papers.arxiv_1912_01826.countableBoundedSubring X) : f ∈ A :=
  hA.countableBoundedSubring_le hf

/-- Every member of $A \in \Sigma_c(X)$ belongs to $C_c(X)$. -/
theorem mem_countableRangeSubring_of_mem {f : C(X, ℝ)} (hf : f ∈ A) :
    f ∈ Papers.arxiv_1912_01826.countableRangeSubring X := hA.le_countableRangeSubring hf

/-- Every element of $A \in \Sigma_c(X)$ has countable range in $\mathbb{R}$. -/
theorem countable_range (f : A) : (Set.range f.1).Countable := hA.le_countableRangeSubring f.2

/-- Every constant real function belongs to any $A \in \Sigma_c(X)$. -/
theorem const_mem (c : ℝ) : ContinuousMap.const X c ∈ A :=
  mem_of_mem_countableBoundedSubring (const_mem_countableBoundedSubring c)

end IsCountableIntermediateRing

end CountableIntermediateRing

/-- Strict separation witness on $\mathbb{N}$: $C_c^*(\mathbb{N}) < C_c(\mathbb{N})$. -/
theorem countableBoundedSubring_nat_lt_countableRangeSubring_nat :
    countableBoundedSubring ℕ < countableRangeSubring ℕ := by
  refine lt_of_le_not_ge (countableBoundedSubring_le_countableRangeSubring ℕ) fun hle ↦ ?_
  let ι : C(ℕ, ℝ) := ⟨fun n : ℕ ↦ (n : ℝ), continuous_of_discreteTopology⟩
  obtain ⟨C, hC⟩ := (mem_countableBoundedSubring_iff.mp
    (hle (show ι ∈ countableRangeSubring ℕ from Set.countable_range _))).2
  obtain ⟨n, hn⟩ := exists_nat_gt C; linarith [(le_abs_self (n : ℝ)).trans (hC n)]

/-- Non-membership witness on $\mathbb{R}$: $C(\mathbb{R}, \mathbb{R}) \notin
\Sigma_c(\mathbb{R})$. -/
theorem not_isCountableIntermediateRing_top_real :
    ¬ IsCountableIntermediateRing (⊤ : Subring C(ℝ, ℝ)) := fun h ↦ by
  have hcnt : (Set.range (ContinuousMap.id ℝ)).Countable :=
    mem_countableRangeSubring_iff.mp (h.le_countableRangeSubring (Subring.mem_top _))
  linarith [Cardinal.Real.Ioo_countable_iff.mp
    (hcnt.mono (s₁ := Set.Ioo 0 1) fun x _ ↦ Set.mem_range_self x)]

/-! ### 2. Absolute convexity, lattice-ordered ring structure, and Byun--Watson convexity -/

namespace IsCountableIntermediateRing

section LatticeAndConvexity

variable {X : Type*} [TopologicalSpace X] {A : Subring C(X, ℝ)} [hA : IsCountableIntermediateRing A]

/-- **Absolute convexity of $A \in \Sigma_c(X)$ in $C_c(X)$**: if $f \in C_c(X)$, $g \in A$, and
$|f(x)| \le |g(x)|$ for all $x \in X$, then $f \in A$. -/
theorem mem_of_forall_abs_le {f : C(X, ℝ)} (hf : f ∈ countableRangeSubring X)
    {g : C(X, ℝ)} (hg : g ∈ A) (hle : ∀ x : X, |f x| ≤ |g x|) : f ∈ A := by
  have hden_cnt : (1 : C(X, ℝ)) + g ^ 2 ∈ countableRangeSubring X :=
    (countableRangeSubring X).add_mem (countableRangeSubring X).one_mem
      ((countableRangeSubring X).pow_mem (mem_countableRangeSubring_of_mem hg) 2)
  have hne : ∀ x : X, ((1 : C(X, ℝ)) + g ^ 2) x ≠ 0 := fun x ↦ by
    change (1 : ℝ) + (g x) ^ 2 ≠ 0; positivity
  let h : C(X, ℝ) := ⟨fun x ↦ f x / (((1 : C(X, ℝ)) + g ^ 2) x),
    f.continuous.div ((1 : C(X, ℝ)) + g ^ 2).continuous hne⟩
  have hh_bdd : h ∈ ContinuousMap.boundedSubring X :=
    ContinuousMap.mem_boundedSubring_iff.mpr ⟨1, fun x ↦ by
      have hpos : (0 : ℝ) < 1 + (g x) ^ 2 := by positivity
      change |f x / (1 + (g x) ^ 2)| ≤ 1; rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact (hle x).trans (by nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x)])⟩
  have hh_mem : h ∈ A := mem_of_mem_countableBoundedSubring
    ⟨div_mem_countableRangeSubring_of_forall_ne_zero hf hden_cnt hne, hh_bdd⟩
  exact (show f = h * ((1 : C(X, ℝ)) + g ^ 2) by
      ext x; exact (div_mul_cancel₀ (f x) (hne x)).symm) ▸
    A.mul_mem hh_mem (A.add_mem A.one_mem (A.pow_mem hg 2))

/-- Order-theoretic form of absolute convexity in $C_c(X)$: if $f \in C_c(X)$, $g \in A$, and
$|f| \le |g|$ in $C(X, \mathbb{R})$, then $f \in A$. -/
theorem mem_of_abs_le {f : C(X, ℝ)} (hf : f ∈ countableRangeSubring X)
    {g : C(X, ℝ)} (hg : g ∈ A) (hle : |f| ≤ |g|) : f ∈ A :=
  mem_of_forall_abs_le hf hg fun x ↦ by simpa using hle x

/-- Bundled subtype form of absolute convexity for $f \in C_c(X)$ and $g \in A$. -/
theorem coe_mem_of_forall_abs_le (f : countableRangeSubring X) (g : A)
    (hle : ∀ x : X, |f.1 x| ≤ |g.1 x|) : f.1 ∈ A := mem_of_forall_abs_le f.2 g.2 hle

/-- Every $A \in \Sigma_c(X)$ is closed under pointwise absolute value. -/
theorem abs_mem {f : C(X, ℝ)} (hf : f ∈ A) : |f| ∈ A :=
  mem_of_forall_abs_le (abs_mem_countableRangeSubring (mem_countableRangeSubring_of_mem hf)) hf
    fun _ ↦ by simp

/-- Every $A \in \Sigma_c(X)$ is closed under pointwise binary suprema. -/
theorem sup_mem {f g : C(X, ℝ)} (hf : f ∈ A) (hg : g ∈ A) : f ⊔ g ∈ A := by
  refine mem_of_forall_abs_le
    (sup_mem_countableRangeSubring (mem_countableRangeSubring_of_mem hf)
      (mem_countableRangeSubring_of_mem hg))
    (A.add_mem (abs_mem hf) (abs_mem hg)) fun x ↦ ?_
  simp only [ContinuousMap.sup_apply, ContinuousMap.add_apply, ContinuousMap.abs_apply,
    abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))), abs_le]
  exact ⟨le_sup_of_le_left (by linarith [neg_abs_le (f x), abs_nonneg (g x)]),
    sup_le (by linarith [le_abs_self (f x), abs_nonneg (g x)])
      (by linarith [le_abs_self (g x), abs_nonneg (f x)])⟩

/-- Every $A \in \Sigma_c(X)$ is closed under pointwise binary infima. -/
theorem inf_mem {f g : C(X, ℝ)} (hf : f ∈ A) (hg : g ∈ A) : f ⊓ g ∈ A :=
  (show f ⊓ g = -((-f) ⊔ (-g)) by rw [neg_sup, neg_neg, neg_neg]) ▸
    A.neg_mem (sup_mem (A.neg_mem hf) (A.neg_mem hg))

/-- Every $A \in \Sigma_c(X)$ is closed under $g \mapsto \sqrt{|g|}$. -/
theorem sqrt_abs_mem {g : C(X, ℝ)} (hg : g ∈ A) :
    (⟨fun x ↦ Real.sqrt |g x|, g.continuous.abs.sqrt⟩ : C(X, ℝ)) ∈ A := by
  refine mem_of_forall_abs_le
    (countable_range_comp₁ (mem_countableRangeSubring_of_mem hg) fun r : ℝ ↦ Real.sqrt |r|)
    (A.add_mem A.one_mem (abs_mem hg)) fun x ↦ ?_
  have hnonneg : 0 ≤ 1 + |g x| := by positivity
  simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.one_apply,
    ContinuousMap.abs_apply, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hnonneg]
  exact Real.sqrt_le_iff.mpr ⟨hnonneg, by nlinarith [abs_nonneg (g x)]⟩

/-- Canonical distributive lattice structure on $A \in \Sigma_c(X)$ inherited from
$C(X, \mathbb{R})$. -/
instance instDistribLattice : DistribLattice A where
  sup f g := ⟨f.1 ⊔ g.1, sup_mem f.2 g.2⟩
  inf f g := ⟨f.1 ⊓ g.1, inf_mem f.2 g.2⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 x := sup_le (h1 x) (h2 x)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 x := le_inf (h1 x) (h2 x)
  le_sup_inf f g h x := le_sup_inf (x := f.1 x) (y := g.1 x) (z := h.1 x)

/-- Canonical `IsOrderedAddMonoid` structure on $A \in \Sigma_c(X)$. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid A where
  add_le_add_left _ _ hfg c x := add_le_add_left (hfg x) (c.1 x)

@[simp, norm_cast] theorem coe_sup (f g : A) :
    ((f ⊔ g : A) : C(X, ℝ)) = (f : C(X, ℝ)) ⊔ (g : C(X, ℝ)) := rfl

@[simp, norm_cast] theorem coe_inf (f g : A) :
    ((f ⊓ g : A) : C(X, ℝ)) = (f : C(X, ℝ)) ⊓ (g : C(X, ℝ)) := rfl

@[simp] theorem abs_coe_eq_coe_abs (f : A) : ((|f| : A) : C(X, ℝ)) = |(f : C(X, ℝ))| := rfl

/-- **Byun--Watson theorem for $\Sigma_c(X)$**: every prime ideal of $A \in \Sigma_c(X)$ is
absolutely convex. -/
theorem isAbsolutelyConvex_of_isPrime {P : Ideal A} (hP : P.IsPrime) : P.IsAbsolutelyConvex := by
  classical
  rw [Ideal.isAbsolutelyConvex_iff]; intro f g hfg hgP
  have hfg_pt : ∀ x : X, |f.1 x| ≤ |g.1 x| := fun x ↦ by simpa [abs_coe_eq_coe_abs] using hfg x
  have hg_abs : |g| ∈ P := (hP.mem_or_mem
    ((show |g| * |g| = g * g by ext x; simp [abs_mul_abs_self]) ▸ P.mul_mem_left g hgP)).elim id id
  let uFun : X → ℝ := fun x ↦ if g.1 x = 0 then 0 else f.1 x / Real.sqrt |g.1 x|
  have hu_bound : ∀ x : X, |uFun x| ≤ Real.sqrt |g.1 x| := fun x ↦ by
    dsimp only [uFun]; split_ifs with hgx; · simp
    have hsqrt_pos : 0 < Real.sqrt |g.1 x| := Real.sqrt_pos.mpr (abs_pos.mpr hgx)
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos, Real.mul_self_sqrt (abs_nonneg _)]
    exact hfg_pt x
  have hu_cont : Continuous uFun := by
    rw [continuous_iff_continuousAt]; intro x₀; by_cases hgx₀ : g.1 x₀ = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      have hsqrt_tend : Tendsto (fun x ↦ Real.sqrt |g.1 x|) (𝓝 x₀) (𝓝 0) := by
        simpa [hgx₀] using (g.1.continuous.abs.sqrt.continuousAt (x := x₀)).tendsto
      filter_upwards [Metric.tendsto_nhds.mp hsqrt_tend ε hε] with x hx
      simpa [Real.dist_eq, uFun, hgx₀] using (hu_bound x).trans_lt
        (by simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hx)
    · refine (f.1.continuous.continuousAt.div g.1.continuous.abs.sqrt.continuousAt
        (Real.sqrt_pos.mpr (abs_pos.mpr hgx₀)).ne').congr ?_
      filter_upwards [(isOpen_ne.preimage g.1.continuous).mem_nhds hgx₀] with x hx
      have hgx_ne : g.1 x ≠ 0 := hx; simp [uFun, hgx_ne]
  let uC : C(X, ℝ) := ⟨uFun, hu_cont⟩
  have hu_cnt : uC ∈ countableRangeSubring X :=
    (((countable_range f).image2 (countable_range g) fun a b : ℝ ↦ a / Real.sqrt |b|).insert 0).mono
      fun _ ⟨x, hx⟩ ↦ by
        rw [← hx]; change uFun x ∈ _; dsimp only [uFun]; split_ifs
        · exact Set.mem_insert 0 _
        · exact Set.mem_insert_of_mem 0 ⟨f.1 x, ⟨x, rfl⟩, g.1 x, ⟨x, rfl⟩, rfl⟩
  have hu_mem : uC ∈ A := by
    refine mem_of_forall_abs_le hu_cnt (A.add_mem A.one_mem (abs_mem g.2)) fun x ↦ ?_
    have hnonneg : 0 ≤ 1 + |g.1 x| := by positivity
    simp only [uC, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.one_apply,
      ContinuousMap.abs_apply, abs_of_nonneg hnonneg]
    exact (hu_bound x).trans (Real.sqrt_le_iff.mpr ⟨hnonneg, by nlinarith [abs_nonneg (g.1 x)]⟩)
  let u : A := ⟨uC, hu_mem⟩
  have hfac : f * f = (u * u) * |g| := by
    ext x; simp only [Subring.coe_mul, abs_coe_eq_coe_abs, ContinuousMap.mul_apply,
      ContinuousMap.abs_apply, u, uC, ContinuousMap.coe_mk]
    dsimp only [uFun]; split_ifs with hgx
    · have hfx_le : |f.1 x| ≤ 0 := by have := hfg_pt x; rwa [hgx, abs_zero] at this
      simp [abs_eq_zero.mp (le_antisymm hfx_le (abs_nonneg _))]
    · calc f.1 x * f.1 x
          = (f.1 x * f.1 x) / |g.1 x| * |g.1 x| := (div_mul_cancel₀ _ (abs_ne_zero.mpr hgx)).symm
        _ = (f.1 x / Real.sqrt |g.1 x| * (f.1 x / Real.sqrt |g.1 x|)) * |g.1 x| := by
          rw [div_mul_div_comm, Real.mul_self_sqrt (abs_nonneg _)]
  exact (hP.mem_or_mem (hfac ▸ P.mul_mem_left (u * u) hg_abs)).elim id id

/-- Every maximal ideal of $A \in \Sigma_c(X)$ is absolutely convex. -/
theorem isAbsolutelyConvex_of_isMaximal {𝔪 : Ideal A} (h𝔪 : 𝔪.IsMaximal) :
    𝔪.IsAbsolutelyConvex := isAbsolutelyConvex_of_isPrime h𝔪.isPrime

/-- Every ring $z$-ideal of $A \in \Sigma_c(X)$ is absolutely convex. -/
theorem isAbsolutelyConvex_of_isZIdeal {I : Ideal A} (hI : I.IsZIdeal) : I.IsAbsolutelyConvex := by
  rw [Ideal.isAbsolutelyConvex_iff]
  exact fun _ _ hfg hgI ↦ Ideal.isZIdeal_iff.mp hI hgI fun _ h𝔪 hg𝔪 ↦
    Ideal.isAbsolutelyConvex_iff.mp (isAbsolutelyConvex_of_isMaximal h𝔪) hfg hg𝔪

/-- For any prime ideal $P$ of $A \in \Sigma_c(X)$, $|f| \in P \iff f \in P$. -/
theorem abs_mem_iff_of_isPrime {P : Ideal A} (hP : P.IsPrime) {f : A} : |f| ∈ P ↔ f ∈ P :=
  (isAbsolutelyConvex_of_isPrime hP).abs_mem_iff

end LatticeAndConvexity

end IsCountableIntermediateRing

/-! ### 3. Idempotent multiple splitting and the Gelfand ring property -/

private lemma continuous_ite_of_isClopen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} (hW : IsClopen W) [DecidablePred (· ∈ W)] {f₁ f₂ : X → Y}
    (hf₁ : ContinuousOn f₁ W) (hf₂ : ContinuousOn f₂ Wᶜ) :
    Continuous (fun x ↦ if x ∈ W then f₁ x else f₂ x) := by
  refine continuous_of_cover_nhds (s := fun b : Bool ↦ if b then W else Wᶜ)
    (fun x ↦ if hx : x ∈ W then ⟨true, hW.2.mem_nhds hx⟩
      else ⟨false, hW.1.isOpen_compl.mem_nhds hx⟩) ?_
  rintro (_ | _)
  · simpa using hf₂.congr fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)
  · simpa using hf₁.congr fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

private lemma exists_mem_Ioo_zero_one_notMem_of_countable {S : Set ℝ} (hS : S.Countable) :
    ∃ r : ℝ, (0 < r ∧ r < 1) ∧ r ∉ S := by
  by_contra! hall
  linarith [Cardinal.Real.Ioo_countable_iff.mp (hS.mono (s₁ := Set.Ioo 0 1) fun r hr ↦ hall r hr)]

private lemma isClopen_preimage_Iio_of_notMem_range {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) {r : ℝ} (hr : r ∉ Set.range f) : IsClopen (f ⁻¹' Set.Iio r) := by
  refine ⟨?_, isOpen_Iio.preimage f.continuous⟩
  have heq : f ⁻¹' Set.Iio r = f ⁻¹' Set.Iic r := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Iic]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun h ↦ hr ⟨x, h⟩⟩
  exact heq ▸ isClosed_Iic.preimage f.continuous

private lemma countable_range_ite_insert {X α : Type*} {W : Set X} [DecidablePred (· ∈ W)]
    {S : Set α} (hS : S.Countable) {f : X → α} (hf : ∀ x ∈ W, f x ∈ S) (c : α) :
    (Set.range fun x ↦ if x ∈ W then f x else c).Countable :=
  (hS.insert c).mono <| by
    rintro _ ⟨x, rfl⟩; dsimp only; split_ifs with hx
    · exact Set.mem_insert_of_mem c (hf x hx)
    · exact Set.mem_insert c _

namespace IsCountableIntermediateRing

section IdempotentSplittingAndGelfand

variable {X : Type*} [TopologicalSpace X] (A : Subring C(X, ℝ)) [IsCountableIntermediateRing A]

/-- **Idempotent multiple splitting in $\Sigma_c(X)$**: for every topological space $X$, every
$A \in \Sigma_c(X)$, and every $f \in A$, there exists an idempotent element $e \in A$ such that
$f \mid e$ and $(1 - f) \mid (1 - e)$ in $A$. -/
theorem exists_isIdempotentElem_dvd (f : A) :
    ∃ e : A, IsIdempotentElem e ∧ f ∣ e ∧ (1 - f) ∣ (1 - e) := by
  classical
  obtain ⟨r, ⟨hr0, hr1⟩, hr_notMem⟩ :=
    exists_mem_Ioo_zero_one_notMem_of_countable (countable_range f)
  let W : Set X := f.1 ⁻¹' Set.Iio r
  have hW : IsClopen W := isClopen_preimage_Iio_of_notMem_range f.1 hr_notMem
  let eC : C(X, ℝ) := ⟨fun x ↦ if x ∈ W then 0 else 1,
    continuous_ite_of_isClopen hW continuousOn_const continuousOn_const⟩
  have he_mem : eC ∈ A := mem_of_mem_countableBoundedSubring
    ⟨countable_range_ite_insert (Set.countable_singleton 0) (fun _ _ ↦ rfl) 1,
      ContinuousMap.mem_boundedSubring_iff.mpr ⟨1, fun x ↦ by
        change |if x ∈ W then (0 : ℝ) else 1| ≤ 1; split_ifs <;> norm_num⟩⟩
  let e : A := ⟨eC, he_mem⟩
  have he_idem : IsIdempotentElem e := by
    ext x; change eC x * eC x = eC x; dsimp only [eC, ContinuousMap.coe_mk]; split_ifs <;> ring
  have hinv_f_cont : ContinuousOn (fun x : X ↦ (f.1 x)⁻¹) Wᶜ :=
    f.1.continuous.continuousOn.inv₀ fun x hxW ↦ (lt_of_lt_of_le hr0 (not_lt.mp hxW)).ne'
  let hC : C(X, ℝ) := ⟨fun x ↦ if x ∈ Wᶜ then (f.1 x)⁻¹ else 0,
    continuous_ite_of_isClopen hW.compl hinv_f_cont continuousOn_const⟩
  have hh_mem : hC ∈ A := mem_of_mem_countableBoundedSubring
    ⟨countable_range_ite_insert ((countable_range f).image Inv.inv)
        (fun x _ ↦ ⟨f.1 x, ⟨x, rfl⟩, rfl⟩) 0,
      ContinuousMap.mem_boundedSubring_iff.mpr ⟨r⁻¹, fun x ↦ by
        change |if x ∈ Wᶜ then (f.1 x)⁻¹ else (0 : ℝ)| ≤ r⁻¹; split_ifs with hxW
        · have hrx : r ≤ f.1 x := not_lt.mp hxW
          rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hr0 hrx))]; exact inv_anti₀ hr0 hrx
        · simp [le_of_lt (inv_pos.mpr hr0)]⟩⟩
  have hinv_sub_cont : ContinuousOn (fun x : X ↦ (1 - f.1 x)⁻¹) W :=
    ((continuousOn_const (c := (1 : ℝ))).sub f.1.continuous.continuousOn).inv₀ fun x hxW ↦
      (sub_pos.mpr (lt_trans (show f.1 x < r from hxW) hr1)).ne'
  let kC : C(X, ℝ) := ⟨fun x ↦ if x ∈ W then (1 - f.1 x)⁻¹ else 0,
    continuous_ite_of_isClopen hW hinv_sub_cont continuousOn_const⟩
  have hk_mem : kC ∈ A := mem_of_mem_countableBoundedSubring
    ⟨countable_range_ite_insert ((countable_range f).image fun t : ℝ ↦ (1 - t)⁻¹)
        (fun x _ ↦ ⟨f.1 x, ⟨x, rfl⟩, rfl⟩) 0,
      ContinuousMap.mem_boundedSubring_iff.mpr ⟨(1 - r)⁻¹, fun x ↦ by
        have h1r : 0 < 1 - r := sub_pos.mpr hr1
        change |if x ∈ W then (1 - f.1 x)⁻¹ else (0 : ℝ)| ≤ (1 - r)⁻¹; split_ifs with hxW
        · have hxr : 1 - r ≤ 1 - f.1 x := sub_le_sub_left (le_of_lt hxW) 1
          rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le h1r hxr))]; exact inv_anti₀ h1r hxr
        · simp [le_of_lt (inv_pos.mpr h1r)]⟩⟩
  refine ⟨e, he_idem, ⟨⟨hC, hh_mem⟩, ?_⟩, ⟨⟨kC, hk_mem⟩, ?_⟩⟩
  · ext x; change eC x = f.1 x * hC x; dsimp only [eC, hC, ContinuousMap.coe_mk]
    by_cases hxW : x ∈ W; · simp [hxW]
    simp [hxW, (mul_inv_cancel₀ (lt_of_lt_of_le hr0 (not_lt.mp hxW)).ne').symm]
  · ext x; change 1 - eC x = (1 - f.1 x) * kC x; dsimp only [eC, kC, ContinuousMap.coe_mk]
    split_ifs with hxW
    · rw [sub_zero]; exact (mul_inv_cancel₀ (sub_pos.mpr (lt_trans hxW hr1)).ne').symm
    · ring

/-- Every countable-range intermediate ring $A \in \Sigma_c(X)$ is a Gelfand ring: each prime
ideal of $A$ is contained in a unique maximal ideal of $A$. -/
instance instIsGelfandRing : Ring.IsGelfandRing A where
  unique_maximal_of_isPrime := by
    intro P M₁ M₂ hP hM₁ hM₂ hPM₁ hPM₂; by_contra hne
    have : M₁.IsMaximal := hM₁; have : M₂.IsMaximal := hM₂
    obtain ⟨a, haM₁, b, hbM₂, hab⟩ := Submodule.mem_sup.mp
      ((Ideal.isCoprime_of_isMaximal hne).sup_eq.symm ▸ Submodule.mem_top : (1 : A) ∈ M₁ ⊔ M₂)
    have h1a : 1 - a = b := (eq_sub_iff_add_eq'.mpr hab).symm
    obtain ⟨e, he_idem, ⟨h, he_eq⟩, ⟨k, h1e_eq⟩⟩ := exists_isIdempotentElem_dvd A a
    rcases hP.mem_or_mem ((show e * (1 - e) = 0 by rw [mul_sub, mul_one, he_idem.eq, sub_self]) ▸
      P.zero_mem) with heP | h1eP
    · have h1eM₂ : 1 - e ∈ M₂ := h1e_eq ▸ M₂.mul_mem_right k (h1a ▸ hbM₂)
      exact hM₂.ne_top (Ideal.eq_top_of_isUnit_mem M₂
        (add_sub_cancel e 1 ▸ M₂.add_mem (hPM₂ heP) h1eM₂) isUnit_one)
    · have heM₁ : e ∈ M₁ := he_eq ▸ M₁.mul_mem_right h haM₁
      exact hM₁.ne_top (Ideal.eq_top_of_isUnit_mem M₁
        (add_sub_cancel e 1 ▸ M₁.add_mem heM₁ (hPM₁ h1eP)) isUnit_one)

/-- The maximal spectrum `MaximalSpectrum A` of every $A \in \Sigma_c(X)$ is Hausdorff. -/
instance instT2SpaceMaximalSpectrum : T2Space (MaximalSpectrum A) :=
  MaximalSpectrum.t2Space_of_isGelfandRing A

end IdempotentSplittingAndGelfand

end IsCountableIntermediateRing

/-! ### 4. Countable-range zero sets $\mathcal{Z}_c(X)$ and zero-dimensional separation -/

section CountableZeroSets

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The family $\mathcal{Z}_c(X) := \{Z(f) \mid f \in C_c(X)\}$ of countable-range zero sets. -/
def countableZeroSets : Set (Set X) :=
  {Z : Set X | ∃ f ∈ countableRangeSubring X, f.zeroSet = Z}

variable (X) in
lemma countableZeroSets_def :
    countableZeroSets X = {Z : Set X | ∃ f ∈ countableRangeSubring X, f.zeroSet = Z} := rfl

@[simp, grind =] theorem mem_countableZeroSets_iff {Z : Set X} :
    Z ∈ countableZeroSets X ↔ ∃ f ∈ countableRangeSubring X, f.zeroSet = Z := Iff.rfl

/-- Inclusion $\mathcal{Z}_c(X) \subseteq \mathcal{Z}(X)$. -/
theorem countableZeroSets_subset_zeroSets : countableZeroSets X ⊆ TopologicalSpace.zeroSets X := by
  rintro Z ⟨f, _, rfl⟩; exact TopologicalSpace.mem_zeroSets_iff.mpr ⟨f, rfl⟩

/-- Every member of $\mathcal{Z}_c(X)$ is closed in $X$. -/
theorem isClosed_of_mem_countableZeroSets {Z : Set X} (hZ : Z ∈ countableZeroSets X) :
    IsClosed Z := TopologicalSpace.isClosed_of_mem_zeroSets (countableZeroSets_subset_zeroSets hZ)

/-- Every member of $\mathcal{Z}_c(X)$ is a $G_\delta$ subset of $X$. -/
theorem isGδ_of_mem_countableZeroSets {Z : Set X} (hZ : Z ∈ countableZeroSets X) : IsGδ Z :=
  TopologicalSpace.isGδ_of_mem_zeroSets (countableZeroSets_subset_zeroSets hZ)

/-- The empty set belongs to $\mathcal{Z}_c(X)$. -/
theorem empty_mem_countableZeroSets : (∅ : Set X) ∈ countableZeroSets X :=
  ⟨1, (countableRangeSubring X).one_mem, by ext x; simp⟩

/-- The whole space `Set.univ` belongs to $\mathcal{Z}_c(X)$. -/
theorem univ_mem_countableZeroSets : (Set.univ : Set X) ∈ countableZeroSets X :=
  ⟨0, (countableRangeSubring X).zero_mem, by ext x; simp⟩

/-- Binary union closure of $\mathcal{Z}_c(X)$: $Z_1 \cup Z_2 \in \mathcal{Z}_c(X)$. -/
theorem union_mem_countableZeroSets {Z₁ Z₂ : Set X} (h₁ : Z₁ ∈ countableZeroSets X)
    (h₂ : Z₂ ∈ countableZeroSets X) : Z₁ ∪ Z₂ ∈ countableZeroSets X := by
  rcases h₁ with ⟨f₁, hf₁, rfl⟩; rcases h₂ with ⟨f₂, hf₂, rfl⟩
  exact ⟨f₁ * f₂, (countableRangeSubring X).mul_mem hf₁ hf₂, ContinuousMap.zeroSet_mul f₁ f₂⟩

/-- Binary intersection closure of $\mathcal{Z}_c(X)$: $Z_1 \cap Z_2 \in \mathcal{Z}_c(X)$. -/
theorem inter_mem_countableZeroSets {Z₁ Z₂ : Set X} (h₁ : Z₁ ∈ countableZeroSets X)
    (h₂ : Z₂ ∈ countableZeroSets X) : Z₁ ∩ Z₂ ∈ countableZeroSets X := by
  rcases h₁ with ⟨f₁, hf₁, rfl⟩; rcases h₂ with ⟨f₂, hf₂, rfl⟩
  refine ⟨|f₁| + |f₂|, (countableRangeSubring X).add_mem
    (abs_mem_countableRangeSubring hf₁) (abs_mem_countableRangeSubring hf₂), ?_⟩
  ext x; simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.add_apply, ContinuousMap.abs_apply,
    Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨abs_eq_zero.mp (by linarith [abs_nonneg (f₁ x), abs_nonneg (f₂ x)]),
      abs_eq_zero.mp (by linarith [abs_nonneg (f₁ x), abs_nonneg (f₂ x)])⟩,
    fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩

/-- Every $Z \in \mathcal{Z}_c(X)$ is the zero set of a $[0, 1]$-valued function in
$C_c^*(X)$. -/
theorem exists_mem_countableBoundedSubring_zeroSet_eq {Z : Set X} (hZ : Z ∈ countableZeroSets X) :
    ∃ g ∈ countableBoundedSubring X, (∀ x : X, 0 ≤ g x ∧ g x ≤ 1) ∧ g.zeroSet = Z := by
  rcases hZ with ⟨f, hf, rfl⟩
  let g : C(X, ℝ) := |f| ⊓ ContinuousMap.const X 1
  have hg_bounds : ∀ x : X, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦
    ⟨le_inf (abs_nonneg (f x)) zero_le_one, inf_le_right⟩
  refine ⟨g, ⟨inf_mem_countableRangeSubring (abs_mem_countableRangeSubring hf)
    (const_mem_countableRangeSubring 1),
    ContinuousMap.mem_boundedSubring_iff.mpr ⟨1, fun x ↦ ?_⟩⟩, hg_bounds, ?_⟩
  · rw [abs_of_nonneg (hg_bounds x).1]; exact (hg_bounds x).2
  · ext x; simp only [ContinuousMap.mem_zeroSet_iff, g, ContinuousMap.inf_apply,
      ContinuousMap.abs_apply, ContinuousMap.const_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    rcases min_cases |f x| 1 with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact abs_eq_zero.mp (hmin.symm.trans h)
    · linarith

/-- For every $f \in A$ ($A \in \Sigma_c(X)$), $Z(f) \in \mathcal{Z}_c(X)$. -/
theorem IsCountableIntermediateRing.zeroSet_mem_countableZeroSets {A : Subring C(X, ℝ)}
    [IsCountableIntermediateRing A] (f : A) : f.1.zeroSet ∈ countableZeroSets X :=
  ⟨f.1, IsCountableIntermediateRing.mem_countableRangeSubring_of_mem f.2, rfl⟩

/-- For every $A \in \Sigma_c(X)$, $\{Z(f) \mid f \in A\} = \mathcal{Z}_c(X)$. -/
theorem IsCountableIntermediateRing.image_zeroSet_eq_countableZeroSets (A : Subring C(X, ℝ))
    [IsCountableIntermediateRing A] :
    {Z : Set X | ∃ f : A, f.1.zeroSet = Z} = countableZeroSets X := by
  ext Z; refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ IsCountableIntermediateRing.zeroSet_mem_countableZeroSets f,
    fun hZ ↦ ?_⟩
  obtain ⟨g, hg_mem, _, hgZ⟩ := exists_mem_countableBoundedSubring_zeroSet_eq hZ
  exact ⟨⟨g, IsCountableIntermediateRing.mem_of_mem_countableBoundedSubring hg_mem⟩, hgZ⟩

/-- Every clopen subset $W \subseteq X$ admits an indicator in $C_c^*(X)$ equal to $1$ on $W$,
equal to $0$ on $W^\complement$, and having zero set $W^\complement$. -/
theorem exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isClopen {W : Set X}
    (hW : IsClopen W) :
    ∃ f ∈ countableBoundedSubring X,
      (∀ x ∈ W, f x = 1) ∧ (∀ x ∈ Wᶜ, f x = 0) ∧ Set.range f ⊆ {0, 1} ∧ f.zeroSet = Wᶜ := by
  classical
  let f : C(X, ℝ) := ⟨fun x ↦ if x ∈ W then 1 else 0,
    continuous_ite_of_isClopen hW continuousOn_const continuousOn_const⟩
  have hrange : Set.range f ⊆ {0, 1} := by
    rintro _ ⟨x, rfl⟩; change (if x ∈ W then (1 : ℝ) else 0) ∈ ({0, 1} : Set ℝ); split_ifs <;> simp
  refine ⟨f, ⟨({0, 1} : Set ℝ).to_countable.mono hrange,
    ContinuousMap.mem_boundedSubring_iff.mpr ⟨1, fun x ↦ ?_⟩⟩,
    fun x hx ↦ by simp [f, hx], fun x (hx : x ∉ W) ↦ by simp [f, hx], hrange, ?_⟩
  · change |if x ∈ W then (1 : ℝ) else 0| ≤ 1; split_ifs <;> norm_num
  · ext x; change (if x ∈ W then (1 : ℝ) else 0) = 0 ↔ x ∉ W; split_ifs with hx <;> simp [hx]

/-- The complement of any clopen set belongs to $\mathcal{Z}_c(X)$. -/
theorem compl_mem_countableZeroSets_of_isClopen {W : Set X} (hW : IsClopen W) :
    Wᶜ ∈ countableZeroSets X := by
  obtain ⟨f, hf, _, _, _, hfZ⟩ := exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isClopen hW
  exact ⟨f, countableBoundedSubring_le_countableRangeSubring X hf, hfZ⟩

/-- Every clopen subset $W \subseteq X$ belongs to $\mathcal{Z}_c(X)$. -/
theorem mem_countableZeroSets_of_isClopen {W : Set X} (hW : IsClopen W) :
    W ∈ countableZeroSets X := by
  simpa only [compl_compl] using compl_mem_countableZeroSets_of_isClopen hW.compl

/-- **Countable-intersection closure of $\mathcal{Z}_c(X)$**: any countable intersection of sets in
`countableZeroSets X` belongs to `countableZeroSets X`. -/
theorem iInter_mem_countableZeroSets {Z : ℕ → Set X}
    (hZ : ∀ n, Z n ∈ countableZeroSets X) : (⋂ n, Z n) ∈ countableZeroSets X := by
  classical
  choose f hf_cnt hfZ using fun n ↦ mem_countableZeroSets_iff.mp (hZ n)
  let g : ℕ → C(X, ℝ) := fun n ↦ |f n| ⊓ ContinuousMap.const X (1 / ((n : ℝ) + 1))
  have hg_cnt : ∀ n, g n ∈ countableRangeSubring X := fun n ↦
    inf_mem_countableRangeSubring (abs_mem_countableRangeSubring (hf_cnt n))
      (const_mem_countableRangeSubring _)
  have hg_nonneg : ∀ n x, 0 ≤ g n x := fun n x ↦ by
    change 0 ≤ min |f n x| (1 / ((n : ℝ) + 1)); exact le_min (abs_nonneg (f n x)) (by positivity)
  have hg_le : ∀ n x, g n x ≤ 1 / ((n : ℝ) + 1) := fun _ _ ↦ inf_le_right
  have hg_tail : ∀ {N n : ℕ} (x : X), ¬ n < N + 1 → g n x ≤ 1 / ((N : ℝ) + 1) :=
    fun {N n} x hn ↦ by
      have hNn_nat : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (not_lt.mp hn : N + 1 ≤ n)
      exact (hg_le n x).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hbdd : ∀ x : X, BddAbove (Set.range fun n : ℕ ↦ g n x) := fun x ↦ ⟨1, by
    rintro _ ⟨n, rfl⟩; have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (hg_le n x).trans (div_le_one_of_le₀ hn1 (by positivity))⟩
  let FFun : X → ℝ := fun x ↦ ⨆ n : ℕ, g n x
  have hFFun_nonneg : ∀ x : X, 0 ≤ FFun x := fun x ↦ (hg_nonneg 0 x).trans (le_ciSup (hbdd x) 0)
  have hFFun_cont : Continuous FFun := by
    rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
    let FN : X → ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun n x ↦ g n x
    have hFN_cont : Continuous FN :=
      Continuous.finset_sup' Finset.nonempty_range_add_one fun n _ ↦ (g n).continuous
    have hFN_approx : ∀ x : X, FN x ≤ FFun x ∧ FFun x ≤ FN x + 1 / ((N : ℝ) + 1) := fun x ↦ by
      rw [show FN x = (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ g n x) from
        Finset.sup'_apply Finset.nonempty_range_add_one (fun n y ↦ g n y) x]
      refine ⟨Finset.sup'_le Finset.nonempty_range_add_one _ fun n _ ↦ le_ciSup (hbdd x) n,
        ciSup_le fun n ↦ ?_⟩
      by_cases hn : n < N + 1
      · have hle_FN : g n x ≤ _ := Finset.le_sup' (fun k ↦ g k x) (Finset.mem_range.mpr hn)
        linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
      · have h0_le : (0 : ℝ) ≤ _ := (hg_nonneg 0 x).trans
          (Finset.le_sup' (fun k ↦ g k x) (b := 0) (Finset.mem_range.mpr (Nat.succ_pos N)))
        linarith [hg_tail x hn]
    filter_upwards [Metric.tendsto_nhds.mp hFN_cont.continuousAt.tendsto (ε / 3) (by positivity)]
      with x hx
    have hnear : |FN x - FN x₀| < ε / 3 := by simpa [Real.dist_eq] using hx
    obtain ⟨h1x, h2x⟩ := hFN_approx x; obtain ⟨h1x₀, h2x₀⟩ := hFN_approx x₀
    rw [Real.dist_eq, abs_lt]; rw [abs_lt] at hnear; constructor <;> linarith
  let F : C(X, ℝ) := ⟨FFun, hFFun_cont⟩
  have hF_cnt : F ∈ countableRangeSubring X := by
    refine ((Set.countable_iUnion fun n ↦ hg_cnt n).insert 0).mono ?_
    rintro _ ⟨x, rfl⟩; change FFun x ∈ _; by_cases hFx0 : FFun x = 0
    · rw [hFx0]; exact Set.mem_insert 0 _
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (hFFun_nonneg x) (Ne.symm hFx0))
      let S : Finset ℕ := (Finset.range (N + 1)).filter (fun k ↦ 1 / ((N : ℝ) + 1) < g k x)
      have hS_ne : S.Nonempty := let ⟨k, hk⟩ := exists_lt_of_lt_ciSup hN
        ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by_contra fun hkN ↦ by linarith [hg_tail x hkN]), hk⟩⟩
      obtain ⟨k₀, hk₀S, hk₀_max⟩ := S.exists_max_image (fun k ↦ g k x) hS_ne
      have hFFun_eq : FFun x = g k₀ x := le_antisymm
        (ciSup_le fun n ↦ if hn_gt : 1 / ((N : ℝ) + 1) < g n x then
          hk₀_max n (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by_contra fun hnN ↦ by linarith [hg_tail x hnN]), hn_gt⟩)
        else (not_lt.mp hn_gt).trans (le_of_lt (Finset.mem_filter.mp hk₀S).2))
        (le_ciSup (hbdd x) k₀)
      exact Set.mem_insert_of_mem 0 (Set.mem_iUnion.mpr ⟨k₀, x, hFFun_eq.symm⟩)
  refine ⟨F, hF_cnt, ?_⟩
  ext x; simp only [ContinuousMap.mem_zeroSet_iff, Set.mem_iInter, F, ContinuousMap.coe_mk]
  refine ⟨fun hFx n ↦ ?_, fun hx ↦ le_antisymm (ciSup_le fun n ↦ ?_) (hFFun_nonneg x)⟩
  · have hgn0 : g n x = 0 :=
      le_antisymm ((le_ciSup (hbdd x) n).trans (le_of_eq hFx)) (hg_nonneg n x)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [← hfZ n, ContinuousMap.mem_zeroSet_iff]
    rcases min_cases |f n x| (1 / ((n : ℝ) + 1)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact abs_eq_zero.mp (hmin.symm.trans hgn0)
    · linarith [show g n x = min |f n x| (1 / ((n : ℝ) + 1)) from rfl]
  · have hfn0 : f n x = 0 := ContinuousMap.mem_zeroSet_iff.mp ((hfZ n).symm ▸ hx n)
    change min |f n x| (1 / ((n : ℝ) + 1)) ≤ 0; rw [hfn0, abs_zero, min_eq_left (by positivity)]

/-- **Clopen separation of disjoint countable-range zero sets**: if $Z_1, Z_2 \in
\mathcal{Z}_c(X)$ are disjoint, there exists a clopen subset $W \subseteq X$ with $Z_1 \subseteq W$
and `Disjoint Z₂ W`. -/
theorem exists_isClopen_subset_disjoint_of_mem_countableZeroSets {Z₁ Z₂ : Set X}
    (hZ₁ : Z₁ ∈ countableZeroSets X) (hZ₂ : Z₂ ∈ countableZeroSets X) (hdisj : Disjoint Z₁ Z₂) :
    ∃ W : Set X, IsClopen W ∧ Z₁ ⊆ W ∧ Disjoint Z₂ W := by
  rcases hZ₁ with ⟨f₁, hf₁, rfl⟩; rcases hZ₂ with ⟨f₂, hf₂, rfl⟩
  have hden_ne : ∀ x : X, (|f₁| + |f₂|) x ≠ 0 := fun x hsum ↦ by
    change |f₁ x| + |f₂ x| = 0 at hsum
    exact Set.disjoint_left.mp hdisj
      (abs_eq_zero.mp (by linarith [abs_nonneg (f₁ x), abs_nonneg (f₂ x)]))
      (abs_eq_zero.mp (by linarith [abs_nonneg (f₁ x), abs_nonneg (f₂ x)]))
  let q : C(X, ℝ) := ⟨fun x ↦ |f₁| x / (|f₁| + |f₂|) x,
    |f₁|.continuous.div (|f₁| + |f₂|).continuous hden_ne⟩
  have hq_cnt : q ∈ countableRangeSubring X :=
    div_mem_countableRangeSubring_of_forall_ne_zero (abs_mem_countableRangeSubring hf₁)
      ((countableRangeSubring X).add_mem (abs_mem_countableRangeSubring hf₁)
        (abs_mem_countableRangeSubring hf₂)) hden_ne
  obtain ⟨r, ⟨hr0, hr1⟩, hr_notMem⟩ := exists_mem_Ioo_zero_one_notMem_of_countable hq_cnt
  refine ⟨q ⁻¹' Set.Iio r, isClopen_preimage_Iio_of_notMem_range q hr_notMem,
    fun x hx₁ ↦ ?_, Set.disjoint_left.mpr fun x hx₂ hxW ↦ ?_⟩
  · have hfx₁ : f₁ x = 0 := hx₁
    change |f₁ x| / (|f₁ x| + |f₂ x|) < r; rw [hfx₁, abs_zero, zero_div]; exact hr0
  · have hfx₂ : f₂ x = 0 := hx₂
    have hfx₁ : f₁ x ≠ 0 := fun hx₁ ↦ Set.disjoint_left.mp hdisj hx₁ hx₂
    have hqx : q x = 1 := by
      change |f₁ x| / (|f₁ x| + |f₂ x|) = 1
      rw [hfx₂, abs_zero, add_zero, div_self (abs_ne_zero.mpr hfx₁)]
    have hlt : q x < r := hxW; linarith

/-- **Neighborhood divisibility in $C_c(X)$**: if $f, h \in C_c(X)$ satisfy
$Z(h) \subseteq \mathrm{int}(Z(f))$, then $h \mid f$ in `countableRangeSubring X`. -/
theorem dvd_of_zeroSet_subset_interior_zeroSet {f h : countableRangeSubring X}
    (hsub : h.1.zeroSet ⊆ interior f.1.zeroSet) : h ∣ f := by
  classical
  let kFun : X → ℝ := fun x ↦ f.1 x / h.1 x
  have hk_cont : Continuous kFun := by
    refine continuous_of_cover_nhds
      (s := fun b : Bool ↦ if b then interior f.1.zeroSet else h.1.zeroSetᶜ)
      (fun x ↦ if hx : x ∈ h.1.zeroSet then ⟨true, isOpen_interior.mem_nhds (hsub hx)⟩
        else ⟨false, h.1.isClosed_zeroSet.isOpen_compl.mem_nhds hx⟩) ?_
    rintro (_ | _)
    · change ContinuousOn kFun h.1.zeroSetᶜ
      exact f.1.continuous.continuousOn.div h.1.continuous.continuousOn fun _ hx ↦ hx
    · change ContinuousOn kFun (interior f.1.zeroSet)
      exact (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
        simp [kFun, show f.1 x = 0 from interior_subset hx]
  refine ⟨⟨⟨kFun, hk_cont⟩, countable_range_comp₂ f.2 h.2 (· / ·)⟩, ?_⟩
  ext x; change f.1 x = h.1 x * (f.1 x / h.1 x); by_cases hhx : h.1 x = 0
  · simp [hhx, show f.1 x = 0 from interior_subset (hsub hhx)]
  · exact (mul_div_cancel₀ (f.1 x) hhx).symm

end CountableZeroSets

section ZeroDimensionalSeparation

variable {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X]

/-- In a zero-dimensional space $X$, the complements of sets in `countableZeroSets X` form a
topological basis of $X$. -/
theorem isTopologicalBasis_compl_countableZeroSets :
    TopologicalSpace.IsTopologicalBasis (compl '' countableZeroSets X) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨Z, hZ, rfl⟩; exact (isClosed_of_mem_countableZeroSets hZ).isOpen_compl)
    fun x U hxU hUo ↦ ?_
  obtain ⟨V, hVc, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen hUo hxU
  exact ⟨V, ⟨Vᶜ, compl_mem_countableZeroSets_of_isClopen hVc, compl_compl V⟩, hxV, hVU⟩

/-- In a zero-dimensional space $X$, any compact set $K$ contained in an open set $U$ can be
separated from $U^\complement$ by a clopen set $W$ with $K \subseteq W \subseteq U$. -/
theorem exists_isClopen_of_isCompact_subset_isOpen {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) : ∃ W : Set X, IsClopen W ∧ K ⊆ W ∧ W ⊆ U := by
  choose V hV using fun x : K ↦ exists_isClopen_mem_of_isOpen hU (hKU x.2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun x ↦ (hV x).1.isOpen)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hV ⟨x, hx⟩).2.1⟩
  exact ⟨⋃ x ∈ s, V x, s.finite_toSet.isClopen_biUnion (fun x _ ↦ (hV x).1), hs,
    Set.iUnion₂_subset fun x _ ↦ (hV x).2.2⟩

/-- **Compact-open `{0, 1}`-separation in $C_c^*(X)$**: on a zero-dimensional space $X$, if
$K \subseteq U$ with $K$ compact and $U$ open, there exists $f \in C_c^*(X)$ equal to $0$ on $K$,
equal to $1$ on $U^\complement$, and satisfying $\mathrm{range}(f) \subseteq \{0, 1\}$. -/
theorem exists_mem_countableBoundedSubring_eq_zero_eq_one_of_isCompact {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f ∈ countableBoundedSubring X,
      (∀ x ∈ K, f x = 0) ∧ (∀ x ∈ Uᶜ, f x = 1) ∧ Set.range f ⊆ {0, 1} := by
  obtain ⟨W, hWc, hKW, hWU⟩ := exists_isClopen_of_isCompact_subset_isOpen hK hU hKU
  obtain ⟨f, hf, hf1, hf0, hrange, _⟩ :=
    exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isClopen hWc.compl
  exact ⟨f, hf, fun x hxK ↦ hf0 x (not_not.mpr (hKW hxK)),
    fun x hxUc ↦ hf1 x fun hxW ↦ hxUc (hWU hxW), hrange⟩

/-- **Point-open `{0, 1}`-separation in $C_c^*(X)$**: on a zero-dimensional space $X$, if $U$ is an
open neighborhood of $x \in X$, there exists $f \in C_c^*(X)$ with $f(x) = 1$, $f = 0$ on
$U^\complement$, and $\mathrm{range}(f) \subseteq \{0, 1\}$. -/
theorem exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isOpen {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) :
    ∃ f ∈ countableBoundedSubring X,
      f x = 1 ∧ (∀ y ∈ Uᶜ, f y = 0) ∧ Set.range f ⊆ {0, 1} := by
  obtain ⟨W, hWc, hxW, hWU⟩ := exists_isClopen_mem_of_isOpen hU hx
  obtain ⟨f, hf, hf1, hf0, hrange, _⟩ :=
    exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isClopen hWc
  exact ⟨f, hf, hf1 x hxW, fun y hyUc ↦ hf0 y fun hyW ↦ hyUc (hWU hyW), hrange⟩

end ZeroDimensionalSeparation

end Papers.arxiv_1912_01826
