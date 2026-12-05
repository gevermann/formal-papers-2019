module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Gadgil, "Homogeneous length
   functions on Groups: Intertwined computer & human proofs", arXiv:1904.05214 (v1),
   https://arxiv.org/abs/1904.05214. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TauCeti.Analysis.Normed.Group.ConjInvariant

import Mathlib.Analysis.Normed.Module.Basic

/-!
# Homogeneous Pseudo-Length Functions and Free Group Preliminaries

Basic definitions from Section 1 of Siddhartha Gadgil, *"Homogeneous length functions on Groups:
Intertwined computer & human proofs"* (`arXiv:1904.05214v1`).

We build directly on Mathlib's `GroupSeminorm` (pseudo-length functions), `GroupNorm` (positive
length functions), and TauCeti's `GroupSeminorm.IsConjInvariant` (conjugacy invariance).

## Main declarations

- `Papers.arxiv_1904_05214.IsHomogeneous`: homogeneity `ℓ (g ^ n) = n * ℓ g` for `n : ℕ`
  (equivalently `ℓ (g ^ k) = |k| * ℓ g` for `k : ℤ`), repairing the sign omission in the source.
- `Papers.arxiv_1904_05214.normSeminormOfModule`,
  `Papers.arxiv_1904_05214.normOfModule`: homogeneous, conjugacy-invariant pseudo-lengths and
  length functions induced by real normed vector spaces, with concrete $\mathbb{R}^2$ instances
  `l1R2` and `l2R2`.
- `Papers.arxiv_1904_05214.genA`, `Papers.arxiv_1904_05214.genB`,
  `Papers.arxiv_1904_05214.commAB`, `Papers.arxiv_1904_05214.IsNormalized`: the free group on
  two generators, its commutator, and normalized pseudo-lengths.
- `Papers.arxiv_1904_05214.ExistsHomogConjInvLength`: existence question for a homogeneous,
  conjugacy-invariant length function on `FreeGroup (Fin 2)`.
- `Papers.arxiv_1904_05214.IsSignedZHomogeneous`,
  `Papers.arxiv_1904_05214.eq_zero_of_isSignedZHomogeneous`: proof that the literal signed
  $\mathbb{Z}$-homogeneity condition collapses every group seminorm to zero and fails on `l1R2`
  and `l2R2`.

## Source correspondence

- `main.tex:113-120` (Definition 1.1, pseudo-length function): `GroupSeminorm G`.
- `main.tex:122-124` (Definition 1.2, conjugacy invariance): `GroupSeminorm.IsConjInvariant`.
- `main.tex:128-130` (Definition 1.3, homogeneity): `IsHomogeneous` (and signed-exponent analysis
  `IsSignedZHomogeneous`).
- `main.tex:132-134` (Definition 1.4, length function): `GroupNorm G`.
- `main.tex:136` (norms on vector spaces and $\mathbb{R}^2$): `normOfModule`, `l1R2`, `l2R2`.
- `main.tex:140-157` (Question 1.5): `genA`, `genB`, `commAB`, `ExistsHomogConjInvLength`.
- `main.tex:167` (normalized pseudo-length): `IsNormalized`.

## Formalization notes

- Definition 1.3 (`main.tex:128-130`): Literal integer homogeneity `l(g^n) = n * l(g)` for `n : ℤ`
  forces `l = 0` by `n = -1` and symmetry `l(g⁻¹) = l(g)`, contradicting `main.tex:136` (`l1R2`,
  `l2R2`). Formalized with `n : ℕ` (equivalently `|k| * l(g)` for `k : ℤ`), with counterexamples
  `not_isSignedZHomogeneous_l1R2` and `not_isSignedZHomogeneous_l2R2`.
-/

public section

namespace Papers.arxiv_1904_05214

open scoped commutatorElement

section Homogeneity

variable {G H : Type*} [Group G] [Group H]

/-- A group seminorm `ℓ` is homogeneous if `ℓ (g ^ n) = (n : ℝ) * ℓ g` for every `g : G` and
`n : ℕ` (equivalently `ℓ (g ^ k) = |(k : ℝ)| * ℓ g` for every `k : ℤ`). -/
def IsHomogeneous (ℓ : GroupSeminorm G) : Prop :=
  ∀ (g : G) (n : ℕ), ℓ (g ^ n) = (n : ℝ) * ℓ g

/-- Definitional unfolding of `IsHomogeneous`. -/
theorem isHomogeneous_def (ℓ : GroupSeminorm G) :
    IsHomogeneous ℓ = ∀ (g : G) (n : ℕ), ℓ (g ^ n) = (n : ℝ) * ℓ g := by
  rw [IsHomogeneous]

/-- Characterization of `IsHomogeneous` via natural-number powers. -/
@[simp, grind =]
theorem isHomogeneous_iff {ℓ : GroupSeminorm G} :
    IsHomogeneous ℓ ↔ ∀ (g : G) (n : ℕ), ℓ (g ^ n) = (n : ℝ) * ℓ g :=
  Iff.rfl

/-- Natural-power homogeneity for a homogeneous group seminorm. -/
theorem IsHomogeneous.map_pow {ℓ : GroupSeminorm G} (hℓ : IsHomogeneous ℓ) (g : G) (n : ℕ) :
    ℓ (g ^ n) = (n : ℝ) * ℓ g :=
  hℓ g n

/-- Integer-power homogeneity with absolute value `ℓ (g ^ k) = |(k : ℝ)| * ℓ g`. -/
theorem IsHomogeneous.map_zpow {ℓ : GroupSeminorm G} (hℓ : IsHomogeneous ℓ) (g : G) (k : ℤ) :
    ℓ (g ^ k) = |(k : ℝ)| * ℓ g := by
  cases k with
  | ofNat n =>
    simp [hℓ.map_pow g n]
  | negSucc n =>
    rw [zpow_negSucc, map_inv_eq_map, hℓ.map_pow g (n + 1)]
    have hneg : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      simp [Int.negSucc_eq]
    rw [hneg, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Equivalence between natural-number homogeneity and absolute-value integer homogeneity. -/
theorem isHomogeneous_iff_zpow {ℓ : GroupSeminorm G} :
    IsHomogeneous ℓ ↔ ∀ (g : G) (k : ℤ), ℓ (g ^ k) = |(k : ℝ)| * ℓ g := by
  refine ⟨fun hℓ g k ↦ hℓ.map_zpow g k, fun h g n ↦ ?_⟩
  simpa using h g n

/-- Every torsion element has zero value under a homogeneous group seminorm. -/
theorem IsHomogeneous.map_eq_zero_of_isOfFinOrder {ℓ : GroupSeminorm G} (hℓ : IsHomogeneous ℓ)
    {g : G} (hg : IsOfFinOrder g) : ℓ g = 0 := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have h1 : (n : ℝ) * ℓ g = 0 := by
    rw [← hℓ.map_pow g n, hgn, map_one_eq_zero]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact (mul_eq_zero.mp h1).resolve_left hn0

/-- The zero group seminorm is homogeneous. -/
theorem isHomogeneous_zero : IsHomogeneous (0 : GroupSeminorm G) := by
  intro g n
  simp

/-- The zero group seminorm is conjugation invariant. -/
theorem isConjInvariant_zero : (0 : GroupSeminorm G).IsConjInvariant := by
  rw [GroupSeminorm.isConjInvariant_iff]
  intro g h
  simp

/-- Pullback of a homogeneous group seminorm along a monoid homomorphism is homogeneous. -/
theorem IsHomogeneous.comp {ℓ : GroupSeminorm G} (hℓ : IsHomogeneous ℓ) (f : H →* G) :
    IsHomogeneous (ℓ.comp f) := by
  intro h n
  simp [map_pow, hℓ.map_pow]

/-- Nonnegative scalar multiples preserve homogeneity. -/
theorem IsHomogeneous.smul {ℓ : GroupSeminorm G} (hℓ : IsHomogeneous ℓ) (r : NNReal) :
    IsHomogeneous (r • ℓ) := by
  intro g n
  simp [hℓ.map_pow]

/-- Sums of homogeneous group seminorms are homogeneous. -/
theorem IsHomogeneous.add {ℓ₁ ℓ₂ : GroupSeminorm G} (h₁ : IsHomogeneous ℓ₁)
    (h₂ : IsHomogeneous ℓ₂) : IsHomogeneous (ℓ₁ + ℓ₂) := by
  intro g n
  simp [h₁.map_pow, h₂.map_pow]
  ring

/-- Pointwise maxima of homogeneous group seminorms are homogeneous. -/
theorem IsHomogeneous.sup {ℓ₁ ℓ₂ : GroupSeminorm G} (h₁ : IsHomogeneous ℓ₁)
    (h₂ : IsHomogeneous ℓ₂) : IsHomogeneous (ℓ₁ ⊔ ℓ₂) := by
  intro g n
  simp [h₁.map_pow, h₂.map_pow, mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]

/-- Pointwise suprema of bounded nonempty sets of conjugation-invariant seminorms remain
conjugation invariant. -/
theorem isConjInvariant_sSup {s : Set (GroupSeminorm G)} (hne : s.Nonempty)
    (hbdd : BddAbove s) (hs : ∀ ℓ ∈ s, ℓ.IsConjInvariant) :
    (sSup s).IsConjInvariant := by
  classical
  have : Nonempty s := hne.to_subtype
  rw [GroupSeminorm.isConjInvariant_iff]
  intro g h
  simp only [GroupSeminorm.coe_sSup_apply hbdd]
  refine congr_arg iSup (funext fun p ↦ ?_)
  exact (hs p.1 p.2).map_conj g h

/-- Pointwise suprema of bounded nonempty sets of homogeneous seminorms remain homogeneous. -/
theorem isHomogeneous_sSup {s : Set (GroupSeminorm G)} (hne : s.Nonempty)
    (hbdd : BddAbove s) (hs : ∀ ℓ ∈ s, IsHomogeneous ℓ) :
    IsHomogeneous (sSup s) := by
  classical
  have : Nonempty s := hne.to_subtype
  intro g n
  simp only [GroupSeminorm.coe_sSup_apply hbdd]
  have heq : (fun p : s ↦ p.1 (g ^ n)) = fun p : s ↦ (n : ℝ) * p.1 g :=
    funext fun p ↦ (hs p.1 p.2).map_pow g n
  rw [heq, ← Real.mul_iSup_of_nonneg (Nat.cast_nonneg n)]

end Homogeneity

section VectorSpaceNorms

/-- Pseudo-length on the multiplicative additive group of a real seminormed vector space. -/
def normSeminormOfModule (V : Type*) [SeminormedAddCommGroup V] :
    GroupSeminorm (Multiplicative V) where
  toFun v := ‖Multiplicative.toAdd v‖
  map_one' := by simp
  mul_le' x y := norm_add_le _ _
  inv' x := by simp

/-- Evaluation lemma for `normSeminormOfModule`. -/
@[simp]
theorem normSeminormOfModule_apply {V : Type*} [SeminormedAddCommGroup V]
    (v : Multiplicative V) :
    normSeminormOfModule V v = ‖Multiplicative.toAdd v‖ := by
  rfl

/-- Any pseudo-length induced by a seminormed vector space is conjugation invariant. -/
theorem isConjInvariant_normSeminormOfModule (V : Type*) [SeminormedAddCommGroup V] :
    (normSeminormOfModule V).IsConjInvariant :=
  GroupSeminorm.isConjInvariant_of_commGroup _

/-- Any pseudo-length induced by a real normed space is homogeneous. -/
theorem isHomogeneous_normSeminormOfModule (V : Type*) [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] :
    IsHomogeneous (normSeminormOfModule V) := by
  intro v n
  simp only [normSeminormOfModule_apply, toAdd_pow]
  rw [← Nat.cast_smul_eq_nsmul ℝ n (Multiplicative.toAdd v), norm_smul, Real.norm_natCast]

/-- Length function on the multiplicative additive group of a real normed vector space. -/
def normOfModule (V : Type*) [NormedAddCommGroup V] :
    GroupNorm (Multiplicative V) where
  toGroupSeminorm := normSeminormOfModule V
  eq_one_of_map_eq_zero' v hv := by
    have h0 : Multiplicative.toAdd v = 0 := norm_eq_zero.mp hv
    exact Multiplicative.toAdd.injective (by simpa using h0)

/-- Evaluation lemma for `normOfModule`. -/
@[simp]
theorem normOfModule_apply {V : Type*} [NormedAddCommGroup V] (v : Multiplicative V) :
    normOfModule V v = ‖Multiplicative.toAdd v‖ := by
  rfl

/-- Any length function induced by a real normed space is conjugation invariant. -/
theorem isConjInvariant_normOfModule (V : Type*) [NormedAddCommGroup V] :
    (normOfModule V).toGroupSeminorm.IsConjInvariant :=
  GroupSeminorm.isConjInvariant_of_commGroup _

/-- Any length function induced by a real normed space is homogeneous. -/
theorem isHomogeneous_normOfModule (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsHomogeneous (normOfModule V).toGroupSeminorm :=
  isHomogeneous_normSeminormOfModule V

/-- The $\ell^1$ length function $l_1(x, y) = |x| + |y|$ on $\mathbb{R}^2$. -/
noncomputable def l1R2 : GroupNorm (Multiplicative (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :=
  normOfModule (PiLp 1 (fun _ : Fin 2 ↦ ℝ))

/-- Formula for `l1R2` in coordinates. -/
@[simp]
theorem l1R2_apply (v : Multiplicative (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :
    l1R2 v = |Multiplicative.toAdd v 0| + |Multiplicative.toAdd v 1| := by
  have h : ‖Multiplicative.toAdd v‖ = ∑ i : Fin 2, ‖Multiplicative.toAdd v i‖ :=
    PiLp.norm_eq_of_L1 (Multiplicative.toAdd v)
  simpa [l1R2, Fin.sum_univ_two, Real.norm_eq_abs] using h

/-- `l1R2` is conjugation invariant. -/
theorem isConjInvariant_l1R2 : l1R2.toGroupSeminorm.IsConjInvariant :=
  isConjInvariant_normOfModule _

/-- `l1R2` is homogeneous. -/
theorem isHomogeneous_l1R2 : IsHomogeneous l1R2.toGroupSeminorm :=
  isHomogeneous_normOfModule _

/-- The $\ell^2$ Euclidean length function $l_2(x, y) = \sqrt{x^2 + y^2}$ on $\mathbb{R}^2$. -/
noncomputable def l2R2 : GroupNorm (Multiplicative (EuclideanSpace ℝ (Fin 2))) :=
  normOfModule (EuclideanSpace ℝ (Fin 2))

/-- Formula for `l2R2` in coordinates. -/
@[simp]
theorem l2R2_apply (v : Multiplicative (EuclideanSpace ℝ (Fin 2))) :
    l2R2 v = Real.sqrt ((Multiplicative.toAdd v 0) ^ 2 + (Multiplicative.toAdd v 1) ^ 2) := by
  have h : ‖Multiplicative.toAdd v‖ = Real.sqrt (∑ i : Fin 2, ‖Multiplicative.toAdd v i‖ ^ 2) :=
    PiLp.norm_eq_of_L2 (Multiplicative.toAdd v)
  simpa [l2R2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h

/-- `l2R2` is conjugation invariant. -/
theorem isConjInvariant_l2R2 : l2R2.toGroupSeminorm.IsConjInvariant :=
  isConjInvariant_normOfModule _

/-- `l2R2` is homogeneous. -/
theorem isHomogeneous_l2R2 : IsHomogeneous l2R2.toGroupSeminorm :=
  isHomogeneous_normOfModule _

end VectorSpaceNorms

section FreeGroupTwo

/-- First generator $\alpha$ of the free group on two generators `FreeGroup (Fin 2)`. -/
def genA : FreeGroup (Fin 2) :=
  FreeGroup.of 0

/-- Second generator $\beta$ of the free group on two generators `FreeGroup (Fin 2)`. -/
def genB : FreeGroup (Fin 2) :=
  FreeGroup.of 1

/-- Commutator $\alpha\beta\alpha^{-1}\beta^{-1}$ of the two generators. -/
def commAB : FreeGroup (Fin 2) :=
  ⁅genA, genB⁆

/-- Definitional unfolding of `genA`. -/
theorem genA_def : genA = FreeGroup.of (0 : Fin 2) := by
  rfl

/-- Definitional unfolding of `genB`. -/
theorem genB_def : genB = FreeGroup.of (1 : Fin 2) := by
  rfl

/-- Definitional unfolding of `commAB`. -/
theorem commAB_def : commAB = ⁅genA, genB⁆ := by
  rfl

/-- Expanded product form $\alpha\beta\alpha^{-1}\beta^{-1}$ of `commAB`. -/
theorem commAB_eq_mul : commAB = genA * genB * genA⁻¹ * genB⁻¹ := by
  rw [commAB_def, commutatorElement_def]

/-- Reduced word of `genA`. -/
@[simp]
theorem toWord_genA : genA.toWord = [(0, true)] := by
  rw [genA_def, FreeGroup.toWord_of]

/-- Reduced word of `genB`. -/
@[simp]
theorem toWord_genB : genB.toWord = [(1, true)] := by
  rw [genB_def, FreeGroup.toWord_of]

/-- Reduced word of `commAB`. -/
@[simp]
theorem toWord_commAB :
    commAB.toWord = [(0, true), (1, true), (0, false), (1, false)] := by
  rw [commAB_def, genA_def, genB_def]
  decide

/-- A pseudo-length on `FreeGroup (Fin 2)` is normalized if the generators have length at most
`1` (and hence their inverses also have length at most `1`). -/
def IsNormalized (ℓ : GroupSeminorm (FreeGroup (Fin 2))) : Prop :=
  ℓ genA ≤ 1 ∧ ℓ genB ≤ 1

/-- Definitional unfolding of `IsNormalized`. -/
theorem isNormalized_def (ℓ : GroupSeminorm (FreeGroup (Fin 2))) :
    IsNormalized ℓ = (ℓ genA ≤ 1 ∧ ℓ genB ≤ 1) := by
  rfl

/-- Characterization of `IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {ℓ : GroupSeminorm (FreeGroup (Fin 2))} :
    IsNormalized ℓ ↔ ℓ genA ≤ 1 ∧ ℓ genB ≤ 1 :=
  Iff.rfl

/-- Characterization of `IsNormalized` including both generators and their inverses. -/
theorem isNormalized_iff_gens_and_inv {ℓ : GroupSeminorm (FreeGroup (Fin 2))} :
    IsNormalized ℓ ↔ ℓ genA ≤ 1 ∧ ℓ genB ≤ 1 ∧ ℓ genA⁻¹ ≤ 1 ∧ ℓ genB⁻¹ ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2, ?_, ?_⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  · simpa using h.1
  · simpa using h.2

/-- Bound on `genA` from normalization. -/
theorem IsNormalized.apply_genA_le {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ : IsNormalized ℓ) : ℓ genA ≤ 1 :=
  hℓ.1

/-- Bound on `genB` from normalization. -/
theorem IsNormalized.apply_genB_le {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ : IsNormalized ℓ) : ℓ genB ≤ 1 :=
  hℓ.2

/-- A normalized pseudo-length on `FreeGroup (Fin 2)` is at most `1` on any generator or inverse
letter. -/
theorem IsNormalized.apply_mk_singleton_le {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ : IsNormalized ℓ) (a : Fin 2) (b : Bool) :
    ℓ (FreeGroup.mk [(a, b)]) ≤ 1 := by
  fin_cases a <;> cases b <;> dsimp
  · rw [show ([(0, false)] : List (Fin 2 × Bool)) = FreeGroup.invRev [(0, true)] by rfl,
      ← FreeGroup.inv_mk, map_inv_eq_map]
    simpa [FreeGroup.of, genA_def] using hℓ.1
  · simpa [FreeGroup.of, genA_def] using hℓ.1
  · rw [show ([(1, false)] : List (Fin 2 × Bool)) = FreeGroup.invRev [(1, true)] by rfl,
      ← FreeGroup.inv_mk, map_inv_eq_map]
    simpa [FreeGroup.of, genB_def] using hℓ.2
  · simpa [FreeGroup.of, genB_def] using hℓ.2

/-- A normalized pseudo-length on `FreeGroup (Fin 2)` is bounded above by the word length of
any representing list of letters. -/
theorem IsNormalized.apply_mk_le_length {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ : IsNormalized ℓ) (L : List (Fin 2 × Bool)) :
    ℓ (FreeGroup.mk L) ≤ (L.length : ℝ) := by
  induction L with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one_eq_zero]
    simp
  | cons p L ih =>
    have hmul : FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk, List.singleton_append]
    rw [hmul, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      ℓ (FreeGroup.mk [p] * FreeGroup.mk L)
        ≤ ℓ (FreeGroup.mk [p]) + ℓ (FreeGroup.mk L) := map_mul_le_add ℓ _ _
      _ ≤ 1 + (L.length : ℝ) := add_le_add (hℓ.apply_mk_singleton_le p.1 p.2) ih
      _ = (L.length : ℝ) + 1 := add_comm _ _

/-- A normalized pseudo-length on `FreeGroup (Fin 2)` is bounded above by the reduced word
length `FreeGroup.norm`. -/
theorem IsNormalized.apply_le_norm {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ : IsNormalized ℓ) (g : FreeGroup (Fin 2)) :
    ℓ g ≤ (FreeGroup.norm g : ℝ) := by
  have hmk : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
  simpa [FreeGroup.norm, hmk] using hℓ.apply_mk_le_length g.toWord

/-- The zero pseudo-length is normalized. -/
theorem isNormalized_zero : IsNormalized (0 : GroupSeminorm (FreeGroup (Fin 2))) := by
  simp

/-- Pointwise suprema of bounded nonempty sets of normalized pseudo-lengths remain normalized. -/
theorem isNormalized_sSup {s : Set (GroupSeminorm (FreeGroup (Fin 2)))} (hne : s.Nonempty)
    (hbdd : BddAbove s) (hs : ∀ ℓ ∈ s, IsNormalized ℓ) :
    IsNormalized (sSup s) := by
  classical
  have : Nonempty s := hne.to_subtype
  rw [isNormalized_iff]
  refine ⟨?_, ?_⟩
  · simp only [GroupSeminorm.coe_sSup_apply hbdd]
    exact ciSup_le fun p ↦ (hs p.1 p.2).1
  · simp only [GroupSeminorm.coe_sSup_apply hbdd]
    exact ciSup_le fun p ↦ (hs p.1 p.2).2

/-- Question 1.5: does there exist a homogeneous, conjugacy-invariant length
function on `FreeGroup (Fin 2)`? -/
def ExistsHomogConjInvLength : Prop :=
  ∃ ℓ : GroupNorm (FreeGroup (Fin 2)),
    ℓ.toGroupSeminorm.IsConjInvariant ∧ IsHomogeneous ℓ.toGroupSeminorm

/-- Definitional unfolding of `ExistsHomogConjInvLength`. -/
theorem existsHomogConjInvLength_def :
    ExistsHomogConjInvLength =
      (∃ ℓ : GroupNorm (FreeGroup (Fin 2)),
        ℓ.toGroupSeminorm.IsConjInvariant ∧ IsHomogeneous ℓ.toGroupSeminorm) := by
  rfl

/-- Characterization of `ExistsHomogConjInvLength`. -/
@[simp, grind =]
theorem existsHomogConjInvLength_iff :
    ExistsHomogConjInvLength ↔
      ∃ ℓ : GroupNorm (FreeGroup (Fin 2)),
        ℓ.toGroupSeminorm.IsConjInvariant ∧ IsHomogeneous ℓ.toGroupSeminorm :=
  Iff.rfl

end FreeGroupTwo

section SignedZHomogeneity

/-- Literal signed integer-power condition `ℓ (g ^ k) = (k : ℝ) * ℓ g` for all `k : ℤ` from
the literal wording of the homogeneity definition in `main.tex:128-130`. -/
def IsSignedZHomogeneous {G : Type*} [Group G] (ℓ : GroupSeminorm G) : Prop :=
  ∀ (g : G) (k : ℤ), ℓ (g ^ k) = (k : ℝ) * ℓ g

/-- Definitional unfolding of `IsSignedZHomogeneous`. -/
theorem isSignedZHomogeneous_def {G : Type*} [Group G] (ℓ : GroupSeminorm G) :
    IsSignedZHomogeneous ℓ = ∀ (g : G) (k : ℤ), ℓ (g ^ k) = (k : ℝ) * ℓ g := by
  rfl

/-- Any group seminorm satisfying `IsSignedZHomogeneous` vanishes identically, since taking
`k = -1` together with symmetry `ℓ g⁻¹ = ℓ g` yields `ℓ g = -ℓ g`. -/
theorem eq_zero_of_isSignedZHomogeneous {G : Type*} [Group G] {ℓ : GroupSeminorm G}
    (hℓ : IsSignedZHomogeneous ℓ) (g : G) : ℓ g = 0 := by
  have hneg := hℓ g (-1)
  simp only [zpow_neg_one, map_inv_eq_map, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hneg
  linarith

/-- Counterexample showing that `l1R2` (`main.tex:136`) fails the literal signed `ℤ`-homogeneity
condition `IsSignedZHomogeneous` (`main.tex:128-130`). -/
theorem not_isSignedZHomogeneous_l1R2 :
    ¬ IsSignedZHomogeneous l1R2.toGroupSeminorm := by
  intro h
  let v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
  have hv0 : l1R2 (Multiplicative.ofAdd v) = 0 :=
    eq_zero_of_isSignedZHomogeneous h (Multiplicative.ofAdd v)
  have hv1 : l1R2 (Multiplicative.ofAdd v) = 1 := by
    simp [v]
  linarith

/-- Counterexample showing that `l2R2` (`main.tex:136`) fails the literal signed `ℤ`-homogeneity
condition `IsSignedZHomogeneous` (`main.tex:128-130`). -/
theorem not_isSignedZHomogeneous_l2R2 :
    ¬ IsSignedZHomogeneous l2R2.toGroupSeminorm := by
  intro h
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv0 : l2R2 (Multiplicative.ofAdd v) = 0 :=
    eq_zero_of_isSignedZHomogeneous h (Multiplicative.ofAdd v)
  have hv1 : l2R2 (Multiplicative.ofAdd v) = 1 := by
    simp [v]
  linarith

end SignedZHomogeneity

end Papers.arxiv_1904_05214
