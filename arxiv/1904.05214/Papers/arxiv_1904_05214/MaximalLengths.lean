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

public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_1904_05214.Basic

/-!
# Maximal Pseudo-Length Functions and Homogeneity Sequences

Formalization of Sections 3.1–3.4 and Footnote 3 of Siddhartha Gadgil, *"Homogeneous length
functions on Groups: Intertwined computer & human proofs"* (`arXiv:1904.05214v1`).

## Main declarations

- `Papers.arxiv_1904_05214.wordNormSeminorm`: reduced-word length on `FreeGroup (Fin 2)` as a
  `GroupSeminorm`, bounding every normalized pseudo-length.
- `Papers.arxiv_1904_05214.homogConjInvPseudoLengths`,
  `Papers.arxiv_1904_05214.conjInvPseudoLengths`,
  `Papers.arxiv_1904_05214.elemBoundPseudoLengths`: sets of admissible pseudo-lengths.
- `Papers.arxiv_1904_05214.maxHomogSeminorm`, `Papers.arxiv_1904_05214.maxHomogLength`:
  maximal normalized, conjugacy-invariant, homogeneous pseudo-length $l_h$.
- `Papers.arxiv_1904_05214.maxConjSeminorm`, `Papers.arxiv_1904_05214.maxConjLength`:
  maximal normalized, conjugacy-invariant pseudo-length $l_c$.
- `Papers.arxiv_1904_05214.maxElemBoundSeminorm`,
  `Papers.arxiv_1904_05214.maxElemBoundLength`: maximal normalized, conjugacy-invariant
  pseudo-length $l_b(\cdot; B)$ with elementary bounds $B$.
- `Papers.arxiv_1904_05214.maxElemBoundLength_zero_bounds_eq_zero_iff`: word-problem
  equivalence via `PresentedGroup`.
- `Papers.arxiv_1904_05214.IsAdmissibleBounds`, `Papers.arxiv_1904_05214.homogSeqStep`,
  `Papers.arxiv_1904_05214.homogSeqBounds`, `Papers.arxiv_1904_05214.homogSeqState`:
  admissible elementary bounds and inductive bounds from homogeneity pair sequences.

## Source correspondence

- `main.tex:239-243` (Section 3.1, $l_h$): `homogConjInvPseudoLengths`, `maxHomogSeminorm`,
  `maxHomogLength`, `maxHomogLength_eq_zero_iff`,
  `not_existsHomogConjInvLength_of_maxHomogLength_commAB_eq_zero`.
- `main.tex:245-251` (Section 3.2, $\mathcal{L}_c$, $l_c$): `conjInvPseudoLengths`,
  `maxConjSeminorm`, `maxConjLength`, `maxHomogLength_le_maxConjLength`.
- `main.tex:253-266` (Section 3.3, $l_b$, admissibility): `elemBoundPseudoLengths`,
  `maxElemBoundSeminorm`, `maxElemBoundLength`, `IsAdmissibleBounds`,
  `maxHomogLength_le_maxElemBoundLength`, `isAdmissibleBounds_map_conjUpperBound`.
- `main.tex:261` (Footnote 3, word problem): `maxElemBoundLength_zero_bounds_eq_zero_iff`.
- `main.tex:268-303` (Section 3.4): `homogSeqStep`, `homogSeqBounds`,
  `homogSeqState`, `isAdmissibleBounds_homogSeqState`, `maxHomogLength_le_homogSeqState_upper`.
-/

public section

namespace Papers.arxiv_1904_05214

section WordNormUpperBound

/-- The reduced-word length on `FreeGroup (Fin 2)` packaged as a `GroupSeminorm`. -/
def wordNormSeminorm : GroupSeminorm (FreeGroup (Fin 2)) where
  toFun g := (FreeGroup.norm g : ℝ)
  map_one' := by simp
  mul_le' x y := by exact_mod_cast FreeGroup.norm_mul_le x y
  inv' x := by simp

/-- Evaluation formula for `wordNormSeminorm`. -/
@[simp] theorem wordNormSeminorm_apply (g : FreeGroup (Fin 2)) :
    wordNormSeminorm g = (FreeGroup.norm g : ℝ) := by rfl

/-- `wordNormSeminorm` is normalized. -/
theorem isNormalized_wordNormSeminorm : IsNormalized wordNormSeminorm := by
  rw [isNormalized_iff]; refine ⟨?_, ?_⟩ <;> simp [genA_def, genB_def]

/-- Every normalized pseudo-length on `FreeGroup (Fin 2)` is bounded by `wordNormSeminorm`. -/
theorem IsNormalized.le_wordNormSeminorm {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ : IsNormalized ℓ) : ℓ ≤ wordNormSeminorm := fun g ↦ hℓ.apply_le_norm g

/-- Any set of normalized pseudo-lengths on `FreeGroup (Fin 2)` is bounded above. -/
theorem bddAbove_of_forall_isNormalized {s : Set (GroupSeminorm (FreeGroup (Fin 2)))}
    (hs : ∀ ℓ ∈ s, IsNormalized ℓ) : BddAbove s :=
  ⟨wordNormSeminorm, fun _ hℓ ↦ (hs _ hℓ).le_wordNormSeminorm⟩

private theorem groupSeminorm_le_sSup {G : Type*} [Group G] {s : Set (GroupSeminorm G)}
    (hbdd : BddAbove s) {ℓ : GroupSeminorm G} (hℓ : ℓ ∈ s) : ℓ ≤ sSup s := by
  classical
  intro g
  rw [GroupSeminorm.coe_sSup_apply hbdd]
  obtain ⟨u, hu⟩ := hbdd
  have hbdd_g : BddAbove (Set.range fun p : s ↦ (p : GroupSeminorm G) g) :=
    ⟨u g, Set.forall_mem_range.mpr fun p ↦ hu p.2 g⟩
  exact le_ciSup hbdd_g ⟨ℓ, hℓ⟩

end WordNormUpperBound

section PseudoLengthSets

/-- Normalized, conjugacy-invariant, homogeneous pseudo-lengths on `FreeGroup (Fin 2)`. -/
def homogConjInvPseudoLengths : Set (GroupSeminorm (FreeGroup (Fin 2))) :=
  {ℓ | IsNormalized ℓ ∧ ℓ.IsConjInvariant ∧ IsHomogeneous ℓ}

/-- Definitional unfolding of `homogConjInvPseudoLengths`. -/
theorem homogConjInvPseudoLengths_def :
    homogConjInvPseudoLengths =
      {ℓ : GroupSeminorm (FreeGroup (Fin 2)) |
        IsNormalized ℓ ∧ ℓ.IsConjInvariant ∧ IsHomogeneous ℓ} := by rfl

/-- Membership characterization for `homogConjInvPseudoLengths`. -/
@[simp] theorem mem_homogConjInvPseudoLengths_iff {ℓ : GroupSeminorm (FreeGroup (Fin 2))} :
    ℓ ∈ homogConjInvPseudoLengths ↔ IsNormalized ℓ ∧ ℓ.IsConjInvariant ∧ IsHomogeneous ℓ :=
  Iff.rfl

/-- `homogConjInvPseudoLengths` is nonempty (containing `0`). -/
theorem homogConjInvPseudoLengths_nonempty : homogConjInvPseudoLengths.Nonempty :=
  ⟨0, isNormalized_zero, isConjInvariant_zero, isHomogeneous_zero⟩

/-- `homogConjInvPseudoLengths` is bounded above. -/
theorem bddAbove_homogConjInvPseudoLengths : BddAbove homogConjInvPseudoLengths :=
  bddAbove_of_forall_isNormalized fun _ hℓ ↦ hℓ.1

/-- Normalized, conjugacy-invariant pseudo-lengths on `FreeGroup (Fin 2)`. -/
def conjInvPseudoLengths : Set (GroupSeminorm (FreeGroup (Fin 2))) :=
  {ℓ | IsNormalized ℓ ∧ ℓ.IsConjInvariant}

/-- Definitional unfolding of `conjInvPseudoLengths`. -/
theorem conjInvPseudoLengths_def :
    conjInvPseudoLengths =
      {ℓ : GroupSeminorm (FreeGroup (Fin 2)) | IsNormalized ℓ ∧ ℓ.IsConjInvariant} := by rfl

/-- Membership characterization for `conjInvPseudoLengths`. -/
@[simp] theorem mem_conjInvPseudoLengths_iff {ℓ : GroupSeminorm (FreeGroup (Fin 2))} :
    ℓ ∈ conjInvPseudoLengths ↔ IsNormalized ℓ ∧ ℓ.IsConjInvariant := Iff.rfl

/-- `conjInvPseudoLengths` is nonempty (containing `0`). -/
theorem conjInvPseudoLengths_nonempty : conjInvPseudoLengths.Nonempty :=
  ⟨0, isNormalized_zero, isConjInvariant_zero⟩

/-- `conjInvPseudoLengths` is bounded above. -/
theorem bddAbove_conjInvPseudoLengths : BddAbove conjInvPseudoLengths :=
  bddAbove_of_forall_isNormalized fun _ hℓ ↦ hℓ.1

/-- Every homogeneous conjugacy-invariant pseudo-length lies in `conjInvPseudoLengths`. -/
theorem homogConjInvPseudoLengths_subset_conjInvPseudoLengths :
    homogConjInvPseudoLengths ⊆ conjInvPseudoLengths := fun _ hℓ ↦ ⟨hℓ.1, hℓ.2.1⟩

/-- Normalized, conjugacy-invariant pseudo-lengths satisfying elementary bounds `B`. -/
def elemBoundPseudoLengths (B : List (FreeGroup (Fin 2) × ℝ)) :
    Set (GroupSeminorm (FreeGroup (Fin 2))) :=
  {ℓ | IsNormalized ℓ ∧ ℓ.IsConjInvariant ∧ ∀ p ∈ B, ℓ p.1 ≤ p.2}

/-- Definitional unfolding of `elemBoundPseudoLengths`. -/
theorem elemBoundPseudoLengths_def (B : List (FreeGroup (Fin 2) × ℝ)) :
    elemBoundPseudoLengths B =
      {ℓ : GroupSeminorm (FreeGroup (Fin 2)) |
        IsNormalized ℓ ∧ ℓ.IsConjInvariant ∧ ∀ p ∈ B, ℓ p.1 ≤ p.2} := by rfl

/-- Membership characterization for `elemBoundPseudoLengths`. -/
@[simp] theorem mem_elemBoundPseudoLengths_iff {B : List (FreeGroup (Fin 2) × ℝ)}
    {ℓ : GroupSeminorm (FreeGroup (Fin 2))} :
    ℓ ∈ elemBoundPseudoLengths B ↔
      IsNormalized ℓ ∧ ℓ.IsConjInvariant ∧ ∀ p ∈ B, ℓ p.1 ≤ p.2 := Iff.rfl

/-- `elemBoundPseudoLengths B` is nonempty whenever all bounds in `B` are nonnegative. -/
theorem elemBoundPseudoLengths_nonempty {B : List (FreeGroup (Fin 2) × ℝ)}
    (hB : ∀ p ∈ B, 0 ≤ p.2) : (elemBoundPseudoLengths B).Nonempty :=
  ⟨0, isNormalized_zero, isConjInvariant_zero, fun p hp ↦ hB p hp⟩

/-- `elemBoundPseudoLengths B` is empty if some bound in `B` is negative. -/
theorem elemBoundPseudoLengths_eq_empty_of_neg {B : List (FreeGroup (Fin 2) × ℝ)}
    (hB : ∃ p ∈ B, p.2 < 0) : elemBoundPseudoLengths B = ∅ := by
  ext ℓ; simp only [Set.mem_empty_iff_false, iff_false]; intro hℓ
  obtain ⟨p, hp, hpneg⟩ := hB
  linarith [apply_nonneg ℓ p.1, hℓ.2.2 p hp]

/-- `elemBoundPseudoLengths B` is bounded above for every list `B`. -/
theorem bddAbove_elemBoundPseudoLengths (B : List (FreeGroup (Fin 2) × ℝ)) :
    BddAbove (elemBoundPseudoLengths B) :=
  bddAbove_of_forall_isNormalized fun _ hℓ ↦ hℓ.1

/-- An empty list of elementary bounds recovers `conjInvPseudoLengths`. -/
@[simp] theorem elemBoundPseudoLengths_nil :
    elemBoundPseudoLengths [] = conjInvPseudoLengths := by ext ℓ; simp

/-- Elementary-bounded pseudo-lengths form a subset of `conjInvPseudoLengths`. -/
theorem elemBoundPseudoLengths_subset_conjInvPseudoLengths
    (B : List (FreeGroup (Fin 2) × ℝ)) :
    elemBoundPseudoLengths B ⊆ conjInvPseudoLengths := fun _ hℓ ↦ ⟨hℓ.1, hℓ.2.1⟩

/-- Adding elementary bounds shrinks the set of admissible pseudo-lengths. -/
theorem elemBoundPseudoLengths_anti {B₁ B₂ : List (FreeGroup (Fin 2) × ℝ)}
    (h : ∀ p ∈ B₁, p ∈ B₂) : elemBoundPseudoLengths B₂ ⊆ elemBoundPseudoLengths B₁ :=
  fun _ hℓ ↦ ⟨hℓ.1, hℓ.2.1, fun p hp ↦ hℓ.2.2 p (h p hp)⟩

/-- `elemBoundPseudoLengths` depends only on the underlying set of pairs in `B`. -/
theorem elemBoundPseudoLengths_congr {B₁ B₂ : List (FreeGroup (Fin 2) × ℝ)}
    (h : ∀ p, p ∈ B₁ ↔ p ∈ B₂) : elemBoundPseudoLengths B₁ = elemBoundPseudoLengths B₂ :=
  le_antisymm (elemBoundPseudoLengths_anti fun p hp ↦ (h p).mpr hp)
    (elemBoundPseudoLengths_anti fun p hp ↦ (h p).mp hp)

end PseudoLengthSets

section MaxHomogLength

/-- Maximal normalized, conjugacy-invariant, homogeneous pseudo-length on `FreeGroup (Fin 2)`. -/
noncomputable def maxHomogSeminorm : GroupSeminorm (FreeGroup (Fin 2)) :=
  sSup homogConjInvPseudoLengths

/-- Definitional unfolding of `maxHomogSeminorm`. -/
theorem maxHomogSeminorm_def : maxHomogSeminorm = sSup homogConjInvPseudoLengths := by rfl

/-- Maximal normalized, conjugacy-invariant, homogeneous pseudo-length evaluated at `g`. -/
noncomputable def maxHomogLength (g : FreeGroup (Fin 2)) : ℝ := maxHomogSeminorm g

/-- Definitional unfolding of `maxHomogLength`. -/
theorem maxHomogLength_def (g : FreeGroup (Fin 2)) :
    maxHomogLength g = maxHomogSeminorm g := by rfl

/-- `maxHomogSeminorm` belongs to `homogConjInvPseudoLengths`. -/
theorem maxHomogSeminorm_mem : maxHomogSeminorm ∈ homogConjInvPseudoLengths :=
  ⟨isNormalized_sSup homogConjInvPseudoLengths_nonempty
    bddAbove_homogConjInvPseudoLengths fun _ h ↦ h.1,
   isConjInvariant_sSup homogConjInvPseudoLengths_nonempty
    bddAbove_homogConjInvPseudoLengths fun _ h ↦ h.2.1,
   isHomogeneous_sSup homogConjInvPseudoLengths_nonempty
    bddAbove_homogConjInvPseudoLengths fun _ h ↦ h.2.2⟩

/-- `maxHomogSeminorm` is normalized. -/
theorem isNormalized_maxHomogSeminorm : IsNormalized maxHomogSeminorm := maxHomogSeminorm_mem.1

/-- `maxHomogSeminorm` is conjugation invariant. -/
theorem isConjInvariant_maxHomogSeminorm : maxHomogSeminorm.IsConjInvariant :=
  maxHomogSeminorm_mem.2.1

/-- `maxHomogSeminorm` is homogeneous. -/
theorem isHomogeneous_maxHomogSeminorm : IsHomogeneous maxHomogSeminorm :=
  maxHomogSeminorm_mem.2.2

/-- `maxHomogSeminorm` dominates every element of `homogConjInvPseudoLengths`. -/
theorem le_maxHomogSeminorm {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ : ℓ ∈ homogConjInvPseudoLengths) : ℓ ≤ maxHomogSeminorm :=
  groupSeminorm_le_sSup bddAbove_homogConjInvPseudoLengths hℓ

/-- Pointwise maximality of `maxHomogLength`. -/
theorem le_maxHomogLength {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ_norm : IsNormalized ℓ) (hℓ_conj : ℓ.IsConjInvariant) (hℓ_hom : IsHomogeneous ℓ)
    (g : FreeGroup (Fin 2)) : ℓ g ≤ maxHomogLength g :=
  le_maxHomogSeminorm ⟨hℓ_norm, hℓ_conj, hℓ_hom⟩ g

/-- Nonnegativity of `maxHomogLength`. -/
theorem maxHomogLength_nonneg (g : FreeGroup (Fin 2)) : 0 ≤ maxHomogLength g :=
  apply_nonneg maxHomogSeminorm g

/-- `maxHomogLength` is conjugation invariant. -/
@[simp] theorem maxHomogLength_conj (g h : FreeGroup (Fin 2)) :
    maxHomogLength (h * g * h⁻¹) = maxHomogLength g :=
  isConjInvariant_maxHomogSeminorm.map_conj g h

/-- `maxHomogLength` is homogeneous under natural-number powers. -/
@[simp] theorem maxHomogLength_pow (g : FreeGroup (Fin 2)) (n : ℕ) :
    maxHomogLength (g ^ n) = (n : ℝ) * maxHomogLength g :=
  isHomogeneous_maxHomogSeminorm.map_pow g n

/-- Recovering `maxHomogLength g` from a positive power `g ^ n`. -/
theorem maxHomogLength_eq_div_pow {g : FreeGroup (Fin 2)} {n : ℕ} (hn : 0 < n) :
    maxHomogLength g = maxHomogLength (g ^ n) / (n : ℝ) := by
  rw [maxHomogLength_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Vanishing of `maxHomogLength g` is equivalent to vanishing of `ℓ g` for every
conjugacy-invariant, homogeneous pseudo-length `ℓ` (without requiring normalization). -/
theorem maxHomogLength_eq_zero_iff (g : FreeGroup (Fin 2)) :
    maxHomogLength g = 0 ↔
      ∀ ℓ : GroupSeminorm (FreeGroup (Fin 2)),
        ℓ.IsConjInvariant → IsHomogeneous ℓ → ℓ g = 0 := by
  constructor
  · intro hg ℓ hconj hhom
    let M : ℝ := max 1 (max (ℓ genA) (ℓ genB))
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let r : NNReal := ⟨M⁻¹, inv_nonneg.mpr hMpos.le⟩
    let ℓ' : GroupSeminorm (FreeGroup (Fin 2)) := r • ℓ
    have hnorm' : IsNormalized ℓ' := by
      rw [isNormalized_iff]
      refine ⟨?_, ?_⟩
      · change (r : ℝ) * ℓ genA ≤ 1
        rw [show (r : ℝ) = M⁻¹ from rfl, inv_mul_le_one₀ hMpos]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · change (r : ℝ) * ℓ genB ≤ 1
        rw [show (r : ℝ) = M⁻¹ from rfl, inv_mul_le_one₀ hMpos]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
    have h0 : (r : ℝ) * ℓ g = 0 :=
      le_antisymm ((le_maxHomogLength hnorm' (hconj.smul r) (hhom.smul r) g).trans_eq hg)
        (apply_nonneg ℓ' g)
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hMpos.ne')
  · exact fun h ↦ h maxHomogSeminorm isConjInvariant_maxHomogSeminorm
      isHomogeneous_maxHomogSeminorm

/-- Vanishing of `maxHomogLength commAB` refutes `ExistsHomogConjInvLength`. -/
theorem not_existsHomogConjInvLength_of_maxHomogLength_commAB_eq_zero
    (h : maxHomogLength commAB = 0) : ¬ ExistsHomogConjInvLength := by
  intro hEx; rw [existsHomogConjInvLength_iff] at hEx
  obtain ⟨ℓ, hconj, hhom⟩ := hEx
  have heq : commAB = 1 :=
    ℓ.eq_one_of_map_eq_zero' commAB
      ((maxHomogLength_eq_zero_iff commAB).mp h ℓ.toGroupSeminorm hconj hhom)
  have hw := congr_arg FreeGroup.toWord heq
  simp at hw

end MaxHomogLength

section MaxConjLength

/-- Maximal normalized, conjugacy-invariant pseudo-length on `FreeGroup (Fin 2)`. -/
noncomputable def maxConjSeminorm : GroupSeminorm (FreeGroup (Fin 2)) :=
  sSup conjInvPseudoLengths

/-- Definitional unfolding of `maxConjSeminorm`. -/
theorem maxConjSeminorm_def : maxConjSeminorm = sSup conjInvPseudoLengths := by rfl

/-- Maximal normalized, conjugacy-invariant pseudo-length evaluated at `g`. -/
noncomputable def maxConjLength (g : FreeGroup (Fin 2)) : ℝ := maxConjSeminorm g

/-- Definitional unfolding of `maxConjLength`. -/
theorem maxConjLength_def (g : FreeGroup (Fin 2)) :
    maxConjLength g = maxConjSeminorm g := by rfl

/-- `maxConjSeminorm` belongs to `conjInvPseudoLengths`. -/
theorem maxConjSeminorm_mem : maxConjSeminorm ∈ conjInvPseudoLengths :=
  ⟨isNormalized_sSup conjInvPseudoLengths_nonempty
    bddAbove_conjInvPseudoLengths fun _ h ↦ h.1,
   isConjInvariant_sSup conjInvPseudoLengths_nonempty
    bddAbove_conjInvPseudoLengths fun _ h ↦ h.2⟩

/-- `maxConjSeminorm` is normalized. -/
theorem isNormalized_maxConjSeminorm : IsNormalized maxConjSeminorm := maxConjSeminorm_mem.1

/-- `maxConjSeminorm` is conjugation invariant. -/
theorem isConjInvariant_maxConjSeminorm : maxConjSeminorm.IsConjInvariant :=
  maxConjSeminorm_mem.2

/-- `maxConjSeminorm` dominates every element of `conjInvPseudoLengths`. -/
theorem le_maxConjSeminorm {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ : ℓ ∈ conjInvPseudoLengths) : ℓ ≤ maxConjSeminorm :=
  groupSeminorm_le_sSup bddAbove_conjInvPseudoLengths hℓ

/-- Pointwise maximality of `maxConjLength`. -/
theorem le_maxConjLength {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ_norm : IsNormalized ℓ) (hℓ_conj : ℓ.IsConjInvariant) (g : FreeGroup (Fin 2)) :
    ℓ g ≤ maxConjLength g := le_maxConjSeminorm ⟨hℓ_norm, hℓ_conj⟩ g

/-- Nonnegativity of `maxConjLength`. -/
theorem maxConjLength_nonneg (g : FreeGroup (Fin 2)) : 0 ≤ maxConjLength g :=
  apply_nonneg maxConjSeminorm g

/-- `maxHomogSeminorm` is bounded above by `maxConjSeminorm`. -/
theorem maxHomogSeminorm_le_maxConjSeminorm : maxHomogSeminorm ≤ maxConjSeminorm :=
  le_maxConjSeminorm
    (homogConjInvPseudoLengths_subset_conjInvPseudoLengths maxHomogSeminorm_mem)

/-- Pointwise inequality $l_h(g) \le l_c(g)$. -/
theorem maxHomogLength_le_maxConjLength (g : FreeGroup (Fin 2)) :
    maxHomogLength g ≤ maxConjLength g := maxHomogSeminorm_le_maxConjSeminorm g

end MaxConjLength

section MaxElemBoundLength

/-- Maximal normalized, conjugacy-invariant pseudo-length with elementary bounds `B`, guarded to
`0` if any bound in `B` is negative. -/
noncomputable def maxElemBoundSeminorm (B : List (FreeGroup (Fin 2) × ℝ)) :
    GroupSeminorm (FreeGroup (Fin 2)) := by
  classical exact if ∀ p ∈ B, 0 ≤ p.2 then sSup (elemBoundPseudoLengths B) else 0

/-- Evaluation of `maxElemBoundSeminorm B` as a supremum when all bounds are nonnegative. -/
theorem maxElemBoundSeminorm_eq_sSup {B : List (FreeGroup (Fin 2) × ℝ)}
    (hB : ∀ p ∈ B, 0 ≤ p.2) :
    maxElemBoundSeminorm B = sSup (elemBoundPseudoLengths B) := by
  classical dsimp [maxElemBoundSeminorm]; split_ifs; rfl

/-- Evaluation of `maxElemBoundSeminorm B` as `0` when some bound in `B` is negative. -/
theorem maxElemBoundSeminorm_eq_zero_of_not_nonneg {B : List (FreeGroup (Fin 2) × ℝ)}
    (hB : ¬ ∀ p ∈ B, 0 ≤ p.2) : maxElemBoundSeminorm B = 0 := by
  classical dsimp [maxElemBoundSeminorm]; split_ifs; rfl

/-- Maximal normalized, conjugacy-invariant pseudo-length with elementary bounds `B` at `g`. -/
noncomputable def maxElemBoundLength (B : List (FreeGroup (Fin 2) × ℝ))
    (g : FreeGroup (Fin 2)) : ℝ := maxElemBoundSeminorm B g

/-- Definitional unfolding of `maxElemBoundLength`. -/
theorem maxElemBoundLength_def (B : List (FreeGroup (Fin 2) × ℝ))
    (g : FreeGroup (Fin 2)) : maxElemBoundLength B g = maxElemBoundSeminorm B g := by rfl

/-- When all bounds in `B` are nonnegative, `maxElemBoundSeminorm B` lies in
`elemBoundPseudoLengths B`. -/
theorem maxElemBoundSeminorm_mem {B : List (FreeGroup (Fin 2) × ℝ)}
    (hB : ∀ p ∈ B, 0 ≤ p.2) : maxElemBoundSeminorm B ∈ elemBoundPseudoLengths B := by
  rw [maxElemBoundSeminorm_eq_sSup hB]
  have hne := elemBoundPseudoLengths_nonempty hB
  have hbdd := bddAbove_elemBoundPseudoLengths B
  refine ⟨isNormalized_sSup hne hbdd fun _ h ↦ h.1,
    isConjInvariant_sSup hne hbdd fun _ h ↦ h.2.1, fun p hp ↦ ?_⟩
  have : Nonempty (elemBoundPseudoLengths B) := hne.to_subtype
  rw [GroupSeminorm.coe_sSup_apply hbdd]
  exact ciSup_le fun q ↦ q.2.2.2 p hp

/-- `maxElemBoundSeminorm B` is normalized for every list `B`. -/
theorem isNormalized_maxElemBoundSeminorm (B : List (FreeGroup (Fin 2) × ℝ)) :
    IsNormalized (maxElemBoundSeminorm B) := by
  by_cases hB : ∀ p ∈ B, 0 ≤ p.2
  · exact (maxElemBoundSeminorm_mem hB).1
  · rw [maxElemBoundSeminorm_eq_zero_of_not_nonneg hB]; exact isNormalized_zero

/-- `maxElemBoundSeminorm B` is conjugation invariant for every list `B`. -/
theorem isConjInvariant_maxElemBoundSeminorm (B : List (FreeGroup (Fin 2) × ℝ)) :
    (maxElemBoundSeminorm B).IsConjInvariant := by
  by_cases hB : ∀ p ∈ B, 0 ≤ p.2
  · exact (maxElemBoundSeminorm_mem hB).2.1
  · rw [maxElemBoundSeminorm_eq_zero_of_not_nonneg hB]; exact isConjInvariant_zero

/-- When all bounds in `B` are nonnegative, `maxElemBoundLength B` satisfies every bound. -/
theorem maxElemBoundLength_le_of_mem {B : List (FreeGroup (Fin 2) × ℝ)}
    (hB : ∀ q ∈ B, 0 ≤ q.2) {p : FreeGroup (Fin 2) × ℝ} (hp : p ∈ B) :
    maxElemBoundLength B p.1 ≤ p.2 := (maxElemBoundSeminorm_mem hB).2.2 p hp

/-- `maxElemBoundSeminorm B` dominates every element of `elemBoundPseudoLengths B`. -/
theorem le_maxElemBoundSeminorm {B : List (FreeGroup (Fin 2) × ℝ)}
    {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hℓ : ℓ ∈ elemBoundPseudoLengths B) :
    ℓ ≤ maxElemBoundSeminorm B := by
  rw [maxElemBoundSeminorm_eq_sSup fun p hp ↦ (apply_nonneg ℓ p.1).trans (hℓ.2.2 p hp)]
  exact groupSeminorm_le_sSup (bddAbove_elemBoundPseudoLengths B) hℓ

/-- Pointwise maximality of `maxElemBoundLength B`. -/
theorem le_maxElemBoundLength {B : List (FreeGroup (Fin 2) × ℝ)}
    {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hℓ_norm : IsNormalized ℓ) (hℓ_conj : ℓ.IsConjInvariant)
    (hℓ_B : ∀ p ∈ B, ℓ p.1 ≤ p.2) (g : FreeGroup (Fin 2)) :
    ℓ g ≤ maxElemBoundLength B g := le_maxElemBoundSeminorm ⟨hℓ_norm, hℓ_conj, hℓ_B⟩ g

/-- Nonnegativity of `maxElemBoundLength`. -/
theorem maxElemBoundLength_nonneg (B : List (FreeGroup (Fin 2) × ℝ))
    (g : FreeGroup (Fin 2)) : 0 ≤ maxElemBoundLength B g :=
  apply_nonneg (maxElemBoundSeminorm B) g

/-- With no elementary bounds, `maxElemBoundSeminorm []` equals `maxConjSeminorm`. -/
@[simp] theorem maxElemBoundSeminorm_nil : maxElemBoundSeminorm [] = maxConjSeminorm := by
  rw [maxElemBoundSeminorm_eq_sSup (by simp), elemBoundPseudoLengths_nil, maxConjSeminorm_def]

/-- With no elementary bounds, `maxElemBoundLength []` equals `maxConjLength`. -/
@[simp] theorem maxElemBoundLength_nil (g : FreeGroup (Fin 2)) :
    maxElemBoundLength [] g = maxConjLength g := by
  simp [maxElemBoundLength_def, maxConjLength_def]

/-- `maxElemBoundSeminorm B` is bounded above by `maxConjSeminorm`. -/
theorem maxElemBoundSeminorm_le_maxConjSeminorm (B : List (FreeGroup (Fin 2) × ℝ)) :
    maxElemBoundSeminorm B ≤ maxConjSeminorm := by
  by_cases hB : ∀ p ∈ B, 0 ≤ p.2
  · exact le_maxConjSeminorm
      (elemBoundPseudoLengths_subset_conjInvPseudoLengths B (maxElemBoundSeminorm_mem hB))
  · rw [maxElemBoundSeminorm_eq_zero_of_not_nonneg hB]; exact maxConjLength_nonneg

/-- Pointwise inequality $l_b(g; B) \le l_c(g)$. -/
theorem maxElemBoundLength_le_maxConjLength (B : List (FreeGroup (Fin 2) × ℝ))
    (g : FreeGroup (Fin 2)) : maxElemBoundLength B g ≤ maxConjLength g :=
  maxElemBoundSeminorm_le_maxConjSeminorm B g

/-- Adding elementary bounds can only decrease `maxElemBoundSeminorm`. -/
theorem maxElemBoundSeminorm_anti {B₁ B₂ : List (FreeGroup (Fin 2) × ℝ)}
    (h : ∀ p ∈ B₁, p ∈ B₂) : maxElemBoundSeminorm B₂ ≤ maxElemBoundSeminorm B₁ := by
  by_cases hB₂ : ∀ p ∈ B₂, 0 ≤ p.2
  · exact le_maxElemBoundSeminorm (elemBoundPseudoLengths_anti h (maxElemBoundSeminorm_mem hB₂))
  · rw [maxElemBoundSeminorm_eq_zero_of_not_nonneg hB₂]; exact maxElemBoundLength_nonneg B₁

/-- Adding elementary bounds can only decrease `maxElemBoundLength`. -/
theorem maxElemBoundLength_anti {B₁ B₂ : List (FreeGroup (Fin 2) × ℝ)}
    (h : ∀ p ∈ B₁, p ∈ B₂) (g : FreeGroup (Fin 2)) :
    maxElemBoundLength B₂ g ≤ maxElemBoundLength B₁ g := maxElemBoundSeminorm_anti h g

/-- `maxElemBoundSeminorm B` does not depend on the order or multiplicity of pairs in `B`. -/
theorem maxElemBoundSeminorm_congr {B₁ B₂ : List (FreeGroup (Fin 2) × ℝ)}
    (h : ∀ p, p ∈ B₁ ↔ p ∈ B₂) : maxElemBoundSeminorm B₁ = maxElemBoundSeminorm B₂ :=
  le_antisymm (maxElemBoundSeminorm_anti fun p hp ↦ (h p).mpr hp)
    (maxElemBoundSeminorm_anti fun p hp ↦ (h p).mp hp)

/-- `maxElemBoundLength B` does not depend on the order or multiplicity of pairs in `B`. -/
theorem maxElemBoundLength_congr {B₁ B₂ : List (FreeGroup (Fin 2) × ℝ)}
    (h : ∀ p, p ∈ B₁ ↔ p ∈ B₂) (g : FreeGroup (Fin 2)) :
    maxElemBoundLength B₁ g = maxElemBoundLength B₂ g := by
  simp [maxElemBoundLength_def, maxElemBoundSeminorm_congr h]

end MaxElemBoundLength

section WordProblemEquivalence

private theorem one_groupSeminorm_isConjInvariant {H : Type*} [Group H] [DecidableEq H] :
    (1 : GroupSeminorm H).IsConjInvariant := by
  rw [GroupSeminorm.isConjInvariant_iff]; intro x y
  by_cases hx : x = 1
  · subst hx; simp
  · have hconj : y * x * y⁻¹ ≠ 1 := fun hc ↦ hx (mul_eq_left.mp (mul_inv_eq_one.mp hc))
    simp [GroupSeminorm.apply_one, hx, hconj]

/-- Word-problem equivalence: `maxElemBoundLength` with zero bounds on `R` vanishes at `g`
iff `g` is trivial in `PresentedGroup (R.toFinset : Set (FreeGroup (Fin 2)))`. -/
theorem maxElemBoundLength_zero_bounds_eq_zero_iff (R : List (FreeGroup (Fin 2)))
    (g : FreeGroup (Fin 2)) :
    maxElemBoundLength (R.map (fun r ↦ (r, (0 : ℝ)))) g = 0 ↔
      PresentedGroup.mk (R.toFinset : Set (FreeGroup (Fin 2))) g = 1 := by
  classical
  let B : List (FreeGroup (Fin 2) × ℝ) := R.map (fun r ↦ (r, (0 : ℝ)))
  have hB : ∀ p ∈ B, 0 ≤ p.2 := fun p hp ↦ by
    rcases List.mem_map.mp hp with ⟨r, _, rfl⟩; exact le_rfl
  constructor
  · intro hg; by_contra hneq
    let π := PresentedGroup.mk (R.toFinset : Set (FreeGroup (Fin 2)))
    let ℓ : GroupSeminorm (FreeGroup (Fin 2)) :=
      (1 : GroupSeminorm (PresentedGroup (R.toFinset : Set (FreeGroup (Fin 2))))).comp π
    have hnorm : IsNormalized ℓ := by
      rw [isNormalized_iff]
      refine ⟨?_, ?_⟩ <;> (
        simp only [ℓ, GroupSeminorm.comp_apply, GroupSeminorm.apply_one]
        split_ifs <;> norm_num)
    have hconj : ℓ.IsConjInvariant :=
      (one_groupSeminorm_isConjInvariant (H := PresentedGroup _)).comp π
    have hbounds : ∀ p ∈ B, ℓ p.1 ≤ p.2 := fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
      have hπr : π r = 1 :=
        PresentedGroup.one_of_mem (Finset.mem_coe.mpr (List.mem_toFinset.mpr hr))
      simp [ℓ, hπr]
    have hle : ℓ g ≤ maxElemBoundLength B g := le_maxElemBoundLength hnorm hconj hbounds g
    have hℓg : ℓ g = 1 := by simp [ℓ, π, hneq]
    linarith
  · intro hg
    have hmem : g ∈ Subgroup.normalClosure (R.toFinset : Set (FreeGroup (Fin 2))) :=
      PresentedGroup.mk_eq_one_iff.mp hg
    let ℓ := maxElemBoundSeminorm B
    have hℓ_mem := maxElemBoundSeminorm_mem hB
    let N : Subgroup (FreeGroup (Fin 2)) :=
      { carrier := {x | ℓ x = 0}
        one_mem' := map_one_eq_zero ℓ
        mul_mem' := fun {x y} hx hy ↦ by
          have hx0 : ℓ x = 0 := hx; have hy0 : ℓ y = 0 := hy
          exact le_antisymm
            ((map_mul_le_add ℓ x y).trans_eq (by rw [hx0, hy0, add_zero])) (apply_nonneg ℓ _)
        inv_mem' := fun {x} hx ↦ by
          have hx0 : ℓ x = 0 := hx; change ℓ x⁻¹ = 0; rw [map_inv_eq_map, hx0] }
    have hN_normal : N.Normal :=
      ⟨fun x hx y ↦ by
        have hx0 : ℓ x = 0 := hx; change ℓ (y * x * y⁻¹) = 0; rw [hℓ_mem.2.1.map_conj, hx0]⟩
    have hsub : (R.toFinset : Set (FreeGroup (Fin 2))) ⊆ N := fun r hr ↦ by
      have hrB : (r, (0 : ℝ)) ∈ B :=
        List.mem_map.mpr ⟨r, List.mem_toFinset.mp (Finset.mem_coe.mp hr), rfl⟩
      exact le_antisymm (hℓ_mem.2.2 (r, (0 : ℝ)) hrB) (apply_nonneg ℓ r)
    exact Subgroup.normalClosure_le_normal hsub hmem

end WordProblemEquivalence

section AdmissibleBounds

/-- A list `B` of elementary bounds is admissible if `maxHomogLength p.1 ≤ p.2` for all
`p ∈ B`. -/
def IsAdmissibleBounds (B : List (FreeGroup (Fin 2) × ℝ)) : Prop :=
  ∀ p ∈ B, maxHomogLength p.1 ≤ p.2

/-- Definitional unfolding of `IsAdmissibleBounds`. -/
theorem isAdmissibleBounds_def (B : List (FreeGroup (Fin 2) × ℝ)) :
    IsAdmissibleBounds B = ∀ p ∈ B, maxHomogLength p.1 ≤ p.2 := by rfl

/-- Characterization of `IsAdmissibleBounds`. -/
@[simp, grind =] theorem isAdmissibleBounds_iff {B : List (FreeGroup (Fin 2) × ℝ)} :
    IsAdmissibleBounds B ↔ ∀ p ∈ B, maxHomogLength p.1 ≤ p.2 := Iff.rfl

/-- The empty list of elementary bounds is admissible. -/
theorem isAdmissibleBounds_nil : IsAdmissibleBounds [] := by simp

/-- Every admissible list of elementary bounds has nonnegative upper bounds. -/
theorem IsAdmissibleBounds.nonneg {B : List (FreeGroup (Fin 2) × ℝ)}
    (hB : IsAdmissibleBounds B) : ∀ p ∈ B, 0 ≤ p.2 :=
  fun p hp ↦ (maxHomogLength_nonneg p.1).trans (hB p hp)

/-- If `B` is admissible, then `maxHomogSeminorm ≤ maxElemBoundSeminorm B`. -/
theorem maxHomogSeminorm_le_maxElemBoundSeminorm {B : List (FreeGroup (Fin 2) × ℝ)}
    (hB : IsAdmissibleBounds B) : maxHomogSeminorm ≤ maxElemBoundSeminorm B :=
  le_maxElemBoundSeminorm
    ⟨isNormalized_maxHomogSeminorm, isConjInvariant_maxHomogSeminorm, fun p hp ↦ hB p hp⟩

/-- If `B` is admissible, then $l_h(g) \le l_b(g; B)$ for every `g`. -/
theorem maxHomogLength_le_maxElemBoundLength {B : List (FreeGroup (Fin 2) × ℝ)}
    (hB : IsAdmissibleBounds B) (g : FreeGroup (Fin 2)) :
    maxHomogLength g ≤ maxElemBoundLength B g := maxHomogSeminorm_le_maxElemBoundSeminorm hB g

/-- Admissible elementary bounds obtained directly from a homogeneity pair sequence and any
upper bound `L_c` for `maxConjLength`. -/
theorem isAdmissibleBounds_map_conjUpperBound (seq : List (FreeGroup (Fin 2) × ℕ))
    (hseq : ∀ p ∈ seq, 0 < p.2) {L_c : FreeGroup (Fin 2) → ℝ}
    (hLc : ∀ g, maxConjLength g ≤ L_c g) :
    IsAdmissibleBounds (seq.map (fun p ↦ (p.1, L_c (p.1 ^ p.2) / (p.2 : ℝ)))) := by
  intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  rw [maxHomogLength_eq_div_pow (hseq p hp)]
  exact div_le_div_of_nonneg_right ((maxHomogLength_le_maxConjLength _).trans (hLc _))
    (Nat.cast_nonneg _)

end AdmissibleBounds

section HomogeneitySequence

/-- One inductive step appending `(p.1, L_b B (p.1 ^ p.2) / p.2)` to `B`. -/
noncomputable def homogSeqStep (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (B : List (FreeGroup (Fin 2) × ℝ)) (p : FreeGroup (Fin 2) × ℕ) :
    List (FreeGroup (Fin 2) × ℝ) := B ++ [(p.1, L_b B (p.1 ^ p.2) / (p.2 : ℝ))]

/-- Definitional unfolding of `homogSeqStep`. -/
theorem homogSeqStep_def (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (B : List (FreeGroup (Fin 2) × ℝ)) (p : FreeGroup (Fin 2) × ℕ) :
    homogSeqStep L_b B p = B ++ [(p.1, L_b B (p.1 ^ p.2) / (p.2 : ℝ))] := by rfl

/-- Elementary bounds accumulated by iterating `homogSeqStep` over `seq`. -/
noncomputable def homogSeqBounds (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (seq : List (FreeGroup (Fin 2) × ℕ)) : List (FreeGroup (Fin 2) × ℝ) :=
  seq.foldl (homogSeqStep L_b) []

/-- Definitional unfolding of `homogSeqBounds`. -/
theorem homogSeqBounds_def (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (seq : List (FreeGroup (Fin 2) × ℕ)) :
    homogSeqBounds L_b seq = seq.foldl (homogSeqStep L_b) [] := by rfl

/-- Empty homogeneity pair sequence produces empty elementary bounds. -/
@[simp] theorem homogSeqBounds_nil
    (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ) :
    homogSeqBounds L_b [] = [] := by rfl

/-- The inductive state `(B_k, L_k)` after processing the first `k` pairs of `seq`. -/
noncomputable def homogSeqState (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (seq : List (FreeGroup (Fin 2) × ℕ)) (k : ℕ) :
    List (FreeGroup (Fin 2) × ℝ) × (FreeGroup (Fin 2) → ℝ) :=
  let B := homogSeqBounds L_b (seq.take k); (B, L_b B)

/-- Definitional unfolding of `homogSeqState`. -/
theorem homogSeqState_def (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (seq : List (FreeGroup (Fin 2) × ℕ)) (k : ℕ) :
    homogSeqState L_b seq k =
      (homogSeqBounds L_b (seq.take k), L_b (homogSeqBounds L_b (seq.take k))) := by rfl

/-- Initial state `([], L_b [])` at step `0`. -/
@[simp] theorem homogSeqState_zero (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (seq : List (FreeGroup (Fin 2) × ℕ)) : homogSeqState L_b seq 0 = ([], L_b []) := by
  simp [homogSeqState_def]

/-- Inductive transition of the elementary bounds in `homogSeqState` at step `k + 1`. -/
theorem homogSeqState_succ (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (seq : List (FreeGroup (Fin 2) × ℕ)) {k : ℕ} (hk : k < seq.length) :
    (homogSeqState L_b seq (k + 1)).1 =
      homogSeqStep L_b (homogSeqState L_b seq k).1 seq[k] := by
  simp only [homogSeqState_def, homogSeqBounds_def, List.take_add_one,
    List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- Final state at `k = seq.length` uses `homogSeqBounds L_b seq`. -/
theorem homogSeqState_length (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (seq : List (FreeGroup (Fin 2) × ℕ)) :
    homogSeqState L_b seq seq.length =
      (homogSeqBounds L_b seq, L_b (homogSeqBounds L_b seq)) := by
  simp [homogSeqState_def]

/-- Single-step preservation of `IsAdmissibleBounds` under `homogSeqStep`. -/
theorem homogSeqStep_isAdmissibleBounds
    {L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ}
    (hLb : ∀ B g, (∀ p ∈ B, 0 ≤ p.2) → maxElemBoundLength B g ≤ L_b B g)
    {B : List (FreeGroup (Fin 2) × ℝ)} (hB : IsAdmissibleBounds B)
    {p : FreeGroup (Fin 2) × ℕ} (hp : 0 < p.2) :
    IsAdmissibleBounds (homogSeqStep L_b B p) := by
  intro q hq; rw [homogSeqStep_def, List.mem_append, List.mem_singleton] at hq
  rcases hq with hqB | rfl
  · exact hB q hqB
  · rw [maxHomogLength_eq_div_pow hp]
    exact div_le_div_of_nonneg_right
      ((maxHomogLength_le_maxElemBoundLength hB _).trans (hLb B _ hB.nonneg))
      (Nat.cast_nonneg _)

private theorem foldl_homogSeqStep_isAdmissibleBounds
    {L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ}
    (hLb : ∀ B g, (∀ p ∈ B, 0 ≤ p.2) → maxElemBoundLength B g ≤ L_b B g)
    (seq : List (FreeGroup (Fin 2) × ℕ)) (hseq : ∀ p ∈ seq, 0 < p.2)
    {B : List (FreeGroup (Fin 2) × ℝ)} (hB : IsAdmissibleBounds B) :
    IsAdmissibleBounds (seq.foldl (homogSeqStep L_b) B) := by
  induction seq generalizing B with
  | nil => exact hB
  | cons p ps ih =>
    exact ih (fun q hq ↦ hseq q (List.mem_cons_of_mem p hq))
      (homogSeqStep_isAdmissibleBounds hLb hB (hseq p List.mem_cons_self))

/-- Admissibility invariant for `homogSeqBounds L_b seq`. -/
theorem isAdmissibleBounds_homogSeqBounds
    {L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ}
    (hLb : ∀ B g, (∀ p ∈ B, 0 ≤ p.2) → maxElemBoundLength B g ≤ L_b B g)
    {seq : List (FreeGroup (Fin 2) × ℕ)} (hseq : ∀ p ∈ seq, 0 < p.2) :
    IsAdmissibleBounds (homogSeqBounds L_b seq) :=
  foldl_homogSeqStep_isAdmissibleBounds hLb seq hseq isAdmissibleBounds_nil

/-- Admissibility invariant at step `k` of `homogSeqState`. -/
theorem isAdmissibleBounds_homogSeqState
    {L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ}
    (hLb : ∀ B g, (∀ p ∈ B, 0 ≤ p.2) → maxElemBoundLength B g ≤ L_b B g)
    {seq : List (FreeGroup (Fin 2) × ℕ)} (hseq : ∀ p ∈ seq, 0 < p.2) (k : ℕ) :
    IsAdmissibleBounds (homogSeqState L_b seq k).1 :=
  isAdmissibleBounds_homogSeqBounds hLb fun p hp ↦ hseq p (List.mem_of_mem_take hp)

/-- Nonnegativity invariant at step `k` of `homogSeqState`. -/
theorem homogSeqState_bounds_nonneg
    {L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ}
    (hLb : ∀ B g, (∀ p ∈ B, 0 ≤ p.2) → maxElemBoundLength B g ≤ L_b B g)
    {seq : List (FreeGroup (Fin 2) × ℕ)} (hseq : ∀ p ∈ seq, 0 < p.2) (k : ℕ) :
    ∀ p ∈ (homogSeqState L_b seq k).1, 0 ≤ p.2 :=
  (isAdmissibleBounds_homogSeqState hLb hseq k).nonneg

/-- Combined bounds $l_h(g) \le l_k(g) \le L_k(g)$ at step `k` of the homogeneity sequence. -/
theorem maxHomogLength_le_homogSeqState_chain
    {L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ}
    (hLb : ∀ B g, (∀ p ∈ B, 0 ≤ p.2) → maxElemBoundLength B g ≤ L_b B g)
    {seq : List (FreeGroup (Fin 2) × ℕ)} (hseq : ∀ p ∈ seq, 0 < p.2)
    (k : ℕ) (g : FreeGroup (Fin 2)) :
    maxHomogLength g ≤ maxElemBoundLength (homogSeqState L_b seq k).1 g ∧
      maxElemBoundLength (homogSeqState L_b seq k).1 g ≤ (homogSeqState L_b seq k).2 g :=
  ⟨maxHomogLength_le_maxElemBoundLength (isAdmissibleBounds_homogSeqState hLb hseq k) g,
   hLb _ g (homogSeqState_bounds_nonneg hLb hseq k)⟩

/-- Upper bound $l_h(g) \le L_k(g)$ at step `k` of the homogeneity pair sequence. -/
theorem maxHomogLength_le_homogSeqState_upper
    {L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ}
    (hLb : ∀ B g, (∀ p ∈ B, 0 ≤ p.2) → maxElemBoundLength B g ≤ L_b B g)
    {seq : List (FreeGroup (Fin 2) × ℕ)} (hseq : ∀ p ∈ seq, 0 < p.2)
    (k : ℕ) (g : FreeGroup (Fin 2)) :
    maxHomogLength g ≤ (homogSeqState L_b seq k).2 g :=
  let ⟨h1, h2⟩ := maxHomogLength_le_homogSeqState_chain hLb hseq k g; h1.trans h2

/-- Final upper bound $l_h(g) \le L_b(g; B_m)$ from the full homogeneity pair sequence. -/
theorem maxHomogLength_le_homogSeqBounds_upper
    {L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ}
    (hLb : ∀ B g, (∀ p ∈ B, 0 ≤ p.2) → maxElemBoundLength B g ≤ L_b B g)
    {seq : List (FreeGroup (Fin 2) × ℕ)} (hseq : ∀ p ∈ seq, 0 < p.2)
    (g : FreeGroup (Fin 2)) : maxHomogLength g ≤ L_b (homogSeqBounds L_b seq) g := by
  simpa [homogSeqState_length] using
    maxHomogLength_le_homogSeqState_upper hLb hseq seq.length g

private theorem mem_foldl_homogSeqStep_of_mem
    {L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ}
    (seq : List (FreeGroup (Fin 2) × ℕ)) {B : List (FreeGroup (Fin 2) × ℝ)}
    {p : FreeGroup (Fin 2) × ℝ} (hp : p ∈ B) : p ∈ seq.foldl (homogSeqStep L_b) B := by
  induction seq generalizing B with
  | nil => exact hp
  | cons q qs ih => apply ih; rw [homogSeqStep_def]; exact List.mem_append_left _ hp

/-- The maximal lengths $l_k(g)$ along a homogeneity pair sequence are antitone in `k`. -/
theorem maxElemBoundLength_homogSeqState_antitone
    (L_b : List (FreeGroup (Fin 2) × ℝ) → FreeGroup (Fin 2) → ℝ)
    (seq : List (FreeGroup (Fin 2) × ℕ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (g : FreeGroup (Fin 2)) :
    maxElemBoundLength (homogSeqState L_b seq k₂).1 g ≤
      maxElemBoundLength (homogSeqState L_b seq k₁).1 g := by
  refine maxElemBoundLength_anti (fun p hp ↦ ?_) g
  have htake : seq.take k₂ = seq.take k₁ ++ (seq.drop k₁).take (k₂ - k₁) := by
    have hsplit : k₂ = k₁ + (k₂ - k₁) := (Nat.add_sub_of_le hk).symm
    conv_lhs => rw [hsplit, List.take_add]
  simp only [homogSeqState_def, homogSeqBounds_def] at hp ⊢
  rw [htake, List.foldl_append]
  exact mem_foldl_homogSeqStep_of_mem _ hp

end HomogeneitySequence

end Papers.arxiv_1904_05214
