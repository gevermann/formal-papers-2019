module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Uniform Multi-Hypergraphs and Degree Measures

This module formalizes the hypergraph carrier and degree measure theory from Sections 1, 2.2, 3,
and 4.4 of Balogh and Samotij, *An efficient container lemma* (`arXiv:1910.09208v2`):

1. **Finite `r`-uniform multi-hypergraphs** (`UniformMultiHypergraph r V`): weighted `r`-uniform
   hypergraphs with nonnegative integer edge multiplicities, algebraic operations (`+`, `-`, `•`,
   `≤`), induced subhypergraphs, vertex deletion, complete hypergraphs, simple hypergraphs, link
   hypergraphs (`link`), and double-counting identities.
2. **Degree measures and `ℓ²`-norms** (`degMeasure`, `degMeasure1`, `degMeasureNormSq`,
   `degMeasureNorm`, `weightedDegMeasureNormSq`, `weightedDegMeasureNorm`, `hatDelta`,
   `hatDeltaWeighted`): scaling invariance, complete hypergraph evaluation, general norm bounds
   (Fact 3.1), subhypergraph monotonicity
   (Fact 3.2), edge-deletion vertex-count lower bound
   (Lemma 3.3), and link hypergraph identities
   (Fact 3.4,
   Fact 3.5,
   Fact 3.6).

## Main declarations

- `Papers.arxiv_1910_09208.UniformMultiHypergraph`: finite `r`-uniform multi-hypergraph.
- `Papers.arxiv_1910_09208.UniformMultiHypergraph.numEdges`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.IsNonempty`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.deg`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.vdeg`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.maxDeg`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.IsIndep`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.induce`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.deleteVerts`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.deleteVert`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.complete`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.ofSimpleEdges`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.link`.
- `Papers.arxiv_1910_09208.UniformMultiHypergraph.degMeasure`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.degMeasure1`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.degMeasureNormSq`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.degMeasureNorm`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.weightedDegMeasureNormSq`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.weightedDegMeasureNorm`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.hatDelta`,
  `Papers.arxiv_1910_09208.UniformMultiHypergraph.hatDeltaWeighted`.
- `Papers.arxiv_1910_09208.fact_codegree_measure_norm_bounds`,
  `Papers.arxiv_1910_09208.fact_codegree_measure_subhypergraph`,
  `Papers.arxiv_1910_09208.lemma_degree_measure`,
  `Papers.arxiv_1910_09208.fact_codegree_measure_neighbourhood_measure`,
  `Papers.arxiv_1910_09208.fact_codegree_measure_norm_square`,
  `Papers.arxiv_1910_09208.fact_codegree_measure_neighbourhood_measure_alpha`.

## Source correspondence

- Fact 3.1 →
  `fact_codegree_measure_norm_bounds`
- Fact 3.2 →
  `fact_codegree_measure_subhypergraph`
- Lemma 3.3 → `lemma_degree_measure`
- Fact 3.4 →
  `fact_codegree_measure_neighbourhood_measure`
- Fact 3.5 →
  `fact_codegree_measure_norm_square`
- Fact 3.6 →
  `fact_codegree_measure_neighbourhood_measure_alpha`
- eq. (4) → `UniformMultiHypergraph.hatDelta`

-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset

/-! ### Uniform multi-hypergraphs -/

/-- A finite `r`-uniform multi-hypergraph (weighted `r`-uniform hypergraph) on vertex type `V`,
represented by its edge multiplicity function `mult : Finset V → ℕ`. -/
@[ext]
structure UniformMultiHypergraph (r : ℕ) (V : Type*) where
  /-- Edge multiplicity `w(A) ∈ ℕ` for each finite vertex subset `A`. -/
  mult : Finset V → ℕ
  /-- Every edge with positive multiplicity has cardinality `r`. -/
  card_eq_of_pos : ∀ ⦃e : Finset V⦄, 0 < mult e → e.card = r

namespace UniformMultiHypergraph

section Basic

variable {r : ℕ} {V : Type*}

/-- If `e.card ≠ r`, then `H.mult e = 0`. -/
@[simp, grind =]
lemma mult_eq_zero_of_card_ne (H : UniformMultiHypergraph r V) {e : Finset V}
    (he : e.card ≠ r) : H.mult e = 0 := by
  by_contra h
  exact he (H.card_eq_of_pos (Nat.pos_of_ne_zero h))

/-- The empty `r`-uniform multi-hypergraph on `V`. -/
instance instZero : Zero (UniformMultiHypergraph r V) where
  zero := ⟨fun _ ↦ 0, fun _ h ↦ absurd h (lt_irrefl 0)⟩

@[simp, grind =]
lemma zero_mult (e : Finset V) : (0 : UniformMultiHypergraph r V).mult e = 0 := rfl

/-- Pointwise subhypergraph partial order: `H₁ ≤ H₂` iff every edge has multiplicity in `H₁` at
most its multiplicity in `H₂`. -/
instance instPartialOrder : PartialOrder (UniformMultiHypergraph r V) where
  le H₁ H₂ := ∀ e, H₁.mult e ≤ H₂.mult e
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ e := le_trans (h₁₂ e) (h₂₃ e)
  le_antisymm _ _ h₁₂ h₂₁ := UniformMultiHypergraph.ext (funext fun e ↦ le_antisymm (h₁₂ e) (h₂₁ e))

lemma le_def (H₁ H₂ : UniformMultiHypergraph r V) :
    H₁ ≤ H₂ ↔ ∀ e, H₁.mult e ≤ H₂.mult e := Iff.rfl

@[simp, grind =]
lemma le_iff (H₁ H₂ : UniformMultiHypergraph r V) :
    H₁ ≤ H₂ ↔ ∀ e, H₁.mult e ≤ H₂.mult e := Iff.rfl

lemma zero_le (H : UniformMultiHypergraph r V) : 0 ≤ H := fun _ ↦ Nat.zero_le _

/-- Multiset union (addition of multiplicities) of two `r`-uniform multi-hypergraphs. -/
instance instAdd : Add (UniformMultiHypergraph r V) where
  add H₁ H₂ :=
    ⟨fun e ↦ H₁.mult e + H₂.mult e, fun e he ↦ by
      by_cases h1 : 0 < H₁.mult e
      · exact H₁.card_eq_of_pos h1
      · exact H₂.card_eq_of_pos (by omega)⟩

@[simp, grind =]
lemma add_mult (H₁ H₂ : UniformMultiHypergraph r V) (e : Finset V) :
    (H₁ + H₂).mult e = H₁.mult e + H₂.mult e := rfl

/-- Truncated multiset difference of two `r`-uniform multi-hypergraphs. -/
instance instSub : Sub (UniformMultiHypergraph r V) where
  sub H₁ H₂ :=
    ⟨fun e ↦ H₁.mult e - H₂.mult e, fun _ he ↦ H₁.card_eq_of_pos (by omega)⟩

@[simp, grind =]
lemma sub_mult (H₁ H₂ : UniformMultiHypergraph r V) (e : Finset V) :
    (H₁ - H₂).mult e = H₁.mult e - H₂.mult e := rfl

/-- Uniform scaling of all edge multiplicities by a natural number `k`. -/
instance instSMulNat : SMul ℕ (UniformMultiHypergraph r V) where
  smul k H :=
    ⟨fun e ↦ k * H.mult e, fun _ he ↦ H.card_eq_of_pos (Nat.pos_of_mul_pos_left he)⟩

@[simp, grind =]
lemma smul_mult (k : ℕ) (H : UniformMultiHypergraph r V) (e : Finset V) :
    (k • H).mult e = k * H.mult e := rfl

lemma add_comm (H₁ H₂ : UniformMultiHypergraph r V) : H₁ + H₂ = H₂ + H₁ :=
  UniformMultiHypergraph.ext (funext fun _ ↦ Nat.add_comm _ _)

lemma add_assoc (H₁ H₂ H₃ : UniformMultiHypergraph r V) : H₁ + H₂ + H₃ = H₁ + (H₂ + H₃) :=
  UniformMultiHypergraph.ext (funext fun _ ↦ Nat.add_assoc _ _ _)

@[simp]
lemma zero_add (H : UniformMultiHypergraph r V) : 0 + H = H :=
  UniformMultiHypergraph.ext (funext fun _ ↦ Nat.zero_add _)

@[simp]
lemma add_zero (H : UniformMultiHypergraph r V) : H + 0 = H :=
  UniformMultiHypergraph.ext (funext fun _ ↦ Nat.add_zero _)

lemma le_add_right (H₁ H₂ : UniformMultiHypergraph r V) : H₁ ≤ H₁ + H₂ :=
  fun _ ↦ Nat.le_add_right _ _

lemma le_add_left (H₁ H₂ : UniformMultiHypergraph r V) : H₂ ≤ H₁ + H₂ :=
  fun _ ↦ Nat.le_add_left _ _

lemma sub_le (H₁ H₂ : UniformMultiHypergraph r V) : H₁ - H₂ ≤ H₁ := fun _ ↦ Nat.sub_le _ _

lemma add_sub_cancel_of_le {H₁ H₂ : UniformMultiHypergraph r V} (h : H₁ ≤ H₂) :
    H₁ + (H₂ - H₁) = H₂ :=
  UniformMultiHypergraph.ext (funext fun e ↦ Nat.add_sub_of_le (h e))

/-- Independence predicate: a vertex set `I` is independent in `H` if no edge of positive
multiplicity in `H` is contained in `I`. -/
def IsIndep (H : UniformMultiHypergraph r V) (I : Finset V) : Prop :=
  ∀ e, 0 < H.mult e → ¬ e ⊆ I

lemma isIndep_def (H : UniformMultiHypergraph r V) (I : Finset V) :
    H.IsIndep I ↔ ∀ e, 0 < H.mult e → ¬ e ⊆ I := Iff.rfl

@[simp, grind =]
lemma isIndep_iff (H : UniformMultiHypergraph r V) (I : Finset V) :
    H.IsIndep I ↔ ∀ e, 0 < H.mult e → ¬ e ⊆ I := Iff.rfl

lemma IsIndep.anti {H₁ H₂ : UniformMultiHypergraph r V} {I : Finset V}
    (hH : H₁ ≤ H₂) (hI : H₂.IsIndep I) : H₁.IsIndep I :=
  fun e he ↦ hI e (lt_of_lt_of_le he (hH e))

lemma IsIndep.subset {H : UniformMultiHypergraph r V} {I J : Finset V}
    (hIJ : I ⊆ J) (hJ : H.IsIndep J) : H.IsIndep I :=
  fun e he heI ↦ hJ e he (heI.trans hIJ)

@[grind =]
lemma isIndep_add_iff (H₁ H₂ : UniformMultiHypergraph r V) (I : Finset V) :
    (H₁ + H₂).IsIndep I ↔ H₁.IsIndep I ∧ H₂.IsIndep I := by
  refine ⟨fun h ↦ ⟨h.anti (le_add_right H₁ H₂), h.anti (le_add_left H₁ H₂)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ e he
  by_cases h1 : 0 < H₁.mult e
  · exact h₁ e h1
  · exact h₂ e (by simp only [add_mult] at he; omega)

@[grind =]
lemma isIndep_smul_iff {k : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph r V) (I : Finset V) :
    (k • H).IsIndep I ↔ H.IsIndep I := by
  simp only [isIndep_iff, smul_mult, Nat.mul_pos_iff_of_pos_left hk]

/-- The subhypergraph of `H` induced by a vertex subset `W`. -/
def induce [DecidableEq V] (H : UniformMultiHypergraph r V) (W : Finset V) :
    UniformMultiHypergraph r V where
  mult e := if e ⊆ W then H.mult e else 0
  card_eq_of_pos _ he := by
    split_ifs at he
    · exact H.card_eq_of_pos he
    · exact absurd he (lt_irrefl 0)

lemma induce_def [DecidableEq V] (H : UniformMultiHypergraph r V) (W e : Finset V) :
    (H.induce W).mult e = if e ⊆ W then H.mult e else 0 := rfl

@[simp, grind =]
lemma induce_mult [DecidableEq V] (H : UniformMultiHypergraph r V) (W e : Finset V) :
    (H.induce W).mult e = if e ⊆ W then H.mult e else 0 := rfl

lemma induce_le [DecidableEq V] (H : UniformMultiHypergraph r V) (W : Finset V) :
    H.induce W ≤ H := fun _ ↦ by
  simp only [induce_mult]
  split_ifs <;> omega

lemma induce_mono_right [DecidableEq V] (H : UniformMultiHypergraph r V) {W₁ W₂ : Finset V}
    (h : W₁ ⊆ W₂) : H.induce W₁ ≤ H.induce W₂ := fun _ ↦ by
  simp only [induce_mult]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- The complete `r`-uniform simple hypergraph on `V` (every `r`-subset has multiplicity `1`). -/
def complete (r : ℕ) (V : Type*) : UniformMultiHypergraph r V where
  mult e := if e.card = r then 1 else 0
  card_eq_of_pos _ he := by
    split_ifs at he with h
    · exact h
    · exact absurd he (lt_irrefl 0)

lemma complete_def (r : ℕ) (V : Type*) (e : Finset V) :
    (complete r V).mult e = if e.card = r then 1 else 0 := rfl

@[simp, grind =]
lemma complete_mult (r : ℕ) (V : Type*) (e : Finset V) :
    (complete r V).mult e = if e.card = r then 1 else 0 := rfl

/-- Construct a simple `r`-uniform multi-hypergraph from a `Finset` of `r`-element edges. -/
def ofSimpleEdges [DecidableEq V] (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r) :
    UniformMultiHypergraph r V where
  mult e := if e ∈ E then 1 else 0
  card_eq_of_pos e he := by
    split_ifs at he with h
    · exact hE e h
    · exact absurd he (lt_irrefl 0)

lemma ofSimpleEdges_def [DecidableEq V] (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r)
    (e : Finset V) : (ofSimpleEdges E hE).mult e = if e ∈ E then 1 else 0 := rfl

@[simp, grind =]
lemma ofSimpleEdges_mult [DecidableEq V] (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r)
    (e : Finset V) : (ofSimpleEdges E hE).mult e = if e ∈ E then 1 else 0 := rfl

/-- The link (neighbourhood) hypergraph `H_v` of a vertex `v` in an `(r + 1)`-uniform
multi-hypergraph `H`. -/
def link [DecidableEq V] (H : UniformMultiHypergraph (r + 1) V) (v : V) :
    UniformMultiHypergraph r V where
  mult A := if v ∉ A ∧ A.card = r then H.mult (insert v A) else 0
  card_eq_of_pos _ hA := by
    split_ifs at hA with h
    · exact h.2
    · exact absurd hA (lt_irrefl 0)

lemma link_def [DecidableEq V] (H : UniformMultiHypergraph (r + 1) V) (v : V) (A : Finset V) :
    (H.link v).mult A = if v ∉ A ∧ A.card = r then H.mult (insert v A) else 0 := rfl

@[simp, grind =]
lemma link_mult [DecidableEq V] (H : UniformMultiHypergraph (r + 1) V) (v : V) (A : Finset V) :
    (H.link v).mult A = if v ∉ A ∧ A.card = r then H.mult (insert v A) else 0 := rfl

lemma link_mono [DecidableEq V] {H₁ H₂ : UniformMultiHypergraph (r + 1) V} (h : H₁ ≤ H₂) (v : V) :
    H₁.link v ≤ H₂.link v := fun _ ↦ by
  simp only [link_mult]
  split_ifs
  · exact h _
  · exact le_rfl

lemma IsIndep.link [DecidableEq V] {H : UniformMultiHypergraph (r + 1) V} {I : Finset V} {v : V}
    (hI : H.IsIndep I) (hv : v ∈ I) : (H.link v).IsIndep I := by
  intro A hA hAI
  simp only [link_mult] at hA
  split_ifs at hA
  · exact hI (insert v A) hA (insert_subset hv hAI)
  · exact absurd hA (lt_irrefl 0)

end Basic

section NumEdges

variable {r : ℕ} {V : Type*} [Fintype V]

/-- Helper bijection between `V` and `1`-element subsets of `V` for finite sums. -/
private lemma sum_powersetCard_one_eq_sum_univ {M : Type*} [AddCommMonoid M]
    (f : Finset V → M) :
    ∑ T ∈ (Finset.univ : Finset V).powersetCard 1, f T = ∑ v : V, f {v} := by
  symm
  refine Finset.sum_nbij (fun v ↦ ({v} : Finset V)) ?_ ?_ ?_ ?_
  · intro v _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton v⟩
  · intro _ _ _ _ h
    exact Finset.singleton_injective h
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    rcases Finset.card_eq_one.mp hT.2 with ⟨v, rfl⟩
    exact ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v), rfl⟩
  · intro _ _
    rfl

/-- The total number of edges (counted with multiplicity) of `H`. -/
def numEdges (H : UniformMultiHypergraph r V) : ℕ :=
  ∑ e ∈ (Finset.univ : Finset V).powersetCard r, H.mult e

lemma numEdges_def (H : UniformMultiHypergraph r V) :
    H.numEdges = ∑ e ∈ (Finset.univ : Finset V).powersetCard r, H.mult e := rfl

lemma numEdges_eq_sum_univ (H : UniformMultiHypergraph r V) :
    H.numEdges = ∑ e : Finset V, H.mult e := by
  rw [numEdges_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  rw [mem_powersetCard] at he
  exact H.mult_eq_zero_of_card_ne (fun hc ↦ he ⟨Finset.subset_univ _, hc⟩)

/-- `H` is nonempty if it has at least one edge (counted with multiplicity). -/
def IsNonempty (H : UniformMultiHypergraph r V) : Prop :=
  0 < H.numEdges

lemma isNonempty_def (H : UniformMultiHypergraph r V) : H.IsNonempty ↔ 0 < H.numEdges := Iff.rfl

@[simp, grind =]
lemma isNonempty_iff (H : UniformMultiHypergraph r V) : H.IsNonempty ↔ 0 < H.numEdges := Iff.rfl

lemma numEdges_pos {H : UniformMultiHypergraph r V} (hH : H.IsNonempty) : 0 < H.numEdges := hH

lemma numEdges_cast_pos {H : UniformMultiHypergraph r V} (hH : H.IsNonempty) :
    (0 : ℝ) < (H.numEdges : ℝ) := Nat.cast_pos.mpr hH

@[simp, grind =]
lemma numEdges_zero : (0 : UniformMultiHypergraph r V).numEdges = 0 := by simp [numEdges_def]

@[simp, grind =]
lemma numEdges_add (H₁ H₂ : UniformMultiHypergraph r V) :
    (H₁ + H₂).numEdges = H₁.numEdges + H₂.numEdges := by
  simp [numEdges_def, Finset.sum_add_distrib]

@[simp, grind =]
lemma numEdges_smul (k : ℕ) (H : UniformMultiHypergraph r V) :
    (k • H).numEdges = k * H.numEdges := by
  simp [numEdges_def, Finset.mul_sum]

lemma numEdges_mono {H₁ H₂ : UniformMultiHypergraph r V} (h : H₁ ≤ H₂) :
    H₁.numEdges ≤ H₂.numEdges := Finset.sum_le_sum fun e _ ↦ h e

lemma numEdges_sub_of_le {H₁ H₂ : UniformMultiHypergraph r V} (h : H₁ ≤ H₂) :
    (H₂ - H₁).numEdges = H₂.numEdges - H₁.numEdges := by
  have h1 := numEdges_add H₁ (H₂ - H₁)
  rw [add_sub_cancel_of_le h] at h1
  omega

lemma isNonempty_smul_iff {k : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph r V) :
    (k • H).IsNonempty ↔ H.IsNonempty := by
  simp only [isNonempty_iff, numEdges_smul, Nat.mul_pos_iff_of_pos_left hk]

lemma isNonempty_add_left {H₁ H₂ : UniformMultiHypergraph r V} (h : H₁.IsNonempty) :
    (H₁ + H₂).IsNonempty := by
  rw [isNonempty_iff, numEdges_add]
  exact Nat.add_pos_left h _

lemma isNonempty_add_right {H₁ H₂ : UniformMultiHypergraph r V} (h : H₂.IsNonempty) :
    (H₁ + H₂).IsNonempty := by
  rw [isNonempty_iff, numEdges_add]
  exact Nat.add_pos_right _ h

@[simp, grind =]
lemma numEdges_complete : (complete r V).numEdges = (Fintype.card V).choose r := by
  rw [numEdges_def]
  have h : ∑ e ∈ (Finset.univ : Finset V).powersetCard r, (complete r V).mult e =
      ∑ _e ∈ (Finset.univ : Finset V).powersetCard r, (1 : ℕ) :=
    Finset.sum_congr rfl fun e he ↦ by simp [complete_mult, (mem_powersetCard.mp he).2]
  rw [h, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ]

end NumEdges

section Finite

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

@[simp, grind =]
lemma numEdges_ofSimpleEdges (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = r) :
    (ofSimpleEdges E hE).numEdges = E.card := by
  rw [numEdges_eq_sum_univ]
  simp [ofSimpleEdges_mult]

/-- The degree of a vertex subset `T` in `H`: the sum of multiplicities of edges containing `T`. -/
def deg (H : UniformMultiHypergraph r V) (T : Finset V) : ℕ :=
  ∑ e ∈ (Finset.univ : Finset V).powersetCard r with T ⊆ e, H.mult e

lemma deg_def (H : UniformMultiHypergraph r V) (T : Finset V) :
    H.deg T = ∑ e ∈ (Finset.univ : Finset V).powersetCard r with T ⊆ e, H.mult e := rfl

lemma deg_eq_sum_univ (H : UniformMultiHypergraph r V) (T : Finset V) :
    H.deg T = ∑ e : Finset V, if T ⊆ e then H.mult e else 0 := by
  rw [deg_def, Finset.sum_filter]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  rw [mem_powersetCard] at he
  split_ifs
  · exact H.mult_eq_zero_of_card_ne (fun hc ↦ he ⟨Finset.subset_univ _, hc⟩)
  · rfl

lemma deg_eq_sum_powersetCard (H : UniformMultiHypergraph r V) (T : Finset V) :
    H.deg T = ∑ e ∈ (Finset.univ : Finset V).powersetCard r, if T ⊆ e then H.mult e else 0 := by
  rw [deg_def, Finset.sum_filter]

@[simp, grind =]
lemma deg_zero (T : Finset V) : (0 : UniformMultiHypergraph r V).deg T = 0 := by simp [deg_def]

@[simp, grind =]
lemma deg_empty (H : UniformMultiHypergraph r V) : H.deg ∅ = H.numEdges := by
  simp [deg_def, numEdges_def]

@[simp, grind =]
lemma deg_add (H₁ H₂ : UniformMultiHypergraph r V) (T : Finset V) :
    (H₁ + H₂).deg T = H₁.deg T + H₂.deg T := by
  simp [deg_def, Finset.sum_add_distrib]

@[simp, grind =]
lemma deg_smul (k : ℕ) (H : UniformMultiHypergraph r V) (T : Finset V) :
    (k • H).deg T = k * H.deg T := by
  simp [deg_def, Finset.mul_sum]

lemma deg_mono {H₁ H₂ : UniformMultiHypergraph r V} (h : H₁ ≤ H₂) (T : Finset V) :
    H₁.deg T ≤ H₂.deg T := Finset.sum_le_sum fun e _ ↦ h e

lemma deg_le_numEdges (H : UniformMultiHypergraph r V) (T : Finset V) : H.deg T ≤ H.numEdges := by
  rw [deg_def, numEdges_def]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma deg_eq_zero_of_card_gt (H : UniformMultiHypergraph r V) {T : Finset V} (hT : r < T.card) :
    H.deg T = 0 := by
  rw [deg_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powersetCard] at he
  have := Finset.card_le_card he.2
  omega

/-- The vertex degree `deg_H v = deg_H {v}` of a vertex `v` in `H`. -/
def vdeg (H : UniformMultiHypergraph r V) (v : V) : ℕ := H.deg {v}

lemma vdeg_def (H : UniformMultiHypergraph r V) (v : V) : H.vdeg v = H.deg {v} := rfl

@[simp, grind =]
lemma vdeg_zero (v : V) : (0 : UniformMultiHypergraph r V).vdeg v = 0 := deg_zero {v}

@[simp, grind =]
lemma vdeg_add (H₁ H₂ : UniformMultiHypergraph r V) (v : V) :
    (H₁ + H₂).vdeg v = H₁.vdeg v + H₂.vdeg v := deg_add H₁ H₂ {v}

@[simp, grind =]
lemma vdeg_smul (k : ℕ) (H : UniformMultiHypergraph r V) (v : V) :
    (k • H).vdeg v = k * H.vdeg v := deg_smul k H {v}

lemma vdeg_mono {H₁ H₂ : UniformMultiHypergraph r V} (h : H₁ ≤ H₂) (v : V) :
    H₁.vdeg v ≤ H₂.vdeg v := deg_mono h {v}

lemma vdeg_le_numEdges (H : UniformMultiHypergraph r V) (v : V) :
    H.vdeg v ≤ H.numEdges := deg_le_numEdges H {v}

/-- The maximum `t`-degree `Δ_t(H)` of `H`. -/
def maxDeg (H : UniformMultiHypergraph r V) (t : ℕ) : ℕ :=
  ((Finset.univ : Finset V).powersetCard t).sup H.deg

lemma maxDeg_def (H : UniformMultiHypergraph r V) (t : ℕ) :
    H.maxDeg t = ((Finset.univ : Finset V).powersetCard t).sup H.deg := rfl

lemma deg_le_maxDeg (H : UniformMultiHypergraph r V) {t : ℕ} {T : Finset V} (hT : T.card = t) :
    H.deg T ≤ H.maxDeg t :=
  Finset.le_sup (f := H.deg) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩)

lemma vdeg_le_maxDeg_one (H : UniformMultiHypergraph r V) (v : V) : H.vdeg v ≤ H.maxDeg 1 :=
  H.deg_le_maxDeg (Finset.card_singleton v)

lemma maxDeg_le_iff (H : UniformMultiHypergraph r V) {t n : ℕ} :
    H.maxDeg t ≤ n ↔ ∀ T : Finset V, T.card = t → H.deg T ≤ n := by
  rw [maxDeg_def, Finset.sup_le_iff]
  exact ⟨fun h T hT ↦ h T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩),
    fun h T hT ↦ h T (Finset.mem_powersetCard.mp hT).2⟩

lemma maxDeg_one_le_iff (H : UniformMultiHypergraph r V) {n : ℕ} :
    H.maxDeg 1 ≤ n ↔ ∀ v : V, H.vdeg v ≤ n := by
  rw [maxDeg_le_iff]
  refine ⟨fun h v ↦ h {v} (Finset.card_singleton v), fun h T hT ↦ ?_⟩
  rcases Finset.card_eq_one.mp hT with ⟨v, rfl⟩
  exact h v

lemma maxDeg_mono {H₁ H₂ : UniformMultiHypergraph r V} (h : H₁ ≤ H₂) (t : ℕ) :
    H₁.maxDeg t ≤ H₂.maxDeg t :=
  Finset.sup_le fun T hT ↦ (deg_mono h T).trans (Finset.le_sup (f := H₂.deg) hT)

/-- Delete a set `D` of vertices (and all edges intersecting `D`) from `H`. -/
def deleteVerts (H : UniformMultiHypergraph r V) (D : Finset V) : UniformMultiHypergraph r V :=
  H.induce (Finset.univ \ D)

lemma deleteVerts_def (H : UniformMultiHypergraph r V) (D : Finset V) :
    H.deleteVerts D = H.induce (Finset.univ \ D) := rfl

@[simp, grind =]
lemma deleteVerts_mult (H : UniformMultiHypergraph r V) (D e : Finset V) :
    (H.deleteVerts D).mult e = if Disjoint e D then H.mult e else 0 := by
  simp only [deleteVerts_def, induce_mult]
  have hiff : e ⊆ Finset.univ \ D ↔ Disjoint e D := by
    rw [Finset.subset_sdiff, and_iff_right (Finset.subset_univ _)]
  simp [hiff]

lemma deleteVerts_le (H : UniformMultiHypergraph r V) (D : Finset V) :
    H.deleteVerts D ≤ H := H.induce_le _

lemma deleteVerts_vdeg_eq_zero (H : UniformMultiHypergraph r V) {D : Finset V} {v : V}
    (hv : v ∈ D) : (H.deleteVerts D).vdeg v = 0 := by
  rw [vdeg_def, deg_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have hve : v ∈ e := Finset.singleton_subset_iff.mp he.2
  rw [deleteVerts_mult, ite_eq_right_iff]
  intro hdisj
  exact absurd (Finset.disjoint_left.mp hdisj hve hv) False.elim

/-- Delete a single vertex `v` (and all edges containing `v`) from `H`. -/
def deleteVert (H : UniformMultiHypergraph r V) (v : V) : UniformMultiHypergraph r V :=
  H.deleteVerts {v}

lemma deleteVert_def (H : UniformMultiHypergraph r V) (v : V) :
    H.deleteVert v = H.deleteVerts {v} := rfl

@[simp, grind =]
lemma deleteVert_mult (H : UniformMultiHypergraph r V) (v : V) (e : Finset V) :
    (H.deleteVert v).mult e = if v ∉ e then H.mult e else 0 := by
  simp [deleteVert_def, deleteVerts_mult]

lemma deleteVert_le (H : UniformMultiHypergraph r V) (v : V) :
    H.deleteVert v ≤ H := H.deleteVerts_le {v}

@[simp, grind =]
lemma deleteVert_vdeg_self (H : UniformMultiHypergraph r V) (v : V) :
    (H.deleteVert v).vdeg v = 0 := H.deleteVerts_vdeg_eq_zero (Finset.mem_singleton_self v)

lemma numEdges_deleteVert (H : UniformMultiHypergraph r V) (v : V) :
    (H.deleteVert v).numEdges + H.vdeg v = H.numEdges := by
  rw [numEdges_def, vdeg_def, deg_eq_sum_powersetCard, numEdges_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [deleteVert_mult, Finset.singleton_subset_iff]
  split_ifs <;> omega

/-- Number of edges removed by deleting vertex set `D` is at most `∑ v ∈ D, H.vdeg v`. -/
lemma numEdges_sub_deleteVerts_le_sum_vdeg (H : UniformMultiHypergraph r V) (D : Finset V) :
    H.numEdges ≤ (H.deleteVerts D).numEdges + ∑ v ∈ D, H.vdeg v := by
  have hsum : ∑ v ∈ D, H.vdeg v =
      ∑ e ∈ (Finset.univ : Finset V).powersetCard r, (e ∩ D).card * H.mult e := by
    simp_rw [vdeg_def, deg_eq_sum_powersetCard]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 : ∑ v ∈ D, (if ({v} : Finset V) ⊆ e then H.mult e else 0) =
        ∑ _v ∈ D with _v ∈ e, H.mult e := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have h2 : D.filter (fun v ↦ v ∈ e) = e ∩ D := by ext v; simp [and_comm]
    rw [h1, h2, Finset.sum_const, smul_eq_mul]
  rw [hsum, numEdges_def, numEdges_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [deleteVerts_mult]
  split_ifs with hdisj
  · exact Nat.le_add_right _ _
  · rw [Nat.zero_add]
    have hpos : 0 < (e ∩ D).card := by
      rcases Finset.not_disjoint_iff.mp hdisj with ⟨v, hve, hvD⟩
      exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hve, hvD⟩⟩
    exact Nat.le_mul_of_pos_left _ hpos

/-! ### Link hypergraph identities -/

/-- The number of edges of the link hypergraph `H.link v` equals `H.vdeg v`. -/
@[simp, grind =]
lemma numEdges_link (H : UniformMultiHypergraph (r + 1) V) (v : V) :
    (H.link v).numEdges = H.vdeg v := by
  rw [numEdges_def, vdeg_def, deg_def]
  have hfilter : ∑ A ∈ (Finset.univ : Finset V).powersetCard r, (H.link v).mult A =
      ∑ A ∈ (Finset.univ : Finset V).powersetCard r with v ∉ A, H.mult (insert v A) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun A hA ↦ by simp [link_mult, (mem_powersetCard.mp hA).2]
  rw [hfilter]
  refine Finset.sum_nbij (fun A ↦ insert v A) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hA.2, hA.1.2]⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v A)⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
    simpa [Finset.erase_insert hA₁.2, Finset.erase_insert hA₂.2] using
      congr_arg (fun s ↦ s.erase v) heq
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at he
    have hve : v ∈ e := Finset.singleton_subset_iff.mp he.2
    refine ⟨e.erase v, ?_, Finset.insert_erase hve⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hve, he.1.2]; omega⟩,
      Finset.notMem_erase v e⟩
  · intro _ _; rfl

/-- Degree of `T` in the link hypergraph `H.link v`. -/
@[simp, grind =]
lemma deg_link (H : UniformMultiHypergraph (r + 1) V) (v : V) (T : Finset V) :
    (H.link v).deg T = if v ∈ T then 0 else H.deg (insert v T) := by
  split_ifs with hvT
  · rw [deg_def]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    simp [link_mult, (Finset.mem_filter.mp hA).2 hvT]
  · rw [deg_def, deg_def]
    have hfilter : ∑ A ∈ (Finset.univ : Finset V).powersetCard r with T ⊆ A, (H.link v).mult A =
        ∑ A ∈ (Finset.univ : Finset V).powersetCard r with T ⊆ A ∧ v ∉ A, H.mult (insert v A) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      by_cases hTA : T ⊆ A <;> by_cases hvA : v ∉ A <;>
        simp [link_mult, (mem_powersetCard.mp hA).2, hTA, hvA]
    rw [hfilter]
    refine Finset.sum_nbij (fun A ↦ insert v A) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hA.2.2, hA.1.2]⟩,
        Finset.insert_subset_insert v hA.2.1⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
      simpa [Finset.erase_insert hA₁.2.2, Finset.erase_insert hA₂.2.2] using
        congr_arg (fun s ↦ s.erase v) heq
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at he
      have hve : v ∈ e := he.2 (Finset.mem_insert_self v T)
      refine ⟨e.erase v, ?_, Finset.insert_erase hve⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hve, he.1.2]; omega⟩,
        fun x hx ↦ Finset.mem_erase.mpr
          ⟨fun hxv ↦ hvT (hxv ▸ hx), he.2 (Finset.mem_insert_of_mem hx)⟩,
        Finset.notMem_erase v e⟩
    · intro _ _; rfl

/-! ### Double-counting identities -/

/-- Double counting `t`-degrees: `∑_{T ∈ V^(t)} deg_H T = C(r, t) * e(H)`. -/
lemma sum_deg_powersetCard (H : UniformMultiHypergraph r V) (t : ℕ) :
    ∑ T ∈ (Finset.univ : Finset V).powersetCard t, H.deg T = r.choose t * H.numEdges := by
  simp_rw [deg_eq_sum_powersetCard]
  rw [Finset.sum_comm, numEdges_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.mem_powersetCard] at he
  have hsub : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, (if T ⊆ e then H.mult e else 0) =
      ∑ _T ∈ e.powersetCard t, H.mult e := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hsub, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, he.2]

/-- Handshaking lemma for `r`-uniform multi-hypergraphs: `∑_{v ∈ V} deg_H v = r * e(H)`. -/
lemma sum_vdeg (H : UniformMultiHypergraph r V) : ∑ v : V, H.vdeg v = r * H.numEdges := by
  have h1 := H.sum_deg_powersetCard 1
  rw [Nat.choose_one_right, sum_powersetCard_one_eq_sum_univ] at h1
  exact h1

/-- Double counting extensions of `T` by a single vertex `v ∉ T`:
`∑_{v ∈ V \ T} deg_H (insert v T) = (r - |T|) * deg_H T`. -/
lemma sum_deg_insert_sdiff (H : UniformMultiHypergraph r V) (T : Finset V) :
    ∑ v ∈ Finset.univ \ T, H.deg (insert v T) = (r - T.card) * H.deg T := by
  simp_rw [deg_eq_sum_powersetCard]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.mem_powersetCard] at he
  by_cases hTe : T ⊆ e
  · simp only [hTe, ↓reduceIte]
    have hfilt : ∑ v ∈ Finset.univ \ T, (if insert v T ⊆ e then H.mult e else 0) =
        ∑ _v ∈ e \ T, H.mult e := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.insert_subset_iff, hTe, and_comm]
    rw [hfilt, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hTe, he.2]
  · simp only [hTe, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hni : ¬ insert v T ⊆ e := fun h ↦ hTe ((Finset.subset_insert v T).trans h)
    simp [hni]

/-- Complete `r`-uniform hypergraph `t`-degree formula. -/
lemma deg_complete {t : ℕ} (ht : t ≤ r) {T : Finset V} (hT : T.card = t) :
    (complete r V).deg T = (Fintype.card V - t).choose (r - t) := by
  rw [deg_def]
  have hsum : ∑ e ∈ (Finset.univ : Finset V).powersetCard r with T ⊆ e, (complete r V).mult e =
      ((Finset.univ : Finset V).powersetCard r |>.filter (fun e ↦ T ⊆ e)).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun e he ↦ by
      simp [complete_mult, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2]
  rw [hsum]
  have hbij : ((Finset.univ : Finset V).powersetCard r |>.filter (fun e ↦ T ⊆ e)).card =
      ((Finset.univ \ T).powersetCard (r - t)).card := by
    refine Finset.card_bij (fun e _ ↦ e \ T) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, Finset.mem_powersetCard] at he
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl,
          by rw [Finset.card_sdiff_of_subset he.2, he.1.2, hT]⟩
    · intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_filter] at he₁ he₂
      simpa [Finset.sdiff_union_of_subset he₁.2, Finset.sdiff_union_of_subset he₂.2] using
        congr_arg (fun s ↦ s ∪ T) heq
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hdisj : Disjoint s T := Finset.disjoint_of_subset_left hs.1 Finset.sdiff_disjoint
      refine ⟨s ∪ T, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hs.2, hT]; omega⟩,
        Finset.subset_union_right⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, hT]

/-! ### Degree measures and norms -/

/-- The `t`-degree measure `σ_H^{(t)}(T)` of an `r`-uniform multi-hypergraph `H`. -/
noncomputable def degMeasure (H : UniformMultiHypergraph r V) (t : ℕ) (T : Finset V) : ℝ :=
  if T.card = t then (H.deg T : ℝ) / ((r.choose t : ℝ) * (H.numEdges : ℝ)) else 0

lemma degMeasure_def (H : UniformMultiHypergraph r V) (t : ℕ) (T : Finset V) :
    H.degMeasure t T =
      if T.card = t then (H.deg T : ℝ) / ((r.choose t : ℝ) * (H.numEdges : ℝ)) else 0 := rfl

@[simp, grind =]
lemma degMeasure_of_card_eq (H : UniformMultiHypergraph r V) {t : ℕ} {T : Finset V}
    (hT : T.card = t) :
    H.degMeasure t T = (H.deg T : ℝ) / ((r.choose t : ℝ) * (H.numEdges : ℝ)) := by
  simp [degMeasure_def, hT]

@[simp, grind =]
lemma degMeasure_of_card_ne (H : UniformMultiHypergraph r V) {t : ℕ} {T : Finset V}
    (hT : T.card ≠ t) : H.degMeasure t T = 0 := by
  simp [degMeasure_def, hT]

lemma degMeasure_nonneg (H : UniformMultiHypergraph r V) (t : ℕ) (T : Finset V) :
    0 ≤ H.degMeasure t T := by
  rw [degMeasure_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- The `1`-degree measure `σ_H(v) = σ_H^{(1)}({v})` of a vertex `v`. -/
noncomputable def degMeasure1 (H : UniformMultiHypergraph r V) (v : V) : ℝ := H.degMeasure 1 {v}

lemma degMeasure1_def (H : UniformMultiHypergraph r V) (v : V) :
    H.degMeasure1 v = H.degMeasure 1 {v} := rfl

lemma degMeasure1_eq (H : UniformMultiHypergraph r V) (v : V) :
    H.degMeasure1 v = (H.vdeg v : ℝ) / ((r : ℝ) * (H.numEdges : ℝ)) := by
  simp [degMeasure1_def, degMeasure_of_card_eq, vdeg_def]

lemma degMeasure1_nonneg (H : UniformMultiHypergraph r V) (v : V) :
    0 ≤ H.degMeasure1 v := H.degMeasure_nonneg 1 {v}

/-- Sum of the `t`-degree measure over all `t`-subsets is `1` for nonempty `H` and `t ≤ r`. -/
lemma sum_degMeasure {H : UniformMultiHypergraph r V} (hH : H.IsNonempty) {t : ℕ} (ht : t ≤ r) :
    ∑ T ∈ (Finset.univ : Finset V).powersetCard t, H.degMeasure t T = 1 := by
  have h1 : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, H.degMeasure t T =
      (∑ T ∈ (Finset.univ : Finset V).powersetCard t, (H.deg T : ℝ)) /
        ((r.choose t : ℝ) * (H.numEdges : ℝ)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun T hT ↦ H.degMeasure_of_card_eq (Finset.mem_powersetCard.mp hT).2
  rw [h1, ← Nat.cast_sum, H.sum_deg_powersetCard t, Nat.cast_mul]
  have hch : (0 : ℝ) < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  exact div_self (ne_of_gt (mul_pos hch (H.numEdges_cast_pos hH)))

/-- Sum of the `1`-degree measure over all vertices is `1` for nonempty `H` and `1 ≤ r`. -/
lemma sum_degMeasure1 {H : UniformMultiHypergraph r V} (hH : H.IsNonempty) (hr : 1 ≤ r) :
    ∑ v : V, H.degMeasure1 v = 1 := by
  have h1 := H.sum_degMeasure hH hr
  rw [sum_powersetCard_one_eq_sum_univ] at h1
  exact h1

/-- Squared `ℓ²`-norm `‖σ_H^{(t)}‖²` of the `t`-degree measure. -/
noncomputable def degMeasureNormSq (H : UniformMultiHypergraph r V) (t : ℕ) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset V).powersetCard t, (H.degMeasure t T) ^ 2

lemma degMeasureNormSq_def (H : UniformMultiHypergraph r V) (t : ℕ) :
    H.degMeasureNormSq t =
      ∑ T ∈ (Finset.univ : Finset V).powersetCard t, (H.degMeasure t T) ^ 2 := rfl

lemma degMeasureNormSq_nonneg (H : UniformMultiHypergraph r V) (t : ℕ) :
    0 ≤ H.degMeasureNormSq t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma degMeasureNormSq_one_eq_sum_univ (H : UniformMultiHypergraph r V) :
    H.degMeasureNormSq 1 = ∑ v : V, (H.degMeasure1 v) ^ 2 := by
  rw [degMeasureNormSq_def, sum_powersetCard_one_eq_sum_univ]
  rfl

/-- `ℓ²`-norm `‖σ_H^{(t)}‖` of the `t`-degree measure. -/
noncomputable def degMeasureNorm (H : UniformMultiHypergraph r V) (t : ℕ) : ℝ :=
  Real.sqrt (H.degMeasureNormSq t)

lemma degMeasureNorm_def (H : UniformMultiHypergraph r V) (t : ℕ) :
    H.degMeasureNorm t = Real.sqrt (H.degMeasureNormSq t) := rfl

lemma degMeasureNorm_nonneg (H : UniformMultiHypergraph r V) (t : ℕ) :
    0 ≤ H.degMeasureNorm t := Real.sqrt_nonneg _

@[simp, grind =]
lemma degMeasureNorm_sq (H : UniformMultiHypergraph r V) (t : ℕ) :
    (H.degMeasureNorm t) ^ 2 = H.degMeasureNormSq t := Real.sq_sqrt (H.degMeasureNormSq_nonneg t)

/-- Weighted squared `ℓ²`-norm `‖σ_α(H)‖² = ∑_{t=1}^k α_t ‖σ_H^{(t)}‖²`. -/
noncomputable def weightedDegMeasureNormSq {k : ℕ} (H : UniformMultiHypergraph r V)
    (α : Fin k → ℝ) : ℝ :=
  ∑ t : Fin k, α t * H.degMeasureNormSq (t.1 + 1)

lemma weightedDegMeasureNormSq_def {k : ℕ} (H : UniformMultiHypergraph r V) (α : Fin k → ℝ) :
    H.weightedDegMeasureNormSq α = ∑ t : Fin k, α t * H.degMeasureNormSq (t.1 + 1) := rfl

lemma weightedDegMeasureNormSq_nonneg {k : ℕ} (H : UniformMultiHypergraph r V) {α : Fin k → ℝ}
    (hα : ∀ t, 0 ≤ α t) : 0 ≤ H.weightedDegMeasureNormSq α :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (hα t) (H.degMeasureNormSq_nonneg _)

/-- Weighted `ℓ²`-norm `‖σ_α(H)‖ = √(‖σ_α(H)‖²)`. -/
noncomputable def weightedDegMeasureNorm {k : ℕ} (H : UniformMultiHypergraph r V)
    (α : Fin k → ℝ) : ℝ :=
  Real.sqrt (H.weightedDegMeasureNormSq α)

lemma weightedDegMeasureNorm_def {k : ℕ} (H : UniformMultiHypergraph r V) (α : Fin k → ℝ) :
    H.weightedDegMeasureNorm α = Real.sqrt (H.weightedDegMeasureNormSq α) := rfl

lemma weightedDegMeasureNorm_nonneg {k : ℕ} (H : UniformMultiHypergraph r V) (α : Fin k → ℝ) :
    0 ≤ H.weightedDegMeasureNorm α := Real.sqrt_nonneg _

lemma weightedDegMeasureNorm_sq {k : ℕ} (H : UniformMultiHypergraph r V) {α : Fin k → ℝ}
    (hα : ∀ t, 0 ≤ α t) : (H.weightedDegMeasureNorm α) ^ 2 = H.weightedDegMeasureNormSq α :=
  Real.sq_sqrt (H.weightedDegMeasureNormSq_nonneg hα)

/-- The robust degree parameter `Del_t(H) = (r / t) * e(H) * ‖σ_H^{(t)}‖²` (eq. (4)). -/
noncomputable def hatDelta (H : UniformMultiHypergraph r V) (t : ℕ) : ℝ :=
  ((r : ℝ) / (t : ℝ)) * (H.numEdges : ℝ) * H.degMeasureNormSq t

lemma hatDelta_def (H : UniformMultiHypergraph r V) (t : ℕ) :
    H.hatDelta t = ((r : ℝ) / (t : ℝ)) * (H.numEdges : ℝ) * H.degMeasureNormSq t := rfl

lemma hatDelta_nonneg (H : UniformMultiHypergraph r V) (t : ℕ) : 0 ≤ H.hatDelta t := by
  rw [hatDelta_def]
  exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg t))
    (Nat.cast_nonneg _)) (H.degMeasureNormSq_nonneg t)

/-- The weighted robust degree parameter `Del_α(A) = ∑_{t=1}^r α_t * Del_{t+1}(A)` for an
`(r + 1)`-uniform multi-hypergraph `A`. -/
noncomputable def hatDeltaWeighted (H : UniformMultiHypergraph (r + 1) V) (α : Fin r → ℝ) : ℝ :=
  ∑ t : Fin r, α t * H.hatDelta (t.1 + 2)

lemma hatDeltaWeighted_def (H : UniformMultiHypergraph (r + 1) V) (α : Fin r → ℝ) :
    H.hatDeltaWeighted α = ∑ t : Fin r, α t * H.hatDelta (t.1 + 2) := rfl

lemma hatDeltaWeighted_nonneg (H : UniformMultiHypergraph (r + 1) V) {α : Fin r → ℝ}
    (hα : ∀ t, 0 ≤ α t) : 0 ≤ H.hatDeltaWeighted α :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (hα t) (H.hatDelta_nonneg _)

/-! ### Scaling invariance and complete hypergraph degree measure -/

@[simp, grind =]
lemma degMeasure_smul {k : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph r V) (t : ℕ) :
    (k • H).degMeasure t = H.degMeasure t := by
  ext T
  rw [degMeasure_def, degMeasure_def]
  split_ifs with hT
  · simp only [deg_smul, numEdges_smul, Nat.cast_mul]
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    rw [show (r.choose t : ℝ) * ((k : ℝ) * (H.numEdges : ℝ)) =
      (k : ℝ) * ((r.choose t : ℝ) * (H.numEdges : ℝ)) by ring]
    exact mul_div_mul_left _ _ hk'
  · rfl

@[simp, grind =]
lemma degMeasure1_smul {k : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph r V) (v : V) :
    (k • H).degMeasure1 v = H.degMeasure1 v := by
  rw [degMeasure1_def, degMeasure1_def, degMeasure_smul hk]

@[simp, grind =]
lemma degMeasureNormSq_smul {k : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph r V) (t : ℕ) :
    (k • H).degMeasureNormSq t = H.degMeasureNormSq t := by
  simp [degMeasureNormSq_def, degMeasure_smul hk]

@[simp, grind =]
lemma degMeasureNorm_smul {k : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph r V) (t : ℕ) :
    (k • H).degMeasureNorm t = H.degMeasureNorm t := by
  simp [degMeasureNorm_def, degMeasureNormSq_smul hk]

@[simp, grind =]
lemma weightedDegMeasureNormSq_smul {k m : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph r V)
    (α : Fin m → ℝ) :
    (k • H).weightedDegMeasureNormSq α = H.weightedDegMeasureNormSq α := by
  simp [weightedDegMeasureNormSq_def, degMeasureNormSq_smul hk]

@[simp, grind =]
lemma weightedDegMeasureNorm_smul {k m : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph r V)
    (α : Fin m → ℝ) :
    (k • H).weightedDegMeasureNorm α = H.weightedDegMeasureNorm α := by
  simp [weightedDegMeasureNorm_def, weightedDegMeasureNormSq_smul hk]

@[simp, grind =]
lemma hatDelta_smul {k : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph r V) (t : ℕ) :
    (k • H).hatDelta t = (k : ℝ) * H.hatDelta t := by
  rw [hatDelta_def, hatDelta_def, numEdges_smul, Nat.cast_mul, degMeasureNormSq_smul hk]
  ring

@[simp, grind =]
lemma hatDeltaWeighted_smul {k : ℕ} (hk : 0 < k) (H : UniformMultiHypergraph (r + 1) V)
    (α : Fin r → ℝ) :
    (k • H).hatDeltaWeighted α = (k : ℝ) * H.hatDeltaWeighted α := by
  rw [hatDeltaWeighted_def, hatDeltaWeighted_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [hatDelta_smul hk]; ring

/-- The `t`-degree measure of the complete `r`-uniform hypergraph on `V` is uniform on
`t`-element subsets for `t ≤ r ≤ |V|`. -/
lemma degMeasure_complete {t : ℕ} (ht : t ≤ r) (hr : r ≤ Fintype.card V) {T : Finset V}
    (hT : T.card = t) :
    (complete r V).degMeasure t T = ((Fintype.card V).choose t : ℝ)⁻¹ := by
  rw [degMeasure_of_card_eq _ hT, deg_complete ht hT, numEdges_complete]
  have hmul : (Fintype.card V).choose r * r.choose t =
      (Fintype.card V).choose t * (Fintype.card V - t).choose (r - t) :=
    Nat.choose_mul (n := Fintype.card V) ht
  have hpos1 : (0 : ℝ) < ((Fintype.card V).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hpos2 : (0 : ℝ) < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hpos3 : (0 : ℝ) < ((Fintype.card V).choose t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (ht.trans hr))
  rw [div_eq_iff (ne_of_gt (mul_pos hpos2 hpos1))]
  have hmulR : ((Fintype.card V).choose r : ℝ) * (r.choose t : ℝ) =
      ((Fintype.card V).choose t : ℝ) * ((Fintype.card V - t).choose (r - t) : ℝ) := by
    exact_mod_cast hmul
  rw [mul_comm (r.choose t : ℝ), hmulR, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos3), one_mul]

/-- The squared `ℓ²`-norm of the `t`-degree measure of the complete `r`-uniform hypergraph equals
`C(|V|, t)⁻¹` for `t ≤ r ≤ |V|`. -/
lemma degMeasureNormSq_complete {t : ℕ} (ht : t ≤ r) (hr : r ≤ Fintype.card V) :
    (complete r V).degMeasureNormSq t = ((Fintype.card V).choose t : ℝ)⁻¹ := by
  rw [degMeasureNormSq_def]
  have hsum : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, ((complete r V).degMeasure t T) ^ 2 =
      ∑ _T ∈ (Finset.univ : Finset V).powersetCard t, (((Fintype.card V).choose t : ℝ)⁻¹) ^ 2 :=
    Finset.sum_congr rfl fun T hT ↦ by
      rw [degMeasure_complete ht hr (Finset.mem_powersetCard.mp hT).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
  have hpos : ((Fintype.card V).choose t : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (ht.trans hr)))
  field_simp [hpos]

end Finite

end UniformMultiHypergraph

/-! ### Properties of degree measures (Section 3) -/

section Section3

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: `deg_H (insert v T) ≤ vdeg_H v`. -/
private lemma deg_insert_le_vdeg (H : UniformMultiHypergraph r V) (v : V) (T : Finset V) :
    H.deg (insert v T) ≤ H.vdeg v := by
  rw [UniformMultiHypergraph.vdeg_def, UniformMultiHypergraph.deg_def,
    UniformMultiHypergraph.deg_def]
  refine Finset.sum_le_sum_of_subset fun e he ↦ ?_
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v T)).trans he.2⟩

/-- Helper: sum over `V` with `v ∈ T` zeroed out equals sum over `V \ T`. -/
private lemma sum_ite_mem_eq_sum_sdiff (T : Finset V) (f : V → ℝ) :
    ∑ v : V, (if v ∈ T then (0 : ℝ) else f v) = ∑ v ∈ Finset.univ \ T, f v := by
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ T)]
  have h1 : ∑ v : V, (if v ∈ T then (0 : ℝ) else f v) + ∑ v ∈ T, f v = ∑ v : V, f v := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun v ↦ v ∈ T) (f := f)]
    have hA : ∑ v ∈ Finset.univ with v ∈ T, f v = ∑ v ∈ T, f v :=
      Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
    have hB : ∑ v : V, (if v ∈ T then (0 : ℝ) else f v) = ∑ v ∈ Finset.univ with v ∉ T, f v := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    rw [hA, hB, add_comm]
  linarith

/-- General lower and upper bounds on `‖σ_H^{(t)}‖²` in terms of `|V|`, `e(H)`, and `Δ_t(H)`
(Fact 3.1). -/
theorem fact_codegree_measure_norm_bounds {H : UniformMultiHypergraph r V} (hH : H.IsNonempty)
    {t : ℕ} (ht : t ≤ r) :
    max (1 / ((Fintype.card V).choose t : ℝ)) (1 / ((r.choose t : ℝ) * (H.numEdges : ℝ))) ≤
        H.degMeasureNormSq t ∧
      H.degMeasureNormSq t ≤ (H.maxDeg t : ℝ) / ((r.choose t : ℝ) * (H.numEdges : ℝ)) := by
  have hch : (0 : ℝ) < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have he : (0 : ℝ) < (H.numEdges : ℝ) := H.numEdges_cast_pos hH
  have hden : (0 : ℝ) < (r.choose t : ℝ) * (H.numEdges : ℝ) := mul_pos hch he
  have hsum1 : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, H.degMeasure t T = 1 :=
    H.sum_degMeasure hH ht
  constructor
  · let supp := ((Finset.univ : Finset V).powersetCard t).filter (fun T ↦ 0 < H.deg T)
    have hsupp_sub : supp ⊆ (Finset.univ : Finset V).powersetCard t := Finset.filter_subset _ _
    have hdeg_zero : ∀ T ∈ (Finset.univ : Finset V).powersetCard t, T ∉ supp → H.deg T = 0 := by
      intro T hT hTn
      by_contra hne
      exact hTn (Finset.mem_filter.mpr ⟨hT, Nat.pos_of_ne_zero hne⟩)
    have hsum_supp : ∑ T ∈ supp, H.degMeasure t T = 1 := by
      rw [← hsum1]
      exact Finset.sum_subset hsupp_sub fun T hT hTn ↦ by
        simp [H.degMeasure_of_card_eq (Finset.mem_powersetCard.mp hT).2, hdeg_zero T hT hTn]
    have hsq_supp : H.degMeasureNormSq t = ∑ T ∈ supp, (H.degMeasure t T) ^ 2 := by
      rw [UniformMultiHypergraph.degMeasureNormSq_def]
      symm
      exact Finset.sum_subset hsupp_sub fun T hT hTn ↦ by
        simp [H.degMeasure_of_card_eq (Finset.mem_powersetCard.mp hT).2, hdeg_zero T hT hTn]
    have hsupp_pos : (0 : ℝ) < (supp.card : ℝ) := by
      have hne : supp.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsum_supp
        norm_num at hsum_supp
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hcs : (1 : ℝ) ≤ (supp.card : ℝ) * H.degMeasureNormSq t := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := supp) (f := H.degMeasure t)
      rw [hsum_supp, one_pow, ← hsq_supp] at h1
      exact h1
    have hinv_le : 1 / (supp.card : ℝ) ≤ H.degMeasureNormSq t := by
      rw [div_le_iff₀ hsupp_pos]
      simpa [mul_comm] using hcs
    have hcard_le1 : supp.card ≤ (Fintype.card V).choose t :=
      (Finset.card_le_card hsupp_sub).trans
        (by rw [Finset.card_powersetCard, Finset.card_univ])
    have hcard_le2 : supp.card ≤ r.choose t * H.numEdges := by
      calc supp.card = ∑ _T ∈ supp, 1 := by simp
        _ ≤ ∑ T ∈ supp, H.deg T := Finset.sum_le_sum fun T hT ↦ (Finset.mem_filter.mp hT).2
        _ ≤ ∑ T ∈ (Finset.univ : Finset V).powersetCard t, H.deg T :=
            Finset.sum_le_sum_of_subset hsupp_sub
        _ = r.choose t * H.numEdges := H.sum_deg_powersetCard t
    refine max_le (le_trans ?_ hinv_le) (le_trans ?_ hinv_le)
    · exact one_div_le_one_div_of_le hsupp_pos (by exact_mod_cast hcard_le1)
    · exact one_div_le_one_div_of_le hsupp_pos (by exact_mod_cast hcard_le2)
  · rw [UniformMultiHypergraph.degMeasureNormSq_def]
    calc ∑ T ∈ (Finset.univ : Finset V).powersetCard t, (H.degMeasure t T) ^ 2
        ≤ ∑ T ∈ (Finset.univ : Finset V).powersetCard t,
            ((H.maxDeg t : ℝ) / ((r.choose t : ℝ) * (H.numEdges : ℝ))) * H.degMeasure t T := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          rw [Finset.mem_powersetCard] at hT
          rw [sq]
          refine mul_le_mul_of_nonneg_right ?_ (H.degMeasure_nonneg t T)
          rw [H.degMeasure_of_card_eq hT.2]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (H.deg_le_maxDeg hT.2)) (le_of_lt hden)
      _ = ((H.maxDeg t : ℝ) / ((r.choose t : ℝ) * (H.numEdges : ℝ))) *
            ∑ T ∈ (Finset.univ : Finset V).powersetCard t, H.degMeasure t T := by
          rw [← Finset.mul_sum]
      _ = (H.maxDeg t : ℝ) / ((r.choose t : ℝ) * (H.numEdges : ℝ)) := by rw [hsum1, mul_one]

/-- Pointwise comparison of `t`-degree measures for a nonempty subhypergraph `H' ≤ H`. -/
lemma degMeasure_le_of_le {H' H : UniformMultiHypergraph r V} (hle : H' ≤ H) (hH' : H'.IsNonempty)
    (t : ℕ) (T : Finset V) :
    H'.degMeasure t T ≤ ((H.numEdges : ℝ) / (H'.numEdges : ℝ)) * H.degMeasure t T := by
  rw [UniformMultiHypergraph.degMeasure_def, UniformMultiHypergraph.degMeasure_def]
  split_ifs with hT
  · have hH : H.IsNonempty := lt_of_lt_of_le hH' (UniformMultiHypergraph.numEdges_mono hle)
    have he' : (0 : ℝ) < (H'.numEdges : ℝ) := H'.numEdges_cast_pos hH'
    have he : (0 : ℝ) < (H.numEdges : ℝ) := H.numEdges_cast_pos hH
    have hdeg : (H'.deg T : ℝ) ≤ (H.deg T : ℝ) :=
      Nat.cast_le.mpr (UniformMultiHypergraph.deg_mono hle T)
    by_cases hch : r.choose t = 0
    · simp [hch]
    · have hch_pos : (0 : ℝ) < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hch)
      have hrhs : ((H.numEdges : ℝ) / (H'.numEdges : ℝ)) *
          ((H.deg T : ℝ) / ((r.choose t : ℝ) * (H.numEdges : ℝ))) =
          (H.deg T : ℝ) / ((r.choose t : ℝ) * (H'.numEdges : ℝ)) := by
        field_simp [ne_of_gt he', ne_of_gt he, ne_of_gt hch_pos]
      rw [hrhs]
      exact div_le_div_of_nonneg_right hdeg (le_of_lt (mul_pos hch_pos he'))
  · simp

/-- Squared `ℓ²`-norm bound for a nonempty subhypergraph `H' ≤ H`. -/
lemma degMeasureNormSq_le_of_le {H' H : UniformMultiHypergraph r V} (hle : H' ≤ H)
    (hH' : H'.IsNonempty) (t : ℕ) :
    H'.degMeasureNormSq t ≤
      ((H.numEdges : ℝ) / (H'.numEdges : ℝ)) ^ 2 * H.degMeasureNormSq t := by
  rw [UniformMultiHypergraph.degMeasureNormSq_def, UniformMultiHypergraph.degMeasureNormSq_def,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun T _ ↦ by
    simpa [mul_pow] using pow_le_pow_left₀ (H'.degMeasure_nonneg t T)
      (degMeasure_le_of_le hle hH' t T) 2

/-- Subhypergraph `ℓ²`-norm bound (Fact 3.2):
`‖σ_{H'}^{(t)}‖ ≤ (e(H) / e(H')) * ‖σ_H^{(t)}‖`. -/
theorem fact_codegree_measure_subhypergraph {H' H : UniformMultiHypergraph r V} (hle : H' ≤ H)
    (hH' : H'.IsNonempty) (t : ℕ) :
    H'.degMeasureNorm t ≤ ((H.numEdges : ℝ) / (H'.numEdges : ℝ)) * H.degMeasureNorm t := by
  rw [UniformMultiHypergraph.degMeasureNorm_def, UniformMultiHypergraph.degMeasureNorm_def]
  have hratio : 0 ≤ (H.numEdges : ℝ) / (H'.numEdges : ℝ) := by positivity
  calc Real.sqrt (H'.degMeasureNormSq t)
      ≤ Real.sqrt (((H.numEdges : ℝ) / (H'.numEdges : ℝ)) ^ 2 * H.degMeasureNormSq t) :=
        Real.sqrt_le_sqrt (degMeasureNormSq_le_of_le hle hH' t)
    _ = Real.sqrt (((H.numEdges : ℝ) / (H'.numEdges : ℝ)) ^ 2) *
          Real.sqrt (H.degMeasureNormSq t) := Real.sqrt_mul (sq_nonneg _) _
    _ = ((H.numEdges : ℝ) / (H'.numEdges : ℝ)) * Real.sqrt (H.degMeasureNormSq t) := by
        rw [Real.sqrt_sq hratio]

/-- Weighted squared `ℓ²`-norm bound for a nonempty subhypergraph `H' ≤ H`. -/
lemma weightedDegMeasureNormSq_le_of_le {k : ℕ} {H' H : UniformMultiHypergraph r V} (hle : H' ≤ H)
    (hH' : H'.IsNonempty) {α : Fin k → ℝ} (hα : ∀ t, 0 ≤ α t) :
    H'.weightedDegMeasureNormSq α ≤
      ((H.numEdges : ℝ) / (H'.numEdges : ℝ)) ^ 2 * H.weightedDegMeasureNormSq α := by
  rw [UniformMultiHypergraph.weightedDegMeasureNormSq_def,
    UniformMultiHypergraph.weightedDegMeasureNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have h2 := mul_le_mul_of_nonneg_left (degMeasureNormSq_le_of_le hle hH' (t.1 + 1)) (hα t)
  linarith

/-- Weighted `ℓ²`-norm bound for a nonempty subhypergraph `H' ≤ H`. -/
lemma weightedDegMeasureNorm_le_of_le {k : ℕ} {H' H : UniformMultiHypergraph r V} (hle : H' ≤ H)
    (hH' : H'.IsNonempty) {α : Fin k → ℝ} (hα : ∀ t, 0 ≤ α t) :
    H'.weightedDegMeasureNorm α ≤
      ((H.numEdges : ℝ) / (H'.numEdges : ℝ)) * H.weightedDegMeasureNorm α := by
  rw [UniformMultiHypergraph.weightedDegMeasureNorm_def,
    UniformMultiHypergraph.weightedDegMeasureNorm_def]
  have hratio : 0 ≤ (H.numEdges : ℝ) / (H'.numEdges : ℝ) := by positivity
  calc Real.sqrt (H'.weightedDegMeasureNormSq α)
      ≤ Real.sqrt (((H.numEdges : ℝ) / (H'.numEdges : ℝ)) ^ 2 * H.weightedDegMeasureNormSq α) :=
        Real.sqrt_le_sqrt (weightedDegMeasureNormSq_le_of_le hle hH' hα)
    _ = Real.sqrt (((H.numEdges : ℝ) / (H'.numEdges : ℝ)) ^ 2) *
          Real.sqrt (H.weightedDegMeasureNormSq α) := Real.sqrt_mul (sq_nonneg _) _
    _ = ((H.numEdges : ℝ) / (H'.numEdges : ℝ)) * Real.sqrt (H.weightedDegMeasureNormSq α) := by
        rw [Real.sqrt_sq hratio]

/-- Vertex-set deletion cardinality lower bound in terms of `‖σ_H‖⁻²`
(Lemma 3.3): if `e(H - D) ≤ (1 - ε) e(H)` with `ε > 0`, then
`|D| ≥ (ε / r)² * ‖σ_H‖⁻²`. -/
theorem lemma_degree_measure {H : UniformMultiHypergraph r V} (hH : H.IsNonempty) (hr : 1 ≤ r)
    {D : Finset V} {ε : ℝ} (hε : 0 < ε)
    (hdel : ((H.deleteVerts D).numEdges : ℝ) ≤ (1 - ε) * (H.numEdges : ℝ)) :
    (ε / (r : ℝ)) ^ 2 * (H.degMeasureNormSq 1)⁻¹ ≤ (D.card : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  have he_pos : (0 : ℝ) < (H.numEdges : ℝ) := H.numEdges_cast_pos hH
  have hnorm_pos : (0 : ℝ) < H.degMeasureNormSq 1 := by
    have hlow := (fact_codegree_measure_norm_bounds hH hr).1
    have hpos2 : (0 : ℝ) < 1 / ((r.choose 1 : ℝ) * (H.numEdges : ℝ)) := by
      rw [Nat.choose_one_right]
      exact div_pos one_pos (mul_pos hr_pos he_pos)
    exact lt_of_lt_of_le (lt_of_lt_of_le hpos2 (le_max_right _ _)) hlow
  have hsum_ge : ε * (H.numEdges : ℝ) ≤ ∑ v ∈ D, (H.vdeg v : ℝ) := by
    have hnat : (H.numEdges : ℝ) ≤ ((H.deleteVerts D).numEdges : ℝ) + ∑ v ∈ D, (H.vdeg v : ℝ) := by
      exact_mod_cast H.numEdges_sub_deleteVerts_le_sum_vdeg D
    linarith
  have hinner : ε / (r : ℝ) ≤ ∑ v ∈ D, H.degMeasure1 v := by
    have hrew : ∑ v ∈ D, H.degMeasure1 v =
        (∑ v ∈ D, (H.vdeg v : ℝ)) / ((r : ℝ) * (H.numEdges : ℝ)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ ↦ H.degMeasure1_eq v
    rw [hrew, div_le_div_iff₀ hr_pos (mul_pos hr_pos he_pos)]
    nlinarith
  have hcs : (∑ v ∈ D, H.degMeasure1 v) ^ 2 ≤ (D.card : ℝ) * H.degMeasureNormSq 1 := by
    calc (∑ v ∈ D, H.degMeasure1 v) ^ 2
        ≤ (D.card : ℝ) * ∑ v ∈ D, (H.degMeasure1 v) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (D.card : ℝ) * ∑ v : V, (H.degMeasure1 v) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) (fun _ _ _ ↦ sq_nonneg _))
            (Nat.cast_nonneg _)
      _ = (D.card : ℝ) * H.degMeasureNormSq 1 := by rw [H.degMeasureNormSq_one_eq_sum_univ]
  have hsq : (ε / (r : ℝ)) ^ 2 ≤ (D.card : ℝ) * H.degMeasureNormSq 1 :=
    (pow_le_pow_left₀ (div_nonneg (le_of_lt hε) (le_of_lt hr_pos)) hinner 2).trans hcs
  rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hnorm_pos]
  linarith

/-- Convex-combination identity for link degree measures
(Fact 3.4):
`∑_{v ∈ V} σ_H(v) * σ_{H_v}^{(t)}(T) = σ_H^{(t)}(T)`. -/
theorem fact_codegree_measure_neighbourhood_measure {H : UniformMultiHypergraph (r + 1) V}
    (hH : H.IsNonempty) {t : ℕ} (ht : t ≤ r) (T : Finset V) :
    ∑ v : V, H.degMeasure1 v * (H.link v).degMeasure t T = H.degMeasure t T := by
  by_cases hT : T.card = t
  · have hch_r : (0 : ℝ) < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
    have hch_r1 : (0 : ℝ) < ((r + 1).choose t : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (ht.trans (Nat.le_succ r)))
    have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    have he : (0 : ℝ) < (H.numEdges : ℝ) := H.numEdges_cast_pos hH
    have hterm : ∀ v : V, H.degMeasure1 v * (H.link v).degMeasure t T =
        (if v ∈ T then (0 : ℝ) else (H.deg (insert v T) : ℝ)) /
          (((r + 1 : ℕ) : ℝ) * (r.choose t : ℝ) * (H.numEdges : ℝ)) := by
      intro v
      rw [H.degMeasure1_eq v, (H.link v).degMeasure_of_card_eq hT,
        UniformMultiHypergraph.numEdges_link, UniformMultiHypergraph.deg_link]
      by_cases hv0 : H.vdeg v = 0
      · have hzero : (if v ∈ T then 0 else H.deg (insert v T)) = 0 := by
          split_ifs
          · rfl
          · have hle := deg_insert_le_vdeg H v T; omega
        split_ifs at hzero ⊢ <;> simp [hv0, hzero]
      · have hv_pos : (0 : ℝ) < (H.vdeg v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0)
        split_ifs
        · simp
        · field_simp [ne_of_gt hv_pos, ne_of_gt hr1, ne_of_gt hch_r, ne_of_gt he]
    simp_rw [hterm, ← Finset.sum_div]
    rw [sum_ite_mem_eq_sum_sdiff T (fun v ↦ (H.deg (insert v T) : ℝ)), ← Nat.cast_sum,
      H.sum_deg_insert_sdiff T, hT, Nat.cast_mul, H.degMeasure_of_card_eq hT]
    have hbinR : ((r + 1 : ℕ) : ℝ) * (r.choose t : ℝ) =
        ((r + 1 - t : ℕ) : ℝ) * ((r + 1).choose t : ℝ) := by
      have h1 := Nat.choose_mul_succ_eq r t
      exact_mod_cast (by linarith : (r + 1) * r.choose t = (r + 1 - t) * (r + 1).choose t)
    rw [div_eq_div_iff (ne_of_gt (mul_pos (mul_pos hr1 hch_r) he))
      (ne_of_gt (mul_pos hch_r1 he))]
    calc ((r + 1 - t : ℕ) : ℝ) * (H.deg T : ℝ) * (((r + 1).choose t : ℝ) * (H.numEdges : ℝ))
        = (H.deg T : ℝ) *
            ((((r + 1 - t : ℕ) : ℝ) * ((r + 1).choose t : ℝ)) * (H.numEdges : ℝ)) := by ring
      _ = (H.deg T : ℝ) * ((((r + 1 : ℕ) : ℝ) * (r.choose t : ℝ)) * (H.numEdges : ℝ)) := by
            rw [hbinR]
      _ = (H.deg T : ℝ) * (((r + 1 : ℕ) : ℝ) * (r.choose t : ℝ) * (H.numEdges : ℝ)) := by ring
  · simp [UniformMultiHypergraph.degMeasure_of_card_ne _ hT]

/-- Link squared-norm identity (Fact 3.5):
`∑_{v ∈ V} σ_H(v)² * ‖σ_{H_v}^{(t)}‖² = ‖σ_H^{(t+1)}‖² / (t + 1)`. -/
theorem fact_codegree_measure_norm_square {H : UniformMultiHypergraph (r + 1) V}
    (hH : H.IsNonempty) {t : ℕ} (ht : t ≤ r) :
    ∑ v : V, (H.degMeasure1 v) ^ 2 * (H.link v).degMeasureNormSq t =
      H.degMeasureNormSq (t + 1) / ((t + 1 : ℕ) : ℝ) := by
  have hch_r : (0 : ℝ) < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hch_r1 : (0 : ℝ) < ((r + 1).choose (t + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.succ_le_succ ht))
  have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  have ht1 : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  have he : (0 : ℝ) < (H.numEdges : ℝ) := H.numEdges_cast_pos hH
  have hbinR : ((r + 1 : ℕ) : ℝ) * (r.choose t : ℝ) =
      ((t + 1 : ℕ) : ℝ) * ((r + 1).choose (t + 1) : ℝ) := by
    have h := Nat.add_one_mul_choose_eq r t
    exact_mod_cast (by linarith : (r + 1) * r.choose t = (t + 1) * (r + 1).choose (t + 1))
  have hlhs_step : ∑ v : V, (H.degMeasure1 v) ^ 2 * (H.link v).degMeasureNormSq t =
      (∑ T ∈ (Finset.univ : Finset V).powersetCard t,
        ∑ v ∈ Finset.univ \ T, ((H.deg (insert v T) : ℝ) ^ 2)) /
        (((r + 1 : ℕ) : ℝ) * (r.choose t : ℝ) * (H.numEdges : ℝ)) ^ 2 := by
    have hterm : ∀ v : V, (H.degMeasure1 v) ^ 2 * (H.link v).degMeasureNormSq t =
        (∑ T ∈ (Finset.univ : Finset V).powersetCard t,
          if v ∈ T then (0 : ℝ) else (H.deg (insert v T) : ℝ) ^ 2) /
          (((r + 1 : ℕ) : ℝ) * (r.choose t : ℝ) * (H.numEdges : ℝ)) ^ 2 := by
      intro v
      rw [UniformMultiHypergraph.degMeasureNormSq_def, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [H.degMeasure1_eq v, (H.link v).degMeasure_of_card_eq (Finset.mem_powersetCard.mp hT).2,
        UniformMultiHypergraph.numEdges_link, UniformMultiHypergraph.deg_link]
      by_cases hv0 : H.vdeg v = 0
      · have hzero : (if v ∈ T then 0 else H.deg (insert v T)) = 0 := by
          split_ifs
          · rfl
          · have hle := deg_insert_le_vdeg H v T; omega
        split_ifs at hzero ⊢ <;> simp [hv0, hzero]
      · have hv_pos : (0 : ℝ) < (H.vdeg v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0)
        split_ifs
        · simp
        · field_simp [ne_of_gt hv_pos, ne_of_gt hr1, ne_of_gt hch_r, ne_of_gt he]
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun T _ ↦
      sum_ite_mem_eq_sum_sdiff T (fun v ↦ (H.deg (insert v T) : ℝ) ^ 2)
  have hdouble : ∑ T ∈ (Finset.univ : Finset V).powersetCard t,
        ∑ v ∈ Finset.univ \ T, (H.deg (insert v T) : ℝ) ^ 2 =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard (t + 1),
        ∑ _v ∈ S, (H.deg S : ℝ) ^ 2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
      rw [Finset.mem_sigma, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]⟩,
        Finset.mem_insert_self p.2 p.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sdiff] at hp₁ hp₂
      have hv : p₁.2 = p₂.2 := congr_arg Sigma.snd heq
      have hS : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := congr_arg Sigma.fst heq
      have hT : p₁.1 = p₂.1 := by
        have h1 := congr_arg (fun s ↦ s.erase p₁.2) hS
        rw [Finset.erase_insert hp₁.2.2, hv, Finset.erase_insert hp₂.2.2] at h1
        exact h1
      exact Sigma.ext hT (heq_of_eq hv)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at hq
      refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, Sigma.ext (Finset.insert_erase hq.2) (heq_of_eq rfl)⟩
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hq.2, hq.1.2]; omega⟩,
        Finset.mem_univ _, Finset.notMem_erase q.2 q.1⟩
    · intro _ _; rfl
  have hdouble2 : ∑ S ∈ (Finset.univ : Finset V).powersetCard (t + 1),
        ∑ _v ∈ S, (H.deg S : ℝ) ^ 2 =
      ((t + 1 : ℕ) : ℝ) *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard (t + 1), (H.deg S : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]
  rw [hlhs_step, hdouble, hdouble2, UniformMultiHypergraph.degMeasureNormSq_def]
  have hrhs_step : ∑ S ∈ (Finset.univ : Finset V).powersetCard (t + 1),
        (H.degMeasure (t + 1) S) ^ 2 =
      (∑ S ∈ (Finset.univ : Finset V).powersetCard (t + 1), (H.deg S : ℝ) ^ 2) /
        (((r + 1).choose (t + 1) : ℝ) * (H.numEdges : ℝ)) ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun S hS ↦ by
      rw [H.degMeasure_of_card_eq (Finset.mem_powersetCard.mp hS).2, div_pow]
  rw [hrhs_step, hbinR]
  field_simp [ne_of_gt ht1, ne_of_gt hch_r1, ne_of_gt he]

/-- Coordinatewise convex-combination identity for weighted degree measures
(Fact 3.6): for `α : Fin k → ℝ` and `k ≤ r`,
`∑_{v ∈ V} σ_H(v) * (√(α t) * σ_{H_v}^{(t+1)}(T)) = √(α t) * σ_H^{(t+1)}(T)`. -/
theorem fact_codegree_measure_neighbourhood_measure_alpha {k : ℕ} (hk : k ≤ r)
    {H : UniformMultiHypergraph (r + 1) V} (hH : H.IsNonempty) (α : Fin k → ℝ)
    (t : Fin k) (T : Finset V) :
    ∑ v : V, H.degMeasure1 v * (Real.sqrt (α t) * (H.link v).degMeasure (t.1 + 1) T) =
      Real.sqrt (α t) * H.degMeasure (t.1 + 1) T := by
  have ht : t.1 + 1 ≤ r := Nat.succ_le_of_lt (lt_of_lt_of_le t.2 hk)
  have h1 : ∑ v : V, H.degMeasure1 v * (Real.sqrt (α t) * (H.link v).degMeasure (t.1 + 1) T) =
      Real.sqrt (α t) * ∑ v : V, H.degMeasure1 v * (H.link v).degMeasure (t.1 + 1) T := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, fact_codegree_measure_neighbourhood_measure hH ht T]

end Section3

end Papers.arxiv_1910_09208

end
