module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Labelings vs. Embeddings

Defines distance labeling schemes (word-valued and bit-valued), distortion, prioritized
label-size, $\ell_\infty$-embeddings (both finite-dimensional `PiLp ⊤` and sequence-space
`lp`), prioritized dimension, prioritized contractive distortion, and foundational counting
and real-line separation lemmas used throughout the formalization of `arXiv:1907.06857`
(Section 1 and Preliminaries).

## Main definitions

* `Papers.arxiv_1907_06857.WordLabeling`: a word-based distance labeling on a metric space.
* `Papers.arxiv_1907_06857.BitLabeling`: a bit-string distance labeling on a metric space.
* `Papers.arxiv_1907_06857.HasDistortion`: non-contractive embedding distortion `t`.
* `Papers.arxiv_1907_06857.HasContractiveDistortion`: Lipschitz embedding with contraction `c`.
* `Papers.arxiv_1907_06857.HasPrioritizedDim`: prioritized dimension `α` for `PiLp ⊤`.
* `Papers.arxiv_1907_06857.HasPrioritizedDimLp`: prioritized dimension `α` for `lp ⊤`.
* `Papers.arxiv_1907_06857.HasPrioritizedContractiveDistortion`: prioritized contractive
  distortion `α` (equation (1.1)).
* `Papers.arxiv_1907_06857.chiBeta`: inverse threshold function `χ_β(j)`.

## Main results

* `Papers.arxiv_1907_06857.exists_cross_abs_sub_ge_min`: 4-point real-line separation lemma.
* `Papers.arxiv_1907_06857.card_bitLabel_tuples_le`: counting bound on bounded-length bit-label
  tuples.
* `Papers.arxiv_1907_06857.exists_piLp_of_hasPrioritizedDimLp`: equivalence between finite-support
  `lp ⊤` prioritized embeddings and finite-dimensional `PiLp ⊤` prioritized embeddings.
-/

public section

namespace Papers.arxiv_1907_06857

open scoped ENNReal

/-- Shorthand for finite-dimensional $\ell_\infty^D$, using Mathlib's canonical `PiLp ⊤`. -/
abbrev LinfSpace (D : ℕ) : Type := PiLp ⊤ (fun _ : Fin D ↦ ℝ)

/-- Shorthand for finite-dimensional $\ell_p^d$, using Mathlib's canonical `PiLp p`. -/
abbrev LpSpace (p : ℝ≥0∞) (d : ℕ) : Type := PiLp p (fun _ : Fin d ↦ ℝ)

/-- Shorthand for sequence space $\ell_\infty(\mathbb{N})$, using Mathlib's canonical `lp`. -/
abbrev LinfSeq : Type := lp (fun _ : ℕ ↦ ℝ) ⊤

section Labeling

/-- A word-based distance labeling assignment for a metric space `X`, where each point receives
a list of real-valued words (`List ℝ`) and an oblivious decoder `decode` approximates pairwise
distances from labels alone. -/
@[ext]
structure WordLabeling (X : Type*) where
  /-- Oblivious decoding algorithm mapping a pair of word-labels to an estimated distance. -/
  decode : List ℝ → List ℝ → ℝ
  /-- Label assigned to each point of `X`. -/
  label : X → List ℝ

/-- A word-based distance labeling has distortion `t` on a metric space `X` when every pairwise
estimate satisfies `dist x y ≤ decode (label x) (label y) ≤ t * dist x y`. -/
def WordLabeling.HasDistortion {X : Type*} [PseudoMetricSpace X]
    (L : WordLabeling X) (t : ℝ) : Prop :=
  ∀ x y : X, dist x y ≤ L.decode (L.label x) (L.label y) ∧
    L.decode (L.label x) (L.label y) ≤ t * dist x y

/-- A word-based distance labeling is exact when `decode (label x) (label y) = dist x y` for
all pairs `x, y : X`. -/
def WordLabeling.IsExact {X : Type*} [PseudoMetricSpace X] (L : WordLabeling X) : Prop :=
  ∀ x y : X, L.decode (L.label x) (L.label y) = dist x y

/-- A word-based distance labeling has worst-case label size at most `s` words. -/
def WordLabeling.HasMaxSize {X : Type*} (L : WordLabeling X) (s : ℕ) : Prop :=
  ∀ x : X, (L.label x).length ≤ s

/-- Given a priority ordering `π : Fin n ≃ X` (1-indexed via `k.val + 1`), a word-based labeling
has prioritized label size `β : ℕ → ℕ` if every `π k` has label length at most `β (k.val + 1)`. -/
def WordLabeling.HasPrioritizedSize {X : Type*} {n : ℕ}
    (L : WordLabeling X) (π : Fin n ≃ X) (β : ℕ → ℕ) : Prop :=
  ∀ k : Fin n, (L.label (π k)).length ≤ β (k.val + 1)

/-- Characterization of `WordLabeling.HasDistortion`. -/
theorem WordLabeling.hasDistortion_iff {X : Type*} [PseudoMetricSpace X]
    {L : WordLabeling X} {t : ℝ} :
    L.HasDistortion t ↔ ∀ x y : X, dist x y ≤ L.decode (L.label x) (L.label y) ∧
      L.decode (L.label x) (L.label y) ≤ t * dist x y := Iff.rfl

/-- Characterization of `WordLabeling.IsExact`. -/
theorem WordLabeling.isExact_iff {X : Type*} [PseudoMetricSpace X] {L : WordLabeling X} :
    L.IsExact ↔ ∀ x y : X, L.decode (L.label x) (L.label y) = dist x y := Iff.rfl

/-- Characterization of `WordLabeling.HasMaxSize`. -/
theorem WordLabeling.hasMaxSize_iff {X : Type*} {L : WordLabeling X} {s : ℕ} :
    L.HasMaxSize s ↔ ∀ x : X, (L.label x).length ≤ s := Iff.rfl

/-- Characterization of `WordLabeling.HasPrioritizedSize`. -/
theorem WordLabeling.hasPrioritizedSize_iff {X : Type*} {n : ℕ} {L : WordLabeling X}
    {π : Fin n ≃ X} {β : ℕ → ℕ} :
    L.HasPrioritizedSize π β ↔ ∀ k : Fin n, (L.label (π k)).length ≤ β (k.val + 1) := Iff.rfl

/-- An exact word-based labeling automatically has distortion `1`. -/
theorem WordLabeling.IsExact.hasDistortion_one {X : Type*} [PseudoMetricSpace X]
    {L : WordLabeling X} (h : L.IsExact) : L.HasDistortion 1 := fun x y ↦ by
  rw [h x y, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- A bit-string distance labeling assignment for a metric space `X`, where each point receives
a binary string (`List Bool`) and an oblivious decoder `decode` approximates pairwise distances. -/
@[ext]
structure BitLabeling (X : Type*) where
  /-- Oblivious decoding algorithm mapping a pair of bit-labels to an estimated distance. -/
  decode : List Bool → List Bool → ℝ
  /-- Bit-string label assigned to each point of `X`. -/
  label : X → List Bool

/-- A bit-string distance labeling has distortion `t` on a metric space `X`. -/
def BitLabeling.HasDistortion {X : Type*} [PseudoMetricSpace X]
    (L : BitLabeling X) (t : ℝ) : Prop :=
  ∀ x y : X, dist x y ≤ L.decode (L.label x) (L.label y) ∧
    L.decode (L.label x) (L.label y) ≤ t * dist x y

/-- A bit-string distance labeling is exact when it recovers every pairwise distance exactly. -/
def BitLabeling.IsExact {X : Type*} [PseudoMetricSpace X] (L : BitLabeling X) : Prop :=
  ∀ x y : X, L.decode (L.label x) (L.label y) = dist x y

/-- Given a priority ordering `π : Fin n ≃ X`, a bit-string labeling has prioritized bit-size
`β : ℕ → ℕ` if every `π k` has bit length at most `β (k.val + 1)`. -/
def BitLabeling.HasPrioritizedSize {X : Type*} {n : ℕ}
    (L : BitLabeling X) (π : Fin n ≃ X) (β : ℕ → ℕ) : Prop :=
  ∀ k : Fin n, (L.label (π k)).length ≤ β (k.val + 1)

/-- Characterization of `BitLabeling.HasDistortion`. -/
theorem BitLabeling.hasDistortion_iff {X : Type*} [PseudoMetricSpace X]
    {L : BitLabeling X} {t : ℝ} :
    L.HasDistortion t ↔ ∀ x y : X, dist x y ≤ L.decode (L.label x) (L.label y) ∧
      L.decode (L.label x) (L.label y) ≤ t * dist x y := Iff.rfl

/-- Characterization of `BitLabeling.IsExact`. -/
theorem BitLabeling.isExact_iff {X : Type*} [PseudoMetricSpace X] {L : BitLabeling X} :
    L.IsExact ↔ ∀ x y : X, L.decode (L.label x) (L.label y) = dist x y := Iff.rfl

/-- Characterization of `BitLabeling.HasPrioritizedSize`. -/
theorem BitLabeling.hasPrioritizedSize_iff {X : Type*} {n : ℕ} {L : BitLabeling X}
    {π : Fin n ≃ X} {β : ℕ → ℕ} :
    L.HasPrioritizedSize π β ↔ ∀ k : Fin n, (L.label (π k)).length ≤ β (k.val + 1) := Iff.rfl

/-- An exact bit-string labeling has distortion `1`. -/
theorem BitLabeling.IsExact.hasDistortion_one {X : Type*} [PseudoMetricSpace X]
    {L : BitLabeling X} (h : L.IsExact) : L.HasDistortion 1 := fun x y ↦ by
  rw [h x y, one_mul]
  exact ⟨le_rfl, le_rfl⟩

end Labeling

section Embeddings

/-- A non-contractive embedding `f : X → Y` has distortion `t` if
`dist x y ≤ dist (f x) (f y) ≤ t * dist x y` for all `x, y : X`. -/
def HasDistortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (t : ℝ) : Prop :=
  ∀ x y : X, dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ t * dist x y

/-- A contractive (1-Lipschitz) embedding `f : X → Y` has contraction `c` if
`(1 / c) * dist x y ≤ dist (f x) (f y) ≤ dist x y` for all `x, y : X`. -/
def HasContractiveDistortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (c : ℝ) : Prop :=
  ∀ x y : X, (1 / c) * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ dist x y

/-- An embedding `f : X → Y` is isometric if it preserves all pairwise distances exactly. -/
def IsMetricIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ x y : X, dist (f x) (f y) = dist x y

/-- An isometric embedding has distortion `1`. -/
theorem IsMetricIsometry.hasDistortion_one {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : IsMetricIsometry f) : HasDistortion f 1 := fun x y ↦ by
  rw [hf x y, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Scaling a 1-Lipschitz embedding with contraction `c > 0` by `c` produces a non-contractive
embedding with distortion `c`. -/
theorem hasDistortion_smul_of_hasContractiveDistortion {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {c : ℝ} (hc : 0 < c)
    (hf : HasContractiveDistortion f c) : HasDistortion (fun x ↦ c • f x) c := by
  intro x y
  have h1 := (hf x y).1
  have h2 := (hf x y).2
  have hdist : dist (c • f x) (c • f y) = c * dist (f x) (f y) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
  rw [hdist]
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
  · exact mul_le_mul_of_nonneg_left h2 hc.le

/-- Given a priority ordering `π : Fin n ≃ X`, a finite-dimensional $\ell_\infty^D$-embedding `f`
has prioritized dimension `β : ℕ → ℕ` if `f (π k)` vanishes on all coordinates `i ≥ β (k.val + 1)`.
-/
def HasPrioritizedDim {X : Type*} {n D : ℕ}
    (f : X → LinfSpace D) (π : Fin n ≃ X) (β : ℕ → ℕ) : Prop :=
  ∀ k : Fin n, ∀ i : Fin D, β (k.val + 1) ≤ i.val → f (π k) i = 0

/-- Given a priority ordering `π : Fin n ≃ X`, a sequence-space $\ell_\infty$-embedding `f` has
prioritized dimension `β : ℕ → ℕ` if `f (π k)` vanishes on all coordinates `i ≥ β (k.val + 1)`. -/
def HasPrioritizedDimLp {X : Type*} {n : ℕ}
    (f : X → LinfSeq) (π : Fin n ≃ X) (β : ℕ → ℕ) : Prop :=
  ∀ k : Fin n, ∀ i : ℕ, β (k.val + 1) ≤ i → f (π k) i = 0

/-- Given a priority ordering `π : Fin n ≃ X`, an embedding `f : X → Y` has prioritized
contractive distortion `α : ℕ → ℝ` (equation (1.1)) if it is 1-Lipschitz and every pair `π k, π m`
with `k < m` satisfies `(1 / α (k.val + 1)) * dist (π k) (π m) ≤ dist (f (π k)) (f (π m))`. -/
def HasPrioritizedContractiveDistortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {n : ℕ} (f : X → Y) (π : Fin n ≃ X) (α : ℕ → ℝ) : Prop :=
  (∀ x y : X, dist (f x) (f y) ≤ dist x y) ∧
    ∀ k m : Fin n, k < m →
      (1 / α (k.val + 1)) * dist (π k) (π m) ≤ dist (f (π k)) (f (π m))

/-- Characterization of `HasDistortion`. -/
theorem hasDistortion_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {t : ℝ} :
    HasDistortion f t ↔ ∀ x y : X, dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ t * dist x y :=
  Iff.rfl

/-- Characterization of `HasContractiveDistortion`. -/
theorem hasContractiveDistortion_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {c : ℝ} :
    HasContractiveDistortion f c ↔
      ∀ x y : X, (1 / c) * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ dist x y :=
  Iff.rfl

/-- Characterization of `IsMetricIsometry`. -/
theorem isMetricIsometry_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    IsMetricIsometry f ↔ ∀ x y : X, dist (f x) (f y) = dist x y :=
  Iff.rfl

/-- Characterization of `HasPrioritizedDim`. -/
theorem hasPrioritizedDim_iff {X : Type*} {n D : ℕ} {f : X → LinfSpace D}
    {π : Fin n ≃ X} {β : ℕ → ℕ} :
    HasPrioritizedDim f π β ↔
      ∀ k : Fin n, ∀ i : Fin D, β (k.val + 1) ≤ i.val → f (π k) i = 0 :=
  Iff.rfl

/-- Characterization of `HasPrioritizedDimLp`. -/
theorem hasPrioritizedDimLp_iff {X : Type*} {n : ℕ} {f : X → LinfSeq}
    {π : Fin n ≃ X} {β : ℕ → ℕ} :
    HasPrioritizedDimLp f π β ↔
      ∀ k : Fin n, ∀ i : ℕ, β (k.val + 1) ≤ i → f (π k) i = 0 :=
  Iff.rfl

/-- Characterization of `HasPrioritizedContractiveDistortion`. -/
theorem hasPrioritizedContractiveDistortion_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {n : ℕ} {f : X → Y} {π : Fin n ≃ X} {α : ℕ → ℝ} :
    HasPrioritizedContractiveDistortion f π α ↔
      (∀ x y : X, dist (f x) (f y) ≤ dist x y) ∧
        ∀ k m : Fin n, k < m →
          (1 / α (k.val + 1)) * dist (π k) (π m) ≤ dist (f (π k)) (f (π m)) :=
  Iff.rfl

/-- Monotonicity of `HasPrioritizedDim` in the dimension bound `β`. -/
theorem HasPrioritizedDim.mono {X : Type*} {n D : ℕ} {f : X → LinfSpace D} {π : Fin n ≃ X}
    {β₁ β₂ : ℕ → ℕ} (hf : HasPrioritizedDim f π β₁) (hle : ∀ j, 1 ≤ j → β₁ j ≤ β₂ j) :
    HasPrioritizedDim f π β₂ :=
  fun k i hi ↦ hf k i ((hle (k.val + 1) (Nat.succ_pos k.val)).trans hi)

/-- Distance in `LinfSpace D` equals the supremum of coordinatewise absolute differences. -/
theorem dist_linfSpace_eq_sup {D : ℕ} (u v : LinfSpace D) :
    dist u v = ((Finset.univ.sup fun i : Fin D ↦ ‖u i - v i‖₊ : NNReal) : ℝ) := by
  rw [dist_eq_norm, PiLp.norm_eq_ciSup]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    apply le_antisymm
    · refine ciSup_le fun i ↦ ?_
      have h : ‖u i - v i‖₊ ≤ Finset.univ.sup (fun j : Fin D ↦ ‖u j - v j‖₊) :=
        Finset.le_sup (f := fun j : Fin D ↦ ‖u j - v j‖₊) (Finset.mem_univ i)
      exact_mod_cast h
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j : Fin D ↦ ‖u j - v j‖₊)
      rw [hi]
      exact le_ciSup (f := fun j : Fin D ↦ ‖(u - v) j‖) (Set.finite_range _).bddAbove i

/-- Each coordinate difference is bounded by the `LinfSpace D` distance. -/
theorem abs_sub_le_dist_linfSpace {D : ℕ} (u v : LinfSpace D) (i : Fin D) :
    |u i - v i| ≤ dist u v := by
  rw [dist_linfSpace_eq_sup]
  have h : ‖u i - v i‖₊ ≤ Finset.univ.sup (fun j : Fin D ↦ ‖u j - v j‖₊) :=
    Finset.le_sup (f := fun j : Fin D ↦ ‖u j - v j‖₊) (Finset.mem_univ i)
  exact_mod_cast h

/-- If every coordinate difference is at most `c ≥ 0`, then `dist u v ≤ c` in `LinfSpace D`. -/
theorem dist_linfSpace_le_of_forall {D : ℕ} (u v : LinfSpace D) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i : Fin D, |u i - v i| ≤ c) : dist u v ≤ c := by
  rw [dist_linfSpace_eq_sup]
  have hle : Finset.univ.sup (fun i : Fin D ↦ ‖u i - v i‖₊) ≤ ⟨c, hc⟩ := by
    refine Finset.sup_le fun i _ ↦ ?_
    exact_mod_cast h i
  exact_mod_cast hle

/-- On a positive-dimensional `LinfSpace D`, there exists a coordinate attaining `dist u v`. -/
theorem exists_coord_abs_sub_eq_dist_linfSpace {D : ℕ} (hD : 0 < D) (u v : LinfSpace D) :
    ∃ i : Fin D, |u i - v i| = dist u v := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Fin D ↦ ‖u j - v j‖₊)
  refine ⟨i, ?_⟩
  rw [dist_linfSpace_eq_sup, hi]
  exact (Real.norm_eq_abs _).symm

/-- Every `LinfSpace D` embedding lifts isometrically into `LinfSeq` by zero-padding beyond `D`,
preserving prioritized dimension. -/
noncomputable def linfSpaceToSeq {D : ℕ} (u : LinfSpace D) : LinfSeq :=
  ⟨fun i ↦ if h : i < D then u ⟨i, h⟩ else 0, by
    refine memℓp_infty ?_
    refine ⟨‖u‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    split_ifs with h
    · exact PiLp.norm_apply_le u ⟨i, h⟩
    · simp only [norm_zero]
      exact norm_nonneg u⟩

/-- `linfSpaceToSeq` preserves coordinate values for `i < D` and vanishes for `i ≥ D`. -/
theorem linfSpaceToSeq_apply {D : ℕ} (u : LinfSpace D) (i : ℕ) :
    linfSpaceToSeq u i = if h : i < D then u ⟨i, h⟩ else 0 := by
  rfl

/-- `linfSpaceToSeq` is isometric. -/
theorem dist_linfSpaceToSeq {D : ℕ} (u v : LinfSpace D) :
    dist (linfSpaceToSeq u) (linfSpaceToSeq v) = dist u v := by
  apply le_antisymm
  · rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le dist_nonneg fun i ↦ ?_
    change ‖linfSpaceToSeq u i - linfSpaceToSeq v i‖ ≤ dist u v
    rw [linfSpaceToSeq_apply, linfSpaceToSeq_apply]
    split_ifs with h
    · rw [Real.norm_eq_abs]
      exact abs_sub_le_dist_linfSpace u v ⟨i, h⟩
    · simp [dist_nonneg]
  · refine dist_linfSpace_le_of_forall u v dist_nonneg fun i ↦ ?_
    have h1 : ‖(linfSpaceToSeq u - linfSpaceToSeq v) i.val‖ ≤
        ‖linfSpaceToSeq u - linfSpaceToSeq v‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (linfSpaceToSeq u - linfSpaceToSeq v) i.val
    simpa [linfSpaceToSeq_apply, i.isLt, dist_eq_norm, Real.norm_eq_abs] using h1

/-- Lifting a `LinfSpace D` embedding with prioritized dimension `β` to `LinfSeq` preserves
prioritized dimension `β`. -/
theorem HasPrioritizedDim.toLp {X : Type*} {n D : ℕ} {f : X → LinfSpace D} {π : Fin n ≃ X}
    {β : ℕ → ℕ} (hf : HasPrioritizedDim f π β) :
    HasPrioritizedDimLp (fun x ↦ linfSpaceToSeq (f x)) π β := by
  intro k i hi
  rw [linfSpaceToSeq_apply]
  split_ifs with hD
  · exact hf k ⟨i, hD⟩ hi
  · rfl

/-- Any `LinfSeq` embedding of a finite space with prioritized dimension `β` restricts
isometrically to `LinfSpace D` for `D = max_{k} β (k + 1)` with the same prioritized dimension. -/
theorem exists_piLp_of_hasPrioritizedDimLp {X : Type*} {n : ℕ} {f : X → LinfSeq}
    {π : Fin n ≃ X} {β : ℕ → ℕ} (hf : HasPrioritizedDimLp f π β) :
    ∃ (D : ℕ) (g : X → LinfSpace D),
      (∀ x y : X, dist (g x) (g y) = dist (f x) (f y)) ∧
      HasPrioritizedDim g π β := by
  let D : ℕ := Finset.univ.sup fun k : Fin n ↦ β (k.val + 1)
  let g : X → LinfSpace D := fun x ↦ WithLp.toLp ⊤ fun i : Fin D ↦ f x i.val
  refine ⟨D, g, fun x y ↦ ?_, fun k i hi ↦ hf k i.val hi⟩
  have hzero : ∀ z : X, ∀ i : ℕ, D ≤ i → f z i = 0 := by
    intro z i hi
    have hle : β ((π.symm z).val + 1) ≤ D :=
      Finset.le_sup (f := fun k : Fin n ↦ β (k.val + 1)) (Finset.mem_univ (π.symm z))
    simpa only [Equiv.apply_symm_apply] using hf (π.symm z) i (hle.trans hi)
  apply le_antisymm
  · refine dist_linfSpace_le_of_forall (g x) (g y) dist_nonneg fun i ↦ ?_
    have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (f x - f y) i.val
    simpa [g, dist_eq_norm, Real.norm_eq_abs] using h1
  · rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le dist_nonneg fun i ↦ ?_
    change ‖f x i - f y i‖ ≤ dist (g x) (g y)
    by_cases hi : i < D
    · have := abs_sub_le_dist_linfSpace (g x) (g y) ⟨i, hi⟩
      simpa [g, Real.norm_eq_abs] using this
    · rw [hzero x i (not_lt.mp hi), hzero y i (not_lt.mp hi), sub_self, norm_zero]
      exact dist_nonneg

end Embeddings

section ChiBeta

/-- Given a function `β : ℕ → ℕ` that is unbounded on positive integers (`∀ j, ∃ i ≥ 1, j ≤ β i`),
`chiBeta β h j` is the minimal positive integer `i ≥ 1` such that `j ≤ β i`. -/
noncomputable def chiBeta (β : ℕ → ℕ) (h : ∀ j, ∃ i, 1 ≤ i ∧ j ≤ β i) (j : ℕ) : ℕ :=
  Nat.find (h j)

/-- `chiBeta β h j` is always at least `1`. -/
theorem one_le_chiBeta {β : ℕ → ℕ} (h : ∀ j, ∃ i, 1 ≤ i ∧ j ≤ β i) (j : ℕ) :
    1 ≤ chiBeta β h j :=
  (Nat.find_spec (h j)).1

/-- By definition, `j ≤ β (chiBeta β h j)`. -/
theorem le_beta_chiBeta {β : ℕ → ℕ} (h : ∀ j, ∃ i, 1 ≤ i ∧ j ≤ β i) (j : ℕ) :
    j ≤ β (chiBeta β h j) :=
  (Nat.find_spec (h j)).2

/-- Minimality of `chiBeta`: if `1 ≤ i` and `j ≤ β i`, then `chiBeta β h j ≤ i`. -/
theorem chiBeta_le {β : ℕ → ℕ} (h : ∀ j, ∃ i, 1 ≤ i ∧ j ≤ β i) {j i : ℕ}
    (hi1 : 1 ≤ i) (hj : j ≤ β i) : chiBeta β h j ≤ i :=
  Nat.find_min' (h j) ⟨hi1, hj⟩

/-- For any positive `i < chiBeta β h j`, we have `β i < j`. -/
theorem beta_lt_of_lt_chiBeta {β : ℕ → ℕ} (h : ∀ j, ∃ i, 1 ≤ i ∧ j ≤ β i) {j i : ℕ}
    (hi1 : 1 ≤ i) (hi : i < chiBeta β h j) : β i < j := by
  by_contra hge
  exact not_le_of_gt hi (chiBeta_le h hi1 (not_lt.mp hge))

/-- `chiBeta` is monotone in `j`. -/
theorem chiBeta_mono {β : ℕ → ℕ} (h : ∀ j, ∃ i, 1 ≤ i ∧ j ≤ β i) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    chiBeta β h j₁ ≤ chiBeta β h j₂ :=
  chiBeta_le h (one_le_chiBeta h j₂) (hle.trans (le_beta_chiBeta h j₂))

end ChiBeta

section SharedLemmas

/-- **Four-point real-line separation lemma**: for any four real numbers `a, b, c, d`, at least one
cross-pair from `{a, b} × {c, d}` is separated by at least `min |a - b| |c - d|`. -/
theorem exists_cross_abs_sub_ge_min (a b c d : ℝ) :
    min |a - b| |c - d| ≤ max (max |a - c| |a - d|) (max |b - c| |b - d|) := by
  have h1 : |a - b| + |c - d| ≤ 2 * max (max |a - c| |a - d|) (max |b - c| |b - d|) := by
    have hac : |a - c| ≤ max (max |a - c| |a - d|) (max |b - c| |b - d|) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have had : |a - d| ≤ max (max |a - c| |a - d|) (max |b - c| |b - d|) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hbc : |b - c| ≤ max (max |a - c| |a - d|) (max |b - c| |b - d|) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hbd : |b - d| ≤ max (max |a - c| |a - d|) (max |b - c| |b - d|) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd)]
      have hbc' : b - c ≤ |b - c| := le_abs_self _
      have hda' : d - a ≤ |a - d| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)]
      have hbd' : b - d ≤ |b - d| := le_abs_self _
      have hca' : c - a ≤ |a - c| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd)]
      have hac' : a - c ≤ |a - c| := le_abs_self _
      have hdb' : d - b ≤ |b - d| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)]
      have had' : a - d ≤ |a - d| := le_abs_self _
      have hcb' : c - b ≤ |b - c| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
  have hm1 : min |a - b| |c - d| ≤ |a - b| := min_le_left _ _
  have hm2 : min |a - b| |c - d| ≤ |c - d| := min_le_right _ _
  linarith

/-- Exact counting bound for bit-strings of length at most `L`: they sit inside a finite set of
cardinality `2^(L + 1) - 1`. -/
theorem card_list_bool_length_le_pow (L : ℕ) :
    ∃ s : Finset (List Bool), (∀ l : List Bool, l.length ≤ L → l ∈ s) ∧
      s.card = 2 ^ (L + 1) - 1 := by
  induction L with
  | zero =>
    refine ⟨{[]}, fun l hl ↦ ?_, by decide⟩
    simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
  | succ L ih =>
    obtain ⟨s, hs, hcard⟩ := ih
    let s0 := s.image (List.cons false)
    let s1 := s.image (List.cons true)
    have hdisj01 : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx0
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx1
      cases h
    have hnil0 : [] ∉ s0 := by
      intro h; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h; cases heq
    have hnil1 : [] ∉ s1 := by
      intro h; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h; cases heq
    let s' : Finset (List Bool) := insert [] (s0 ∪ s1)
    refine ⟨s', fun l hl ↦ ?_, ?_⟩
    · cases l with
      | nil => exact Finset.mem_insert_self _ _
      | cons b t =>
        have ht : t ∈ s := hs t (Nat.le_of_succ_le_succ hl)
        cases b
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
    · have hnot : [] ∉ s0 ∪ s1 := by simp [hnil0, hnil1]
      have hc0 : s0.card = s.card := Finset.card_image_of_injective s (fun _ _ h ↦ by cases h; rfl)
      have hc1 : s1.card = s.card := Finset.card_image_of_injective s (fun _ _ h ↦ by cases h; rfl)
      rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj01, hc0, hc1, hcard]
      have hpos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
      omega

/-- **Pigeonhole counting bound for bit-label tuples**: if a finite family `F` is injectively
encoded by tuples of bit-strings `(f a i)_{i : ι}` with `(f a i).length ≤ L i`, then
`Fintype.card F ≤ 2 ^ (∑ i, (L i + 1))`. -/
theorem card_le_two_pow_sum_bit_lengths {F ι : Type*} [Fintype F] [Fintype ι]
    (enc : F → ι → List Bool) (L : ι → ℕ) (hinj : Function.Injective enc)
    (hlen : ∀ a i, (enc a i).length ≤ L i) :
    Fintype.card F ≤ 2 ^ (∑ i : ι, (L i + 1)) := by
  classical
  choose S hSmem hScard using fun i : ι ↦ card_list_bool_length_le_pow (L i)
  let T : Finset (ι → List Bool) := Fintype.piFinset S
  have hmem : ∀ a : F, enc a ∈ T := fun a ↦
    Fintype.mem_piFinset.mpr fun i ↦ hSmem i (enc a i) (hlen a i)
  have hle : Fintype.card F ≤ T.card := by
    have hsub : Finset.univ.image enc ⊆ T := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact hmem a
    calc Fintype.card F = (Finset.univ.image enc).card :=
          (Finset.card_image_of_injective Finset.univ hinj).symm
      _ ≤ T.card := Finset.card_le_card hsub
  calc Fintype.card F ≤ T.card := hle
    _ = ∏ i : ι, (S i).card := Fintype.card_piFinset S
    _ = ∏ i : ι, (2 ^ (L i + 1) - 1) := by simp [hScard]
    _ ≤ ∏ i : ι, 2 ^ (L i + 1) := Finset.prod_le_prod fun i _ ↦ Nat.sub_le _ _
    _ = 2 ^ (∑ i : ι, (L i + 1)) := Finset.prod_pow_eq_pow_sum Finset.univ _ 2

end SharedLemmas

end Papers.arxiv_1907_06857
