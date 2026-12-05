module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Loff and Sagnik Mukhopadhyay, "Lifting
   Theorems for Equality", lipics-stacs-2019-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_50.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thickness and Squares

Formalization of Section 3 of `lipics-stacs-2019-50` ("Lifting Theorems for Equality"):
coordinate joins and projections (Definitions 19–20), auxiliary bipartite degrees, thickness and
average thickness (Definitions 21–22), Lemma 23 (average thickness implies thickness), Lemma 24
(coordinate restriction preserves thickness), and squares with density (Definitions 25–27).
-/

public section

namespace Papers.lipics_stacs_2019_50

open Finset Cslib Cslib.BitString

/-! ### Joins and projections (Definitions 19–20) -/

/-- Join a live-coordinate assignment on `I` and a dead-coordinate assignment on `Iᶜ` into a
full tuple in `Fin p → BitString n` (Definition 19). -/
def joinCompl {n p : ℕ} {I : Finset (Fin p)}
    (s : ↥I → BitString n) (d : ↥(Iᶜ) → BitString n) : Fin p → BitString n :=
  fun i => if h : i ∈ I then s ⟨i, h⟩ else d ⟨i, Finset.mem_compl.mpr h⟩

@[simp]
theorem joinCompl_of_mem {n p : ℕ} {I : Finset (Fin p)}
    (s : ↥I → BitString n) (d : ↥(Iᶜ) → BitString n) {i : Fin p} (hi : i ∈ I) :
    joinCompl s d i = s ⟨i, hi⟩ := by
  simp [joinCompl, hi]

@[simp]
theorem joinCompl_of_notMem {n p : ℕ} {I : Finset (Fin p)}
    (s : ↥I → BitString n) (d : ↥(Iᶜ) → BitString n) {i : Fin p} (hi : i ∉ I) :
    joinCompl s d i = d ⟨i, Finset.mem_compl.mpr hi⟩ := by
  simp [joinCompl, hi]

theorem joinCompl_fst_eq {n p : ℕ} {I : Finset (Fin p)}
    {s₁ s₂ : ↥I → BitString n} {d₁ d₂ : ↥(Iᶜ) → BitString n}
    (h : joinCompl s₁ d₁ = joinCompl s₂ d₂) : s₁ = s₂ := by
  funext ⟨i, hi⟩
  have := congrFun h i
  simpa only [joinCompl_of_mem _ _ hi] using this

/-- Restrict an assignment on `I` to a subset `J ⊆ I`. -/
def restrictSubset {n p : ℕ} {J I : Finset (Fin p)} (hJI : J ⊆ I)
    (s : ↥I → BitString n) : ↥J → BitString n :=
  fun j => s ⟨j.1, hJI j.2⟩

@[simp]
theorem restrictSubset_apply {n p : ℕ} {J I : Finset (Fin p)} (hJI : J ⊆ I)
    (s : ↥I → BitString n) (j : ↥J) :
    restrictSubset hJI s j = s ⟨j.1, hJI j.2⟩ := by
  rfl

/-- Restrict an assignment on `I` to `I.erase i`. -/
def restrictErase {n p : ℕ} {I : Finset (Fin p)} (i : Fin p)
    (s : ↥I → BitString n) : ↥(I.erase i) → BitString n :=
  restrictSubset (Finset.erase_subset i I) s

@[simp]
theorem restrictErase_apply {n p : ℕ} {I : Finset (Fin p)} (i : Fin p)
    (s : ↥I → BitString n) (j : ↥(I.erase i)) :
    restrictErase i s j = s ⟨j.1, Finset.erase_subset i I j.2⟩ := by
  rfl

/-- Join a string `x : BitString n` at coordinate `i ∈ I` with an assignment on `I.erase i`
(Definition 19, `x ×_i s''`). -/
def joinAt {n p : ℕ} {I : Finset (Fin p)} (i : Fin p) (_hi : i ∈ I)
    (x : BitString n) (s'' : ↥(I.erase i) → BitString n) : ↥I → BitString n :=
  fun j => if h : j.1 = i then x else s'' ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩

@[simp]
theorem joinAt_self {n p : ℕ} {I : Finset (Fin p)} (i : Fin p) (hi : i ∈ I)
    (x : BitString n) (s'' : ↥(I.erase i) → BitString n) :
    joinAt i hi x s'' ⟨i, hi⟩ = x := by
  simp [joinAt]

@[simp]
theorem joinAt_of_ne {n p : ℕ} {I : Finset (Fin p)} (i : Fin p) (hi : i ∈ I)
    (x : BitString n) (s'' : ↥(I.erase i) → BitString n) {j : Fin p} (hj : j ∈ I)
    (hji : j ≠ i) :
    joinAt i hi x s'' ⟨j, hj⟩ = s'' ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩ := by
  simp [joinAt, hji]

@[simp]
theorem restrictErase_joinAt {n p : ℕ} {I : Finset (Fin p)} (i : Fin p) (hi : i ∈ I)
    (x : BitString n) (s'' : ↥(I.erase i) → BitString n) :
    restrictErase i (joinAt i hi x s'') = s'' := by
  funext ⟨j, hj⟩
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [restrictErase, restrictSubset, joinAt, hji]

@[simp]
theorem joinAt_restrictErase {n p : ℕ} {I : Finset (Fin p)} (i : Fin p) (hi : i ∈ I)
    (s : ↥I → BitString n) :
    joinAt i hi (s ⟨i, hi⟩) (restrictErase i s) = s := by
  funext ⟨j, hj⟩
  by_cases hji : j = i
  · subst hji
    simp [joinAt]
  · simp [joinAt, restrictErase, restrictSubset, hji]

/-- Coordinate projection `S_i` (Definition 20). -/
def projCoord {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (hi : i ∈ I) : Finset (BitString n) :=
  S.image fun s => s ⟨i, hi⟩

/-- Codimension-1 projection `S_{≠ i}` (Definition 20). -/
def projErase {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) : Finset (↥(I.erase i) → BitString n) :=
  S.image (restrictErase i)

theorem mem_projErase_iff {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (s'' : ↥(I.erase i) → BitString n) :
    s'' ∈ projErase S i ↔ ∃ s ∈ S, restrictErase i s = s'' := by
  simp [projErase]

/-- Projection `S_J` onto a subset `J ⊆ I` (Definition 20). -/
def projSubset {n p : ℕ} {J I : Finset (Fin p)} (hJI : J ⊆ I)
    (S : Finset (↥I → BitString n)) : Finset (↥J → BitString n) :=
  S.image (restrictSubset hJI)

theorem mem_projSubset_iff {n p : ℕ} {J I : Finset (Fin p)} (hJI : J ⊆ I)
    (S : Finset (↥I → BitString n)) (s' : ↥J → BitString n) :
    s' ∈ projSubset hJI S ↔ ∃ s ∈ S, restrictSubset hJI s = s' := by
  simp [projSubset]

theorem projSubset_nonempty {n p : ℕ} {J I : Finset (Fin p)} (hJI : J ⊆ I)
    {S : Finset (↥I → BitString n)} (hS : S.Nonempty) :
    (projSubset hJI S).Nonempty :=
  hS.image _

theorem card_projSubset_sdiff_empty {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) :
    (projSubset (J := I \ ∅) Finset.sdiff_subset S).card = S.card := by
  refine Finset.card_image_of_injective S fun s₁ s₂ h => ?_
  funext ⟨i, hi⟩
  exact congrFun h ⟨i, Finset.mem_sdiff.mpr ⟨hi, Finset.notMem_empty i⟩⟩

theorem card_projErase_projSubset_sdiff_empty {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) :
    (projErase (projSubset (J := I \ ∅) Finset.sdiff_subset S) i).card =
      (projErase S i).card := by
  have hEq : (I \ ∅).erase i = I.erase i := by simp
  refine Finset.card_bij (fun f _ k => f ⟨k.1, hEq.symm ▸ k.2⟩) ?_ ?_ ?_
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_image.mpr ⟨s, hs, by funext ⟨j, hj⟩; rfl⟩
  · intro f₁ _ f₂ _ h
    funext ⟨j, hj⟩
    have hj' : j ∈ I.erase i := hEq ▸ hj
    exact congrFun h ⟨j, hj'⟩
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨restrictErase i (restrictSubset Finset.sdiff_subset s),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hs), by funext ⟨j, hj⟩; rfl⟩

/-- Extensions `Ext_S(s'')` of `s'' ∈ ({0,1}^n)^{I \ {i}}` in `S` at coordinate `i ∈ I`
(Definition 20). -/
def extAt {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (hi : i ∈ I)
    (s'' : ↥(I.erase i) → BitString n) : Finset (BitString n) :=
  Finset.univ.filter fun x => joinAt i hi x s'' ∈ S

theorem mem_extAt_iff {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (hi : i ∈ I)
    (s'' : ↥(I.erase i) → BitString n) (x : BitString n) :
    x ∈ extAt S i hi s'' ↔ joinAt i hi x s'' ∈ S := by
  simp [extAt]

/-- Restriction `S^{i, U}` of `S` to `U ⊆ {0,1}^n` at coordinate `i ∈ I` (Definition 20). -/
def restrictCoord {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (hi : i ∈ I)
    (U : Finset (BitString n)) : Finset (↥I → BitString n) :=
  S.filter fun s => s ⟨i, hi⟩ ∈ U

/-- Restricted projection `S^{i, U}_{≠ i}` (Definition 20). -/
def restrictCoordProj {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (hi : i ∈ I)
    (U : Finset (BitString n)) : Finset (↥(I.erase i) → BitString n) :=
  projErase (restrictCoord S i hi U) i

theorem mem_restrictCoordProj_iff {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (hi : i ∈ I)
    (U : Finset (BitString n)) (r : ↥(I.erase i) → BitString n) :
    r ∈ restrictCoordProj S i hi U ↔ ∃ s ∈ S, s ⟨i, hi⟩ ∈ U ∧ restrictErase i s = r := by
  simp only [restrictCoordProj, projErase, restrictCoord, Finset.mem_image, Finset.mem_filter,
    and_assoc]

theorem card_filter_restrictErase_eq_card_extAt {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (hi : i ∈ I)
    (s'' : ↥(I.erase i) → BitString n) :
    (S.filter fun s => restrictErase i s = s'').card = (extAt S i hi s'').card := by
  refine Finset.card_bij (fun s _ => s ⟨i, hi⟩) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter] at hs
    simp only [extAt, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hs.2, joinAt_restrictErase]
    exact hs.1
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [Finset.mem_filter] at hs₁ hs₂
    rw [← joinAt_restrictErase i hi s₁, ← joinAt_restrictErase i hi s₂, hs₁.2, hs₂.2, h]
  · intro x hx
    simp only [extAt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨joinAt i hi x s'', Finset.mem_filter.mpr ⟨hx, restrictErase_joinAt i hi x s''⟩,
      joinAt_self i hi x s''⟩

theorem card_eq_sum_card_extAt {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (hi : i ∈ I) :
    S.card = ∑ s'' ∈ projErase S i, (extAt S i hi s'').card := by
  rw [Finset.card_eq_sum_card_image (restrictErase i) S]
  refine Finset.sum_congr rfl fun s'' _ => ?_
  exact card_filter_restrictErase_eq_card_extAt S i hi s''

/-! ### Thickness and average thickness (Definitions 21–22) -/

/-- `S ⊆ ({0,1}^n)^I` is `τ`-thick on `F ⊆ I` if for every `i ∈ F` and `s'' ∈ S_{≠ i}`,
`|Ext_S(s'')| ≥ τ · 2^n` (Definition 22). Note that empty `S` is vacuously `τ`-thick. -/
def IsThick {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (F : Finset (Fin p)) (τ : ℝ) : Prop :=
  ∀ i ∈ F, ∀ (hi : i ∈ I), ∀ s'' ∈ projErase S i,
    τ * (2 : ℝ) ^ n ≤ ((extAt S i hi s'').card : ℝ)

theorem isThick_iff {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (F : Finset (Fin p)) (τ : ℝ) :
    IsThick S F τ ↔
      ∀ i ∈ F, ∀ (hi : i ∈ I), ∀ s'' ∈ projErase S i,
        τ * (2 : ℝ) ^ n ≤ ((extAt S i hi s'').card : ℝ) := by
  rfl

/-- `S ⊆ ({0,1}^n)^I` is `φ`-average-thick on `F ⊆ I` if for every `i ∈ F`,
`|S| ≥ φ · 2^n · |S_{≠ i}|` (Definition 22). -/
def IsAvgThick {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (F : Finset (Fin p)) (φ : ℝ) : Prop :=
  ∀ i ∈ F, φ * (2 : ℝ) ^ n * ((projErase S i).card : ℝ) ≤ (S.card : ℝ)

theorem isAvgThick_iff {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (F : Finset (Fin p)) (φ : ℝ) :
    IsAvgThick S F φ ↔
      ∀ i ∈ F, φ * (2 : ℝ) ^ n * ((projErase S i).card : ℝ) ≤ (S.card : ℝ) := by
  rfl

theorem isAvgThick_empty {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (φ : ℝ) : IsAvgThick S ∅ φ :=
  fun _ hi => absurd hi (Finset.notMem_empty _)

theorem isAvgThick_of_nonpos {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (F : Finset (Fin p)) {φ : ℝ} (hφ : φ ≤ 0) :
    IsAvgThick S F φ := by
  intro i _
  have h1 : φ * (2 : ℝ) ^ n * ((projErase S i).card : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hφ (by positivity))
      (Nat.cast_nonneg _)
  exact h1.trans (Nat.cast_nonneg _)

theorem isAvgThick_projSubset_sdiff_empty_iff {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (F : Finset (Fin p)) (φ : ℝ) :
    IsAvgThick (projSubset (J := I \ ∅) Finset.sdiff_subset S) F φ ↔ IsAvgThick S F φ := by
  constructor
  · intro h i hi
    have h1 := h i hi
    rw [card_projSubset_sdiff_empty, card_projErase_projSubset_sdiff_empty] at h1
    exact h1
  · intro h i hi
    have h1 := h i hi
    rw [card_projSubset_sdiff_empty, card_projErase_projSubset_sdiff_empty]
    exact h1

theorem IsThick.mono_param {n p : ℕ} {I : Finset (Fin p)}
    {S : Finset (↥I → BitString n)} {F : Finset (Fin p)} {τ₁ τ₂ : ℝ}
    (h : IsThick S F τ₂) (hle : τ₁ ≤ τ₂) : IsThick S F τ₁ := by
  intro i hiF hiI s'' hs''
  calc τ₁ * (2 : ℝ) ^ n ≤ τ₂ * (2 : ℝ) ^ n := by gcongr
    _ ≤ ((extAt S i hiI s'').card : ℝ) := h i hiF hiI s'' hs''

theorem IsThick.mono_set {n p : ℕ} {I : Finset (Fin p)}
    {S : Finset (↥I → BitString n)} {F₁ F₂ : Finset (Fin p)} {τ : ℝ}
    (h : IsThick S F₂ τ) (hsub : F₁ ⊆ F₂) : IsThick S F₁ τ :=
  fun i hi => h i (hsub hi)

theorem IsAvgThick.mono_param {n p : ℕ} {I : Finset (Fin p)}
    {S : Finset (↥I → BitString n)} {F : Finset (Fin p)} {φ₁ φ₂ : ℝ}
    (h : IsAvgThick S F φ₂) (hle : φ₁ ≤ φ₂) : IsAvgThick S F φ₁ := by
  intro i hiF
  calc φ₁ * (2 : ℝ) ^ n * ((projErase S i).card : ℝ)
      ≤ φ₂ * (2 : ℝ) ^ n * ((projErase S i).card : ℝ) := by gcongr
    _ ≤ (S.card : ℝ) := h i hiF

theorem IsAvgThick.subset_large {n p : ℕ} {I : Finset (Fin p)}
    {S' S : Finset (↥I → BitString n)} {F : Finset (Fin p)} {φ c : ℝ}
    (hsub : S' ⊆ S) (hc : 0 ≤ c) (hφ : 0 ≤ φ)
    (havg : IsAvgThick S F φ) (hcard : c * (S.card : ℝ) ≤ (S'.card : ℝ)) :
    IsAvgThick S' F (c * φ) := by
  intro i hiF
  have hproj : ((projErase S' i).card : ℝ) ≤ ((projErase S i).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image hsub)
  calc c * φ * (2 : ℝ) ^ n * ((projErase S' i).card : ℝ)
      = c * (φ * (2 : ℝ) ^ n * ((projErase S' i).card : ℝ)) := by ring
    _ ≤ c * (φ * (2 : ℝ) ^ n * ((projErase S i).card : ℝ)) := by gcongr
    _ ≤ c * (S.card : ℝ) := by gcongr; exact havg i hiF
    _ ≤ (S'.card : ℝ) := hcard

theorem isThick_univ {n p : ℕ} {I F : Finset (Fin p)} {τ : ℝ} (hτ : τ ≤ 1) :
    IsThick (Finset.univ : Finset (↥I → BitString n)) F τ := by
  intro i _ hiI s'' _
  have hext : extAt (Finset.univ : Finset (↥I → BitString n)) i hiI s'' = Finset.univ := by
    ext x
    simp [extAt]
  rw [hext, Finset.card_univ, BitString.card]
  push_cast
  calc τ * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := by gcongr
    _ = (2 : ℝ) ^ n := one_mul _

/-! ### Lemma 23: Average thickness implies thickness -/

private theorem exists_thick_pruning_aux {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (F : Finset (Fin p)) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∀ k : ℕ, ∀ (S' : Finset (↥I → BitString n))
      (bad : ∀ i : Fin p, Finset (↥(I.erase i) → BitString n)),
      S'.card ≤ k →
      S' ⊆ S →
      (∀ i ∈ F, bad i ⊆ projErase S i) →
      (∀ i ∈ F, ∀ s'' ∈ bad i, s'' ∉ projErase S' i) →
      ((S.card - S'.card : ℕ) : ℝ) ≤ ∑ i ∈ F, ((bad i).card : ℝ) * (θ * (2 : ℝ) ^ n) →
      ∃ T ⊆ S, IsThick T F θ ∧
        ((S.card - T.card : ℕ) : ℝ) ≤
          ∑ i ∈ F, ((projErase S i).card : ℝ) * (θ * (2 : ℝ) ^ n) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S' bad hk hsub hbad_sub _ hdel
    have hS' : S' = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    refine ⟨S', hsub, ?_, ?_⟩
    · intro i _ hi s'' hs''
      simp [hS', projErase] at hs''
    · calc ((S.card - S'.card : ℕ) : ℝ)
          ≤ ∑ i ∈ F, ((bad i).card : ℝ) * (θ * (2 : ℝ) ^ n) := hdel
        _ ≤ ∑ i ∈ F, ((projErase S i).card : ℝ) * (θ * (2 : ℝ) ^ n) := by
            gcongr with i hi
            exact hbad_sub i hi
  | succ k ih =>
    intro S' bad hk hsub hbad_sub hbad_disj hdel
    by_cases hthick : IsThick S' F θ
    · refine ⟨S', hsub, hthick, ?_⟩
      calc ((S.card - S'.card : ℕ) : ℝ)
          ≤ ∑ i ∈ F, ((bad i).card : ℝ) * (θ * (2 : ℝ) ^ n) := hdel
        _ ≤ ∑ i ∈ F, ((projErase S i).card : ℝ) * (θ * (2 : ℝ) ^ n) := by
            gcongr with i hi
            exact hbad_sub i hi
    · simp only [IsThick, not_forall, not_le] at hthick
      obtain ⟨i, hiF, hiI, s'', hs''S', hlt⟩ := hthick
      let fib := S'.filter fun s => restrictErase i s = s''
      let S'' := S' \ fib
      have hfib_sub : fib ⊆ S' := Finset.filter_subset _ _
      have hfib_card : fib.card = (extAt S' i hiI s'').card :=
        card_filter_restrictErase_eq_card_extAt S' i hiI s''
      have hfib_pos : 0 < fib.card := by
        obtain ⟨s, hsS', hseq⟩ := Finset.mem_image.mp hs''S'
        exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS', hseq⟩⟩
      have hS''_card : S''.card + fib.card = S'.card := by
        rw [Finset.card_sdiff_add_card_eq_card hfib_sub]
      have hS''_le_k : S''.card ≤ k := by omega
      have hS''_sub : S'' ⊆ S := Finset.sdiff_subset.trans hsub
      let bad' : ∀ j : Fin p, Finset (↥(I.erase j) → BitString n) :=
        fun j => if h : j = i then insert (h ▸ s'') (bad j) else bad j
      have hs''_not_bad : s'' ∉ bad i := fun h => hbad_disj i hiF s'' h hs''S'
      have hs''_in_S : s'' ∈ projErase S i := Finset.image_subset_image hsub hs''S'
      have hbad'_sub : ∀ j ∈ F, bad' j ⊆ projErase S j := by
        intro j hjF
        by_cases hji : j = i
        · subst hji
          simp only [bad', ↓reduceDIte]
          exact Finset.insert_subset hs''_in_S (hbad_sub j hjF)
        · simp only [bad', dite_eq_right_iff.mpr fun h => absurd h hji]
          exact hbad_sub j hjF
      have hbad'_disj : ∀ j ∈ F, ∀ t ∈ bad' j, t ∉ projErase S'' j := by
        intro j hjF t ht htS''
        by_cases hji : j = i
        · subst hji
          simp only [bad', ↓reduceDIte, Finset.mem_insert] at ht
          rcases ht with rfl | htold
          · obtain ⟨s, hsS'', hseq⟩ := Finset.mem_image.mp htS''
            have hsS' : s ∈ S' := (Finset.mem_sdiff.mp hsS'').1
            have hsnotfib : s ∉ fib := (Finset.mem_sdiff.mp hsS'').2
            exact hsnotfib (Finset.mem_filter.mpr ⟨hsS', hseq⟩)
          · exact hbad_disj j hjF t htold (Finset.image_subset_image Finset.sdiff_subset htS'')
        · simp only [bad', dite_eq_right_iff.mpr fun h => absurd h hji] at ht
          exact hbad_disj j hjF t ht (Finset.image_subset_image Finset.sdiff_subset htS'')
      have hS''_le_S : S''.card ≤ S.card := Finset.card_le_card hS''_sub
      have hS'_le_S : S'.card ≤ S.card := Finset.card_le_card hsub
      have hsub_nat : S.card - S''.card = (S.card - S'.card) + fib.card := by omega
      have hsum_bad' :
          ∑ j ∈ F, ((bad' j).card : ℝ) * (θ * (2 : ℝ) ^ n) =
            (∑ j ∈ F, ((bad j).card : ℝ) * (θ * (2 : ℝ) ^ n)) + θ * (2 : ℝ) ^ n := by
        rw [← Finset.add_sum_erase _ _ hiF, ← Finset.add_sum_erase _ _ hiF]
        have herase :
            ∑ j ∈ F.erase i, ((bad' j).card : ℝ) * (θ * (2 : ℝ) ^ n) =
              ∑ j ∈ F.erase i, ((bad j).card : ℝ) * (θ * (2 : ℝ) ^ n) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [bad', hji]
        rw [herase]
        simp only [bad', ↓reduceDIte, Finset.card_insert_of_notMem hs''_not_bad, Nat.cast_add,
          Nat.cast_one]
        ring
      have hdel' :
          ((S.card - S''.card : ℕ) : ℝ) ≤
            ∑ j ∈ F, ((bad' j).card : ℝ) * (θ * (2 : ℝ) ^ n) := by
        rw [hsub_nat, Nat.cast_add, hsum_bad', hfib_card]
        linarith
      exact ih S'' bad' hS''_le_k hS''_sub hbad'_sub hbad'_disj hdel'

/-- **Lemma 23 (Average thickness implies thickness).** If `S ⊆ ({0,1}^n)^I` is `φ`-average-thick
on `F ⊆ I`, then for every `δ ∈ [0, 1]` there is a subset `S' ⊆ S` which is `(δ / p) · φ`-thick
on `F` and satisfies `|S'| ≥ (1 - δ) · |S|`. -/
theorem lemma_23_exists_subset_isThick_of_isAvgThick {n p : ℕ} {I F : Finset (Fin p)}
    {S : Finset (↥I → BitString n)} {φ δ : ℝ}
    (hp : 0 < p) (hφ : 0 ≤ φ) (hδ0 : 0 ≤ δ)
    (havg : IsAvgThick S F φ) :
    ∃ S' ⊆ S, IsThick S' F ((δ / (p : ℝ)) * φ) ∧ (1 - δ) * (S.card : ℝ) ≤ (S'.card : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hθ : 0 ≤ (δ / (p : ℝ)) * φ := by positivity
  obtain ⟨S', hsub, hthick, hdel⟩ :=
    exists_thick_pruning_aux S F ((δ / (p : ℝ)) * φ) hθ S.card S (fun _ => ∅)
      le_rfl Finset.Subset.rfl (fun _ _ => Finset.empty_subset _) (fun _ _ _ h => by simp at h)
      (by simp)
  refine ⟨S', hsub, hthick, ?_⟩
  have hFcard : (F.card : ℝ) ≤ (p : ℝ) := by
    have : F.card ≤ Fintype.card (Fin p) := Finset.card_le_univ F
    simpa using (Nat.cast_le (α := ℝ).mpr this)
  have hbound :
      ∑ i ∈ F, ((projErase S i).card : ℝ) * (((δ / (p : ℝ)) * φ) * (2 : ℝ) ^ n) ≤
        δ * (S.card : ℝ) := by
    calc ∑ i ∈ F, ((projErase S i).card : ℝ) * (((δ / (p : ℝ)) * φ) * (2 : ℝ) ^ n)
        = ∑ i ∈ F, (δ / (p : ℝ)) * (φ * (2 : ℝ) ^ n * ((projErase S i).card : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ _i ∈ F, (δ / (p : ℝ)) * (S.card : ℝ) := by
            gcongr with i hi
            exact havg i hi
      _ = (F.card : ℝ) * ((δ / (p : ℝ)) * (S.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * ((δ / (p : ℝ)) * (S.card : ℝ)) := by gcongr
      _ = δ * (S.card : ℝ) := by field_simp
  have hcard_le : S'.card ≤ S.card := Finset.card_le_card hsub
  have hdiff : ((S.card - S'.card : ℕ) : ℝ) = (S.card : ℝ) - (S'.card : ℝ) :=
    Nat.cast_sub hcard_le
  rw [hdiff] at hdel
  linarith

/-! ### Lemma 24: Coordinate restriction preserves thickness -/

/-- **Lemma 24 (Part 1: thickness preservation).** If `S ⊆ ({0,1}^n)^I` is `τ`-thick on `F ⊆ I`
and `i ∈ F`, then for any `U ⊆ {0,1}^n`, `S^{i, U}_{≠ i}` is `τ`-thick on `F \ {i}`. -/
theorem lemma_24_isThick_restrictCoordProj {n p : ℕ} {I F : Finset (Fin p)}
    {S : Finset (↥I → BitString n)} {i : Fin p} {τ : ℝ}
    (hFI : F ⊆ I) (hiF : i ∈ F) (hthick : IsThick S F τ) (U : Finset (BitString n)) :
    IsThick (restrictCoordProj S i (hFI hiF) U) (F.erase i) τ := by
  intro j hjFe hjIe t ht
  have hji : j ≠ i := (Finset.mem_erase.mp hjFe).1
  have hjF : j ∈ F := (Finset.mem_erase.mp hjFe).2
  have hjI : j ∈ I := hFI hjF
  have hiI : i ∈ I := hFI hiF
  obtain ⟨r, hr, hrt⟩ := Finset.mem_image.mp ht
  obtain ⟨s, hsU, hsr⟩ := Finset.mem_image.mp hr
  have hsS : s ∈ S := (Finset.mem_filter.mp hsU).1
  have hsi : s ⟨i, hiI⟩ ∈ U := (Finset.mem_filter.mp hsU).2
  have hsj_mem : restrictErase j s ∈ projErase S j := Finset.mem_image_of_mem _ hsS
  have hext_le : (extAt S j hjI (restrictErase j s)).card ≤
      (extAt (restrictCoordProj S i hiI U) j hjIe t).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [extAt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    let s' := joinAt j hjI x (restrictErase j s)
    refine Finset.mem_image.mpr ⟨s', Finset.mem_filter.mpr ⟨hx, ?_⟩, ?_⟩
    · have hi_ne_j : i ≠ j := hji.symm
      have : s' ⟨i, hiI⟩ = s ⟨i, hiI⟩ := by
        simp [s', hi_ne_j, restrictErase, restrictSubset]
      rw [this]
      exact hsi
    · funext ⟨k, hk⟩
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hkI : k ∈ I := (Finset.mem_erase.mp hk).2
      by_cases hkj : k = j
      · subst hkj
        simp [restrictErase, restrictSubset, s', joinAt]
      · have h1 : restrictErase i s' ⟨k, hk⟩ = s ⟨k, hkI⟩ := by
          simp [restrictErase, restrictSubset, s', hkj]
        have h2 : joinAt j hjIe x t ⟨k, hk⟩ =
            t ⟨k, Finset.mem_erase.mpr ⟨hkj, hk⟩⟩ := by
          simp [joinAt, hkj]
        rw [h1, h2, ← hrt, ← hsr]
        simp [restrictErase, restrictSubset]
  calc τ * (2 : ℝ) ^ n ≤ ((extAt S j hjI (restrictErase j s)).card : ℝ) :=
        hthick j hjF hjI (restrictErase j s) hsj_mem
    _ ≤ ((extAt (restrictCoordProj S i hiI U) j hjIe t).card : ℝ) := by exact_mod_cast hext_le

/-- **Lemma 24 (Part 2: emptiness characterization).** `S^{i, U}_{≠ i}` is empty if and only if
`U ∩ S_i` is empty. -/
theorem lemma_24_restrictCoordProj_eq_empty_iff {n p : ℕ} {I : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) (hi : i ∈ I) (U : Finset (BitString n)) :
    restrictCoordProj S i hi U = ∅ ↔ U ∩ projCoord S i hi = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem, restrictCoordProj, projErase, restrictCoord,
    projCoord, Finset.mem_image, Finset.mem_filter, Finset.mem_inter, not_exists, not_and]
  constructor
  · intro h x hxU s hsS hsi
    exact h (restrictErase i s) s ⟨hsS, hsi.symm ▸ hxU⟩ rfl
  · intro h s'' s hs _
    exact h (s ⟨i, hi⟩) hs.2 s hs.1 rfl

/-! ### Squares (Definitions 25–27) -/

/-- A square `𝒮 = ⟨n, p, R = A × B, I, S, α, β⟩` (Definition 25).
Allowing `I = ∅` (where `↥∅ → BitString n` is a singleton) ensures `I' = I \ E₀` in Lemma 28
remains a valid square even when all live coordinates become dead. -/
@[ext]
structure Square (n p : ℕ) where
  /-- Set of live coordinates `I ⊆ [p]`. -/
  I : Finset (Fin p)
  /-- Live-coordinate set `S ⊆ ({0,1}^n)^I`. -/
  S : Finset (↥I → BitString n)
  /-- Alice's dead-coordinate completion `α : ({0,1}^n)^I → ({0,1}^n)^{Iᶜ}`. -/
  α : (↥I → BitString n) → (↥(Iᶜ) → BitString n)
  /-- Bob's dead-coordinate completion `β : ({0,1}^n)^I → ({0,1}^n)^{Iᶜ}`. -/
  β : (↥I → BitString n) → (↥(Iᶜ) → BitString n)
  /-- Alice's and Bob's dead-coordinate values are pairwise distinct on every dead coordinate. -/
  dead_ne : ∀ s ∈ S, ∀ t ∈ S, ∀ i : ↥(Iᶜ), α s i ≠ β t i

namespace Square

variable {n p : ℕ}

/-- Alice's side `A = {s × α(s) | s ∈ S}` of the rectangle of `Sq`. -/
def A (Sq : Square n p) : Finset (Fin p → BitString n) :=
  Sq.S.image fun s => joinCompl s (Sq.α s)

theorem mem_A_iff (Sq : Square n p) (x : Fin p → BitString n) :
    x ∈ Sq.A ↔ ∃ s ∈ Sq.S, joinCompl s (Sq.α s) = x := by
  simp [A]

/-- Bob's side `B = {s × β(s) | s ∈ S}` of the rectangle of `Sq`. -/
def B (Sq : Square n p) : Finset (Fin p → BitString n) :=
  Sq.S.image fun s => joinCompl s (Sq.β s)

theorem mem_B_iff (Sq : Square n p) (y : Fin p → BitString n) :
    y ∈ Sq.B ↔ ∃ s ∈ Sq.S, joinCompl s (Sq.β s) = y := by
  simp [B]

/-- Density `Density(𝒮) = |S| / 2^{n |I|}` of a square (Definition 26). -/
noncomputable def density (Sq : Square n p) : ℝ :=
  (Sq.S.card : ℝ) / (2 : ℝ) ^ (n * Sq.I.card)

theorem density_eq (Sq : Square n p) :
    Sq.density = (Sq.S.card : ℝ) / (2 : ℝ) ^ (n * Sq.I.card) := by
  rfl

theorem density_nonneg (Sq : Square n p) : 0 ≤ Sq.density := by
  unfold density
  positivity

theorem density_le_one (Sq : Square n p) : Sq.density ≤ 1 := by
  unfold density
  rw [div_le_one (by positivity)]
  have hcard : Sq.S.card ≤ Fintype.card (↥Sq.I → BitString n) := Finset.card_le_univ Sq.S
  have hfin : Fintype.card (↥Sq.I → BitString n) = 2 ^ (n * Sq.I.card) := by
    rw [Fintype.card_fun, BitString.card, Fintype.card_coe, ← pow_mul]
  rw [hfin] at hcard
  exact_mod_cast hcard

theorem card_A (Sq : Square n p) : Sq.A.card = Sq.S.card := by
  refine Finset.card_image_of_injective Sq.S ?_
  intro s₁ s₂ h
  exact joinCompl_fst_eq h

theorem card_B (Sq : Square n p) : Sq.B.card = Sq.S.card := by
  refine Finset.card_image_of_injective Sq.S ?_
  intro s₁ s₂ h
  exact joinCompl_fst_eq h

/-- A square is `τ`-thick on `F` if `Sq.S` is `τ`-thick on `F` (Definition 27). -/
def IsThick (Sq : Square n p) (F : Finset (Fin p)) (τ : ℝ) : Prop :=
  Papers.lipics_stacs_2019_50.IsThick Sq.S F τ

theorem isThick_iff (Sq : Square n p) (F : Finset (Fin p)) (τ : ℝ) :
    Sq.IsThick F τ ↔ Papers.lipics_stacs_2019_50.IsThick Sq.S F τ := by
  rfl

theorem IsThick.mono_param {Sq : Square n p} {F : Finset (Fin p)} {τ₁ τ₂ : ℝ}
    (h : Sq.IsThick F τ₂) (hle : τ₁ ≤ τ₂) : Sq.IsThick F τ₁ :=
  Papers.lipics_stacs_2019_50.IsThick.mono_param h hle

theorem IsThick.mono_set {Sq : Square n p} {F₁ F₂ : Finset (Fin p)} {τ : ℝ}
    (h : Sq.IsThick F₂ τ) (hsub : F₁ ⊆ F₂) : Sq.IsThick F₁ τ :=
  Papers.lipics_stacs_2019_50.IsThick.mono_set h hsub

/-- A square is `φ`-average-thick on `F` if `Sq.S` is `φ`-average-thick on `F` (Definition 27). -/
def IsAvgThick (Sq : Square n p) (F : Finset (Fin p)) (φ : ℝ) : Prop :=
  Papers.lipics_stacs_2019_50.IsAvgThick Sq.S F φ

theorem isAvgThick_iff (Sq : Square n p) (F : Finset (Fin p)) (φ : ℝ) :
    Sq.IsAvgThick F φ ↔ Papers.lipics_stacs_2019_50.IsAvgThick Sq.S F φ := by
  rfl

theorem IsAvgThick.mono_param {Sq : Square n p} {F : Finset (Fin p)} {φ₁ φ₂ : ℝ}
    (h : Sq.IsAvgThick F φ₂) (hle : φ₁ ≤ φ₂) : Sq.IsAvgThick F φ₁ :=
  Papers.lipics_stacs_2019_50.IsAvgThick.mono_param h hle

theorem isAvgThick_empty (Sq : Square n p) (φ : ℝ) : Sq.IsAvgThick ∅ φ :=
  Papers.lipics_stacs_2019_50.isAvgThick_empty Sq.S φ

theorem isAvgThick_of_nonpos (Sq : Square n p) (F : Finset (Fin p)) {φ : ℝ} (hφ : φ ≤ 0) :
    Sq.IsAvgThick F φ :=
  Papers.lipics_stacs_2019_50.isAvgThick_of_nonpos Sq.S F hφ

/-- Restrict a square to a subset `S' ⊆ Sq.S` on the same live coordinates. -/
def restrictSub (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)} (hS' : S' ⊆ Sq.S) :
    Square n p where
  I := Sq.I
  S := S'
  α := Sq.α
  β := Sq.β
  dead_ne := fun s hs t ht i => Sq.dead_ne s (hS' hs) t (hS' ht) i

theorem restrictSub_I (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)} (hS' : S' ⊆ Sq.S) :
    (Sq.restrictSub hS').I = Sq.I := by
  rfl

theorem restrictSub_card_S (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)}
    (hS' : S' ⊆ Sq.S) : (Sq.restrictSub hS').S.card = S'.card := by
  rfl

theorem restrictSub_nonempty (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)}
    (hS' : S' ⊆ Sq.S) (h : S'.Nonempty) : (Sq.restrictSub hS').S.Nonempty :=
  h

theorem restrictSub_density (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)}
    (hS' : S' ⊆ Sq.S) :
    (Sq.restrictSub hS').density = (S'.card : ℝ) / (2 : ℝ) ^ (n * Sq.I.card) := by
  rfl

theorem restrictSub_isThick (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)}
    (hS' : S' ⊆ Sq.S) {F : Finset (Fin p)} {τ : ℝ}
    (h : Papers.lipics_stacs_2019_50.IsThick S' F τ) :
    (Sq.restrictSub hS').IsThick F τ :=
  h

theorem restrictSub_A_subset (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)}
    (hS' : S' ⊆ Sq.S) : (Sq.restrictSub hS').A ⊆ Sq.A :=
  Finset.image_subset_image hS'

theorem restrictSub_B_subset (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)}
    (hS' : S' ⊆ Sq.S) : (Sq.restrictSub hS').B ⊆ Sq.B :=
  Finset.image_subset_image hS'

theorem mem_restrictSub_A_iff (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)}
    (hS' : S' ⊆ Sq.S) (x : Fin p → BitString n) :
    x ∈ (Sq.restrictSub hS').A ↔ ∃ s ∈ S', joinCompl s (Sq.α s) = x := by
  simp [A, restrictSub]

theorem mem_restrictSub_B_iff (Sq : Square n p) {S' : Finset (↥Sq.I → BitString n)}
    (hS' : S' ⊆ Sq.S) (y : Fin p → BitString n) :
    y ∈ (Sq.restrictSub hS').B ↔ ∃ s ∈ S', joinCompl s (Sq.β s) = y := by
  simp [B, restrictSub]

/-- The full square on all coordinates `I = univ`, `S = univ`, with density `1`. -/
def full (n p : ℕ) : Square n p where
  I := Finset.univ
  S := Finset.univ
  α := fun _ i => absurd (Finset.mem_univ i.1) (Finset.mem_compl.mp i.2)
  β := fun _ i => absurd (Finset.mem_univ i.1) (Finset.mem_compl.mp i.2)
  dead_ne := fun _ _ _ _ i => absurd (Finset.mem_univ i.1) (Finset.mem_compl.mp i.2)

theorem full_I (n p : ℕ) : (full n p).I = Finset.univ := by
  rfl

theorem full_S_nonempty (n p : ℕ) : (full n p).S.Nonempty :=
  Finset.univ_nonempty

theorem isThick_full (n p : ℕ) (F : Finset (Fin p)) {τ : ℝ} (hτ : τ ≤ 1) :
    (full n p).IsThick F τ :=
  isThick_univ hτ

theorem density_full (n p : ℕ) : (full n p).density = 1 := by
  unfold density full
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Fintype.card_fin, ← pow_mul]
  rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

end Square

end Papers.lipics_stacs_2019_50
