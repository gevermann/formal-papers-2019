module

public import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_1911_03401.CosetGeometry

import PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw
import PaperLib.Combinatorics.PlanarIncidence.BeckExt
import PaperLib.Combinatorics.PlanarIncidence.WeightedIncidence
import Mathlib.Tactic.Positivity

/-!
# Grid Point–Line Incidences via Affine Group Energy

Establishes the Rudnev–Shkredov grid point–line incidence bounds over `ℝ` and prime fields `ZMod p`
under standard Lean axioms, corresponding to the affine-group grid incidence theorem of Giorgis
Petridis, Oliver Roche-Newton, Misha Rudnev, and Audie Warren,
*An Energy Bound in the Affine Group* (`main.tex`).
The proof proceeds by a Cauchy–Schwarz reduction from `S × T` to weighted incidences on `S × S`
indexed by the ratio set `A⁻¹ * A` with multiplicities `ratioRepCount`, followed by dyadic
weight-lifting (`Finset.sum_mul_le_of_biexponent_sum_subset_le`) applied to Szemerédi–Trotter over
`ℝ` and to the Stevens–de Zeeuw and Vinh incidence bounds over `ZMod p`.

## Main declarations

- **Left-ratio multiplicity**:
  - `ratioRepCount`, `ratioRepCount_def`, `ratioRepCount_empty`,
    `ratioRepCount_eq_zero_of_notMem`, `sum_ratioRepCount`, `sum_ratioRepCount_sq`.
- **Canonical preimage of non-vertical, non-horizontal line families**:
  - `linePreimage`, `linePreimage_def`, `mem_linePreimage_iff`, `linePreimage_empty`,
    `linePreimage_map_toAffineLine`, `map_toAffineLine_linePreimage`, `card_linePreimage_eq`.
- **Self-grid bounds and Cauchy–Schwarz reduction**:
  - `pointLineIncidences_selfGrid_singleton_le`,
    `pointLineIncidences_selfGrid_le_card_mul_card`,
    `gridIncidences_sq_le_card_mul_weighted_selfGrid`.
- **Grid point–line incidence theorems over `ℝ` and `ZMod p`**:
  - `exists_const_gridIncidences_le_real`, `exists_const_gridIncidences_lines_le_real`,
    `exists_const_gridIncidences_le_zmod`, `exists_const_gridIncidences_lines_le_zmod`.
- **Intended-domain non-vacuity witnesses**:
  - `exists_gridIncidences_witness_real`, `exists_gridIncidences_witness_zmod5`.

## Source correspondence

- `main.tex`, Section 1 (lines 84–98):
  - ,  (lines 87–93):
    `exists_const_gridIncidences_le_real`,
    `exists_const_gridIncidences_lines_le_real`.
  - ,  (lines 87–89, 94–98):
    `exists_const_gridIncidences_le_zmod`,
    `exists_const_gridIncidences_lines_le_zmod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1911_03401

open scoped Affine Pointwise

/-! ### 1. Left-Ratio Representation Multiplicity -/

section RatioRepCount

open Finset

variable {G : Type*} [Group G]

/-- The left-ratio representation multiplicity
`r_{A⁻¹ A}(f) = |{(g, h) ∈ A × A : g⁻¹ * h = f}|` of `f : G` in a finite subset `A ⊆ G`. -/
noncomputable def ratioRepCount (A : Finset G) (f : G) : ℕ := by
  classical exact ((A ×ˢ A).filter fun gh ↦ gh.1⁻¹ * gh.2 = f).card

/-- Filter-cardinality formula for `ratioRepCount` under `[DecidableEq G]`. -/
theorem ratioRepCount_def [DecidableEq G] (A : Finset G) (f : G) :
    ratioRepCount A f = ((A ×ˢ A).filter fun gh ↦ gh.1⁻¹ * gh.2 = f).card := by
  unfold ratioRepCount; congr 1; ext gh; simp

@[simp, grind =]
theorem ratioRepCount_empty (f : G) : ratioRepCount (∅ : Finset G) f = 0 := by
  classical simp [ratioRepCount_def]

/-- Elements outside the ratio set `A⁻¹ * A` have zero left-ratio multiplicity. -/
theorem ratioRepCount_eq_zero_of_notMem [DecidableEq G] {A : Finset G} {f : G}
    (hf : f ∉ A⁻¹ * A) : ratioRepCount A f = 0 := by
  rw [ratioRepCount_def, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨g, h⟩ hgh heq
  rw [mem_product] at hgh
  exact hf (heq ▸ mul_mem_mul (mem_inv'.mpr (by simpa using hgh.1)) hgh.2)

/-- Summing `ratioRepCount A f` over `f ∈ A⁻¹ * A` recovers `|A|²`. -/
theorem sum_ratioRepCount [DecidableEq G] (A : Finset G) :
    ∑ f ∈ A⁻¹ * A, ratioRepCount A f = A.card ^ 2 := by
  have hmap : Set.MapsTo (fun gh : G × G ↦ gh.1⁻¹ * gh.2)
      ((A ×ˢ A : Finset (G × G)) : Set (G × G)) ((A⁻¹ * A : Finset G) : Set G) := by
    rintro ⟨g, h⟩ hgh
    rw [mem_coe, mem_product] at hgh
    rw [mem_coe]
    exact mul_mem_mul (mem_inv'.mpr (by simpa using hgh.1)) hgh.2
  have hfib := card_eq_sum_card_fiberwise (f := fun gh : G × G ↦ gh.1⁻¹ * gh.2) hmap
  rw [card_product, ← sq] at hfib
  rw [hfib]
  exact sum_congr rfl fun f _ ↦ ratioRepCount_def A f

/-- Summing `(ratioRepCount A f) ^ 2` over `f ∈ A⁻¹ * A` equals `affineEnergy A`. -/
theorem sum_ratioRepCount_sq [DecidableEq G] (A : Finset G) :
    ∑ f ∈ A⁻¹ * A, ratioRepCount A f ^ 2 = affineEnergy A := by
  rw [affineEnergy_eq_card_affineQuadruples]
  have hdisj : ((A⁻¹ * A : Finset G) : Set G).PairwiseDisjoint
      (fun f ↦ ((A ×ˢ A).filter fun gh ↦ gh.1⁻¹ * gh.2 = f) ×ˢ
        ((A ×ˢ A).filter fun uv ↦ uv.1⁻¹ * uv.2 = f)) := by
    intro f₁ _ f₂ _ hne
    rw [Function.onFun, disjoint_left]
    rintro ⟨gh, uv⟩ h₁ h₂
    simp only [mem_product, mem_filter] at h₁ h₂
    exact hne (h₁.1.2.symm.trans h₂.1.2)
  have hunion : (A⁻¹ * A).disjiUnion
      (fun f ↦ ((A ×ˢ A).filter fun gh ↦ gh.1⁻¹ * gh.2 = f) ×ˢ
        ((A ×ˢ A).filter fun uv ↦ uv.1⁻¹ * uv.2 = f)) hdisj =
      affineQuadruples A := by
    ext ⟨⟨g, h⟩, ⟨u, v⟩⟩
    simp only [mem_disjiUnion, mem_product, mem_filter, mem_affineQuadruples_iff]
    constructor
    · rintro ⟨f, _, ⟨⟨hg, hh⟩, hf₁⟩, ⟨hu, hv⟩, hf₂⟩
      exact ⟨hg, hh, hu, hv, hf₁.trans hf₂.symm⟩
    · rintro ⟨hg, hh, hu, hv, heq⟩
      exact ⟨g⁻¹ * h, mul_mem_mul (mem_inv'.mpr (by simpa using hg)) hh,
        ⟨⟨hg, hh⟩, rfl⟩, ⟨hu, hv⟩, heq.symm⟩
  calc ∑ f ∈ A⁻¹ * A, ratioRepCount A f ^ 2
      = ∑ f ∈ A⁻¹ * A, (((A ×ˢ A).filter fun gh ↦ gh.1⁻¹ * gh.2 = f) ×ˢ
          ((A ×ˢ A).filter fun uv ↦ uv.1⁻¹ * uv.2 = f)).card :=
        sum_congr rfl fun f _ ↦ by rw [ratioRepCount_def, card_product, sq]
    _ = ((A⁻¹ * A).disjiUnion _ hdisj).card := (card_disjiUnion ..).symm
    _ = (affineQuadruples A).card := by rw [hunion]

end RatioRepCount

/-! ### 2. Canonical Preimage of Non-Vertical, Non-Horizontal Line Families -/

section LinePreimage

variable {F : Type*} [Field F]

/-- Canonical preimage of a finite family `L` of planar affine subspaces under `toAffineLine`,
recovering the underlying finite subset of `F ≃ᵃ[F] F`. -/
noncomputable def linePreimage (L : Finset (AffineSubspace F (F × F))) : Finset (F ≃ᵃ[F] F) :=
  L.preimage toAffineLine toAffineLine.injective.injOn

/-- Definitional expansion of `linePreimage` via `Finset.preimage`. -/
theorem linePreimage_def (L : Finset (AffineSubspace F (F × F))) :
    linePreimage L = L.preimage toAffineLine toAffineLine.injective.injOn := by rfl

@[simp, grind =]
theorem mem_linePreimage_iff {L : Finset (AffineSubspace F (F × F))} {g : F ≃ᵃ[F] F} :
    g ∈ linePreimage L ↔ toAffineLine g ∈ L := by
  rw [linePreimage_def]
  exact Finset.mem_preimage

@[simp, grind =]
theorem linePreimage_empty :
    linePreimage (∅ : Finset (AffineSubspace F (F × F))) = ∅ := by
  ext g; simp

@[simp, grind =]
theorem linePreimage_map_toAffineLine (A : Finset (F ≃ᵃ[F] F)) :
    linePreimage (A.map toAffineLine) = A := by
  ext g; simp

/-- Mapping `linePreimage L` back via `toAffineLine` recovers `L` whenever every element of `L`
is a `1`-dimensional non-vertical, non-horizontal affine line. -/
theorem map_toAffineLine_linePreimage {L : Finset (AffineSubspace F (F × F))}
    (hL : ∀ ℓ ∈ L, Module.finrank F ℓ.direction = 1 ∧
      ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) :
    (linePreimage L).map toAffineLine = L := by
  ext ℓ
  simp only [Finset.mem_map, mem_linePreimage_iff]
  refine ⟨fun ⟨g, hg, heq⟩ ↦ heq ▸ hg, fun hℓ ↦ ?_⟩
  obtain ⟨g, rfl⟩ :=
    finrank_direction_eq_one_and_not_isVerticalLine_and_not_isHorizontalLine_iff.mp (hL ℓ hℓ)
  exact ⟨g, hℓ, rfl⟩

/-- The cardinality of `linePreimage L` equals `L.card` for any finite family of non-vertical,
non-horizontal planar affine lines. -/
theorem card_linePreimage_eq {L : Finset (AffineSubspace F (F × F))}
    (hL : ∀ ℓ ∈ L, Module.finrank F ℓ.direction = 1 ∧
      ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) :
    (linePreimage L).card = L.card := by
  rw [← Finset.card_map toAffineLine, map_toAffineLine_linePreimage hL]

end LinePreimage

/-! ### 3. Self-Grid Incidence Bounds and Cauchy–Schwarz Reduction -/

section ArbitraryField

open AffineEquiv

variable {F : Type*} [Field F]

/-- Any line `toAffineLine f` meets a square grid `S × S` in at most `|S|` points, since each
first coordinate `s ∈ S` determines `f s` uniquely. -/
theorem pointLineIncidences_selfGrid_singleton_le (S : Finset F) (f : F ≃ᵃ[F] F) :
    AffineSubspace.pointLineIncidences (S ×ˢ S) {toAffineLine f} ≤ S.card := by
  classical
  rw [AffineSubspace.pointLineIncidences_singleton_right]
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · have hp' : p.2 = f p.1 := (mem_toAffineLine_iff f p).mp (Finset.mem_filter.mp hp).2
    have hq' : q.2 = f q.1 := (mem_toAffineLine_iff f q).mp (Finset.mem_filter.mp hq).2
    exact Prod.ext heq (hp'.trans (heq ▸ hq'.symm))

/-- Trivial self-grid incidence upper bound `I(S × S, L) ≤ |S| |L|` for affine-group lines. -/
theorem pointLineIncidences_selfGrid_le_card_mul_card (S : Finset F) (L : Finset (F ≃ᵃ[F] F)) :
    AffineSubspace.pointLineIncidences (S ×ˢ S) (L.map toAffineLine) ≤ S.card * L.card := by
  classical
  rw [AffineSubspace.pointLineIncidences_eq_sum_lines, Finset.sum_map]
  calc ∑ f ∈ L, ((S ×ˢ S).filter fun p ↦ p ∈ toAffineLine f).card
      ≤ ∑ _f ∈ L, S.card := Finset.sum_le_sum fun f _ ↦ by
        simpa [AffineSubspace.pointLineIncidences_singleton_right] using
          pointLineIncidences_selfGrid_singleton_le S f
    _ = S.card * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Cauchy–Schwarz reduction for grid incidences**: over any field `F` with decidable equality,
for finite sets `S, T ⊆ F` and `A ⊆ F ≃ᵃ[F] F`,
$$I(S \times T, A)^2 \le |T| \sum_{f \in A^{-1} A} I(S \times S, \{f\})\, r_{A^{-1} A}(f).$$ -/
theorem gridIncidences_sq_le_card_mul_weighted_selfGrid [DecidableEq F]
    (S T : Finset F) (A : Finset (F ≃ᵃ[F] F)) :
    (AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) : ℝ) ^ 2 ≤
      (T.card : ℝ) * ∑ f ∈ A⁻¹ * A,
        (AffineSubspace.pointLineIncidences (S ×ˢ S) {toAffineLine f} : ℝ) *
          (ratioRepCount A f : ℝ) := by
  classical
  let c : F → ℕ := fun t ↦ ((A ×ˢ S).filter fun gs ↦ gs.1 gs.2 = t).card
  have hI_eq : AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) =
      ∑ t ∈ T, c t := by
    rw [AffineSubspace.pointLineIncidences_def]
    have hbij :
        (((S ×ˢ T) ×ˢ A.map toAffineLine).filter fun pl ↦ pl.1 ∈ pl.2).card =
          (((S ×ˢ T) ×ˢ A).filter fun pg ↦ pg.2 pg.1.1 = pg.1.2).card := by
      refine (Finset.card_bij (fun pg _ ↦ (pg.1, toAffineLine pg.2)) ?_ ?_ ?_).symm
      · rintro ⟨⟨s, t⟩, g⟩ hpg
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
          mem_toAffineLine_iff] at hpg ⊢
        exact ⟨⟨hpg.1.1, ⟨g, hpg.1.2, rfl⟩⟩, hpg.2.symm⟩
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
        exact Prod.ext (Prod.mk.inj heq).1 (toAffineLine.injective (Prod.mk.inj heq).2)
      · rintro ⟨⟨s, t⟩, ℓ⟩ hpl
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hpl
        obtain ⟨⟨hst, g, hg, rfl⟩, hmem⟩ := hpl
        exact ⟨((s, t), g), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr hst, hg⟩,
            ((mem_toAffineLine_iff g (s, t)).mp hmem).symm⟩, rfl⟩
    rw [hbij, Finset.card_filter, Finset.sum_product, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    dsimp only [c]
    rw [Finset.card_filter, Finset.sum_product]
  have hcs :
      (AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) : ℝ) ^ 2 ≤
        (T.card : ℝ) * ∑ t ∈ T, (c t : ℝ) ^ 2 := by
    rw [hI_eq, Nat.cast_sum]
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) (fun t ↦ (c t : ℝ))
  have hsum_sq_nat :
      ∑ t ∈ T, c t ^ 2 ≤
        ∑ f ∈ A⁻¹ * A,
          AffineSubspace.pointLineIncidences (S ×ˢ S) {toAffineLine f} *
            ratioRepCount A f := by
    have hdisjT : (T : Set F).PairwiseDisjoint
        (fun t ↦ ((A ×ˢ S).filter fun gs ↦ gs.1 gs.2 = t) ×ˢ
          ((A ×ˢ S).filter fun hs ↦ hs.1 hs.2 = t)) := by
      intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨gs, hs⟩ h₁ h₂
      simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
      exact hne (h₁.1.2.symm.trans h₂.1.2)
    have hT_le : ∑ t ∈ T, c t ^ 2 ≤
        (((A ×ˢ S) ×ˢ (A ×ˢ S)).filter fun q ↦ q.1.1 q.1.2 = q.2.1 q.2.2).card := by
      have hcardT : ∑ t ∈ T, c t ^ 2 =
          (T.disjiUnion (fun t ↦ ((A ×ˢ S).filter fun gs ↦ gs.1 gs.2 = t) ×ˢ
            ((A ×ˢ S).filter fun hs ↦ hs.1 hs.2 = t)) hdisjT).card := by
        rw [Finset.card_disjiUnion]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.card_product, sq]
      rw [hcardT]
      refine Finset.card_le_card fun q hq ↦ ?_
      simp only [Finset.mem_disjiUnion, Finset.mem_product, Finset.mem_filter] at hq ⊢
      obtain ⟨t, _, ⟨h1, ht1⟩, ⟨h2, ht2⟩⟩ := hq
      exact ⟨⟨h1, h2⟩, ht1.trans ht2.symm⟩
    have hdisjF : ((A⁻¹ * A : Finset (F ≃ᵃ[F] F)) : Set (F ≃ᵃ[F] F)).PairwiseDisjoint
        (fun f ↦ ((S ×ˢ S).filter fun p ↦ p ∈ toAffineLine f) ×ˢ
          ((A ×ˢ A).filter fun gh ↦ gh.1⁻¹ * gh.2 = f)) := by
      intro f₁ _ f₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨p, gh⟩ h₁ h₂
      simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.2.symm.trans h₂.2.2)
    have hF_eq :
        (((A ×ˢ S) ×ˢ (A ×ˢ S)).filter fun q ↦ q.1.1 q.1.2 = q.2.1 q.2.2).card =
          ∑ f ∈ A⁻¹ * A,
            AffineSubspace.pointLineIncidences (S ×ˢ S) {toAffineLine f} *
              ratioRepCount A f := by
      have hcardF :
          ∑ f ∈ A⁻¹ * A,
            AffineSubspace.pointLineIncidences (S ×ˢ S) {toAffineLine f} *
              ratioRepCount A f =
          ((A⁻¹ * A).disjiUnion
            (fun f ↦ ((S ×ˢ S).filter fun p ↦ p ∈ toAffineLine f) ×ˢ
              ((A ×ˢ A).filter fun gh ↦ gh.1⁻¹ * gh.2 = f)) hdisjF).card := by
        rw [Finset.card_disjiUnion]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.card_product, AffineSubspace.pointLineIncidences_singleton_right,
          ratioRepCount_def]
      rw [hcardF]
      refine Finset.card_bij (fun q _ ↦ ((q.2.2, q.1.2), (q.1.1, q.2.1))) ?_ ?_ ?_
      · rintro ⟨⟨g, s₁⟩, ⟨h, s₂⟩⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_disjiUnion,
          mem_toAffineLine_iff] at hq ⊢
        refine ⟨g⁻¹ * h, Finset.mul_mem_mul (Finset.mem_inv'.mpr (by simpa using hq.1.1.1))
          hq.1.2.1, ⟨⟨hq.1.2.2, hq.1.1.2⟩, ?_⟩, ⟨hq.1.1.1, hq.1.2.1⟩, rfl⟩
        change s₁ = g⁻¹ (h s₂)
        rw [← hq.2, inv_def, symm_apply_apply]
      · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
      · rintro ⟨⟨s₂, s₁⟩, ⟨g, h⟩⟩ hz
        simp only [Finset.mem_disjiUnion, Finset.mem_product, Finset.mem_filter,
          mem_toAffineLine_iff] at hz
        obtain ⟨f, _, ⟨⟨hs₂, hs₁⟩, hmem⟩, ⟨hg, hh⟩, rfl⟩ := hz
        refine ⟨((g, s₁), (h, s₂)), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨⟨hg, hs₁⟩, ⟨hh, hs₂⟩⟩, ?_⟩
        change s₁ = g⁻¹ (h s₂) at hmem
        rw [hmem, inv_def, apply_symm_apply]
    exact hT_le.trans_eq hF_eq
  have hsum_sq :
      ∑ t ∈ T, (c t : ℝ) ^ 2 ≤
        ∑ f ∈ A⁻¹ * A,
          (AffineSubspace.pointLineIncidences (S ×ˢ S) {toAffineLine f} : ℝ) *
            (ratioRepCount A f : ℝ) := by
    exact_mod_cast hsum_sq_nat
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg T.card))

private lemma sum_pointLineIncidences_selfGrid_singleton (S : Finset F)
    (H : Finset (F ≃ᵃ[F] F)) :
    ∑ g ∈ H, (AffineSubspace.pointLineIncidences (S ×ˢ S) {toAffineLine g} : ℝ) =
      (AffineSubspace.pointLineIncidences (S ×ˢ S) (H.map toAffineLine) : ℝ) := by
  classical
  rw [← Nat.cast_sum, AffineSubspace.pointLineIncidences_eq_sum_lines, Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦ AffineSubspace.pointLineIncidences_singleton_right _ _

end ArbitraryField

/-! ### 4. Real Grid Incidence Bound via Szemerédi–Trotter and Dyadic Weight-Lifting -/

section RealCase

private lemma sq_rpow_eq {x r : ℝ} (hx : 0 ≤ x) : (x ^ r) ^ (2 : ℕ) = x ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; ring

private lemma rpow_sq_eq {x r : ℝ} (hx : 0 ≤ x) : (x ^ (2 : ℕ)) ^ r = x ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat]

private lemma mul_rpow_eq {x a : ℝ} (hx : 0 < x) : x * x ^ a = x ^ (1 + a) := by
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma rpow_mul_eq {x a : ℝ} (hx : 0 < x) : x ^ a * x = x ^ (a + 1) := by
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma le_sqrt_mul_add_of_sq_le {I C_sq X Y : ℝ} (hC : 0 ≤ C_sq) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hsq : I ^ 2 ≤ C_sq * (X ^ 2 + Y ^ 2)) :
    I ≤ Real.sqrt C_sq * (X + Y) := by
  have hle : I ^ 2 ≤ (Real.sqrt C_sq * (X + Y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
    exact hsq.trans (mul_le_mul_of_nonneg_left (by nlinarith : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2) hC)
  exact le_of_sq_le_sq hle (by positivity)

private noncomputable def prodRealEquivEuclidean :
    (ℝ × ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toAffineEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }

private lemma pointLineIncidences_le_szemerediTrotter_prod
    (P : Finset (ℝ × ℝ)) (L : Finset (AffineSubspace ℝ (ℝ × ℝ)))
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    (AffineSubspace.pointLineIncidences P L : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (P.card : ℝ) + (L.card : ℝ) := by
  let e := prodRealEquivEuclidean
  let P' := P.map e.toEmbedding
  let L' := L.map (AffineSubspace.mapEquiv e).toEmbedding
  have hL' : ∀ ℓ' ∈ L', Module.finrank ℝ ℓ'.direction = 1 := by
    intro ℓ' hℓ'
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_map.mp hℓ'
    rw [Equiv.coe_toEmbedding, AffineSubspace.finrank_direction_mapEquiv]
    exact hL ℓ hℓ
  have hst := AffineSubspace.pointLineIncidences_le_szemerediTrotter P' L' hL'
  rw [AffineSubspace.pointLineIncidences_map, Finset.card_map, Finset.card_map] at hst
  exact hst

private lemma pointLineIncidences_selfGrid_le_real (S : Finset ℝ) (L : Finset (ℝ ≃ᵃ[ℝ] ℝ)) :
    (AffineSubspace.pointLineIncidences (S ×ˢ S) (L.map toAffineLine) : ℝ) ≤
      8 * (S.card : ℝ) ^ (4 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) + (L.card : ℝ) := by
  set s : ℝ := (S.card : ℝ)
  set m : ℝ := (L.card : ℝ)
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp only [Finset.empty_product, AffineSubspace.pointLineIncidences_empty_left,
      Nat.cast_zero]; positivity
  rcases L.eq_empty_or_nonempty with rfl | hL_ne
  · simp only [Finset.map_empty, AffineSubspace.pointLineIncidences_empty_right,
      Nat.cast_zero]; positivity
  have hs : 0 < s := Nat.cast_pos.mpr hS_ne.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr hL_ne.card_pos
  rcases le_total m s with hms | hsm
  · have htriv : (AffineSubspace.pointLineIncidences (S ×ˢ S) (L.map toAffineLine) : ℝ) ≤
        s * m := by
      dsimp only [s, m]
      exact_mod_cast pointLineIncidences_selfGrid_le_card_mul_card S L
    have hpow : m ^ (1 / 3 : ℝ) ≤ s ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hm0 hms (by norm_num)
    have hsm_le : s * m ≤ s ^ (4 / 3 : ℝ) * m ^ (2 / 3 : ℝ) := by
      calc s * m = s * m ^ (1 / 3 : ℝ) * m ^ (2 / 3 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hm]; norm_num
        _ ≤ s * s ^ (1 / 3 : ℝ) * m ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hs0) (by positivity)
        _ = s ^ (4 / 3 : ℝ) * m ^ (2 / 3 : ℝ) := by
            rw [mul_rpow_eq hs]; norm_num
    nlinarith [show 0 ≤ s ^ (4 / 3 : ℝ) * m ^ (2 / 3 : ℝ) by positivity]
  · have hst := pointLineIncidences_le_szemerediTrotter_prod (S ×ˢ S) (L.map toAffineLine)
      fun ℓ hℓ ↦ by
        obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hℓ
        exact finrank_direction_toAffineLine g
    rw [Finset.card_product, ← sq, Finset.card_map, Nat.cast_pow] at hst
    have hs43 : (s ^ (2 : ℕ)) ^ (2 / 3 : ℝ) = s ^ (4 / 3 : ℝ) := by
      rw [rpow_sq_eq hs0]; norm_num
    rw [hs43] at hst
    have hs2 : s ^ 2 ≤ s ^ (4 / 3 : ℝ) * m ^ (2 / 3 : ℝ) := by
      calc s ^ 2 = s ^ (4 / 3 : ℝ) * s ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hs, show (4 / 3 : ℝ) + 2 / 3 = (2 : ℕ) by norm_num,
              Real.rpow_natCast]
        _ ≤ s ^ (4 / 3 : ℝ) * m ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0 hsm (by norm_num)) (by positivity)
    linarith

/-- **Rudnev–Shkredov grid point–line incidence theorem over `ℝ`** (under standard Lean axioms,
affine-group form): there exists an absolute constant `C > 0` such that for all finite sets
`S, T ⊆ ℝ` and `A ⊆ ℝ ≃ᵃ[ℝ] ℝ`,
$$I(S \times T, A) \le C \bigl(|T|^{1/2} |S|^{2/3} E(A)^{1/6} |A|^{1/3} + |T|^{1/2} |A|\bigr).$$ -/
theorem exists_const_gridIncidences_le_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S T : Finset ℝ) (A : Finset (ℝ ≃ᵃ[ℝ] ℝ)),
        (AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) : ℝ) ≤
          C * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
              (affineEnergy A : ℝ) ^ (1 / 6 : ℝ) * (A.card : ℝ) ^ (1 / 3 : ℝ) +
            (T.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ)) := by
  classical
  have hβ : (2 / 3 : ℝ) ∈ Set.Ioo ((1 : ℝ) / 2) 1 := ⟨by norm_num, by norm_num⟩
  let C_sq : ℝ := max (8 * Finset.dyadicWeightConst (2 / 3 : ℝ)) 2
  have hC_sq_pos : 0 < C_sq := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq_pos, fun S T A ↦ ?_⟩
  have hdyadic := Finset.sum_mul_le_of_biexponent_sum_subset_le (A⁻¹ * A)
    (fun g ↦ (AffineSubspace.pointLineIncidences (S ×ˢ S) {toAffineLine g} : ℝ))
    (ratioRepCount A) (β₁ := 2 / 3) (β₂ := 2 / 3)
    (Φ₁ := 8 * (S.card : ℝ) ^ (4 / 3 : ℝ)) (Φ₂ := 0) (B := 0) (A := 1)
    (fun _ _ ↦ Nat.cast_nonneg _) hβ hβ (by positivity) le_rfl le_rfl zero_le_one
    fun H' _ _ ↦ by
      rw [sum_pointLineIncidences_selfGrid_singleton]
      have hb := pointLineIncidences_selfGrid_le_real S H'
      linarith
  have hW₁ : ∑ g ∈ A⁻¹ * A, (ratioRepCount A g : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_ratioRepCount A
  have hW₂ : ∑ g ∈ A⁻¹ * A, (ratioRepCount A g : ℝ) ^ 2 = (affineEnergy A : ℝ) := by
    exact_mod_cast sum_ratioRepCount_sq A
  rw [hW₁, hW₂] at hdyadic
  have hA23 : ((A.card : ℝ) ^ (2 : ℕ)) ^ (2 * (2 / 3 : ℝ) - 1) = (A.card : ℝ) ^ (2 / 3 : ℝ) := by
    rw [rpow_sq_eq (Nat.cast_nonneg _)]; norm_num
  rw [hA23, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hdyadic
  have hcs := gridIncidences_sq_le_card_mul_weighted_selfGrid S T A
  set X : ℝ := (T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
    (affineEnergy A : ℝ) ^ (1 / 6 : ℝ) * (A.card : ℝ) ^ (1 / 3 : ℝ)
  set Y : ℝ := (T.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ)
  have hXsq : X ^ 2 = (T.card : ℝ) * (S.card : ℝ) ^ (4 / 3 : ℝ) *
      (affineEnergy A : ℝ) ^ (1 / 3 : ℝ) * (A.card : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [X]
    rw [mul_pow, mul_pow, mul_pow, sq_rpow_eq (Nat.cast_nonneg _), sq_rpow_eq (Nat.cast_nonneg _),
      sq_rpow_eq (Nat.cast_nonneg _), sq_rpow_eq (Nat.cast_nonneg _)]
    norm_num
  have hYsq : Y ^ 2 = (T.card : ℝ) * (A.card : ℝ) ^ 2 := by
    dsimp only [Y]
    rw [mul_pow, sq_rpow_eq (Nat.cast_nonneg _)]
    norm_num
  have hcomb :
      (AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) : ℝ) ^ 2 ≤
        C_sq * (X ^ 2 + Y ^ 2) := by
    have hmul := hcs.trans (mul_le_mul_of_nonneg_left hdyadic (Nat.cast_nonneg T.card))
    have hc1 : 8 * Finset.dyadicWeightConst (2 / 3 : ℝ) ≤ C_sq := le_max_left _ _
    have hc2 : (2 : ℝ) ≤ C_sq := le_max_right _ _
    have hnn1 : 0 ≤ (T.card : ℝ) * (S.card : ℝ) ^ (4 / 3 : ℝ) *
        (affineEnergy A : ℝ) ^ (1 / 3 : ℝ) * (A.card : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hnn2 : 0 ≤ (T.card : ℝ) * (A.card : ℝ) ^ 2 := by positivity
    rw [hXsq, hYsq]
    nlinarith
  exact le_sqrt_mul_add_of_sq_le hC_sq_pos.le (by positivity) (by positivity) hcomb

end RealCase

/-! ### 5. Prime-Field Grid Incidence Bound via Stevens–de Zeeuw, Vinh, and Dyadic Lifting -/

section ZModCase

private def toFiniteFieldLine {F : Type*} [Field F] :
    (F ≃ᵃ[F] F) ↪ FiniteFieldIncidence.AffineLine F where
  toFun g := FiniteFieldIncidence.AffineLine.nonVertical (slope g : F) (intercept g)
  inj' _ _ h := by
    have h' := FiniteFieldIncidence.AffineLine.nonVertical.inj h
    exact ext_slope_intercept (Units.ext h'.1) h'.2

private lemma pointLineIncidences_eq_finiteField {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (P : Finset (F × F)) (L : Finset (F ≃ᵃ[F] F)) :
    AffineSubspace.pointLineIncidences P (L.map toAffineLine) =
      FiniteFieldIncidence.pointLineIncidences P (L.map toFiniteFieldLine) := by
  classical
  rw [AffineSubspace.pointLineIncidences_eq_sum_lines, FiniteFieldIncidence.pointLineIncidences_def,
    Finset.sum_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun g _ ↦ congrArg Finset.card ?_
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, mem_toAffineLine_iff,
    apply_eq_slope_mul_add_intercept, FiniteFieldIncidence.mem_lineFinset_iff]
  rfl

private lemma exists_const_pointLineIncidences_selfGrid_le_zmod :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p))
        (L : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)),
        (AffineSubspace.pointLineIncidences (S ×ˢ S) (L.map toAffineLine) : ℝ) ≤
          C₂ * ((S.card : ℝ) ^ (5 / 4 : ℝ) * (L.card : ℝ) ^ (3 / 4 : ℝ) +
            (L.card : ℝ) * max 1 ((S.card : ℝ) ^ 2 / (p : ℝ))) := by
  obtain ⟨C₁, hC₁pos, hSdZ⟩ :=
    FiniteFieldIncidence.exists_const_pointLineIncidences_product_le_zmod_symm (C₀ := 1) zero_le_one
  let C₂ : ℝ := max (2 * C₁) 1
  have hC₂pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₂, hC₂pos, fun p _ S L ↦ ?_⟩
  set s : ℝ := (S.card : ℝ)
  set m : ℝ := (L.card : ℝ)
  set M : ℝ := max 1 (s ^ 2 / (p : ℝ))
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h1leM : (1 : ℝ) ≤ M := le_max_left _ _
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp only [Finset.empty_product, AffineSubspace.pointLineIncidences_empty_left,
      Nat.cast_zero]; positivity
  rcases L.eq_empty_or_nonempty with rfl | hL_ne
  · simp only [Finset.map_empty, AffineSubspace.pointLineIncidences_empty_right,
      Nat.cast_zero]; positivity
  have hs : 0 < s := Nat.cast_pos.mpr hS_ne.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr hL_ne.card_pos
  have h1leC₂ : (1 : ℝ) ≤ C₂ := le_max_right _ _
  have h2C₁leC₂ : 2 * C₁ ≤ C₂ := le_max_left _ _
  have hmain_nn : 0 ≤ s ^ (5 / 4 : ℝ) * m ^ (3 / 4 : ℝ) := by positivity
  have hlin_nn : 0 ≤ m * M := by positivity
  by_cases hsm_p : s * m ≤ (p : ℝ) ^ 2
  · rcases le_total m s with hms | hsm
    · have htriv : (AffineSubspace.pointLineIncidences (S ×ˢ S) (L.map toAffineLine) : ℝ) ≤
          s * m := by
        dsimp only [s, m]
        exact_mod_cast pointLineIncidences_selfGrid_le_card_mul_card S L
      have hpow : m ^ (1 / 4 : ℝ) ≤ s ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hm0 hms (by norm_num)
      have hsm_le : s * m ≤ s ^ (5 / 4 : ℝ) * m ^ (3 / 4 : ℝ) := by
        calc s * m = s * m ^ (1 / 4 : ℝ) * m ^ (3 / 4 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hm]; norm_num
          _ ≤ s * s ^ (1 / 4 : ℝ) * m ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hs0) (by positivity)
          _ = s ^ (5 / 4 : ℝ) * m ^ (3 / 4 : ℝ) := by
              rw [mul_rpow_eq hs]; norm_num
      nlinarith
    · rw [pointLineIncidences_eq_finiteField]
      have hbound := hSdZ p S S (L.map toFiniteFieldLine) (by
        rw [Finset.card_map, min_self, one_mul]; exact hsm_p)
      rw [Finset.card_map, mul_comm ((S.card : ℝ) ^ (1 / 2 : ℝ)), min_self] at hbound
      have hs54 : s ^ (3 / 4 : ℝ) * s ^ (1 / 2 : ℝ) = s ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add hs]; norm_num
      rw [hs54] at hbound
      have hs2 : s * s ≤ s ^ (5 / 4 : ℝ) * m ^ (3 / 4 : ℝ) := by
        calc s * s = s ^ (5 / 4 : ℝ) * s ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hs, show (5 / 4 : ℝ) + 3 / 4 = (2 : ℕ) by norm_num,
                Real.rpow_natCast, sq]
          _ ≤ s ^ (5 / 4 : ℝ) * m ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0 hsm (by norm_num)) (by positivity)
      have hm_le : m ≤ m * M := (mul_one m).symm.trans_le (mul_le_mul_of_nonneg_left h1leM hm0)
      nlinarith
  · push Not at hsm_p
    rw [pointLineIncidences_eq_finiteField]
    have hvinh := FiniteFieldIncidence.pointLineIncidences_zmod_le_vinh
      (S ×ˢ S) (L.map toFiniteFieldLine)
    rw [Finset.card_product, Finset.card_map, Nat.cast_mul] at hvinh
    have hterm1 : s * s * m / (p : ℝ) ≤ m * M := by
      rw [show s * s * m / (p : ℝ) = m * (s ^ 2 / (p : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 _) hm0
    have hterm2 : ((p : ℝ) * (s * s) * m) ^ (1 / 2 : ℝ) ≤ s ^ (5 / 4 : ℝ) * m ^ (3 / 4 : ℝ) := by
      have hp_le : (p : ℝ) ≤ (s * m) ^ (1 / 2 : ℝ) := by
        have hsq : (p : ℝ) ^ 2 ≤ ((s * m) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [sq_rpow_eq (by positivity)]; norm_num; exact hsm_p.le
        exact le_of_sq_le_sq hsq (by positivity)
      have hsq : (((p : ℝ) * (s * s) * m) ^ (1 / 2 : ℝ)) ^ 2 ≤
          (s ^ (5 / 4 : ℝ) * m ^ (3 / 4 : ℝ)) ^ 2 := by
        rw [sq_rpow_eq (by positivity), mul_pow, sq_rpow_eq hs0, sq_rpow_eq hm0]
        norm_num
        calc (p : ℝ) * (s * s) * m ≤ (s * m) ^ (1 / 2 : ℝ) * (s * s) * m := by
              have := mul_le_mul_of_nonneg_right hp_le (by positivity : 0 ≤ s * s * m)
              linarith
          _ = (s ^ (1 / 2 : ℝ) * s * s) * (m ^ (1 / 2 : ℝ) * m) := by
              rw [Real.mul_rpow hs0 hm0]; ring
          _ = s ^ (5 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := by
              have h1 : s ^ (1 / 2 : ℝ) * s * s = s ^ (5 / 2 : ℝ) := by
                rw [mul_assoc, ← sq, ← Real.rpow_natCast s 2, ← Real.rpow_add hs]; norm_num
              have h2 : m ^ (1 / 2 : ℝ) * m = m ^ (3 / 2 : ℝ) := by
                rw [rpow_mul_eq hm]; norm_num
              rw [h1, h2]
      exact le_of_sq_le_sq hsq hmain_nn
    nlinarith

/-- **Rudnev–Shkredov grid point–line incidence theorem over `ZMod p`** (under standard Lean
axioms, affine-group form): there exists an absolute constant `C > 0` such that for every prime
`p`, finite subsets `S, T ⊆ ZMod p`, and `A ⊆ ZMod p ≃ᵃ[ZMod p] ZMod p`,
$$I(S \times T, A) \le C \Bigl(|T|^{1/2} |S|^{5/8} E(A)^{1/8} |A|^{1/2}
  + |T|^{1/2} |A| \sqrt{\max\{1, |S|^2 / p\}}\Bigr).$$ -/
theorem exists_const_gridIncidences_le_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (S T : Finset (ZMod p))
        (A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)),
        (AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) : ℝ) ≤
          C * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (5 / 8 : ℝ) *
              (affineEnergy A : ℝ) ^ (1 / 8 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) +
            (T.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) *
              Real.sqrt (max 1 ((S.card : ℝ) ^ 2 / (p : ℝ)))) := by
  obtain ⟨C₂, hC₂pos, hgrid⟩ := exists_const_pointLineIncidences_selfGrid_le_zmod
  have hβ : (3 / 4 : ℝ) ∈ Set.Ioo ((1 : ℝ) / 2) 1 := ⟨by norm_num, by norm_num⟩
  let C_sq : ℝ := max (Finset.dyadicWeightConst (3 / 4 : ℝ) * C₂) (2 * C₂)
  have hC_sq_pos : 0 < C_sq := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq_pos, fun p _ S T A ↦ ?_⟩
  set M : ℝ := max 1 ((S.card : ℝ) ^ 2 / (p : ℝ))
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hdyadic := Finset.sum_mul_le_of_biexponent_sum_subset_le (A⁻¹ * A)
    (fun g ↦ (AffineSubspace.pointLineIncidences (S ×ˢ S) {toAffineLine g} : ℝ))
    (ratioRepCount A) (β₁ := 3 / 4) (β₂ := 3 / 4)
    (Φ₁ := C₂ * (S.card : ℝ) ^ (5 / 4 : ℝ)) (Φ₂ := 0) (B := 0) (A := C₂ * M)
    (fun _ _ ↦ Nat.cast_nonneg _) hβ hβ (by positivity) le_rfl le_rfl (by positivity)
    fun H' _ _ ↦ by
      rw [sum_pointLineIncidences_selfGrid_singleton]
      have hb := hgrid p S H'
      dsimp only [M] at hb ⊢
      linarith
  have hW₁ : ∑ g ∈ A⁻¹ * A, (ratioRepCount A g : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_ratioRepCount A
  have hW₂ : ∑ g ∈ A⁻¹ * A, (ratioRepCount A g : ℝ) ^ 2 = (affineEnergy A : ℝ) := by
    exact_mod_cast sum_ratioRepCount_sq A
  rw [hW₁, hW₂] at hdyadic
  have hA1 : ((A.card : ℝ) ^ (2 : ℕ)) ^ (2 * (3 / 4 : ℝ) - 1) = (A.card : ℝ) := by
    rw [rpow_sq_eq (Nat.cast_nonneg _)]; norm_num
  rw [hA1, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at hdyadic
  have hcs := gridIncidences_sq_le_card_mul_weighted_selfGrid S T A
  set X : ℝ := (T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (5 / 8 : ℝ) *
    (affineEnergy A : ℝ) ^ (1 / 8 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ)
  set Y : ℝ := (T.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) * Real.sqrt M
  have hXsq : X ^ 2 = (T.card : ℝ) * (S.card : ℝ) ^ (5 / 4 : ℝ) *
      (affineEnergy A : ℝ) ^ (1 / 4 : ℝ) * (A.card : ℝ) := by
    dsimp only [X]
    rw [mul_pow, mul_pow, mul_pow, sq_rpow_eq (Nat.cast_nonneg _), sq_rpow_eq (Nat.cast_nonneg _),
      sq_rpow_eq (Nat.cast_nonneg _), sq_rpow_eq (Nat.cast_nonneg _)]
    norm_num
  have hYsq : Y ^ 2 = (T.card : ℝ) * (A.card : ℝ) ^ 2 * M := by
    dsimp only [Y]
    rw [mul_pow, mul_pow, sq_rpow_eq (Nat.cast_nonneg _), Real.sq_sqrt hM_nn]
    norm_num
  have hcomb :
      (AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) : ℝ) ^ 2 ≤
        C_sq * (X ^ 2 + Y ^ 2) := by
    have hmul := hcs.trans (mul_le_mul_of_nonneg_left hdyadic (Nat.cast_nonneg T.card))
    have hc1 : Finset.dyadicWeightConst (3 / 4 : ℝ) * C₂ ≤ C_sq := le_max_left _ _
    have hc2 : 2 * C₂ ≤ C_sq := le_max_right _ _
    have hnn1 : 0 ≤ (T.card : ℝ) * (S.card : ℝ) ^ (5 / 4 : ℝ) *
        (affineEnergy A : ℝ) ^ (1 / 4 : ℝ) * (A.card : ℝ) := by positivity
    have hnn2 : 0 ≤ (T.card : ℝ) * (A.card : ℝ) ^ 2 * M := by positivity
    rw [hXsq, hYsq]
    nlinarith
  exact le_sqrt_mul_add_of_sq_le hC_sq_pos.le (by positivity) (by positivity) hcomb

end ZModCase

/-! ### 6. Geometric Line-Family Formulations -/

section GeometricLines

/-- **Rudnev–Shkredov grid point–line incidence theorem over `ℝ`** (under standard Lean axioms,
geometric line-family form): there exists an absolute constant `C > 0` such that for all finite
sets `S, T ⊆ ℝ` and every finite family `L` of `1`-dimensional non-vertical, non-horizontal
affine lines in `ℝ × ℝ`,
$$I(S \times T, L) \le C \bigl(|T|^{1/2} |S|^{2/3} E(\mathrm{linePreimage}(L))^{1/6} |L|^{1/3}
  + |T|^{1/2} |L|\bigr).$$ -/
theorem exists_const_gridIncidences_lines_le_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S T : Finset ℝ) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))),
        (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 ∧
          ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) →
          (AffineSubspace.pointLineIncidences (S ×ˢ T) L : ℝ) ≤
            C * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
                (affineEnergy (linePreimage L) : ℝ) ^ (1 / 6 : ℝ) *
                (L.card : ℝ) ^ (1 / 3 : ℝ) +
              (T.card : ℝ) ^ (1 / 2 : ℝ) * (L.card : ℝ)) := by
  obtain ⟨C, hCpos, hbound⟩ := exists_const_gridIncidences_le_real
  refine ⟨C, hCpos, fun S T L hL ↦ ?_⟩
  have h := hbound S T (linePreimage L)
  rwa [map_toAffineLine_linePreimage hL, card_linePreimage_eq hL] at h

/-- **Rudnev–Shkredov grid point–line incidence theorem over `ZMod p`** (under standard Lean
axioms, geometric line-family form): there exists an absolute constant `C > 0` such that for
every prime `p`, finite subsets `S, T ⊆ ZMod p`, and every finite family `L` of `1`-dimensional
non-vertical, non-horizontal affine lines in `ZMod p × ZMod p`,
$$I(S \times T, L) \le C \Bigl(|T|^{1/2} |S|^{5/8} E(\mathrm{linePreimage}(L))^{1/8} |L|^{1/2}
  + |T|^{1/2} |L| \sqrt{\max\{1, |S|^2 / p\}}\Bigr).$$ -/
theorem exists_const_gridIncidences_lines_le_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (S T : Finset (ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
        (∀ ℓ ∈ L, Module.finrank (ZMod p) ℓ.direction = 1 ∧
          ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) →
          (AffineSubspace.pointLineIncidences (S ×ˢ T) L : ℝ) ≤
            C * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (5 / 8 : ℝ) *
                (affineEnergy (linePreimage L) : ℝ) ^ (1 / 8 : ℝ) *
                (L.card : ℝ) ^ (1 / 2 : ℝ) +
              (T.card : ℝ) ^ (1 / 2 : ℝ) * (L.card : ℝ) *
                Real.sqrt (max 1 ((S.card : ℝ) ^ 2 / (p : ℝ)))) := by
  obtain ⟨C, hCpos, hbound⟩ := exists_const_gridIncidences_le_zmod
  refine ⟨C, hCpos, fun p _ S T L hL ↦ ?_⟩
  have h := hbound p S T (linePreimage L)
  rwa [map_toAffineLine_linePreimage hL, card_linePreimage_eq hL] at h

end GeometricLines

/-! ### 7. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private lemma exists_gridIncidences_witness_of_ne_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h4 : (4 : F) ≠ 0) :
    ∃ (S T : Finset F) (A : Finset (F ≃ᵃ[F] F)),
      S.card = 3 ∧ T.card = 3 ∧ A.card = 3 ∧
        (∃ g ∈ A, ∃ h ∈ A, g * h ≠ h * g) ∧
        (∀ ℓ ∈ A.map toAffineLine, Module.finrank F ℓ.direction = 1 ∧
          ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) ∧
        AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) = 7 := by
  classical
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h02 : (0 : F) ≠ 2 := h2.symm
  have h12 : (1 : F) ≠ 2 := fun h ↦ one_ne_zero (by linear_combination -h : (1 : F) = 0)
  have h31 : (3 : F) ≠ 1 := fun h ↦ h2 (by linear_combination h : (2 : F) = 0)
  have h32 : (3 : F) ≠ 2 := fun h ↦ one_ne_zero (by linear_combination h : (1 : F) = 0)
  have h41 : (4 : F) ≠ 1 := fun h ↦ h3 (by linear_combination h : (3 : F) = 0)
  have h42 : (4 : F) ≠ 2 := fun h ↦ h2 (by linear_combination h : (2 : F) = 0)
  let u₂ : Fˣ := Units.mk0 2 h2
  let g₁ : F ≃ᵃ[F] F := ofSlopeIntercept 1 0
  let g₂ : F ≃ᵃ[F] F := ofSlopeIntercept 1 1
  let g₃ : F ≃ᵃ[F] F := ofSlopeIntercept u₂ 0
  let S : Finset F := {0, 1, 2}
  let A : Finset (F ≃ᵃ[F] F) := {g₁, g₂, g₃}
  have hS3 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hg12 : g₁ ≠ g₂ := fun h ↦ h01 (by simpa [g₁, g₂] using congrArg intercept h)
  have hg13 : g₁ ≠ g₃ := fun h ↦
    h12 (by simpa [g₁, g₃, u₂] using congrArg (fun g ↦ (slope g : F)) h)
  have hg23 : g₂ ≠ g₃ := fun h ↦
    h12 (by simpa [g₂, g₃, u₂] using congrArg (fun g ↦ (slope g : F)) h)
  have hA3 : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hg12, hg13]), Finset.card_pair hg23]
  have hnc : g₂ * g₃ ≠ g₃ * g₂ := fun h ↦
    h12 (by simpa [g₂, g₃, u₂] using congrArg (fun g : F ≃ᵃ[F] F ↦ g 0) h)
  have hf1 : ((S ×ˢ S).filter fun p ↦ p ∈ toAffineLine g₁) = {(0, 0), (1, 1), (2, 2)} := by
    ext ⟨x, y⟩
    simp only [S, g₁, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, mem_toAffineLine_iff, ofSlopeIntercept_apply, Units.val_one, one_mul,
      add_zero, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | rfl | rfl, _⟩, rfl⟩ <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hf2 : ((S ×ˢ S).filter fun p ↦ p ∈ toAffineLine g₂) = {(0, 1), (1, 2)} := by
    ext ⟨x, y⟩
    simp only [S, g₂, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, mem_toAffineLine_iff, ofSlopeIntercept_apply, Units.val_one, one_mul,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | rfl | rfl, hy⟩, rfl⟩
      · simp
      · right; norm_num
      · exfalso
        have h21 : (2 : F) + 1 = 3 := by ring
        rw [h21] at hy
        rcases hy with h | h | h
        · exact h3 h
        · exact h31 h
        · exact h32 h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, by ring⟩
      · exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, by ring⟩
  have hf3 : ((S ×ˢ S).filter fun p ↦ p ∈ toAffineLine g₃) = {(0, 0), (1, 2)} := by
    ext ⟨x, y⟩
    simp only [S, g₃, u₂, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, mem_toAffineLine_iff, ofSlopeIntercept_apply, Units.val_mk0, add_zero,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | rfl | rfl, hy⟩, rfl⟩
      · simp
      · right; simp
      · exfalso
        have h22 : (2 : F) * 2 = 4 := by ring
        rw [h22] at hy
        rcases hy with h | h | h
        · exact h4 h
        · exact h41 h
        · exact h42 h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, by ring⟩
      · exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, by ring⟩
  have hinc : AffineSubspace.pointLineIncidences (S ×ˢ S) (A.map toAffineLine) = 7 := by
    rw [AffineSubspace.pointLineIncidences_eq_sum_lines, Finset.sum_map]
    rw [show A = insert g₁ {g₂, g₃} from rfl,
      Finset.sum_insert (by simp [hg12, hg13]), Finset.sum_pair hg23, hf1, hf2, hf3]
    have hc1 : ({((0 : F), (0 : F)), (1, 1), (2, 2)} : Finset (F × F)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_pair (fun h ↦ h12 (congrArg Prod.fst h))]
    have hc2 : ({((0 : F), (1 : F)), (1, 2)} : Finset (F × F)).card = 2 :=
      Finset.card_pair (fun h ↦ h01 (congrArg Prod.fst h))
    have hc3 : ({((0 : F), (0 : F)), (1, 2)} : Finset (F × F)).card = 2 :=
      Finset.card_pair (fun h ↦ h01 (congrArg Prod.fst h))
    rw [hc1, hc2, hc3]
    rfl
  refine ⟨S, S, A, hS3, hS3, hA3, ⟨g₂, by simp [A], g₃, by simp [A], hnc⟩, fun ℓ hℓ ↦ ?_, hinc⟩
  obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hℓ
  exact ⟨finrank_direction_toAffineLine g, not_isVerticalLine_toAffineLine g,
    not_isHorizontalLine_toAffineLine g⟩

/-- Concrete non-vacuity witness over `ℝ` with `|S| = |T| = |A| = 3`, non-commuting affine maps,
`1`-dimensional non-vertical non-horizontal affine lines, and `7` grid incidences. -/
theorem exists_gridIncidences_witness_real :
    ∃ (S T : Finset ℝ) (A : Finset (ℝ ≃ᵃ[ℝ] ℝ)),
      S.card = 3 ∧ T.card = 3 ∧ A.card = 3 ∧
        (∃ g ∈ A, ∃ h ∈ A, g * h ≠ h * g) ∧
        (∀ ℓ ∈ A.map toAffineLine, Module.finrank ℝ ℓ.direction = 1 ∧
          ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) ∧
        AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) = 7 :=
  exists_gridIncidences_witness_of_ne_zero (by norm_num) (by norm_num) (by norm_num)

/-- Concrete non-vacuity witness over `ZMod 5` with `|S| = |T| = |A| = 3`, non-commuting affine
maps, `1`-dimensional non-vertical non-horizontal affine lines, and `7` grid incidences. -/
theorem exists_gridIncidences_witness_zmod5 :
    ∃ (p : ℕ) (hp : Fact p.Prime),
      have := hp
      ∃ (S T : Finset (ZMod p)) (A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)),
        p = 5 ∧ S.card = 3 ∧ T.card = 3 ∧ A.card = 3 ∧
          (∃ g ∈ A, ∃ h ∈ A, g * h ≠ h * g) ∧
          (∀ ℓ ∈ A.map toAffineLine, Module.finrank (ZMod p) ℓ.direction = 1 ∧
            ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) ∧
          AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) = 7 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have h4 : (4 : ZMod 5) ≠ 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨S, T, A, hS, hT, hA, hnc, hlines, hinc⟩ :=
    exists_gridIncidences_witness_of_ne_zero (F := ZMod 5) h2 h3 h4
  exact ⟨5, hp5, S, T, A, rfl, hS, hT, hA, hnc, hlines, hinc⟩

end Witnesses

end Papers.arxiv_1911_03401
