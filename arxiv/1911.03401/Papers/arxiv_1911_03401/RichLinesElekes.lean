module

public import Papers.arxiv_1911_03401.GridIncidence

import Papers.arxiv_1911_03401.AffineEnergy

/-!
# Quantitative Rich-Lines Dichotomy and Elekes' Theorem

Establishes the additive and multiplicative energy Cauchy–Schwarz lower bounds for parallel and
concurrent rich-line families, the quantitative rich-lines dichotomy over `ℝ` (`C = 12`) and
`ZMod p` (`C = 16`), and Elekes' grid rich-lines theorem over `ℝ` under standard Lean axioms,
corresponding to Theorems 1.2 and 2.3 of Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, and
Audie Warren, *An Energy Bound in the Affine Group* (`main.tex`).

## Main declarations

- **Additive and multiplicative energy Cauchy–Schwarz lower bounds**:
  - `sum_sq_pointLineIncidences_parallel_le_addEnergy`
  - `sq_mul_card_le_addEnergy_of_ofSlopeIntercept`
  - `sq_mul_card_le_addEnergy_of_parallel`
  - `sq_half_mul_card_le_max_mulEnergy_of_concurrent`
- **Quantitative rich-lines dichotomy**:
  - `exists_const_richLines_elekes_real`,
    `exists_const_richLines_elekes_lines_real` (`C = 12` over `ℝ`).
  - `exists_const_richLines_elekes_zmod`,
    `exists_const_richLines_elekes_lines_zmod` (`C = 16` over `ZMod p`).
- **Elekes' theorem**:
  - `exists_const_elekes_real`, `exists_const_elekes_lines_real`.
- **Intended-domain non-vacuity witnesses**:
  - `exists_richLines_elekes_witness_real`,
    `exists_richLines_elekes_witness_zmod`,
    `exists_elekes_witness_real`.

## Source correspondence

- `main.tex`, Section 1 (lines 101–108), Section 2 (lines 157–166),
  and Section 3 (lines 357–398):
  -  (lines 101–108): `exists_const_elekes_real`,
    `exists_const_elekes_lines_real`.
  -  (lines 157–166, 357–371):
    `exists_const_richLines_elekes_real`, `exists_const_richLines_elekes_lines_real`,
    `exists_const_richLines_elekes_zmod`, `exists_const_richLines_elekes_lines_zmod`.
  -  and concurrent multiplicative Cauchy–Schwarz step (lines 372–398):
    `sum_sq_pointLineIncidences_parallel_le_addEnergy`,
    `sq_mul_card_le_addEnergy_of_ofSlopeIntercept`,
    `sq_mul_card_le_addEnergy_of_parallel`,
    `sq_half_mul_card_le_max_mulEnergy_of_concurrent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1911_03401

open scoped Affine Pointwise Combinatorics.Additive

/-! ### 1. Energy Cauchy–Schwarz Bounds from Parallel and Concurrent Rich Lines -/

section EnergyCauchySchwarz

open Finset

@[to_additive]
private lemma mul_eq_mul_iff_div_eq_div {α : Type*} [CommGroup α] (a b c d : α) :
    a * c = b * d ↔ a / b = d / c := by
  rw [div_eq_div_iff_mul_eq_mul, mul_comm d b]

@[to_additive]
private lemma mul_pair_eq_iff_div_eq {α : Type*} [CommGroup α] (a b c d : α) :
    a * d = b * c ↔ a / b = c / d := by
  rw [div_eq_div_iff_mul_eq_mul, mul_comm b c]

@[to_additive]
private lemma sum_sq_div_card_eq_mulEnergy {α : Type*} [CommGroup α] [DecidableEq α]
    (u : Finset α) :
    ∑ z ∈ u / u, ((u ×ˢ u).filter fun p ↦ p.1 / p.2 = z).card ^ 2 = Eₘ[u] := by
  have hdisj : ((u / u : Finset α) : Set α).PairwiseDisjoint
      (fun z ↦ ((u ×ˢ u).filter fun p ↦ p.1 / p.2 = z) ×ˢ
        ((u ×ˢ u).filter fun p ↦ p.1 / p.2 = z)) := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, disjoint_left]
    rintro ⟨p, q⟩ h₁ h₂
    simp only [mem_product, mem_filter] at h₁ h₂
    exact hne (h₁.1.2.symm.trans h₂.1.2)
  simp_rw [sq, ← card_product]
  rw [← card_disjiUnion _ _ hdisj, mulEnergy]
  refine card_bij (fun q _ ↦ ((q.1.1, q.1.2), (q.2.2, q.2.1))) ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    simp only [mem_disjiUnion, mem_product, mem_filter] at hq ⊢
    obtain ⟨_, _, ⟨⟨ha₁, ha₂⟩, hz₁⟩, ⟨hb₁, hb₂⟩, hz₂⟩ := hq
    exact ⟨⟨⟨ha₁, ha₂⟩, hb₂, hb₁⟩, (mul_pair_eq_iff_div_eq a₁ a₂ b₁ b₂).mpr (hz₁.trans hz₂.symm)⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₂, b₁⟩⟩ hq
    simp only [mem_filter, mem_product, mem_disjiUnion] at hq ⊢
    exact ⟨((a₁, a₂), (b₁, b₂)), ⟨a₁ / a₂, div_mem_div hq.1.1.1 hq.1.1.2, ⟨hq.1.1, rfl⟩,
      ⟨hq.1.2.2, hq.1.2.1⟩, ((mul_pair_eq_iff_div_eq a₁ a₂ b₁ b₂).mp hq.2).symm⟩, rfl⟩

@[to_additive addEnergy_sq_le_mul]
private lemma mulEnergy_sq_le_mul {α : Type*} [CommGroup α] [DecidableEq α] (s t : Finset α) :
    Eₘ[s, t] ^ 2 ≤ Eₘ[s] * Eₘ[t] := by
  let d : Finset α → α → ℕ := fun u z ↦ ((u ×ˢ u).filter fun p ↦ p.1 / p.2 = z).card
  have hd_swap : ∀ z, ((t ×ˢ t).filter fun q ↦ q.2 / q.1 = z).card = d t z := fun z ↦ by
    refine card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hq; simp only [mem_filter, mem_product] at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · rintro ⟨b, a⟩ hq; simp only [mem_filter, mem_product] at hq ⊢
      exact ⟨(a, b), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have hdisj : ((s / s : Finset α) : Set α).PairwiseDisjoint
      (fun z ↦ ((s ×ˢ s).filter fun p ↦ p.1 / p.2 = z) ×ˢ
        ((t ×ˢ t).filter fun q ↦ q.2 / q.1 = z)) := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, disjoint_left]
    rintro ⟨p, q⟩ h₁ h₂
    simp only [mem_product, mem_filter] at h₁ h₂
    exact hne (h₁.1.2.symm.trans h₂.1.2)
  have hE_st : Eₘ[s, t] = ∑ z ∈ s / s, d s z * d t z := by
    simp_rw [← hd_swap]
    rw [mulEnergy, ← sum_congr rfl fun z _ ↦ card_product _ _, ← card_disjiUnion _ _ hdisj]
    congr 1; ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    simp only [mem_filter, mem_product, mem_disjiUnion, mul_eq_mul_iff_div_eq_div]
    exact ⟨fun ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, heq⟩ ↦
        ⟨a₁ / a₂, div_mem_div ha₁ ha₂, ⟨⟨ha₁, ha₂⟩, rfl⟩, ⟨hb₁, hb₂⟩, heq.symm⟩,
      fun ⟨_, _, ⟨⟨ha₁, ha₂⟩, hz₁⟩, ⟨hb₁, hb₂⟩, hz₂⟩ ↦
        ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, hz₁.trans hz₂.symm⟩⟩
  have hE_t_sub : ∑ z ∈ s / s, d t z ^ 2 ≤ ∑ z ∈ t / t, d t z ^ 2 := by
    have hzero : ∀ z ∈ s / s, z ∉ (s / s) ∩ (t / t) → d t z ^ 2 = 0 := by
      intro z hzs hzn
      have hd0 : d t z = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro ⟨b₁, b₂⟩ hmem heq
        rw [mem_product] at hmem
        exact hzn (mem_inter.mpr ⟨hzs, heq ▸ div_mem_div hmem.1 hmem.2⟩)
      simp [hd0]
    rw [← sum_subset inter_subset_left hzero]
    exact sum_le_sum_of_subset inter_subset_right
  calc Eₘ[s, t] ^ 2
      = (∑ z ∈ s / s, d s z * d t z) ^ 2 := by rw [hE_st]
    _ ≤ (∑ z ∈ s / s, d s z ^ 2) * (∑ z ∈ s / s, d t z ^ 2) :=
        sum_mul_sq_le_sq_mul_sq (s / s) (d s) (d t)
    _ ≤ Eₘ[s] * Eₘ[t] := by
        rw [sum_sq_div_card_eq_mulEnergy s]
        exact Nat.mul_le_mul_left Eₘ[s] (hE_t_sub.trans_eq (sum_sq_div_card_eq_mulEnergy t))

section FieldCS

variable {F : Type*} [Field F] [DecidableEq F]

private lemma addEnergy_image_mul_unit (A : Finset F) (γ : Fˣ) :
    E[A.image fun x ↦ (γ : F) * x] = E[A] := by
  let e : F ↪ F := ⟨fun x ↦ (γ : F) * x, mul_right_injective₀ (Units.ne_zero γ)⟩
  have himg : A.image (fun x ↦ (γ : F) * x) = A.map e := by ext; simp [e]
  rw [himg, addEnergy_eq_card_filter, addEnergy_eq_card_filter]
  refine (card_bij (fun q _ ↦ ((e q.1.1, e q.1.2), (e q.2.1, e q.2.2))) ?_ ?_ ?_).symm
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    simp only [mem_filter, mem_product, mem_map] at hq ⊢
    exact ⟨⟨⟨⟨a₁, hq.1.1.1, rfl⟩, ⟨a₂, hq.1.1.2, rfl⟩⟩,
      ⟨⟨b₁, hq.1.2.1, rfl⟩, ⟨b₂, hq.1.2.2, rfl⟩⟩⟩, by dsimp [e]; linear_combination (γ : F) * hq.2⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Prod.ext (e.injective heq.1.1) (e.injective heq.1.2))
      (Prod.ext (e.injective heq.2.1) (e.injective heq.2.2))
  · rintro ⟨⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ hq
    simp only [mem_filter, mem_product, mem_map] at hq
    obtain ⟨⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩, ⟨⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, rfl⟩⟩⟩ := hq.1
    refine ⟨((a₁, a₂), (b₁, b₂)), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨ha₁, ha₂⟩, mem_product.mpr ⟨hb₁, hb₂⟩⟩, ?_⟩, rfl⟩
    exact mul_left_cancel₀ (Units.ne_zero γ) (by dsimp [e] at hq; linear_combination hq.2)

/-- **Additive energy Cauchy–Schwarz bound for parallel lines**: for any finite subset `A` of a
field `F`, nonzero slope `γ : Fˣ`, and finite set of intercepts `B : Finset F`,
$$\sum_{\beta \in B} I(A \times A, \{y = \gamma x + \beta\})^2 \le E^+(A).$$ -/
theorem sum_sq_pointLineIncidences_parallel_le_addEnergy
    (A : Finset F) (γ : Fˣ) (B : Finset F) :
    ∑ β ∈ B,
      AffineSubspace.pointLineIncidences (A ×ˢ A)
        {toAffineLine (ofSlopeIntercept γ β)} ^ 2 ≤
      E[A] := by
  classical
  let S : Finset F := A.image fun x ↦ (γ : F) * x
  let f : F × F → F := fun p ↦ p.2 - (γ : F) * p.1
  have hdisj : (B : Set F).PairwiseDisjoint
      (fun β ↦ ((A ×ˢ A).filter fun p ↦ f p = β) ×ˢ ((A ×ˢ A).filter fun p ↦ f p = β)) := by
    intro β₁ _ β₂ _ hne
    rw [Function.onFun, disjoint_left]
    rintro ⟨p, q⟩ h₁ h₂; simp only [mem_product, mem_filter] at h₁ h₂
    exact hne (h₁.1.2.symm.trans h₂.1.2)
  have hinc_eq : ∀ β : F,
      AffineSubspace.pointLineIncidences (A ×ˢ A)
        {toAffineLine (ofSlopeIntercept γ β)} =
      ((A ×ˢ A).filter fun p ↦ f p = β).card := fun β ↦ by
    rw [AffineSubspace.pointLineIncidences_singleton_right]
    congr 1; ext ⟨x, y⟩
    simp only [mem_filter, mem_toAffineLine_iff, ofSlopeIntercept_apply, f]
    exact ⟨fun ⟨hxy, heq⟩ ↦ ⟨hxy, by linear_combination heq⟩,
      fun ⟨hxy, heq⟩ ↦ ⟨hxy, by linear_combination heq⟩⟩
  have hsum_le :
      ∑ β ∈ B,
        AffineSubspace.pointLineIncidences (A ×ˢ A)
          {toAffineLine (ofSlopeIntercept γ β)} ^ 2 ≤
        (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun pq ↦ f pq.1 = f pq.2).card := by
    simp_rw [hinc_eq, sq, ← card_product]
    rw [← card_disjiUnion _ _ hdisj]
    refine card_le_card fun ⟨p, q⟩ hpq ↦ ?_
    simp only [mem_disjiUnion, mem_product, mem_filter] at hpq ⊢
    obtain ⟨β, _, ⟨hpA, hpβ⟩, ⟨hqA, hqβ⟩⟩ := hpq
    exact ⟨⟨hpA, hqA⟩, hpβ.trans hqβ.symm⟩
  have heq_cross :
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun pq ↦ f pq.1 = f pq.2).card = E[A, S] := by
    rw [addEnergy_eq_card_filter]
    refine card_bij (fun pq _ ↦ ((pq.1.2, (γ : F) * pq.2.1), (pq.2.2, (γ : F) * pq.1.1)))
      ?_ ?_ ?_
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hpq
      simp only [mem_filter, mem_product, f] at hpq ⊢
      exact ⟨⟨⟨hpq.1.1.2, mem_image_of_mem _ hpq.1.2.1⟩,
        ⟨hpq.1.2.2, mem_image_of_mem _ hpq.1.1.1⟩⟩, by linear_combination hpq.2⟩
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ _ ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Prod.ext (mul_left_cancel₀ (Units.ne_zero γ) heq.2.2) heq.1.1)
        (Prod.ext (mul_left_cancel₀ (Units.ne_zero γ) heq.1.2) heq.2.1)
    · rintro ⟨⟨y₁, z₂⟩, ⟨y₂, z₁⟩⟩ hz
      simp only [mem_filter, mem_product] at hz
      obtain ⟨⟨⟨hy₁, hz₂⟩, ⟨hy₂, hz₁⟩⟩, heq⟩ := hz
      obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp hz₂
      obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hz₁
      exact ⟨((x₁, y₁), (x₂, y₂)), mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx₁, hy₁⟩, mem_product.mpr ⟨hx₂, hy₂⟩⟩,
          by dsimp [f]; linear_combination heq⟩, rfl⟩
  have hcross_sq : E[A, S] ^ 2 ≤ E[A] ^ 2 :=
    (addEnergy_sq_le_mul A S).trans_eq (by rw [addEnergy_image_mul_unit A γ, sq])
  exact hsum_le.trans (heq_cross.symm ▸ (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hcross_sq)

/-- **Additive energy Cauchy–Schwarz lower bound** (slope-intercept form): if each line
`y = γ x + β` (`β ∈ B`) meets `A × A` in at least `r ≥ 0` points, then `r ^ 2 * |B| ≤ E^+(A)`. -/
theorem sq_mul_card_le_addEnergy_of_ofSlopeIntercept
    (A : Finset F) (γ : Fˣ) (B : Finset F) (r : ℝ) (hr : 0 ≤ r)
    (hinc : ∀ β ∈ B, r ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A)
        {toAffineLine (ofSlopeIntercept γ β)} : ℝ)) :
    r ^ 2 * (B.card : ℝ) ≤ (E[A] : ℝ) := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hsum : r * (B.card : ℝ) ≤
        ∑ β ∈ B, (AffineSubspace.pointLineIncidences (A ×ˢ A)
          {toAffineLine (ofSlopeIntercept γ β)} : ℝ) :=
      (by rw [sum_const, nsmul_eq_mul, mul_comm] : r * (B.card : ℝ) = ∑ _β ∈ B, r).trans_le
        (sum_le_sum hinc)
    have hcs : (r * (B.card : ℝ)) ^ 2 ≤ (B.card : ℝ) * (E[A] : ℝ) := by
      calc (r * (B.card : ℝ)) ^ 2
          ≤ (∑ β ∈ B, (AffineSubspace.pointLineIncidences (A ×ˢ A)
              {toAffineLine (ofSlopeIntercept γ β)} : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsum 2
        _ ≤ (∑ _β ∈ B, (1 : ℝ) ^ 2) * ∑ β ∈ B,
              (AffineSubspace.pointLineIncidences (A ×ˢ A)
                {toAffineLine (ofSlopeIntercept γ β)} : ℝ) ^ 2 := by
            simpa using sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1 : ℝ)) _
        _ ≤ (B.card : ℝ) * (E[A] : ℝ) := by
            simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
            refine mul_le_mul_of_nonneg_left ?_ hBpos.le
            exact_mod_cast sum_sq_pointLineIncidences_parallel_le_addEnergy A γ B
    exact le_of_mul_le_mul_right (by nlinarith) hBpos

/-- **Additive energy Cauchy–Schwarz lower bound for parallel affine lines**: if `L'` is a finite
family of pairwise parallel lines in `F ≃ᵃ[F] F`, each meeting `A × A` in at least `r ≥ 0` points,
then `r ^ 2 * |L'| ≤ E^+(A)`. -/
theorem sq_mul_card_le_addEnergy_of_parallel
    (A : Finset F) (L' : Finset (F ≃ᵃ[F] F)) (r : ℝ) (hr : 0 ≤ r)
    (hpar : ∀ g ∈ L', ∀ h ∈ L',
      (toAffineLine g).direction = (toAffineLine h).direction)
    (hinc : ∀ g ∈ L', r ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) :
    r ^ 2 * (L'.card : ℝ) ≤ (E[A] : ℝ) := by
  rcases L'.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · simp
  · let γ : Fˣ := slope g₀
    let B : Finset F := L'.image intercept
    have hslope : ∀ g ∈ L', slope g = γ := fun g hg ↦
      direction_toAffineLine_eq_iff.mp (hpar g hg g₀ hg₀)
    have hcard : B.card = L'.card :=
      card_image_of_injOn fun g₁ hg₁ g₂ hg₂ heq ↦
        ext_slope_intercept ((hslope g₁ hg₁).trans (hslope g₂ hg₂).symm) heq
    have hincB : ∀ β ∈ B, r ≤
        (AffineSubspace.pointLineIncidences (A ×ˢ A)
          {toAffineLine (ofSlopeIntercept γ β)} : ℝ) := by
      intro β hβ; obtain ⟨g, hg, rfl⟩ := mem_image.mp hβ
      rw [← hslope g hg, ofSlopeIntercept_slope_intercept]; exact hinc g hg
    simpa [hcard] using sq_mul_card_le_addEnergy_of_ofSlopeIntercept A γ B r hr hincB

private lemma mulEnergy_map_units (U V : Finset Fˣ) :
    Eₘ[U.map ⟨Units.val, Units.val_injective⟩, V.map ⟨Units.val, Units.val_injective⟩] =
      Eₘ[U, V] := by
  let emb : Fˣ ↪ F := ⟨Units.val, Units.val_injective⟩
  rw [mulEnergy, mulEnergy]
  refine (card_bij (fun q _ ↦ ((emb q.1.1, emb q.1.2), (emb q.2.1, emb q.2.2))) ?_ ?_ ?_).symm
  · rintro ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ hq
    simp only [mem_filter, mem_product, mem_map] at hq ⊢
    exact ⟨⟨⟨⟨u₁, hq.1.1.1, rfl⟩, ⟨u₂, hq.1.1.2, rfl⟩⟩,
      ⟨⟨v₁, hq.1.2.1, rfl⟩, ⟨v₂, hq.1.2.2, rfl⟩⟩⟩, by dsimp [emb]; exact_mod_cast hq.2⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Prod.ext (emb.injective heq.1.1) (emb.injective heq.1.2))
      (Prod.ext (emb.injective heq.2.1) (emb.injective heq.2.2))
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hq
    simp only [mem_filter, mem_product, mem_map] at hq
    obtain ⟨⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, rfl⟩⟩, ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩⟩ := hq.1
    exact ⟨((u₁, u₂), (v₁, v₂)), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hu₁, hu₂⟩, mem_product.mpr ⟨hv₁, hv₂⟩⟩, Units.ext hq.2⟩, rfl⟩

/-- **Multiplicative energy Cauchy–Schwarz lower bound for concurrent lines**: if `L'` is a finite
family of lines in `F ≃ᵃ[F] F` passing through `p₀ = (x₀, y₀)`, each meeting `A × A` in at least
`r ≥ 2` points, then `(r / 2)^2 * |L'| ≤ max (E^×(A - x₀)) (E^×(A - y₀))`. -/
theorem sq_half_mul_card_le_max_mulEnergy_of_concurrent
    (A : Finset F) (p₀ : F × F) (L' : Finset (F ≃ᵃ[F] F)) (r : ℝ) (hr : 2 ≤ r)
    (hpass : ∀ g ∈ L', p₀ ∈ toAffineLine g)
    (hinc : ∀ g ∈ L', r ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) :
    (r / 2) ^ 2 * (L'.card : ℝ) ≤
      max (Eₘ[A.image (· - p₀.1)] : ℝ) (Eₘ[A.image (· - p₀.2)] : ℝ) := by
  classical
  let A_x : Finset F := (A.erase p₀.1).image (· - p₀.1)
  let A_y : Finset F := (A.erase p₀.2).image (· - p₀.2)
  let fib : (F ≃ᵃ[F] F) → Finset (F × F) := fun g ↦
    (A_x ×ˢ A_y).filter fun uv ↦ uv.2 = (slope g : F) * uv.1
  have hAx_ne0 : ∀ u ∈ A_x, u ≠ 0 := by
    intro u hu; obtain ⟨x, hx, rfl⟩ := mem_image.mp hu; exact sub_ne_zero.mpr (mem_erase.mp hx).1
  have hAy_ne0 : ∀ v ∈ A_y, v ≠ 0 := by
    intro v hv; obtain ⟨y, hy, rfl⟩ := mem_image.mp hv; exact sub_ne_zero.mpr (mem_erase.mp hy).1
  have hslope_inj : (L' : Set (F ≃ᵃ[F] F)).InjOn slope := by
    intro g₁ hg₁ g₂ hg₂ hslope
    have hp₁ : g₁ p₀.1 = p₀.2 := ((mem_toAffineLine_iff g₁ p₀).mp (hpass g₁ hg₁)).symm
    have hp₂ : g₂ p₀.1 = p₀.2 := ((mem_toAffineLine_iff g₂ p₀).mp (hpass g₂ hg₂)).symm
    rw [apply_eq_slope_mul_add_intercept] at hp₁ hp₂; rw [hslope] at hp₁
    exact ext_slope_intercept hslope (by linear_combination hp₁ - hp₂)
  have hfib_card : ∀ g ∈ L', r / 2 ≤ (fib g).card := by
    intro g hg
    have hg0 : g p₀.1 = p₀.2 := ((mem_toAffineLine_iff g p₀).mp (hpass g hg)).symm
    have hS_le : AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} ≤
        (fib g).card + 1 := by
      rw [AffineSubspace.pointLineIncidences_singleton_right]
      have hsub : ((A ×ˢ A).filter fun p ↦ p ∈ toAffineLine g) ⊆
          insert p₀ (((A.erase p₀.1) ×ˢ (A.erase p₀.2)).filter
            fun p ↦ p ∈ toAffineLine g) := by
        intro ⟨x, y⟩ hp
        rw [mem_filter, mem_product, mem_toAffineLine_iff] at hp
        by_cases hx : x = p₀.1
        · subst hx; have hy : y = p₀.2 := hp.2.trans hg0; subst hy; exact mem_insert_self _ _
        · have hy : y ≠ p₀.2 := fun hy0 ↦ hx (g.injective (hp.2.symm.trans (hy0 ▸ hg0.symm)))
          exact mem_insert_of_mem (mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_erase.mpr ⟨hx, hp.1.1⟩, mem_erase.mpr ⟨hy, hp.1.2⟩⟩,
            (mem_toAffineLine_iff g (x, y)).mpr hp.2⟩)
      have hbij : (((A.erase p₀.1) ×ˢ (A.erase p₀.2)).filter
          fun p ↦ p ∈ toAffineLine g).card = (fib g).card := by
        refine card_bij (fun p _ ↦ (p.1 - p₀.1, p.2 - p₀.2)) ?_ ?_ ?_
        · rintro ⟨x, y⟩ hp
          simp only [mem_filter, mem_product, mem_toAffineLine_iff, fib, A_x, A_y] at hp ⊢
          refine ⟨⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩, ?_⟩
          have hxy := hp.2; have hp₀ := hg0
          rw [apply_eq_slope_mul_add_intercept] at hxy hp₀
          rw [hxy, ← hp₀]; ring
        · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ heq; simp only [Prod.mk.injEq] at heq
          exact Prod.ext (sub_left_inj.mp heq.1) (sub_left_inj.mp heq.2)
        · rintro ⟨u, v⟩ huv
          simp only [fib, mem_filter, mem_product, mem_image, A_x, A_y] at huv
          obtain ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, heq⟩ := huv
          refine ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩, rfl⟩
          rw [mem_toAffineLine_iff, apply_eq_slope_mul_add_intercept]
          have hp₀ := hg0; rw [apply_eq_slope_mul_add_intercept] at hp₀
          rw [← hp₀] at heq; linear_combination heq
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans_eq (by rw [hbij]))
    have hr1 : r ≤ ((fib g).card : ℝ) + 1 := (hinc g hg).trans (by exact_mod_cast hS_le)
    linarith
  have hdisj : (L' : Set (F ≃ᵃ[F] F)).PairwiseDisjoint (fun g ↦ fib g ×ˢ fib g) := by
    intro g₁ hg₁ g₂ hg₂ hne
    rw [Function.onFun, disjoint_left]
    rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ h₁ h₂
    simp only [mem_product, fib, mem_filter] at h₁ h₂
    have hmul : ((slope g₁ : F) - (slope g₂ : F)) * u₁ = 0 := by
      linear_combination -h₁.1.2 + h₂.1.2
    rcases mul_eq_zero.mp hmul with hsub | hu0
    · exact hne (hslope_inj hg₁ hg₂ (Units.ext (sub_eq_zero.mp hsub)))
    · exact hAx_ne0 u₁ h₁.1.1.1 hu0
  have hsum_le : ∑ g ∈ L', (fib g).card ^ 2 ≤ Eₘ[A_y, A_x] := by
    simp_rw [sq, ← card_product]
    rw [← card_disjiUnion _ _ hdisj, mulEnergy]
    refine card_le_card_of_injOn (fun q ↦ ((q.1.2, q.2.2), (q.2.1, q.1.1))) ?_ ?_
    · rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ hq
      simp only [mem_coe, mem_disjiUnion, mem_product, fib, mem_filter] at hq ⊢
      obtain ⟨g, _, ⟨⟨hu₁, hv₁⟩, heq₁⟩, ⟨⟨hu₂, hv₂⟩, heq₂⟩⟩ := hq
      exact ⟨⟨⟨hv₁, hv₂⟩, ⟨hu₂, hu₁⟩⟩, by rw [heq₁, heq₂]; ring⟩
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
  let emb : Fˣ ↪ F := ⟨Units.val, Units.val_injective⟩
  let U_x : Finset Fˣ := A_x.preimage Units.val Units.val_injective.injOn
  let U_y : Finset Fˣ := A_y.preimage Units.val Units.val_injective.injOn
  have hUx_map : U_x.map emb = A_x := by
    ext x; simp only [mem_map, mem_preimage, U_x, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hu, heq⟩ ↦ heq ▸ hu, fun hx ↦ ⟨Units.mk0 x (hAx_ne0 x hx), hx, rfl⟩⟩
  have hUy_map : U_y.map emb = A_y := by
    ext y; simp only [mem_map, mem_preimage, U_y, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hu, heq⟩ ↦ heq ▸ hu, fun hy ↦ ⟨Units.mk0 y (hAy_ne0 y hy), hy, rfl⟩⟩
  have hEy_x_sq : Eₘ[A_y, A_x] ^ 2 ≤ Eₘ[A_y] * Eₘ[A_x] := by
    rw [← hUx_map, ← hUy_map, mulEnergy_map_units U_y U_x, mulEnergy_map_units U_y U_y,
      mulEnergy_map_units U_x U_x]
    exact mulEnergy_sq_le_mul U_y U_x
  have hEy_x_le : Eₘ[A_y, A_x] ≤ max Eₘ[A.image (· - p₀.1)] Eₘ[A.image (· - p₀.2)] := by
    have h1 : Eₘ[A_y] ≤ max Eₘ[A.image (· - p₀.1)] Eₘ[A.image (· - p₀.2)] :=
      (mulEnergy_mono (image_subset_image (erase_subset _ _))
        (image_subset_image (erase_subset _ _))).trans (le_max_right _ _)
    have h2 : Eₘ[A_x] ≤ max Eₘ[A.image (· - p₀.1)] Eₘ[A.image (· - p₀.2)] :=
      (mulEnergy_mono (image_subset_image (erase_subset _ _))
        (image_subset_image (erase_subset _ _))).trans (le_max_left _ _)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (hEy_x_sq.trans ((Nat.mul_le_mul h1 h2).trans_eq (sq _).symm))
  have hsum_real : (r / 2) ^ 2 * (L'.card : ℝ) ≤ ∑ g ∈ L', ((fib g).card : ℝ) ^ 2 := by
    calc (r / 2) ^ 2 * (L'.card : ℝ) = ∑ _g ∈ L', (r / 2) ^ 2 := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ g ∈ L', ((fib g).card : ℝ) ^ 2 := sum_le_sum fun g hg ↦
          pow_le_pow_left₀ (by positivity) (hfib_card g hg) 2
  have hnat_real : ∑ g ∈ L', ((fib g).card : ℝ) ^ 2 ≤
      max (Eₘ[A.image (· - p₀.1)] : ℝ) (Eₘ[A.image (· - p₀.2)] : ℝ) := by
    rw [← Nat.cast_max]; exact_mod_cast hsum_le.trans hEy_x_le
  exact hsum_real.trans hnat_real

end FieldCS

end EnergyCauchySchwarz

/-! ### 2. Parallel and Concurrent Subfamily Extraction and Branch Helpers -/

section Subfamilies

variable {F : Type*} [Field F]

private lemma exists_max_parallel_subfamily {L : Finset (F ≃ᵃ[F] F)} (hL : L.Nonempty) :
    ∃ L' : Finset (F ≃ᵃ[F] F), L' ⊆ L ∧ L'.Nonempty ∧
      (∀ g ∈ L', ∀ h ∈ L', (toAffineLine g).direction = (toAffineLine h).direction) ∧
      (∀ c : F, AffineSubspace.pointLineIncidences (L.map toPoint)
        {verticalLine c} ≤ L'.card) := by
  classical
  let vCount : (F ≃ᵃ[F] F) → ℕ := fun g ↦
    AffineSubspace.pointLineIncidences (L.map toPoint) {verticalLine (slope g : F)}
  obtain ⟨g₀, hg₀, hg₀_max⟩ := Finset.exists_max_image L vCount hL
  let L' : Finset (F ≃ᵃ[F] F) := L.filter fun g ↦ slope g = slope g₀
  have hL'_card : L'.card = vCount g₀ := by
    dsimp only [vCount, L']
    rw [AffineSubspace.pointLineIncidences_singleton_right, Finset.filter_map, Finset.card_map]
    congr 1; ext g; simp [mem_verticalLine_iff, toPoint_apply, Units.ext_iff]
  refine ⟨L', Finset.filter_subset _ _, ⟨g₀, Finset.mem_filter.mpr ⟨hg₀, rfl⟩⟩,
    fun g hg h hh ↦ ?_, fun c ↦ ?_⟩
  · rw [direction_toAffineLine_eq_iff]
    exact (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hh).2.symm
  · by_cases hne : ((L.map toPoint).filter fun p ↦ p ∈ verticalLine c).Nonempty
    · obtain ⟨p, hp⟩ := hne
      rw [Finset.mem_filter, Finset.mem_map] at hp
      obtain ⟨⟨g, hg, rfl⟩, hc⟩ := hp
      have hcg : (slope g : F) = c := by simpa [mem_verticalLine_iff, toPoint_apply] using hc
      rw [← hcg]; exact (hg₀_max g hg).trans_eq hL'_card.symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [AffineSubspace.pointLineIncidences_singleton_right, hne, Finset.card_empty]
      exact Nat.zero_le _

private lemma exists_max_concurrent_subfamily {L : Finset (F ≃ᵃ[F] F)} (hL : L.Nonempty) :
    ∃ (p₀ : F × F) (L' : Finset (F ≃ᵃ[F] F)), L' ⊆ L ∧ L'.Nonempty ∧
      (∀ g ∈ L', p₀ ∈ toAffineLine g) ∧
      (∀ s b : F, AffineSubspace.pointLineIncidences (L.map toPoint)
        {nonVerticalLine s b} ≤ L'.card) := by
  classical
  let nvCount : F × F → ℕ := fun sb ↦
    AffineSubspace.pointLineIncidences (L.map toPoint)
      {nonVerticalLine sb.1 sb.2}
  let cand : Finset (F × F) :=
    L.image (fun g ↦ ((0 : F), g 0)) ∪
    (L ×ˢ L).image (fun p ↦
      ((intercept p.1 - intercept p.2) / ((slope p.1 : F) - (slope p.2 : F)),
       p.1 (-((intercept p.1 - intercept p.2) / ((slope p.1 : F) - (slope p.2 : F))))))
  obtain ⟨g₀, hg₀⟩ := hL
  have hcand₀ : ((0 : F), g₀ 0) ∈ cand :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg₀)
  obtain ⟨⟨s₀, b₀⟩, _, hmax⟩ := Finset.exists_max_image cand nvCount ⟨((0 : F), g₀ 0), hcand₀⟩
  let p₀ : F × F := (-s₀, b₀)
  let L' : Finset (F ≃ᵃ[F] F) := L.filter fun g ↦ p₀ ∈ toAffineLine g
  have hL'_card : L'.card = nvCount (s₀, b₀) := by
    dsimp only [nvCount, L']
    rw [AffineSubspace.pointLineIncidences_singleton_right, Finset.filter_map, Finset.card_map]
    congr 1; ext g; simp only [Finset.mem_filter, Function.comp_apply]
    rw [mem_toAffineLine_iff_toPoint_mem_nonVerticalLine]; simp [p₀]
  have h1_le : 1 ≤ nvCount (s₀, b₀) := by
    have hmem : toPoint g₀ ∈ nonVerticalLine (0 : F) (g₀ 0) := by
      have hp : ((0 : F), g₀ 0) ∈ toAffineLine g₀ := by rw [mem_toAffineLine_iff]
      rw [mem_toAffineLine_iff_toPoint_mem_nonVerticalLine, neg_zero] at hp; exact hp
    have hpos : 0 < nvCount ((0 : F), g₀ 0) := by
      dsimp only [nvCount]
      rw [AffineSubspace.pointLineIncidences_singleton_right, Finset.card_pos]
      exact ⟨toPoint g₀, Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hg₀, hmem⟩⟩
    exact (Nat.succ_le_of_lt hpos).trans (hmax ((0 : F), g₀ 0) hcand₀)
  refine ⟨p₀, L', Finset.filter_subset _ _,
    Finset.card_pos.mp (hL'_card ▸ h1_le), fun g hg ↦ (Finset.mem_filter.mp hg).2,
    fun s b ↦ ?_⟩
  by_cases hle1 : nvCount (s, b) ≤ 1
  · exact hle1.trans (h1_le.trans_eq hL'_card.symm)
  · have hlt : 1 < ((L.map toPoint).filter fun q ↦ q ∈ nonVerticalLine s b).card :=
      by simpa [nvCount, AffineSubspace.pointLineIncidences_singleton_right] using lt_of_not_ge hle1
    obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ := Finset.one_lt_card.mp hlt
    rw [Finset.mem_filter, Finset.mem_map] at hq₁ hq₂
    obtain ⟨⟨g₁, hg₁, rfl⟩, hmem₁⟩ := hq₁
    obtain ⟨⟨g₂, hg₂, rfl⟩, hmem₂⟩ := hq₂
    have hgne : g₁ ≠ g₂ := fun h ↦ hqne (by rw [h])
    have heq₁ : g₁ (-s) = b :=
      ((mem_toAffineLine_iff g₁ (-s, b)).mp
        ((mem_toAffineLine_iff_toPoint_mem_nonVerticalLine g₁ (-s, b)).mpr
          (by simpa using hmem₁))).symm
    have heq₂ : g₂ (-s) = b :=
      ((mem_toAffineLine_iff g₂ (-s, b)).mp
        ((mem_toAffineLine_iff_toPoint_mem_nonVerticalLine g₂ (-s, b)).mpr
          (by simpa using hmem₂))).symm
    rw [apply_eq_slope_mul_add_intercept] at heq₁ heq₂
    have hsl_ne : (slope g₁ : F) - (slope g₂ : F) ≠ 0 := by
      intro h0
      have hsl : slope g₁ = slope g₂ := Units.ext (sub_eq_zero.mp h0)
      rw [hsl] at heq₁
      exact hgne (ext_slope_intercept hsl (by linear_combination heq₁ - heq₂))
    have hs_eq : s = (intercept g₁ - intercept g₂) / ((slope g₁ : F) - (slope g₂ : F)) := by
      rw [eq_div_iff hsl_ne]; linear_combination -heq₁ + heq₂
    have hb_eq : b = g₁ (-s) := by rw [apply_eq_slope_mul_add_intercept, heq₁]
    have hmem_cand : (s, b) ∈ cand := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(g₁, g₂), Finset.mem_product.mpr ⟨hg₁, hg₂⟩,
        Prod.ext hs_eq.symm (by rw [← hs_eq, hb_eq])⟩)
    exact (hmax (s, b) hmem_cand).trans_eq hL'_card.symm

end Subfamilies

section ElekesProofHelpers

private lemma rpow_neg_half_mul_self {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) * x = x ^ (1 / 2 : ℝ) := by
  calc x ^ (-(1 / 2 : ℝ)) * x = x ^ (-(1 / 2 : ℝ)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx]; norm_num

private lemma rpow_neg_two_eq_inv_sq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma two_le_alpha_mul_n {C₀ α : ℝ} {n : ℕ} (hn : 0 < n) (hC₀ : 2 ≤ C₀)
    (hα : C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ α) : 2 ≤ α * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (2 : ℝ) ≤ C₀ * 1 := by linarith
    _ ≤ C₀ * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.one_le_rpow h1_le_n (by norm_num)) (by linarith)
    _ = C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) := by
        rw [mul_assoc, rpow_neg_half_mul_self hn_pos]
    _ ≤ α * (n : ℝ) := mul_le_mul_of_nonneg_right hα hn_pos.le

private lemma sum_incidences_lower_bound {F : Type*} [Field F]
    (A : Finset F) (L : Finset (F ≃ᵃ[F] F)) (n k : ℕ) (α : ℝ)
    (hL : L.card = k) (hinc : ∀ g ∈ L, α * (n : ℝ) ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) :
    α * (k : ℝ) * (n : ℝ) ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A) (L.map toAffineLine) : ℝ) := by
  classical
  rw [AffineSubspace.pointLineIncidences_eq_sum_lines, Finset.sum_map, Nat.cast_sum]
  simp_rw [← AffineSubspace.pointLineIncidences_singleton_right]
  calc α * (k : ℝ) * (n : ℝ) = ∑ _g ∈ L, α * (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hL]; ring
    _ ≤ ∑ g ∈ L, (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ) :=
        Finset.sum_le_sum hinc

private lemma richLines_parallel_branch {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (L L_par : Finset (F ≃ᵃ[F] F)) (n k t : ℕ) (ht : 6 ≤ t) (α D c₁ : ℝ)
    (hL_par_sub : L_par ⊆ L)
    (hL_par_dir : ∀ g ∈ L_par, ∀ h ∈ L_par,
      (toAffineLine g).direction = (toAffineLine h).direction)
    (hn : 0 < n) (hk : 0 < k) (hα : 0 < α) (hD : 0 < D) (hc₁ : c₁ = 1 / (2 ^ (2 * t) * D ^ 2))
    (hinc : ∀ g ∈ L, α * (n : ℝ) ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ))
    (hpar_step :
      (1 / 2 ^ t : ℝ) * α ^ t * (k : ℝ) ^ t * (n : ℝ) ^ t ≤
        D * (n : ℝ) ^ (t + 1) * (L_par.card : ℝ) ^ (1 / 2 : ℝ) *
          (k : ℝ) ^ (((t - 4 : ℕ) : ℝ) + 5 / 2 : ℝ)) :
    ∃ L' : Finset (F ≃ᵃ[F] F), L' ⊆ L ∧
      (∀ g ∈ L', ∀ h ∈ L', (toAffineLine g).direction = (toAffineLine h).direction) ∧
      c₁ * α ^ (2 * t) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ) ≤ (L'.card : ℝ) ∧
      c₁ * α ^ (2 * t + 2) * (k : ℝ) ^ (3 : ℕ) ≤ (E[A] : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpar_sq := pow_le_pow_left₀ (by positivity) hpar_step 2
  have hk_exp : (((t - 4 : ℕ) : ℝ) + 5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((2 * t - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hrhs_sq :
      (D * (n : ℝ) ^ (t + 1) * (L_par.card : ℝ) ^ (1 / 2 : ℝ) *
        (k : ℝ) ^ (((t - 4 : ℕ) : ℝ) + 5 / 2 : ℝ)) ^ 2 =
        D ^ 2 * (n : ℝ) ^ (2 * t + 2) * (L_par.card : ℝ) * (k : ℝ) ^ (2 * t - 3) := by
    rw [mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast ((L_par.card : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((k : ℝ) ^ (((t - 4 : ℕ) : ℝ) + 5 / 2 : ℝ)) 2,
      ← Real.rpow_mul hk_pos.le,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      hk_exp, Real.rpow_natCast]
    ring
  rw [hrhs_sq] at hpar_sq
  have hm₀_ge : c₁ * α ^ (2 * t) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ) ≤
      (L_par.card : ℝ) := by
    have hpos_den : 0 < D ^ 2 * (n : ℝ) ^ (2 * t + 2) * (k : ℝ) ^ (2 * t - 3) := by positivity
    have hk_split : (k : ℝ) ^ (3 : ℕ) * (k : ℝ) ^ (2 * t - 3) = (k : ℝ) ^ (2 * t) := by
      rw [← pow_add]; congr 1; omega
    have h2t_n : (n : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (2 * t + 2) = (n : ℝ) ^ (2 * t) := by
      rw [zpow_neg, zpow_two, show 2 * t + 2 = 2 + 2 * t by omega, pow_add]
      field_simp [hn_pos.ne']
    have hEq1 :
        (c₁ * α ^ (2 * t) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ)) *
            (D ^ 2 * (n : ℝ) ^ (2 * t + 2) * (k : ℝ) ^ (2 * t - 3)) =
          ((1 / 2 ^ t : ℝ) * α ^ t * (k : ℝ) ^ t * (n : ℝ) ^ t) ^ 2 := by
      calc _ = (c₁ * D ^ 2) * α ^ (2 * t) *
              ((n : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (2 * t + 2)) *
              ((k : ℝ) ^ (3 : ℕ) * (k : ℝ) ^ (2 * t - 3)) := by ring
        _ = (1 / 2 ^ (2 * t)) * α ^ (2 * t) * (n : ℝ) ^ (2 * t) * (k : ℝ) ^ (2 * t) := by
            rw [h2t_n, hk_split, hc₁]; field_simp [hD.ne']
        _ = _ := by ring
    exact le_of_mul_le_mul_right (hEq1.symm ▸ hpar_sq.trans_eq (by ring)) hpos_den
  have hcs := sq_mul_card_le_addEnergy_of_parallel A L_par (α * (n : ℝ))
    (by positivity) hL_par_dir (fun g hg ↦ hinc g (hL_par_sub hg))
  have hmul : (α * (n : ℝ)) ^ 2 *
      (c₁ * α ^ (2 * t) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ)) ≤
      (α * (n : ℝ)) ^ 2 * (L_par.card : ℝ) := mul_le_mul_of_nonneg_left hm₀_ge (sq_nonneg _)
  have heqE : (α * (n : ℝ)) ^ 2 *
      (c₁ * α ^ (2 * t) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ)) =
      c₁ * α ^ (2 * t + 2) * (k : ℝ) ^ (3 : ℕ) := by
    rw [zpow_neg, zpow_two, pow_add]; field_simp [hn_pos.ne']
  exact ⟨L_par, hL_par_sub, hL_par_dir, hm₀_ge, heqE ▸ hmul.trans hcs⟩

private lemma richLines_concurrent_branch {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (L L_conc : Finset (F ≃ᵃ[F] F)) (p₀ : F × F) (n k t : ℕ) (ht : 6 ≤ t)
    (α D c₃ : ℝ) (hL_conc_sub : L_conc ⊆ L) (hL_conc_pass : ∀ g ∈ L_conc, p₀ ∈ toAffineLine g)
    (hn : 0 < n) (hk : 0 < k) (hα : 0 < α) (hD : 0 < D) (hc₃ : c₃ = 1 / (2 ^ t * D))
    (h2 : 2 ≤ α * (n : ℝ))
    (hinc : ∀ g ∈ L, α * (n : ℝ) ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ))
    (hconc_step :
      (1 / 2 ^ t : ℝ) * α ^ t * (k : ℝ) ^ t * (n : ℝ) ^ t ≤
        D * (n : ℝ) ^ (t + 1) * (k : ℝ) ^ (t - 2) * (L_conc.card : ℝ)) :
    ∃ (p₀' : F × F) (L' : Finset (F ≃ᵃ[F] F)), L' ⊆ L ∧
      (∀ g ∈ L', p₀' ∈ toAffineLine g) ∧
      c₃ * α ^ t * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ) ≤ (L'.card : ℝ) ∧
      ∃ s : F,
        (c₃ / 4) * α ^ (t + 2) * (n : ℝ) * (k : ℝ) ^ (2 : ℕ) ≤ (Eₘ[A.image (· - s)] : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hM₀_ge : c₃ * α ^ t * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ) ≤ (L_conc.card : ℝ) := by
    have hpos_den : 0 < D * (n : ℝ) ^ (t + 1) * (k : ℝ) ^ (t - 2) := by positivity
    have hk_split : (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (t - 2) = (k : ℝ) ^ t := by
      rw [← pow_add]; congr 1; omega
    have hn_split : (n : ℝ) ^ (-1 : ℤ) * (n : ℝ) ^ (t + 1) = (n : ℝ) ^ t := by
      rw [zpow_neg_one, pow_succ']; field_simp [hn_pos.ne']
    have hEq1 :
        (c₃ * α ^ t * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ)) *
            (D * (n : ℝ) ^ (t + 1) * (k : ℝ) ^ (t - 2)) =
          (1 / 2 ^ t : ℝ) * α ^ t * (k : ℝ) ^ t * (n : ℝ) ^ t := by
      calc _ = (c₃ * D) * α ^ t * ((n : ℝ) ^ (-1 : ℤ) * (n : ℝ) ^ (t + 1)) *
              ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (t - 2)) := by ring
        _ = (1 / 2 ^ t : ℝ) * α ^ t * (n : ℝ) ^ t * (k : ℝ) ^ t := by
            rw [hn_split, hk_split, hc₃]; field_simp [hD.ne']
        _ = _ := by ring
    exact le_of_mul_le_mul_right (hEq1.symm ▸ hconc_step.trans_eq (by ring)) hpos_den
  have hcs := sq_half_mul_card_le_max_mulEnergy_of_concurrent A p₀ L_conc
    (α * (n : ℝ)) h2 hL_conc_pass (fun g hg ↦ hinc g (hL_conc_sub hg))
  have hmul : (α * (n : ℝ) / 2) ^ 2 *
      (c₃ * α ^ t * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ)) ≤
      (α * (n : ℝ) / 2) ^ 2 * (L_conc.card : ℝ) := mul_le_mul_of_nonneg_left hM₀_ge (sq_nonneg _)
  have heqE : (α * (n : ℝ) / 2) ^ 2 *
      (c₃ * α ^ t * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ)) =
      (c₃ / 4) * α ^ (t + 2) * (n : ℝ) * (k : ℝ) ^ (2 : ℕ) := by
    rw [zpow_neg_one, pow_add]; field_simp [hn_pos.ne']; ring
  rcases le_max_iff.mp (heqE ▸ hmul.trans hcs) with h1 | h2'
  · exact ⟨p₀, L_conc, hL_conc_sub, hL_conc_pass, hM₀_ge, p₀.1, h1⟩
  · exact ⟨p₀, L_conc, hL_conc_sub, hL_conc_pass, hM₀_ge, p₀.2, h2'⟩

private lemma richLines_branch_dichotomy {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (L : Finset (F ≃ᵃ[F] F)) (n k t : ℕ) (ht : 6 ≤ t) (α Cg K : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hL : L.card = k) (hα : 0 < α) (hCg : 0 < Cg) (hK : 0 < K)
    (h2 : 2 ≤ α * (n : ℝ))
    (hinc : ∀ g ∈ L, α * (n : ℝ) ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ))
    (hmain :
      (1 / 2 ^ t : ℝ) * α ^ t * (k : ℝ) ^ t * (n : ℝ) ^ t ≤
        Cg ^ t * (n : ℝ) ^ (t + 1) * (affineEnergy L : ℝ) * (k : ℝ) ^ (t - 4))
    (hEL : ∀ M₀ m₀ : ℕ,
      (∀ s b : F, AffineSubspace.pointLineIncidences (L.map toPoint)
        {nonVerticalLine s b} ≤ M₀) →
      (∀ c : F, AffineSubspace.pointLineIncidences (L.map toPoint)
        {verticalLine c} ≤ m₀) →
      m₀ ≤ k →
      (affineEnergy L : ℝ) ≤
        K * ((m₀ : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) + (M₀ : ℝ) * (k : ℝ) ^ 2)) :
    let D : ℝ := 2 * Cg ^ t * K
    let c₁ : ℝ := 1 / (2 ^ (2 * t) * D ^ 2)
    let c₃ : ℝ := 1 / (2 ^ t * D)
    (∃ L' : Finset (F ≃ᵃ[F] F), L' ⊆ L ∧
      (∀ g ∈ L', ∀ h ∈ L', (toAffineLine g).direction = (toAffineLine h).direction) ∧
      c₁ * α ^ (2 * t) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ) ≤ (L'.card : ℝ) ∧
      c₁ * α ^ (2 * t + 2) * (k : ℝ) ^ (3 : ℕ) ≤ (E[A] : ℝ)) ∨
    (∃ (p₀ : F × F) (L' : Finset (F ≃ᵃ[F] F)), L' ⊆ L ∧
      (∀ g ∈ L', p₀ ∈ toAffineLine g) ∧
      c₃ * α ^ t * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ) ≤ (L'.card : ℝ) ∧
      ∃ s : F,
        (c₃ / 4) * α ^ (t + 2) * (n : ℝ) * (k : ℝ) ^ (2 : ℕ) ≤
          (Eₘ[A.image (· - s)] : ℝ)) := by
  intro D c₁ c₃
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hD_pos : 0 < D := by positivity
  have hLne : L.Nonempty := Finset.card_pos.mp (hL ▸ hk)
  obtain ⟨L_par, hL_par_sub, _, hL_par_dir, hm⟩ := exists_max_parallel_subfamily hLne
  obtain ⟨p₀, L_conc, hL_conc_sub, _, hL_conc_pass, hM⟩ := exists_max_concurrent_subfamily hLne
  have hm_le_k : L_par.card ≤ k := hL ▸ Finset.card_le_card hL_par_sub
  have hcomb :
      (1 / 2 ^ t : ℝ) * α ^ t * (k : ℝ) ^ t * (n : ℝ) ^ t ≤
        Cg ^ t * K * (n : ℝ) ^ (t + 1) * (k : ℝ) ^ (t - 4) *
          ((L_par.card : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) +
            (L_conc.card : ℝ) * (k : ℝ) ^ 2) := by
    calc (1 / 2 ^ t : ℝ) * α ^ t * (k : ℝ) ^ t * (n : ℝ) ^ t
        ≤ Cg ^ t * (n : ℝ) ^ (t + 1) * (affineEnergy L : ℝ) * (k : ℝ) ^ (t - 4) := hmain
      _ = Cg ^ t * (n : ℝ) ^ (t + 1) * (k : ℝ) ^ (t - 4) * (affineEnergy L : ℝ) := by ring
      _ ≤ Cg ^ t * (n : ℝ) ^ (t + 1) * (k : ℝ) ^ (t - 4) *
            (K * ((L_par.card : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) +
              (L_conc.card : ℝ) * (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hEL L_conc.card L_par.card hM hm hm_le_k) (by positivity)
      _ = _ := by ring
  rcases le_total ((L_conc.card : ℝ) * (k : ℝ) ^ 2)
      ((L_par.card : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ)) with hbr | hbr
  · refine Or.inl (richLines_parallel_branch A L L_par n k t ht α D c₁ hL_par_sub hL_par_dir hn hk
      hα hD_pos rfl hinc ?_)
    have hkrpow : (k : ℝ) ^ (t - 4) * (k : ℝ) ^ (5 / 2 : ℝ) =
        (k : ℝ) ^ (((t - 4 : ℕ) : ℝ) + 5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (k : ℝ) (t - 4), ← Real.rpow_add hk_pos]
    calc (1 / 2 ^ t : ℝ) * α ^ t * (k : ℝ) ^ t * (n : ℝ) ^ t
        ≤ Cg ^ t * K * (n : ℝ) ^ (t + 1) * (k : ℝ) ^ (t - 4) *
            (2 * ((L_par.card : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ))) :=
          hcomb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = D * (n : ℝ) ^ (t + 1) * (L_par.card : ℝ) ^ (1 / 2 : ℝ) *
            ((k : ℝ) ^ (t - 4) * (k : ℝ) ^ (5 / 2 : ℝ)) := by dsimp [D]; ring
      _ = _ := by rw [hkrpow]
  · refine Or.inr (richLines_concurrent_branch A L L_conc p₀ n k t ht α D c₃ hL_conc_sub
      hL_conc_pass hn hk hα hD_pos rfl h2 hinc ?_)
    have hk_exp : (k : ℝ) ^ (t - 4) * (k : ℝ) ^ 2 = (k : ℝ) ^ (t - 2) := by
      rw [← pow_add]; congr 1; omega
    calc (1 / 2 ^ t : ℝ) * α ^ t * (k : ℝ) ^ t * (n : ℝ) ^ t
        ≤ Cg ^ t * K * (n : ℝ) ^ (t + 1) * (k : ℝ) ^ (t - 4) *
            (2 * ((L_conc.card : ℝ) * (k : ℝ) ^ 2)) :=
          hcomb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = D * (n : ℝ) ^ (t + 1) * ((k : ℝ) ^ (t - 4) * (k : ℝ) ^ 2) * (L_conc.card : ℝ) := by
          dsimp [D]; ring
      _ = _ := by rw [hk_exp]

end ElekesProofHelpers

/-! ### 3. Quantitative Rich-Lines Dichotomy and Elekes' Theorem -/

section RichLinesReal

/-- **Quantitative rich-lines dichotomy over `ℝ`** (`C = 12`, affine-group form): for any finite
set `A ⊆ ℝ` of size `n` and `L ⊆ ℝ ≃ᵃ[ℝ] ℝ` of size `k`, if each line in `L` meets `A × A` in at
least `α n` points with `C₀ n^{-1/2} ≤ α ≤ 1`, then either at least `c₁ α^12 n^{-2} k^3` lines in
`L` are parallel and `E^+(A) ≥ c₂ α^14 k^3`, or at least `c₃ α^6 n^{-1} k^2` lines in `L` pass
through a common point `p₀` and `E^×(A - s) ≥ c₄ α^8 n k^2` for some `s ∈ ℝ`. -/
theorem exists_const_richLines_elekes_real :
    ∃ (C₀ c₁ c₂ c₃ c₄ : ℝ), 0 < C₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (n k : ℕ) (A : Finset ℝ) (L : Finset (ℝ ≃ᵃ[ℝ] ℝ)) (α : ℝ),
        0 < n → 0 < k → A.card = n → L.card = k →
        C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ α → α ≤ 1 →
        (∀ g ∈ L, α * (n : ℝ) ≤
          (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) →
        (∃ L' : Finset (ℝ ≃ᵃ[ℝ] ℝ), L' ⊆ L ∧
          (∀ g ∈ L', ∀ h ∈ L', (toAffineLine g).direction = (toAffineLine h).direction) ∧
          c₁ * α ^ (12 : ℕ) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ) ≤ (L'.card : ℝ) ∧
          c₂ * α ^ (14 : ℕ) * (k : ℝ) ^ (3 : ℕ) ≤ (E[A] : ℝ)) ∨
        (∃ (p₀ : ℝ × ℝ) (L' : Finset (ℝ ≃ᵃ[ℝ] ℝ)), L' ⊆ L ∧
          (∀ g ∈ L', p₀ ∈ toAffineLine g) ∧
          c₃ * α ^ (6 : ℕ) * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ) ≤ (L'.card : ℝ) ∧
          ∃ s : ℝ,
            c₄ * α ^ (8 : ℕ) * (n : ℝ) * (k : ℝ) ^ (2 : ℕ) ≤
              (Eₘ[A.image (· - s)] : ℝ)) := by
  obtain ⟨Cg, hCg_pos, hgrid⟩ := exists_const_gridIncidences_le_real
  obtain ⟨K, hK_pos, haff⟩ :=
    exists_const_max_affineEnergy_prodEnergy_le_of_nonVertical_vertical.{0}
  let C₀ : ℝ := max (2 * Cg) 2
  let D : ℝ := 2 * Cg ^ 6 * K
  let c₁ : ℝ := 1 / (2 ^ 12 * D ^ 2)
  let c₃ : ℝ := 1 / (2 ^ 6 * D)
  refine ⟨C₀, c₁, c₁, c₃, c₃ / 4, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    by positivity, by positivity, by positivity, by positivity,
    fun n k A L α hn hk hA hL hα _ hinc ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hCg_le : 2 * Cg ≤ C₀ := le_max_left _ _
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hinc_tot := sum_incidences_lower_bound A L n k α hL hinc
  have hinc_ub := hgrid A A L
  rw [hA, hL] at hinc_ub
  have herr : Cg * ((n : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ)) ≤ (1 / 2 : ℝ) * α * (k : ℝ) * (n : ℝ) := by
    have h1 : Cg * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) * α := by nlinarith
    have h2 : Cg * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * α * (n : ℝ) := by
      calc Cg * (n : ℝ) ^ (1 / 2 : ℝ) = Cg * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) := by
            rw [mul_assoc, rpow_neg_half_mul_self hn_pos]
        _ ≤ (1 / 2 : ℝ) * α * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hn_pos.le
    calc Cg * ((n : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ)) = Cg * (n : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * α * (n : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right h2 hk_pos.le
      _ = (1 / 2 : ℝ) * α * (k : ℝ) * (n : ℝ) := by ring
  have hmain_inc : (1 / 2 : ℝ) * α * (k : ℝ) * (n : ℝ) ≤
      Cg * ((n : ℝ) ^ (7 / 6 : ℝ) * (affineEnergy L : ℝ) ^ (1 / 6 : ℝ) *
        (k : ℝ) ^ (1 / 3 : ℝ)) := by
    have hn76 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (7 / 6 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hle := hinc_tot.trans hinc_ub
    rw [mul_add, hn76] at hle
    linarith
  have hpow6 := pow_le_pow_left₀ (by positivity) hmain_inc 6
  have hrhs6 :
      (Cg * ((n : ℝ) ^ (7 / 6 : ℝ) * (affineEnergy L : ℝ) ^ (1 / 6 : ℝ) *
        (k : ℝ) ^ (1 / 3 : ℝ))) ^ 6 =
      Cg ^ 6 * (n : ℝ) ^ 7 * (affineEnergy L : ℝ) * (k : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ (7 / 6 : ℝ)) 6, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast ((affineEnergy L : ℝ) ^ (1 / 6 : ℝ)) 6,
      ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((k : ℝ) ^ (1 / 3 : ℝ)) 6, ← Real.rpow_mul hk_pos.le]
    norm_num; ring
  have hlhs6 : ((1 / 2 : ℝ) * α * (k : ℝ) * (n : ℝ)) ^ 6 =
      (1 / 2 ^ 6 : ℝ) * α ^ 6 * (k : ℝ) ^ 6 * (n : ℝ) ^ 6 := by ring
  rw [hlhs6, hrhs6] at hpow6
  exact richLines_branch_dichotomy A L n k 6 le_rfl α Cg K hn hk hL hα_pos hCg_pos hK_pos
    (two_le_alpha_mul_n hn (le_max_right _ _) hα) hinc hpow6 fun M₀ m₀ hM hm _ ↦ by
      have hE := haff ℝ 0 L M₀ m₀ hM hm (fun h0 ↦ absurd rfl h0)
      rw [hL] at hE
      exact le_trans (le_max_left (affineEnergy L : ℝ) (prodEnergy L : ℝ)) hE

end RichLinesReal

section RichLinesZMod

/-- **Quantitative rich-lines dichotomy over `ZMod p`** (`C = 16`, affine-group form): for any
prime `p`, finite set `A ⊆ ZMod p` of size `n`, and `L ⊆ ZMod p ≃ᵃ[ZMod p] ZMod p` of size `k`,
if each line in `L` meets `A × A` in at least `α n` points with `C₀ n^{-1/2} ≤ α ≤ 1` and
`p ≥ C₀ max {k, α^{-2} n}`, then either at least `c₁ α^16 n^{-2} k^3` lines in `L` are parallel
and `E^+(A) ≥ c₂ α^18 k^3`, or at least `c₃ α^8 n^{-1} k^2` lines in `L` pass through a common
point `p₀` and `E^×(A - s) ≥ c₄ α^10 n k^2` for some `s ∈ ZMod p`. -/
theorem exists_const_richLines_elekes_zmod :
    ∃ (C₀ c₁ c₂ c₃ c₄ : ℝ), 0 < C₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (A : Finset (ZMod p))
        (L : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)) (α : ℝ),
        0 < n → 0 < k → A.card = n → L.card = k →
        C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ α → α ≤ 1 →
        C₀ * max (k : ℝ) (α ^ (-2 : ℝ) * (n : ℝ)) ≤ (p : ℝ) →
        (∀ g ∈ L, α * (n : ℝ) ≤
          (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) →
        (∃ L' : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p), L' ⊆ L ∧
          (∀ g ∈ L', ∀ h ∈ L', (toAffineLine g).direction = (toAffineLine h).direction) ∧
          c₁ * α ^ (16 : ℕ) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ) ≤ (L'.card : ℝ) ∧
          c₂ * α ^ (18 : ℕ) * (k : ℝ) ^ (3 : ℕ) ≤ (E[A] : ℝ)) ∨
        (∃ (p₀ : ZMod p × ZMod p) (L' : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)), L' ⊆ L ∧
          (∀ g ∈ L', p₀ ∈ toAffineLine g) ∧
          c₃ * α ^ (8 : ℕ) * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ) ≤ (L'.card : ℝ) ∧
          ∃ s : ZMod p,
            c₄ * α ^ (10 : ℕ) * (n : ℝ) * (k : ℝ) ^ (2 : ℕ) ≤
              (Eₘ[A.image (· - s)] : ℝ)) := by
  obtain ⟨Cg, hCg_pos, hgrid⟩ := exists_const_gridIncidences_le_zmod
  obtain ⟨K, hK_pos, haff⟩ :=
    exists_const_max_affineEnergy_prodEnergy_le_of_nonVertical_vertical.{0}
  let C₀ : ℝ := max 2 (max (2 * Cg) ((2 * Cg) ^ 2))
  let D : ℝ := 2 * Cg ^ 8 * K
  let c₁ : ℝ := 1 / (2 ^ 16 * D ^ 2)
  let c₃ : ℝ := 1 / (2 ^ 8 * D)
  refine ⟨C₀, c₁, c₁, c₃, c₃ / 4, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    by positivity, by positivity, by positivity, by positivity,
    fun p _ n k A L α hn hk hA hL hα _ hp hinc ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h2C₀ : 2 ≤ C₀ := le_max_left _ _
  have hCg_le : 2 * Cg ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hCg_sq_le : (2 * Cg) ^ 2 ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hk_le_p : k ≤ p := by
    have hk_real : (k : ℝ) ≤ (p : ℝ) := by
      calc (k : ℝ) ≤ C₀ * (k : ℝ) := le_mul_of_one_le_left hk_pos.le (by linarith)
        _ ≤ C₀ * max (k : ℝ) (α ^ (-2 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        _ ≤ (p : ℝ) := hp
    exact_mod_cast hk_real
  have hinc_tot := sum_incidences_lower_bound A L n k α hL hinc
  have hinc_ub := hgrid p A A L
  rw [hA, hL] at hinc_ub
  have hsqrt_le : Real.sqrt (max 1 ((n : ℝ) ^ 2 / (p : ℝ))) ≤
      α * (n : ℝ) ^ (1 / 2 : ℝ) / (2 * Cg) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, max_le ?_ ?_⟩
    · have h1 : 1 ≤ α * (n : ℝ) ^ (1 / 2 : ℝ) / (2 * Cg) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        calc 2 * Cg ≤ C₀ := hCg_le
          _ = C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
          _ ≤ α * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hα (by positivity)
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ (α * (n : ℝ) ^ (1 / 2 : ℝ) / (2 * Cg)) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
    · have hp_bound : (2 * Cg) ^ 2 * (α ^ 2)⁻¹ * (n : ℝ) ≤ (p : ℝ) := by
        calc (2 * Cg) ^ 2 * (α ^ 2)⁻¹ * (n : ℝ)
            ≤ C₀ * (α ^ 2)⁻¹ * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCg_sq_le (by positivity))
                hn_pos.le
          _ = C₀ * (α ^ (-2 : ℝ) * (n : ℝ)) := by
              rw [mul_assoc, rpow_neg_two_eq_inv_sq hα_pos]
          _ ≤ C₀ * max (k : ℝ) (α ^ (-2 : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
          _ ≤ (p : ℝ) := hp
      have hrhs_sq : (α * (n : ℝ) ^ (1 / 2 : ℝ) / (2 * Cg)) ^ 2 =
          α ^ 2 * (n : ℝ) / (2 * Cg) ^ 2 := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hn_pos.le]
        norm_num
      rw [hrhs_sq, div_le_div_iff₀ hp_pos (by positivity)]
      calc (n : ℝ) ^ 2 * (2 * Cg) ^ 2
          = α ^ 2 * (n : ℝ) * ((2 * Cg) ^ 2 * (α ^ 2)⁻¹ * (n : ℝ)) := by
            field_simp [hα_pos.ne']
        _ ≤ α ^ 2 * (n : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hp_bound (by positivity)
  have herr : Cg * ((n : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) *
      Real.sqrt (max 1 ((n : ℝ) ^ 2 / (p : ℝ)))) ≤ (1 / 2 : ℝ) * α * (k : ℝ) * (n : ℝ) := by
    calc Cg * ((n : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) * Real.sqrt (max 1 ((n : ℝ) ^ 2 / (p : ℝ))))
        ≤ Cg * ((n : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) * (α * (n : ℝ) ^ (1 / 2 : ℝ) / (2 * Cg))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hCg_pos.le
      _ = (1 / 2 : ℝ) * α * (k : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
          field_simp [hCg_pos.ne']
      _ = (1 / 2 : ℝ) * α * (k : ℝ) * (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  have hmain_inc : (1 / 2 : ℝ) * α * (k : ℝ) * (n : ℝ) ≤
      Cg * ((n : ℝ) ^ (9 / 8 : ℝ) * (affineEnergy L : ℝ) ^ (1 / 8 : ℝ) *
        (k : ℝ) ^ (1 / 2 : ℝ)) := by
    have hn98 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) = (n : ℝ) ^ (9 / 8 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hle := hinc_tot.trans hinc_ub
    rw [mul_add, hn98] at hle
    linarith
  have hpow8 := pow_le_pow_left₀ (by positivity) hmain_inc 8
  have hrhs8 :
      (Cg * ((n : ℝ) ^ (9 / 8 : ℝ) * (affineEnergy L : ℝ) ^ (1 / 8 : ℝ) *
        (k : ℝ) ^ (1 / 2 : ℝ))) ^ 8 =
      Cg ^ 8 * (n : ℝ) ^ 9 * (affineEnergy L : ℝ) * (k : ℝ) ^ 4 := by
    rw [mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast ((affineEnergy L : ℝ) ^ (1 / 8 : ℝ)) 8,
      ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((k : ℝ) ^ (1 / 2 : ℝ)) 8, ← Real.rpow_mul hk_pos.le]
    norm_num; ring
  have hlhs8 : ((1 / 2 : ℝ) * α * (k : ℝ) * (n : ℝ)) ^ 8 =
      (1 / 2 ^ 8 : ℝ) * α ^ 8 * (k : ℝ) ^ 8 * (n : ℝ) ^ 8 := by ring
  rw [hlhs8, hrhs8] at hpow8
  exact richLines_branch_dichotomy A L n k 8 (by omega) α Cg K hn hk hL hα_pos hCg_pos hK_pos
    (two_le_alpha_mul_n hn h2C₀ hα) hinc hpow8 fun M₀ m₀ hM hm hm₀k ↦ by
      have hm₀p : m₀ * L.card ≤ p ^ 2 := by
        rw [hL, sq]; exact Nat.mul_le_mul (hm₀k.trans hk_le_p) hk_le_p
      have hE := haff (ZMod p) p L M₀ m₀ hM hm (fun _ ↦ hm₀p)
      rw [hL] at hE
      exact le_trans (le_max_left (affineEnergy L : ℝ) (prodEnergy L : ℝ)) hE

end RichLinesZMod

section ElekesReal

/-- **Elekes' theorem on rich lines in grids** (affine-group form): there exist absolute constants
`C > 0` and `c > 0` (explicitly `C = 12`) such that for any positive integer `n`, `α ∈ (0, 1)`,
finite set `A ⊆ ℝ` of size `n`, and `n` lines in `ℝ ≃ᵃ[ℝ] ℝ` each meeting `A × A` in at least
`α n` points, either at least `c α^C n` of these lines are parallel, or at least `c α^C n` of
these lines pass through a common point `p₀`. -/
theorem exists_const_elekes_real :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (A : Finset ℝ) (L : Finset (ℝ ≃ᵃ[ℝ] ℝ)) (α : ℝ),
        0 < n → 0 < α → α < 1 → A.card = n → L.card = n →
        (∀ g ∈ L, α * (n : ℝ) ≤
          (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) →
        (∃ L' : Finset (ℝ ≃ᵃ[ℝ] ℝ), L' ⊆ L ∧
          (∀ g ∈ L', ∀ h ∈ L', (toAffineLine g).direction = (toAffineLine h).direction) ∧
          c * α ^ C * (n : ℝ) ≤ (L'.card : ℝ)) ∨
        (∃ (p₀ : ℝ × ℝ) (L' : Finset (ℝ ≃ᵃ[ℝ] ℝ)), L' ⊆ L ∧
          (∀ g ∈ L', p₀ ∈ toAffineLine g) ∧
          c * α ^ C * (n : ℝ) ≤ (L'.card : ℝ)) := by
  obtain ⟨C₀, c₁, c₂, c₃, c₄, hC₀, hc₁, _, hc₃, _, hrich⟩ := exists_const_richLines_elekes_real
  let c : ℝ := min c₁ (min c₃ (C₀ ^ (-12 : ℤ)))
  refine ⟨(12 : ℝ), c, by norm_num, lt_min hc₁ (lt_min hc₃ (zpow_pos hC₀ _)),
    fun n A L α hn hα0 hα1 hA hL hinc ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα12 : α ^ (12 : ℝ) = α ^ (12 : ℕ) := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  by_cases hthresh : C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ α
  · rcases hrich n n A L α hn hn hA hL hthresh hα1.le hinc with
      ⟨L', hL'sub, hL'dir, hL'card, _⟩ | ⟨p₀, L', hL'sub, hL'pass, hL'card, _⟩
    · refine Or.inl ⟨L', hL'sub, hL'dir, ?_⟩
      have hEq : (n : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (3 : ℕ) = (n : ℝ) := by
        rw [zpow_neg, zpow_two]; field_simp [hn_pos.ne']
      calc c * α ^ (12 : ℝ) * (n : ℝ)
          ≤ c₁ * α ^ (12 : ℕ) * (n : ℝ) := by
            rw [hα12]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hα0.le _)) hn_pos.le
        _ = c₁ * α ^ (12 : ℕ) * ((n : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (3 : ℕ)) := by rw [hEq]
        _ ≤ (L'.card : ℝ) := by simpa [mul_assoc] using hL'card
    · refine Or.inr ⟨p₀, L', hL'sub, hL'pass, ?_⟩
      have hEq : (n : ℝ) ^ (-1 : ℤ) * (n : ℝ) ^ (2 : ℕ) = (n : ℝ) := by
        rw [zpow_neg_one]; field_simp [hn_pos.ne']
      calc c * α ^ (12 : ℝ) * (n : ℝ)
          ≤ c₃ * α ^ (6 : ℕ) * (n : ℝ) := by
            rw [hα12]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul ((min_le_right _ _).trans (min_le_left _ _))
                (pow_le_pow_of_le_one hα0.le hα1.le (by omega)) (by positivity) hc₃.le)
              hn_pos.le
        _ = c₃ * α ^ (6 : ℕ) * ((n : ℝ) ^ (-1 : ℤ) * (n : ℝ) ^ (2 : ℕ)) := by rw [hEq]
        _ ≤ (L'.card : ℝ) := by simpa [mul_assoc] using hL'card
  · push Not at hthresh
    obtain ⟨g₀, hg₀⟩ := Finset.card_pos.mp (hL ▸ hn)
    refine Or.inl ⟨{g₀}, Finset.singleton_subset_iff.mpr hg₀,
      fun g hg h hh ↦ by rw [Finset.mem_singleton] at hg hh; rw [hg, hh], ?_⟩
    rw [Finset.card_singleton, Nat.cast_one]
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hα_mul_half : α * (n : ℝ) ^ (1 / 2 : ℝ) ≤ C₀ := by
      calc α * (n : ℝ) ^ (1 / 2 : ℝ)
          ≤ (C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hthresh.le (by positivity)
        _ = C₀ := by rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
    have hα_sq_n : α ^ 2 * (n : ℝ) ≤ C₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hα_mul_half 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le] at hsq
      norm_num at hsq; exact hsq
    have hα12_n6 : α ^ (12 : ℕ) * (n : ℝ) ^ 6 ≤ C₀ ^ 12 := by
      have hp6 := pow_le_pow_left₀ (by positivity) hα_sq_n 6
      rw [mul_pow, ← pow_mul, ← pow_mul] at hp6; exact hp6
    have hn_le_n6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := by
      simpa using pow_le_pow_right₀ h1_le_n (by omega : 1 ≤ 6)
    have hα12_n : α ^ (12 : ℝ) * (n : ℝ) ≤ C₀ ^ 12 := by
      rw [hα12]
      exact (mul_le_mul_of_nonneg_left hn_le_n6 (pow_nonneg hα0.le _)).trans hα12_n6
    calc c * α ^ (12 : ℝ) * (n : ℝ)
        ≤ C₀ ^ (-12 : ℤ) * (α ^ (12 : ℝ) * (n : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
            (by positivity)
      _ ≤ C₀ ^ (-12 : ℤ) * C₀ ^ 12 := mul_le_mul_of_nonneg_left hα12_n (by positivity)
      _ = 1 := by rw [← zpow_natCast C₀ 12, ← zpow_add₀ hC₀.ne']; norm_num

end ElekesReal

/-! ### 4. Geometric Line-Family Formulations -/

section GeometricLines

private lemma map_parallel_subfamily {F : Type*} [Field F]
    {L : Finset (AffineSubspace F (F × F))}
    (hlines : ∀ ℓ ∈ L, Module.finrank F ℓ.direction = 1 ∧
      ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ)
    {L'_eq : Finset (F ≃ᵃ[F] F)} (hsub : L'_eq ⊆ linePreimage L)
    (hdir : ∀ g ∈ L'_eq, ∀ h ∈ L'_eq,
      (toAffineLine g).direction = (toAffineLine h).direction) :
    let L' := L'_eq.map toAffineLine
    L' ⊆ L ∧ (∀ ℓ₁ ∈ L', ∀ ℓ₂ ∈ L', ℓ₁.direction = ℓ₂.direction) ∧
      (L'.card : ℝ) = (L'_eq.card : ℝ) := by
  refine ⟨(Finset.map_subset_map.mpr hsub).trans_eq (map_toAffineLine_linePreimage hlines),
    fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ ?_, by simp⟩
  obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_map.mp hℓ₁
  obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_map.mp hℓ₂
  exact hdir g₁ hg₁ g₂ hg₂

private lemma map_concurrent_subfamily {F : Type*} [Field F]
    {L : Finset (AffineSubspace F (F × F))}
    (hlines : ∀ ℓ ∈ L, Module.finrank F ℓ.direction = 1 ∧
      ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ)
    {p₀ : F × F} {L'_eq : Finset (F ≃ᵃ[F] F)} (hsub : L'_eq ⊆ linePreimage L)
    (hpass : ∀ g ∈ L'_eq, p₀ ∈ toAffineLine g) :
    let L' := L'_eq.map toAffineLine
    L' ⊆ L ∧ (∀ ℓ ∈ L', p₀ ∈ ℓ) ∧ (L'.card : ℝ) = (L'_eq.card : ℝ) := by
  refine ⟨(Finset.map_subset_map.mpr hsub).trans_eq (map_toAffineLine_linePreimage hlines),
    fun ℓ hℓ ↦ ?_, by simp⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hℓ
  exact hpass g hg

/-- **Quantitative rich-lines dichotomy over `ℝ`** (`C = 12`, geometric line-family form): for any
finite set `A ⊆ ℝ` of size `n` and finite family `L` of `k` `1`-dimensional non-vertical,
non-horizontal affine lines in `ℝ × ℝ`, each meeting `A × A` in at least `α n` points with
`C₀ n^{-1/2} ≤ α ≤ 1`, either at least `c₁ α^12 n^{-2} k^3` lines in `L` are parallel and
`E^+(A) ≥ c₂ α^14 k^3`, or at least `c₃ α^6 n^{-1} k^2` lines in `L` pass through a common point
`p₀` and `E^×(A - s) ≥ c₄ α^8 n k^2` for some `s ∈ ℝ`. -/
theorem exists_const_richLines_elekes_lines_real :
    ∃ (C₀ c₁ c₂ c₃ c₄ : ℝ), 0 < C₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (n k : ℕ) (A : Finset ℝ) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))) (α : ℝ),
        0 < n → 0 < k → A.card = n → L.card = k →
        (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 ∧
          ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) →
        C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ α → α ≤ 1 →
        (∀ ℓ ∈ L, α * (n : ℝ) ≤ (AffineSubspace.pointLineIncidences (A ×ˢ A) {ℓ} : ℝ)) →
        (∃ L' : Finset (AffineSubspace ℝ (ℝ × ℝ)), L' ⊆ L ∧
          (∀ ℓ₁ ∈ L', ∀ ℓ₂ ∈ L', ℓ₁.direction = ℓ₂.direction) ∧
          c₁ * α ^ (12 : ℕ) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ) ≤ (L'.card : ℝ) ∧
          c₂ * α ^ (14 : ℕ) * (k : ℝ) ^ (3 : ℕ) ≤ (E[A] : ℝ)) ∨
        (∃ (p₀ : ℝ × ℝ) (L' : Finset (AffineSubspace ℝ (ℝ × ℝ))), L' ⊆ L ∧
          (∀ ℓ ∈ L', p₀ ∈ ℓ) ∧
          c₃ * α ^ (6 : ℕ) * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ) ≤ (L'.card : ℝ) ∧
          ∃ s : ℝ,
            c₄ * α ^ (8 : ℕ) * (n : ℝ) * (k : ℝ) ^ (2 : ℕ) ≤
              (Eₘ[A.image (· - s)] : ℝ)) := by
  obtain ⟨C₀, c₁, c₂, c₃, c₄, hC₀, hc₁, hc₂, hc₃, hc₄, hrich⟩ :=
    exists_const_richLines_elekes_real
  refine ⟨C₀, c₁, c₂, c₃, c₄, hC₀, hc₁, hc₂, hc₃, hc₄,
    fun n k A L α hn hk hA hL hlines hα0 hα1 hinc ↦ ?_⟩
  rcases hrich n k A (linePreimage L) α hn hk hA ((card_linePreimage_eq hlines).trans hL) hα0 hα1
      (fun g hg ↦ hinc _ (mem_linePreimage_iff.mp hg)) with
    ⟨L'_eq, hL'sub, hL'dir, hL'card, hE⟩ |
    ⟨p₀, L'_eq, hL'sub, hL'pass, hL'card, s, hE⟩
  · obtain ⟨hsub, hdir, hcard⟩ := map_parallel_subfamily hlines hL'sub hL'dir
    exact Or.inl ⟨_, hsub, hdir, hcard ▸ hL'card, hE⟩
  · obtain ⟨hsub, hpass, hcard⟩ := map_concurrent_subfamily hlines hL'sub hL'pass
    exact Or.inr ⟨p₀, _, hsub, hpass, hcard ▸ hL'card, s, hE⟩

/-- **Quantitative rich-lines dichotomy over `ZMod p`** (`C = 16`, geometric line-family form): for
any prime `p`, finite set `A ⊆ ZMod p` of size `n`, and finite family `L` of `k` `1`-dimensional
non-vertical, non-horizontal affine lines in `ZMod p × ZMod p`, each meeting `A × A` in at least
`α n` points with `C₀ n^{-1/2} ≤ α ≤ 1` and `p ≥ C₀ max {k, α^{-2} n}`, either at least
`c₁ α^16 n^{-2} k^3` lines in `L` are parallel and `E^+(A) ≥ c₂ α^18 k^3`, or at least
`c₃ α^8 n^{-1} k^2` lines in `L` pass through a common point `p₀` and `E^×(A - s) ≥ c₄ α^10 n k^2`
for some `s ∈ ZMod p`. -/
theorem exists_const_richLines_elekes_lines_zmod :
    ∃ (C₀ c₁ c₂ c₃ c₄ : ℝ), 0 < C₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (A : Finset (ZMod p))
        (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))) (α : ℝ),
        0 < n → 0 < k → A.card = n → L.card = k →
        (∀ ℓ ∈ L, Module.finrank (ZMod p) ℓ.direction = 1 ∧
          ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) →
        C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ α → α ≤ 1 →
        C₀ * max (k : ℝ) (α ^ (-2 : ℝ) * (n : ℝ)) ≤ (p : ℝ) →
        (∀ ℓ ∈ L, α * (n : ℝ) ≤ (AffineSubspace.pointLineIncidences (A ×ˢ A) {ℓ} : ℝ)) →
        (∃ L' : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p)), L' ⊆ L ∧
          (∀ ℓ₁ ∈ L', ∀ ℓ₂ ∈ L', ℓ₁.direction = ℓ₂.direction) ∧
          c₁ * α ^ (16 : ℕ) * (n : ℝ) ^ (-2 : ℤ) * (k : ℝ) ^ (3 : ℕ) ≤ (L'.card : ℝ) ∧
          c₂ * α ^ (18 : ℕ) * (k : ℝ) ^ (3 : ℕ) ≤ (E[A] : ℝ)) ∨
        (∃ (p₀ : ZMod p × ZMod p) (L' : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
          L' ⊆ L ∧ (∀ ℓ ∈ L', p₀ ∈ ℓ) ∧
          c₃ * α ^ (8 : ℕ) * (n : ℝ) ^ (-1 : ℤ) * (k : ℝ) ^ (2 : ℕ) ≤ (L'.card : ℝ) ∧
          ∃ s : ZMod p,
            c₄ * α ^ (10 : ℕ) * (n : ℝ) * (k : ℝ) ^ (2 : ℕ) ≤
              (Eₘ[A.image (· - s)] : ℝ)) := by
  obtain ⟨C₀, c₁, c₂, c₃, c₄, hC₀, hc₁, hc₂, hc₃, hc₄, hrich⟩ :=
    exists_const_richLines_elekes_zmod
  refine ⟨C₀, c₁, c₂, c₃, c₄, hC₀, hc₁, hc₂, hc₃, hc₄,
    fun p _ n k A L α hn hk hA hL hlines hα0 hα1 hp hinc ↦ ?_⟩
  rcases hrich p n k A (linePreimage L) α hn hk hA ((card_linePreimage_eq hlines).trans hL)
      hα0 hα1 hp (fun g hg ↦ hinc _ (mem_linePreimage_iff.mp hg)) with
    ⟨L'_eq, hL'sub, hL'dir, hL'card, hE⟩ |
    ⟨p₀, L'_eq, hL'sub, hL'pass, hL'card, s, hE⟩
  · obtain ⟨hsub, hdir, hcard⟩ := map_parallel_subfamily hlines hL'sub hL'dir
    exact Or.inl ⟨_, hsub, hdir, hcard ▸ hL'card, hE⟩
  · obtain ⟨hsub, hpass, hcard⟩ := map_concurrent_subfamily hlines hL'sub hL'pass
    exact Or.inr ⟨p₀, _, hsub, hpass, hcard ▸ hL'card, s, hE⟩

/-- **Elekes' theorem on rich lines in grids** (geometric line-family form): there exist absolute
constants `C > 0` and `c > 0` such that for any positive integer `n`, `α ∈ (0, 1)`, finite set
`A ⊆ ℝ` of size `n`, and finite family `L` of `n` `1`-dimensional non-vertical, non-horizontal
affine lines in `ℝ × ℝ`, each meeting `A × A` in at least `α n` points, either at least `c α^C n`
lines in `L` are parallel, or at least `c α^C n` lines in `L` pass through a common point
`p₀`. -/
theorem exists_const_elekes_lines_real :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (A : Finset ℝ) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))) (α : ℝ),
        0 < n → 0 < α → α < 1 → A.card = n → L.card = n →
        (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 ∧
          ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) →
        (∀ ℓ ∈ L, α * (n : ℝ) ≤ (AffineSubspace.pointLineIncidences (A ×ˢ A) {ℓ} : ℝ)) →
        (∃ L' : Finset (AffineSubspace ℝ (ℝ × ℝ)), L' ⊆ L ∧
          (∀ ℓ₁ ∈ L', ∀ ℓ₂ ∈ L', ℓ₁.direction = ℓ₂.direction) ∧
          c * α ^ C * (n : ℝ) ≤ (L'.card : ℝ)) ∨
        (∃ (p₀ : ℝ × ℝ) (L' : Finset (AffineSubspace ℝ (ℝ × ℝ))), L' ⊆ L ∧
          (∀ ℓ ∈ L', p₀ ∈ ℓ) ∧
          c * α ^ C * (n : ℝ) ≤ (L'.card : ℝ)) := by
  obtain ⟨C, c, hC, hc, helekes⟩ := exists_const_elekes_real
  refine ⟨C, c, hC, hc, fun n A L α hn hα0 hα1 hA hL hlines hinc ↦ ?_⟩
  rcases helekes n A (linePreimage L) α hn hα0 hα1 hA ((card_linePreimage_eq hlines).trans hL)
      (fun g hg ↦ hinc _ (mem_linePreimage_iff.mp hg)) with
    ⟨L'_eq, hL'sub, hL'dir, hL'card⟩ | ⟨p₀, L'_eq, hL'sub, hL'pass, hL'card⟩
  · obtain ⟨hsub, hdir, hcard⟩ := map_parallel_subfamily hlines hL'sub hL'dir
    exact Or.inl ⟨_, hsub, hdir, hcard ▸ hL'card⟩
  · obtain ⟨hsub, hpass, hcard⟩ := map_concurrent_subfamily hlines hL'sub hL'pass
    exact Or.inr ⟨p₀, _, hsub, hpass, hcard ▸ hL'card⟩

end GeometricLines

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private lemma threshold_half_witness (C₀ : ℝ) :
    let m : ℕ := Nat.ceil (2 * max C₀ 0 ^ 2) + 1
    C₀ * ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) := by
  intro m
  have hm_ge : 2 * max C₀ 0 ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hmul_sq : (2 * max C₀ 0) ^ 2 ≤ (((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num; linarith
  have hC₀_half : C₀ ≤ (1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    have h2m := le_of_sq_le_sq hmul_sq (by positivity)
    linarith [le_max_left C₀ 0]
  calc C₀ * ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ ((1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
          ((2 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hC₀_half (by positivity)
    _ = 1 / 2 := by rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num

private lemma richLines_three_witness_field {F : Type*} [Field F] [DecidableEq F]
    (m : ℕ) (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0)
    (hinj : ∀ i j : ℕ, i < 2 * m → j < 2 * m → (i : F) = (j : F) → i = j) :
    let A : Finset F := (Finset.range (2 * m)).image ((↑) : ℕ → F)
    let g₁ : F ≃ᵃ[F] F := ofSlopeIntercept 1 0
    let g₂ : F ≃ᵃ[F] F := ofSlopeIntercept 1 (m : F)
    let g₃ : F ≃ᵃ[F] F := ofSlopeIntercept (-1 : Fˣ) ((2 * m - 1 : ℕ) : F)
    let L : Finset (F ≃ᵃ[F] F) := {g₁, g₂, g₃}
    A.card = 2 * m ∧ L.card = 3 ∧
      (∃ g ∈ L, ∃ h ∈ L, g * h ≠ h * g) ∧
      (¬ ∀ g ∈ L, ∀ h ∈ L, (toAffineLine g).direction = (toAffineLine h).direction) ∧
      (¬ ∃ p₀ : F × F, ∀ g ∈ L, p₀ ∈ toAffineLine g) ∧
      (∀ ℓ ∈ L.map toAffineLine, Module.finrank F ℓ.direction = 1 ∧
        ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) ∧
      (∀ g ∈ L, ((1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ)) ≤
        (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) := by
  classical
  intro A g₁ g₂ g₃ L
  have hA : A.card = 2 * m := by
    rw [Finset.card_image_of_injOn fun i hi j hj heq ↦
      hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq, Finset.card_range]
  have hm_ne0 : (m : F) ≠ 0 := fun h0 ↦ by
    have heq := hinj m 0 (by omega) (by omega) (by simpa using h0); omega
  have h1_ne_neg1 : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  have hg₁₂ : g₁ ≠ g₂ := fun h ↦
    hm_ne0 ((by simpa [g₁, g₂] using congrArg intercept h) : (0 : F) = m).symm
  have hg₁₃ : g₁ ≠ g₃ := fun h ↦
    h1_ne_neg1 (by simpa [g₁, g₃] using congrArg (fun g : F ≃ᵃ[F] F ↦ (slope g : F)) h)
  have hg₂₃ : g₂ ≠ g₃ := fun h ↦
    h1_ne_neg1 (by simpa [g₂, g₃] using congrArg (fun g : F ≃ᵃ[F] F ↦ (slope g : F)) h)
  have hL : L.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hg₁₂, hg₁₃]), Finset.card_pair hg₂₃]
  have hnc : ∃ g ∈ L, ∃ h ∈ L, g * h ≠ h * g := by
    refine ⟨g₂, by simp [L], g₃, by simp [L], fun h ↦ ?_⟩
    have hi := congrArg intercept h
    simp only [g₂, g₃, intercept_mul, slope_ofSlopeIntercept, intercept_ofSlopeIntercept,
      Units.val_one, Units.val_neg, one_mul, neg_mul] at hi
    have h2m : (2 : F) * (m : F) = 0 := by linear_combination hi
    rcases mul_eq_zero.mp h2m with h20 | hm0
    · exact h2 h20
    · exact hm_ne0 hm0
  have hnot_par : ¬ ∀ g ∈ L, ∀ h ∈ L, (toAffineLine g).direction = (toAffineLine h).direction := by
    intro hpar
    have hdir := hpar g₁ (by simp [L]) g₃ (by simp [L])
    rw [direction_toAffineLine_eq_iff] at hdir
    have hval := congrArg Units.val hdir
    simp only [g₁, g₃, slope_ofSlopeIntercept, Units.val_one, Units.val_neg] at hval
    exact h1_ne_neg1 hval
  have hnot_conc : ¬ ∃ p₀ : F × F, ∀ g ∈ L, p₀ ∈ toAffineLine g := by
    rintro ⟨p₀, hp₀⟩
    have h1 := (mem_toAffineLine_iff g₁ p₀).mp (hp₀ g₁ (by simp [L]))
    have h2' := (mem_toAffineLine_iff g₂ p₀).mp (hp₀ g₂ (by simp [L]))
    simp only [g₁, g₂, ofSlopeIntercept_apply, Units.val_one, one_mul, add_zero] at h1 h2'
    have h0 : p₀.1 + 0 = p₀.1 + (m : F) := by simpa using h1.symm.trans h2'
    exact hm_ne0 (add_left_cancel h0).symm
  have hlines : ∀ ℓ ∈ L.map toAffineLine, Module.finrank F ℓ.direction = 1 ∧
      ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ := by
    intro ℓ hℓ; obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hℓ
    exact ⟨finrank_direction_toAffineLine g, not_isVerticalLine_toAffineLine g,
      not_isHorizontalLine_toAffineLine g⟩
  have hinc : ∀ g ∈ L, ((1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ)) ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ) := by
    have hm_le : ((1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ)) ≤ (m : ℝ) := by push_cast; linarith
    have h2m_le : ((1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ)) ≤ ((2 * m : ℕ) : ℝ) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; linarith
    intro g hg
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hg
    rw [AffineSubspace.pointLineIncidences_singleton_right]
    rcases hg with rfl | rfl | rfl
    · refine h2m_le.trans (Nat.cast_le.mpr ?_)
      rw [← Finset.card_range (2 * m)]
      refine Finset.card_le_card_of_injOn (fun i ↦ ((i : F), (i : F)))
        (fun i hi ↦ ?_) (fun i hi j hj heq ↦
          hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (Prod.mk.inj heq).1)
      have hmem : (i : F) ∈ A := Finset.mem_image_of_mem _ hi
      simp [g₁, hmem]
    · refine hm_le.trans (Nat.cast_le.mpr ?_)
      rw [← Finset.card_range m]
      refine Finset.card_le_card_of_injOn (fun i ↦ ((i : F), ((i + m : ℕ) : F)))
        (fun i hi ↦ ?_) (fun i hi j hj heq ↦
          hinj i j (by have := Finset.mem_range.mp hi; omega)
            (by have := Finset.mem_range.mp hj; omega) (Prod.mk.inj heq).1)
      have hi' := Finset.mem_range.mp hi
      have hm₁ : (i : F) ∈ A := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      have hm₂ : ((i + m : ℕ) : F) ∈ A :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_toAffineLine_iff, g₂,
        ofSlopeIntercept_apply, Units.val_one, one_mul]
      exact ⟨⟨hm₁, hm₂⟩, by push_cast; rfl⟩
    · refine h2m_le.trans (Nat.cast_le.mpr ?_)
      rw [← Finset.card_range (2 * m)]
      refine Finset.card_le_card_of_injOn (fun i ↦ ((i : F), ((2 * m - 1 - i : ℕ) : F)))
        (fun i hi ↦ ?_) (fun i hi j hj heq ↦
          hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (Prod.mk.inj heq).1)
      have hi' := Finset.mem_range.mp hi
      have hm₁ : (i : F) ∈ A := Finset.mem_image_of_mem _ hi
      have hm₂ : ((2 * m - 1 - i : ℕ) : F) ∈ A :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_toAffineLine_iff, g₃,
        ofSlopeIntercept_apply, Units.val_neg, Units.val_one, neg_mul, one_mul]
      have hcast : ((2 * m - 1 - i : ℕ) : F) + (i : F) = ((2 * m - 1 : ℕ) : F) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : i ≤ 2 * m - 1)]
      exact ⟨⟨hm₁, hm₂⟩, by linear_combination hcast⟩
  exact ⟨hA, hL, hnc, hnot_par, hnot_conc, hlines, hinc⟩

/-- Concrete non-vacuity witness over `ℝ` for every threshold `C₀ > 0`: there exist `n, k`, a
subset `A ⊆ ℝ` of size `n`, and a non-parallel, non-concurrent, non-commuting family
`L ⊆ ℝ ≃ᵃ[ℝ] ℝ` of `3` lines satisfying all hypotheses of the real quantitative rich-lines
theorem simultaneously with `α = 1 / 2`. -/
theorem exists_richLines_elekes_witness_real (C₀ : ℝ) :
    ∃ (n k : ℕ) (A : Finset ℝ) (L : Finset (ℝ ≃ᵃ[ℝ] ℝ)) (α : ℝ),
      0 < n ∧ 0 < k ∧ A.card = n ∧ L.card = k ∧
      C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ α ∧ α ≤ 1 ∧
      (∃ g ∈ L, ∃ h ∈ L, g * h ≠ h * g) ∧
      (¬ ∀ g ∈ L, ∀ h ∈ L, (toAffineLine g).direction = (toAffineLine h).direction) ∧
      (¬ ∃ p₀ : ℝ × ℝ, ∀ g ∈ L, p₀ ∈ toAffineLine g) ∧
      (∀ ℓ ∈ L.map toAffineLine, Module.finrank ℝ ℓ.direction = 1 ∧
        ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) ∧
      (∀ g ∈ L, α * (n : ℝ) ≤
        (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) := by
  let m : ℕ := Nat.ceil (2 * max C₀ 0 ^ 2) + 1
  obtain ⟨hA, hL, hnc, hnot_par, hnot_conc, hlines, hinc⟩ :=
    richLines_three_witness_field (F := ℝ) m (by omega) (by norm_num)
      fun i j _ _ hij ↦ Nat.cast_injective hij
  exact ⟨2 * m, 3, _, _, (1 / 2 : ℝ), by omega, by norm_num, hA, hL,
    threshold_half_witness C₀, by norm_num, hnc, hnot_par, hnot_conc, hlines, hinc⟩

/-- Concrete non-vacuity witness over `ZMod p` for every threshold `C₀ > 0`: there exist a prime
`p`, integers `n, k`, a subset `A ⊆ ZMod p` of size `n`, and a non-parallel, non-concurrent,
non-commuting family `L` of `3` lines satisfying all hypotheses of the prime-field quantitative
rich-lines theorem simultaneously with `α = 1 / 2`. -/
theorem exists_richLines_elekes_witness_zmod (C₀ : ℝ) :
    ∃ (p : ℕ) (hp : Fact p.Prime),
      have := hp
      ∃ (n k : ℕ) (A : Finset (ZMod p)) (L : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)) (α : ℝ),
        0 < n ∧ 0 < k ∧ A.card = n ∧ L.card = k ∧
        C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ α ∧ α ≤ 1 ∧
        C₀ * max (k : ℝ) (α ^ (-2 : ℝ) * (n : ℝ)) ≤ (p : ℝ) ∧
        (∃ g ∈ L, ∃ h ∈ L, g * h ≠ h * g) ∧
        (¬ ∀ g ∈ L, ∀ h ∈ L, (toAffineLine g).direction = (toAffineLine h).direction) ∧
        (¬ ∃ p₀ : ZMod p × ZMod p, ∀ g ∈ L, p₀ ∈ toAffineLine g) ∧
        (∀ ℓ ∈ L.map toAffineLine, Module.finrank (ZMod p) ℓ.direction = 1 ∧
          ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) ∧
        (∀ g ∈ L, α * (n : ℝ) ≤
          (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) := by
  let m : ℕ := Nat.ceil (2 * max C₀ 0 ^ 2) + 1
  let N_p : ℕ := max (Nat.ceil (max C₀ 0 * max 3 (4 * ((2 * m : ℕ) : ℝ)))) (2 * m + 1)
  obtain ⟨p, hpN, hpPrime⟩ := Nat.exists_infinite_primes N_p
  have : Fact p.Prime := ⟨hpPrime⟩
  have hp_gt : 2 * m < p := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hpN)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by omega)
  have hinj : ∀ i j : ℕ, i < 2 * m → j < 2 * m → (i : ZMod p) = (j : ZMod p) → i = j := by
    intro i j hi hj heq
    have hmod := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (hi.trans hp_gt), ZMod.val_natCast_of_lt (hj.trans hp_gt)] at hmod
  obtain ⟨hA, hL, hnc, hnot_par, hnot_conc, hlines, hinc⟩ :=
    richLines_three_witness_field (F := ZMod p) m (by omega) h2ne hinj
  have hceil : max C₀ 0 * max 3 (4 * ((2 * m : ℕ) : ℝ)) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hpN)
  have hp_bound : C₀ * max ((3 : ℕ) : ℝ) ((1 / 2 : ℝ) ^ (-2 : ℝ) * ((2 * m : ℕ) : ℝ)) ≤
      (p : ℝ) := by
    have hpow : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by
      rw [rpow_neg_two_eq_inv_sq (by norm_num)]; norm_num
    rw [hpow]
    exact (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity)).trans hceil
  exact ⟨p, ⟨hpPrime⟩, 2 * m, 3, _, _, (1 / 2 : ℝ), by omega, by norm_num, hA, hL,
    threshold_half_witness C₀, by norm_num, hp_bound, hnc, hnot_par, hnot_conc, hlines, hinc⟩

/-- Explicit `n = 4, α = 1 / 2` non-vacuity witness for Elekes' theorem over `ℝ`, using
`A = {0, 1, 2, 3}` and four non-parallel, non-concurrent, non-commuting lines
`{x, x + 1, x + 2, -x + 3}`. -/
theorem exists_elekes_witness_real :
    ∃ (n : ℕ) (A : Finset ℝ) (L : Finset (ℝ ≃ᵃ[ℝ] ℝ)) (α : ℝ),
      0 < n ∧ 0 < α ∧ α < 1 ∧ A.card = n ∧ L.card = n ∧
      (∃ g ∈ L, ∃ h ∈ L, g * h ≠ h * g) ∧
      (¬ ∀ g ∈ L, ∀ h ∈ L, (toAffineLine g).direction = (toAffineLine h).direction) ∧
      (¬ ∃ p₀ : ℝ × ℝ, ∀ g ∈ L, p₀ ∈ toAffineLine g) ∧
      (∀ ℓ ∈ L.map toAffineLine, Module.finrank ℝ ℓ.direction = 1 ∧
        ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ) ∧
      (∀ g ∈ L, α * (n : ℝ) ≤
        (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ)) := by
  classical
  let A : Finset ℝ := {0, 1, 2, 3}
  let g₁ : ℝ ≃ᵃ[ℝ] ℝ := ofSlopeIntercept 1 0
  let g₂ : ℝ ≃ᵃ[ℝ] ℝ := ofSlopeIntercept 1 1
  let g₃ : ℝ ≃ᵃ[ℝ] ℝ := ofSlopeIntercept 1 2
  let g₄ : ℝ ≃ᵃ[ℝ] ℝ := ofSlopeIntercept (-1 : ℝˣ) 3
  let L : Finset (ℝ ≃ᵃ[ℝ] ℝ) := {g₁, g₂, g₃, g₄}
  have hA : A.card = 4 := by
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  have hL : L.card = 4 := by
    have hg₁₂ : g₁ ≠ g₂ := fun h ↦ by simpa [g₁, g₂] using congrArg intercept h
    have hg₁₃ : g₁ ≠ g₃ := fun h ↦ by simpa [g₁, g₃] using congrArg intercept h
    have hg₁₄ : g₁ ≠ g₄ := fun h ↦ by
      have := congrArg (fun g : ℝ ≃ᵃ[ℝ] ℝ ↦ (slope g : ℝ)) h; norm_num [g₁, g₄] at this
    have hg₂₃ : g₂ ≠ g₃ := fun h ↦ by
      have := congrArg intercept h; norm_num [g₂, g₃] at this
    have hg₂₄ : g₂ ≠ g₄ := fun h ↦ by
      have := congrArg (fun g : ℝ ≃ᵃ[ℝ] ℝ ↦ (slope g : ℝ)) h; norm_num [g₂, g₄] at this
    have hg₃₄ : g₃ ≠ g₄ := fun h ↦ by
      have := congrArg (fun g : ℝ ≃ᵃ[ℝ] ℝ ↦ (slope g : ℝ)) h; norm_num [g₃, g₄] at this
    rw [Finset.card_insert_of_notMem (by simp [hg₁₂, hg₁₃, hg₁₄]),
      Finset.card_insert_of_notMem (by simp [hg₂₃, hg₂₄]), Finset.card_pair hg₃₄]
  have hnc : ∃ g ∈ L, ∃ h ∈ L, g * h ≠ h * g := by
    refine ⟨g₂, by simp [L], g₄, by simp [L], fun h ↦ ?_⟩
    have := congrArg intercept h; norm_num [g₂, g₄] at this
  have hnot_par : ¬ ∀ g ∈ L, ∀ h ∈ L, (toAffineLine g).direction = (toAffineLine h).direction := by
    intro hpar
    have hdir := hpar g₁ (by simp [L]) g₄ (by simp [L])
    rw [direction_toAffineLine_eq_iff] at hdir
    have := congrArg Units.val hdir; norm_num [g₁, g₄] at this
  have hnot_conc : ¬ ∃ p₀ : ℝ × ℝ, ∀ g ∈ L, p₀ ∈ toAffineLine g := by
    rintro ⟨p₀, hp₀⟩
    have h1 := (mem_toAffineLine_iff g₁ p₀).mp (hp₀ g₁ (by simp [L]))
    have h2 := (mem_toAffineLine_iff g₂ p₀).mp (hp₀ g₂ (by simp [L]))
    norm_num [g₁, g₂] at h1 h2; linarith
  have hlines : ∀ ℓ ∈ L.map toAffineLine, Module.finrank ℝ ℓ.direction = 1 ∧
      ¬ IsVerticalLine ℓ ∧ ¬ IsHorizontalLine ℓ := by
    intro ℓ hℓ; obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hℓ
    exact ⟨finrank_direction_toAffineLine g, not_isVerticalLine_toAffineLine g,
      not_isHorizontalLine_toAffineLine g⟩
  have hinc : ∀ g ∈ L, ((1 / 2 : ℝ) * (4 : ℕ)) ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ A) {toAffineLine g} : ℝ) := by
    intro g hg
    rw [AffineSubspace.pointLineIncidences_singleton_right]
    refine (by norm_num : ((1 / 2 : ℝ) * ((4 : ℕ) : ℝ)) ≤ 2).trans (Nat.cast_le.mpr ?_)
    have hpair : ∀ (a b c d : ℝ), a ≠ c → a ∈ A → b ∈ A → c ∈ A → d ∈ A →
        (a, b) ∈ toAffineLine g → (c, d) ∈ toAffineLine g →
        2 ≤ ((A ×ˢ A).filter fun p ↦ p ∈ toAffineLine g).card := by
      intro a b c d hac ha hb hc hd hab hcd
      have hsub : ({(a, b), (c, d)} : Finset (ℝ × ℝ)) ⊆
          (A ×ˢ A).filter fun p ↦ p ∈ toAffineLine g := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hd⟩, hcd⟩
      exact (Finset.card_pair fun h ↦ hac (Prod.mk.inj h).1).symm.trans_le
        (Finset.card_le_card hsub)
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hpair 0 0 1 1 (by norm_num) (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
        (by simp [g₁]) (by simp [g₁])
    · exact hpair 0 1 1 2 (by norm_num) (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
        (by simp [g₂]) (by simp [g₂]; norm_num)
    · exact hpair 0 2 1 3 (by norm_num) (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
        (by simp [g₃]) (by simp [g₃]; norm_num)
    · exact hpair 0 3 1 2 (by norm_num) (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
        (by simp [g₄]) (by simp [g₄]; norm_num)
  exact ⟨4, A, L, (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, hA, hL,
    hnc, hnot_par, hnot_conc, hlines, hinc⟩

end Witnesses

end Papers.arxiv_1911_03401
