module

public import Papers.arxiv_1911_03401.ProjectivePlaneShadow

import Mathlib.Tactic.Positivity
import Papers.arxiv_1911_03401.AffineEnergy
import Papers.arxiv_1911_03401.GridIncidence

/-!
# Projective Line Shadows and Cartesian-Product Shadow Bounds

Formalizes Corollaries 2.4 and 2.5 of Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, and
Audie Warren, *An Energy Bound in the Affine Group* (`main.tex`),
building on the projective line-shadow and affine-dictionary infrastructure in
`Papers/arxiv_1911_03401/ProjectivePlaneShadow.lean`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1911_03401`:

- **Two-line shadow lower bound**:
  - `exists_const_max_card_projShadow_ge_of_const`: Corollary 2.4
    for an arbitrary hypothesis constant `C₀ > 0`, with an output constant `c > 0` independent of
    `δ₁, δ₂ > 0`.
  - `exists_const_max_card_projShadow_ge`: unit-constant (`C₀ = 1`) specialization of Corollary 2.4
    with an absolute constant `c > 0`.
- **Cartesian-product shadow lower bound**:
  - `exists_const_card_projShadow_cartesian_ge`: repaired Corollary 2.5 for the projective
    shadow of `A × A` on any
    `1`-dimensional affine line `ℓ` not equal to `y = x` or `y = -x + k`, guarded by `A.card ≠ 1`.
  - `exists_const_card_lineShadow_cartesian_ge`: repaired Corollary 2.5 for the affine line shadow
    `lineShadow ℝ (A ×ˢ A) ℓ`.
- **Intended-domain non-vacuity and edge-case sharpness witnesses**:
  - `exists_projShadow_witness_real`: `(max 2 N₀) × (max 2 N₀)` grid family in `ℙ ℝ (Fin 3 → ℝ)`
    witnessing joint satisfiability of all hypotheses above arbitrary `N₀` and positive shadows in
    Corollary 2.4.
  - `exists_lineShadow_cartesian_witness_real`: concrete witness `A = {0, 1, 2, 3}` and
    `ℓ = nonVerticalLine 2 1` for Corollary 2.5.
  - `exists_cartesian_singleton_lineShadow_empty`: edge-case sharpness witness showing that
    `A = {0}` (`A.card = 1`) yields an empty line shadow, refuting the unguarded `A.card = 1` case
    for every `c > 0`.

## Source correspondence

- `main.tex`, Section 2 (lines 170–200) and Section 3 (lines
  401–440):
  -  (lines 174–177, 404–424):
    `exists_const_max_card_projShadow_ge_of_const`, `exists_const_max_card_projShadow_ge`.
  -  (lines 196–199, 429–437):
    `exists_const_card_projShadow_cartesian_ge`, `exists_const_card_lineShadow_cartesian_ge`.

## Formalization Notes

- In  (`main.tex`, lines
  196–199), the bound `|L(A × A) ∩ l| ≫ |A|^{2 + 1/14}` is stated for any finite `A ⊂ ℝ` without
  excluding `|A| = 1`. When `|A| = 1`, `A × A` is a singleton, so `L(A × A) = ∅` and
  `|L(A × A) ∩ l| = 0`, contradicting `c · 1^{2 + 1/14} ≤ 0` for every `c > 0` (witnessed in
  `exists_cartesian_singleton_lineShadow_empty`). Adding `A.card ≠ 1` repairs the statement for all
  finite `A : Finset ℝ` (`A.card = 0` holds trivially and `2 ≤ A.card` yields
  `2 ≤ (lineShadow ℝ (A ×ˢ A) ℓ).card`).
-/

public section

namespace Papers.arxiv_1911_03401

open scoped LinearAlgebra.Projectivization Affine
open AffineSubspace (spannedLines mem_spannedLines_iff affineSpan_pair_mem_spannedLines
  isAffineLine_of_mem_spannedLines mem_spannedLines_iff_card_filter)

/-! ### 1. Two-Line Shadow Lower Bound -/

section TwoLineShadow

open Projectivization

section Corollary24Helpers

private lemma exists_nat_ge_rpow (M δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ M ≤ (N : ℝ) ^ δ := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (1 / δ)
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge (max 2 M)
  let k : ℕ := max 1 k₀
  let B : ℕ := max 2 B₀
  have hkδ : 1 ≤ (k : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (hk₀.trans (by exact_mod_cast le_max_right 1 k₀))
  have hBM : M ≤ (B : ℝ) :=
    (le_max_right 2 M).trans (hB₀.trans (by exact_mod_cast le_max_right 2 B₀))
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (show 1 ≤ B by exact (le_max_left 2 B₀).trans' (by omega))
  refine ⟨B ^ k, (le_max_left 2 B₀).trans ((pow_one B).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (le_max_left 1 k₀))), ?_⟩
  calc M ≤ (B : ℝ) := hBM
    _ = (B : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (B : ℝ) ^ ((k : ℝ) * δ) := Real.rpow_le_rpow_of_exponent_le hB1 hkδ
    _ = ((B ^ k : ℕ) : ℝ) ^ δ := by
      rw [Real.rpow_mul (by positivity), Real.rpow_natCast]; push_cast; rfl

private lemma rpow_sixth_add_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (X + Y) ^ (1 / 6 : ℝ) ≤ X ^ (1 / 6 : ℝ) + Y ^ (1 / 6 : ℝ) := by
  let a := X ^ (1 / 6 : ℝ); let b := Y ^ (1 / 6 : ℝ)
  have ha6 : a ^ 6 = X := by dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
  have hb6 : b ^ 6 = Y := by dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY]; norm_num
  have hsum : X + Y ≤ (a + b) ^ 6 := by
    rw [← ha6, ← hb6, show (a + b) ^ 6 = a ^ 6 + b ^ 6 + (6 * a ^ 5 * b + 15 * a ^ 4 * b ^ 2 +
      20 * a ^ 3 * b ^ 3 + 15 * a ^ 2 * b ^ 4 + 6 * a * b ^ 5) by ring]
    linarith [show 0 ≤ 6 * a ^ 5 * b + 15 * a ^ 4 * b ^ 2 + 20 * a ^ 3 * b ^ 3 +
      15 * a ^ 2 * b ^ 4 + 6 * a * b ^ 5 by positivity]
  calc (X + Y) ^ (1 / 6 : ℝ) ≤ ((a + b) ^ 6) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hsum (by norm_num)
    _ = a + b := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

private lemma cor24_algebra {c₂ P S T δ₁ δ₂ : ℝ}
    (hc₂ : 0 < c₂) (hP1 : 1 ≤ P) (hS0 : 0 ≤ S) (hT0 : 0 ≤ T) (hδ₁_le : δ₁ ≤ 1)
    (hineq : c₂ * P ^ 2 ≤
      T ^ (1 / 2 : ℝ) * S ^ (2 / 3 : ℝ) * P ^ (5 / 6 - δ₁ / 12) +
      T ^ (1 / 2 : ℝ) * S ^ (2 / 3 : ℝ) * P ^ (5 / 6 - δ₂ / 6) +
      T ^ (1 / 2 : ℝ) * P) :
    min ((c₂ / 3) ^ (6 / 7 : ℝ)) ((c₂ / 3) ^ 2) *
        min (P ^ (1 + δ₁ / 14)) (P ^ (1 + δ₂ / 7)) ≤ max S T := by
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  let X := max S T
  have hX0 : 0 ≤ X := le_trans hS0 (le_max_left _ _)
  let c₃ := c₂ / 3
  have hc₃ : 0 < c₃ := by positivity
  have hcases : c₃ * P ^ 2 ≤ T ^ (1 / 2 : ℝ) * S ^ (2 / 3 : ℝ) * P ^ (5 / 6 - δ₁ / 12) ∨
      c₃ * P ^ 2 ≤ T ^ (1 / 2 : ℝ) * S ^ (2 / 3 : ℝ) * P ^ (5 / 6 - δ₂ / 6) ∨
      c₃ * P ^ 2 ≤ T ^ (1 / 2 : ℝ) * P := by
    by_contra! hnot
    linarith [show c₃ * P ^ 2 + c₃ * P ^ 2 + c₃ * P ^ 2 = c₂ * P ^ 2 by dsimp [c₃]; ring]
  have hTSX : T ^ (1 / 2 : ℝ) * S ^ (2 / 3 : ℝ) ≤ X ^ (7 / 6 : ℝ) := by
    calc T ^ (1 / 2 : ℝ) * S ^ (2 / 3 : ℝ)
        ≤ X ^ (1 / 2 : ℝ) * X ^ (2 / 3 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow hT0 (le_max_right _ _) (by norm_num))
            (Real.rpow_le_rpow hS0 (le_max_left _ _) (by norm_num)) (by positivity) (by positivity)
      _ = X ^ (7 / 6 : ℝ) := by
        rcases eq_or_lt_of_le hX0 with hx0 | hxpos
        · simp [← hx0]
        · rw [← Real.rpow_add hxpos]; norm_num
  have hbranch : ∀ {d : ℝ}, c₃ * P ^ 2 ≤ X ^ (7 / 6 : ℝ) * P ^ (5 / 6 - d / 2) →
      c₃ ^ (6 / 7 : ℝ) * P ^ (1 + d * 3 / 7) ≤ X := fun {d} hle ↦ by
    have hdiv := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hP_pos.le (d / 2 - 5 / 6))
    have hlhs : c₃ * P ^ 2 * P ^ (d / 2 - 5 / 6) = c₃ * P ^ (7 / 6 + d / 2) := by
      rw [mul_assoc, ← Real.rpow_natCast P 2, ← Real.rpow_add hP_pos]; congr 2; norm_num; ring
    have hrhs : X ^ (7 / 6 : ℝ) * P ^ (5 / 6 - d / 2) * P ^ (d / 2 - 5 / 6) = X ^ (7 / 6 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hP_pos, show (5 / 6 - d / 2) + (d / 2 - 5 / 6) = 0 by ring,
        Real.rpow_zero, mul_one]
    rw [hlhs, hrhs] at hdiv
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 6 / 7)
    have hlhs2 : (c₃ * P ^ (7 / 6 + d / 2)) ^ (6 / 7 : ℝ) =
        c₃ ^ (6 / 7 : ℝ) * P ^ (1 + d * 3 / 7) := by
      rw [Real.mul_rpow hc₃.le (by positivity), ← Real.rpow_mul hP_pos.le]; congr 2; ring
    have hrhs2 : (X ^ (7 / 6 : ℝ)) ^ (6 / 7 : ℝ) = X := by
      rw [← Real.rpow_mul hX0]; norm_num
    rwa [hlhs2, hrhs2] at hpow
  rcases hcases with h1 | h2 | h3
  · have hb := hbranch (d := δ₁ / 6)
      (by simpa only [show δ₁ / 6 / 2 = δ₁ / 12 by ring] using
        h1.trans (mul_le_mul_of_nonneg_right hTSX (by positivity)))
    rw [show δ₁ / 6 * 3 / 7 = δ₁ / 14 by ring] at hb
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) (by positivity) (by positivity)).trans hb
  · have hb := hbranch (d := δ₂ / 3)
      (by simpa only [show δ₂ / 3 / 2 = δ₂ / 6 by ring] using
        h2.trans (mul_le_mul_of_nonneg_right hTSX (by positivity)))
    rw [show δ₂ / 3 * 3 / 7 = δ₂ / 7 by ring] at hb
    exact (mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)).trans hb
  · have hlin : c₃ * P ≤ X ^ (1 / 2 : ℝ) := le_of_mul_le_mul_right
      (by calc (c₃ * P) * P = c₃ * P ^ 2 := by ring
        _ ≤ T ^ (1 / 2 : ℝ) * P := h3
        _ ≤ X ^ (1 / 2 : ℝ) * P :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT0 (le_max_right _ _) (by norm_num))
            hP_pos.le) hP_pos
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hX0, Nat.cast_ofNat,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at hsq
    have hmin_le : min (P ^ (1 + δ₁ / 14)) (P ^ (1 + δ₂ / 7)) ≤ P ^ 2 :=
      (min_le_left _ _).trans (by
        rw [← Real.rpow_natCast P 2]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith))
    exact (mul_le_mul (min_le_right _ _) hmin_le (by positivity) (by positivity)).trans hsq

private lemma ncard_filter_orthogonal_eq_card (P : Finset (ℙ ℝ (Fin 3 → ℝ)))
    (ℓ : ℙ ℝ (Fin 3 → ℝ)) :
    {p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard =
      @Finset.card (ℙ ℝ (Fin 3 → ℝ)) (@Finset.filter (ℙ ℝ (Fin 3 → ℝ))
        (fun p ↦ p.orthogonal ℓ) (Classical.decPred _) P) := by
  classical
  have h : {p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ} =
      ↑(P.filter fun p ↦ p.orthogonal ℓ) := by ext p; simp
  rw [h, Set.ncard_coe_finset]

private noncomputable def shadowS (P : Finset (ℙ ℝ (Fin 3 → ℝ))) : Finset ℝ := by
  classical
  exact (projShadow P (infProjLine ℝ)).preimage
    (fun s ↦ mk ℝ ![1, s, 0] fun h ↦ one_ne_zero (congrFun h 0))
    fun s₁ _ s₂ _ h ↦ by
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h
      have ha0 : a = 1 := by simpa using congrFun ha 0
      simpa [ha0] using (congrFun ha 1).symm

private noncomputable def shadowT (P : Finset (ℙ ℝ (Fin 3 → ℝ))) : Finset ℝ := by
  classical
  exact (projShadow P (yAxisProjLine ℝ)).preimage
    (fun t ↦ mk ℝ ![0, t, 1] fun h ↦ one_ne_zero (congrFun h 2))
    fun t₁ _ t₂ _ h ↦ by
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h
      have ha2 : a = 1 := by simpa using congrFun ha 2
      simpa [ha2] using (congrFun ha 1).symm

private noncomputable def pairToAff (p : ℝ × ℝ) : ℝ ≃ᵃ[ℝ] ℝ := by
  classical
  exact if h : p.1 ≠ 0 then
    ofSlopeIntercept (Units.mk0 (-p.1) (neg_ne_zero.mpr h)) p.2
  else 1

private lemma toPoint_pairToAff {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    toPoint (pairToAff p) = (-p.1, p.2) := by
  classical
  unfold pairToAff; rw [dite_eq_left_of_eq_true (eq_true hp)]; simp

private noncomputable def lineToPair (ℓ : AffineSubspace ℝ (ℝ × ℝ)) : ℝ × ℝ := by
  classical
  exact if h : ∃ s t : ℝ, ℓ = nonVerticalLine s t then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (0, 0)

private lemma lineToPair_nonVerticalLine (s t : ℝ) :
    lineToPair (nonVerticalLine s t) = (s, t) := by
  classical
  unfold lineToPair
  have hex : ∃ s' t' : ℝ, nonVerticalLine s t = nonVerticalLine s' t' := ⟨s, t, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hs, ht⟩ := nonVerticalLine_inj.mp (Classical.choose_spec (Classical.choose_spec hex))
  exact Prod.ext hs.symm ht.symm

private noncomputable def affGroupOfPlane (P_aff : Finset (ℝ × ℝ)) : Finset (ℝ ≃ᵃ[ℝ] ℝ) := by
  classical exact P_aff.image pairToAff

private lemma card_shadowS_le (P : Finset (ℙ ℝ (Fin 3 → ℝ))) :
    (shadowS P).card ≤ (projShadow P (infProjLine ℝ)).card := by
  classical
  unfold shadowS
  exact Finset.card_le_card_of_injOn _ (fun s hs ↦ Finset.mem_preimage.mp hs)
    fun s₁ _ s₂ _ h ↦ by
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h
      have ha0 : a = 1 := by simpa using congrFun ha 0
      simpa [ha0] using (congrFun ha 1).symm

private lemma card_shadowT_le (P : Finset (ℙ ℝ (Fin 3 → ℝ))) :
    (shadowT P).card ≤ (projShadow P (yAxisProjLine ℝ)).card := by
  classical
  unfold shadowT
  exact Finset.card_le_card_of_injOn _ (fun t ht ↦ Finset.mem_preimage.mp ht)
    fun t₁ _ t₂ _ h ↦ by
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h
      have ha2 : a = 1 := by simpa using congrFun ha 2
      simpa [ha2] using (congrFun ha 1).symm

private lemma cor24_affGroup_properties (P : Finset (ℙ ℝ (Fin 3 → ℝ)))
    (P_aff : Finset (ℝ × ℝ)) (hsub : P_aff.map (affinePlaneToProj ℝ) ⊆ P)
    (hnz : ∀ p ∈ P_aff, p.1 ≠ 0) :
    (affGroupOfPlane P_aff).card ≤ P.card ∧
    (∀ (m : ℕ) (c : ℝ),
      (∀ ℓ : ℙ ℝ (Fin 3 → ℝ),
        (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal ℓ →
        {p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard ≤ m) →
      AffineSubspace.pointLineIncidences ((affGroupOfPlane P_aff).map toPoint)
        {verticalLine c} ≤ m) ∧
    (∀ (M : ℕ) (s b : ℝ),
      (∀ ℓ : ℙ ℝ (Fin 3 → ℝ),
        ¬ (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal ℓ →
        {p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard ≤ M) →
      AffineSubspace.pointLineIncidences ((affGroupOfPlane P_aff).map toPoint)
        {nonVerticalLine s b} ≤ M) := by
  classical
  have hcard : (affGroupOfPlane P_aff).card ≤ P.card := by
    unfold affGroupOfPlane
    exact Finset.card_image_le.trans
      (by simpa only [Finset.card_map] using Finset.card_le_card hsub)
  have hmem_pt : ∀ g ∈ affGroupOfPlane P_aff, ∃ p ∈ P_aff, toPoint g = (-p.1, p.2) := by
    intro g hg; unfold affGroupOfPlane at hg
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨p, hp, toPoint_pairToAff (hnz p hp)⟩
  refine ⟨hcard, ?_, ?_⟩
  · intro m c h_thru
    rw [AffineSubspace.pointLineIncidences_singleton_right]
    refine le_trans ?_ (h_thru _ ((orthogonal_projLineInter_yAxis_inf_affineLineToProj_iff
      (finrank_direction_verticalLine (-c))).mpr ((isVerticalLine_iff _).mpr ⟨-c, rfl⟩)))
    rw [ncard_filter_orthogonal_eq_card]
    refine Finset.card_le_card_of_injOn (fun q ↦ affinePlaneToProj ℝ (-q.1, q.2))
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_)
    · obtain ⟨hq_map, hqc⟩ := Finset.mem_filter.mp hq
      obtain ⟨g, hgA, rfl⟩ := Finset.mem_map.mp hq_map
      obtain ⟨p, hp_aff, hgp⟩ := hmem_pt g hgA
      rw [hgp] at hqc ⊢
      dsimp only; rw [show (- -p.1, p.2) = p by ext <;> simp]
      refine Finset.mem_filter.mpr ⟨hsub (Finset.mem_map.mpr ⟨p, hp_aff, rfl⟩), ?_⟩
      rw [orthogonal_affinePlaneToProj_affineLineToProj_iff
        (finrank_direction_verticalLine (-c)), mem_verticalLine_iff]
      rw [mem_verticalLine_iff] at hqc; dsimp at hqc; linear_combination -hqc
    · have hneg := (affinePlaneToProj ℝ).injective heq
      exact Prod.ext (neg_inj.mp (Prod.mk.inj hneg).1) (Prod.mk.inj hneg).2
  · intro M s b h_other
    rw [AffineSubspace.pointLineIncidences_singleton_right]
    have hnot : ¬ (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal
        (affineLineToProj ℝ (nonVerticalLine (-s) b)) := by
      rw [orthogonal_projLineInter_yAxis_inf_affineLineToProj_iff
        (finrank_direction_nonVerticalLine (-s) b), isVerticalLine_iff]
      rintro ⟨c, hc⟩; exact nonVerticalLine_ne_verticalLine (-s) b c hc
    refine le_trans ?_ (h_other _ hnot)
    rw [ncard_filter_orthogonal_eq_card]
    refine Finset.card_le_card_of_injOn (fun q ↦ affinePlaneToProj ℝ (-q.1, q.2))
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_)
    · obtain ⟨hq_map, hqc⟩ := Finset.mem_filter.mp hq
      obtain ⟨g, hgA, rfl⟩ := Finset.mem_map.mp hq_map
      obtain ⟨p, hp_aff, hgp⟩ := hmem_pt g hgA
      rw [hgp] at hqc ⊢
      dsimp only; rw [show (- -p.1, p.2) = p by ext <;> simp]
      refine Finset.mem_filter.mpr ⟨hsub (Finset.mem_map.mpr ⟨p, hp_aff, rfl⟩), ?_⟩
      rw [orthogonal_affinePlaneToProj_affineLineToProj_iff
        (finrank_direction_nonVerticalLine (-s) b), mem_nonVerticalLine_iff]
      rw [mem_nonVerticalLine_iff] at hqc; dsimp at hqc; linear_combination hqc
    · have hneg := (affinePlaneToProj ℝ).injective heq
      exact Prod.ext (neg_inj.mp (Prod.mk.inj hneg).1) (Prod.mk.inj hneg).2

private lemma cor24_incidences_lower (P : Finset (ℙ ℝ (Fin 3 → ℝ)))
    (P_aff : Finset (ℝ × ℝ)) (hsub : P_aff.map (affinePlaneToProj ℝ) ⊆ P)
    (hnz : ∀ p ∈ P_aff, p.1 ≠ 0) :
    (@Finset.filter _ (fun ℓ : AffineSubspace ℝ (ℝ × ℝ) ↦ ¬ IsVerticalLine ℓ)
        (Classical.decPred _) (spannedLines ℝ P_aff)).card ≤
      AffineSubspace.pointLineIncidences (shadowS P ×ˢ shadowT P)
        ((affGroupOfPlane P_aff).map toAffineLine) := by
  classical
  let L_nv := (spannedLines ℝ P_aff).filter fun ℓ ↦ ¬ IsVerticalLine ℓ
  have hL_nv_eq : @Finset.filter _ (fun ℓ : AffineSubspace ℝ (ℝ × ℝ) ↦ ¬ IsVerticalLine ℓ)
      (Classical.decPred _) (spannedLines ℝ P_aff) = L_nv := by
    ext ℓ; simp [L_nv]
  rw [hL_nv_eq]
  have hL_nv_le_inc : L_nv.card ≤ AffineSubspace.pointLineIncidences P_aff L_nv := by
    rw [AffineSubspace.pointLineIncidences_eq_sum_lines]
    calc L_nv.card = ∑ _ℓ ∈ L_nv, 1 := by simp
      _ ≤ ∑ ℓ ∈ L_nv, (P_aff.filter fun p ↦ p ∈ ℓ).card :=
        Finset.sum_le_sum fun ℓ hℓ ↦ by
          have h2 := (mem_spannedLines_iff_card_filter.mp (Finset.mem_filter.mp hℓ).1).2
          omega
  refine hL_nv_le_inc.trans ?_
  rw [AffineSubspace.pointLineIncidences_def, AffineSubspace.pointLineIncidences_def]
  have hP_aff_nv : ∀ ℓ ∈ L_nv, ∃ s t : ℝ, ℓ = nonVerticalLine s t := by
    intro ℓ hℓ
    rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one
      (isAffineLine_of_mem_spannedLines (Finset.mem_filter.mp hℓ).1).finrank_direction_eq_one with
      ⟨c, hc⟩ | ⟨s, t, rfl⟩
    · exact absurd ((isVerticalLine_iff _).mpr ⟨c, hc⟩) (Finset.mem_filter.mp hℓ).2
    · exact ⟨s, t, rfl⟩
  have hmem_ST : ∀ {s t : ℝ}, nonVerticalLine s t ∈ L_nv →
      (s, t) ∈ shadowS P ×ˢ shadowT P := by
    intro s t hst
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂, hp_span⟩ :=
      mem_spannedLines_iff.mp (Finset.mem_filter.mp hst).1
    have hL_sp : affineLineToProj ℝ (nonVerticalLine s t) ∈ spannedProjLines P := by
      rw [hp_span, ← projLineThrough_affinePlaneToProj hp₁₂]
      exact projLineThrough_mem_spannedProjLines
        (hsub (Finset.mem_map.mpr ⟨p₁, hp₁, rfl⟩))
        (hsub (Finset.mem_map.mpr ⟨p₂, hp₂, rfl⟩))
        ((affinePlaneToProj ℝ).injective.ne hp₁₂)
    have hne_inf : affineLineToProj ℝ (nonVerticalLine s t) ≠ infProjLine ℝ :=
      affineLineToProj_ne_infProjLine (finrank_direction_nonVerticalLine s t)
    have hne_y : affineLineToProj ℝ (nonVerticalLine s t) ≠ yAxisProjLine ℝ := by
      intro heq; rw [affineLineToProj_nonVerticalLine, yAxisProjLine_def, mk_eq_mk_iff'] at heq
      obtain ⟨a, ha⟩ := heq; have := congrFun ha 1; norm_num at this
    unfold shadowS shadowT
    refine Finset.mem_product.mpr ⟨Finset.mem_preimage.mpr ?_, Finset.mem_preimage.mpr ?_⟩ <;>
    · rw [mem_projShadow_iff]; refine ⟨?_, _, hL_sp, ?_, ?_⟩
      · first | (rw [infProjLine_def, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]) |
          (rw [yAxisProjLine_def, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three])
      · assumption
      · rw [affineLineToProj_nonVerticalLine, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]
  let f_inj : (ℝ × ℝ) × AffineSubspace ℝ (ℝ × ℝ) → (ℝ × ℝ) × AffineSubspace ℝ (ℝ × ℝ) :=
    fun pl ↦ (lineToPair pl.2, toAffineLine (pairToAff pl.1))
  refine Finset.card_le_card_of_injOn f_inj (fun pl hpl ↦ ?_) (fun pl₁ hpl₁ pl₂ hpl₂ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpl ⊢
    obtain ⟨⟨hp, hℓ⟩, hmem⟩ := hpl
    obtain ⟨s, t, hℓ_eq⟩ := hP_aff_nv pl.2 hℓ
    have hst := hmem_ST (hℓ_eq ▸ hℓ)
    have hp_mem : pairToAff pl.1 ∈ affGroupOfPlane P_aff := by
      unfold affGroupOfPlane; exact Finset.mem_image_of_mem _ hp
    dsimp only [f_inj]; rw [hℓ_eq, lineToPair_nonVerticalLine]
    refine ⟨⟨hst, Finset.mem_map.mpr ⟨pairToAff pl.1, hp_mem, rfl⟩⟩, ?_⟩
    rw [mem_toAffineLine_iff, apply_eq_slope_mul_add_intercept]
    have hpt := toPoint_pairToAff (hnz pl.1 hp)
    rw [toPoint_apply] at hpt
    have hs_eq : (slope (pairToAff pl.1) : ℝ) = -pl.1.1 := (Prod.mk.inj hpt).1
    have ht_eq : intercept (pairToAff pl.1) = pl.1.2 := (Prod.mk.inj hpt).2
    rw [hs_eq, ht_eq]
    rw [hℓ_eq, mem_nonVerticalLine_iff] at hmem
    dsimp; linear_combination -hmem
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpl₁ hpl₂
    obtain ⟨⟨hp₁, hℓ₁⟩, _⟩ := hpl₁; obtain ⟨⟨hp₂, hℓ₂⟩, _⟩ := hpl₂
    obtain ⟨s₁, t₁, hℓ₁_eq⟩ := hP_aff_nv pl₁.2 hℓ₁
    obtain ⟨s₂, t₂, hℓ₂_eq⟩ := hP_aff_nv pl₂.2 hℓ₂
    dsimp only [f_inj] at heq
    rw [hℓ₁_eq, hℓ₂_eq, lineToPair_nonVerticalLine, lineToPair_nonVerticalLine] at heq
    have hst : (s₁, t₁) = (s₂, t₂) := (Prod.mk.inj heq).1
    have hline := toAffineLine.injective (Prod.mk.inj heq).2
    have hpt := congrArg toPoint hline
    rw [toPoint_pairToAff (hnz pl₁.1 hp₁), toPoint_pairToAff (hnz pl₂.1 hp₂)] at hpt
    have hp_eq : pl₁.1 = pl₂.1 :=
      Prod.ext (neg_inj.mp (Prod.mk.inj hpt).1) (Prod.mk.inj hpt).2
    exact Prod.ext hp_eq (hℓ₁_eq.trans (by rw [(Prod.mk.inj hst).1, (Prod.mk.inj hst).2, ← hℓ₂_eq]))

private lemma cor24_energy_to_grid_bound {C₀ K C_grid δ₁ δ₂ : ℝ}
    (hC₀ : 0 < C₀) (hKpos : 0 < K) (hC_grid : 0 < C_grid)
    (P : Finset (ℙ ℝ (Fin 3 → ℝ))) (hPpos : 0 < P.card)
    (S T : Finset ℝ) (A : Finset (ℝ ≃ᵃ[ℝ] ℝ)) (hA_card : A.card ≤ P.card)
    (hEnergy : (max (affineEnergy A) (prodEnergy A) : ℝ) ≤
      K * ((Nat.floor (C₀ * (P.card : ℝ) ^ (1 - δ₁)) : ℝ) ^ (1 / 2 : ℝ) *
          (A.card : ℝ) ^ (5 / 2 : ℝ) +
        (Nat.floor (C₀ * (P.card : ℝ) ^ (1 - δ₂)) : ℝ) * (A.card : ℝ) ^ 2))
    (hGrid : (AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) : ℝ) ≤
      C_grid * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
        (affineEnergy A : ℝ) ^ (1 / 6 : ℝ) * (A.card : ℝ) ^ (1 / 3 : ℝ) +
        (T.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ))) :
    (AffineSubspace.pointLineIncidences (S ×ˢ T) (A.map toAffineLine) : ℝ) ≤
      (C_grid * max ((K * max (C₀ ^ (1 / 2 : ℝ)) C₀) ^ (1 / 6 : ℝ)) 1) *
        ((T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
            (P.card : ℝ) ^ (5 / 6 - δ₁ / 12) +
          (T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
            (P.card : ℝ) ^ (5 / 6 - δ₂ / 6) +
          (T.card : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ)) := by
  have hPr_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPpos
  have hA_r : (A.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hA_card
  let M₀ := K * max (C₀ ^ (1 / 2 : ℝ)) C₀
  have hM₀ : 0 ≤ M₀ := by positivity
  have hEA : (affineEnergy A : ℝ) ≤
      M₀ * (P.card : ℝ) ^ (3 - δ₁ / 2) + M₀ * (P.card : ℝ) ^ (3 - δ₂) := by
    have hm_r : (Nat.floor (C₀ * (P.card : ℝ) ^ (1 - δ₁)) : ℝ) ≤ C₀ * (P.card : ℝ) ^ (1 - δ₁) :=
      Nat.floor_le (by positivity)
    have hM_r : (Nat.floor (C₀ * (P.card : ℝ) ^ (1 - δ₂)) : ℝ) ≤ C₀ * (P.card : ℝ) ^ (1 - δ₂) :=
      Nat.floor_le (by positivity)
    have hterm1 : (Nat.floor (C₀ * (P.card : ℝ) ^ (1 - δ₁)) : ℝ) ^ (1 / 2 : ℝ) *
        (A.card : ℝ) ^ (5 / 2 : ℝ) ≤ C₀ ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (3 - δ₁ / 2) := by
      calc _ ≤ (C₀ * (P.card : ℝ) ^ (1 - δ₁)) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_r (by norm_num))
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_r (by norm_num))
              (by positivity) (by positivity)
        _ = C₀ ^ (1 / 2 : ℝ) * (((P.card : ℝ) ^ (1 - δ₁)) ^ (1 / 2 : ℝ) *
              (P.card : ℝ) ^ (5 / 2 : ℝ)) := by rw [Real.mul_rpow hC₀.le (by positivity), mul_assoc]
        _ = C₀ ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (3 - δ₁ / 2) := by
            rw [← Real.rpow_mul hPr_pos.le, ← Real.rpow_add hPr_pos]; congr 2; ring
    have hterm2 : (Nat.floor (C₀ * (P.card : ℝ) ^ (1 - δ₂)) : ℝ) * (A.card : ℝ) ^ 2 ≤
        C₀ * (P.card : ℝ) ^ (3 - δ₂) := by
      calc _ ≤ (C₀ * (P.card : ℝ) ^ (1 - δ₂)) * (P.card : ℝ) ^ 2 :=
            mul_le_mul hM_r (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_r 2)
              (by positivity) (by positivity)
        _ = C₀ * ((P.card : ℝ) ^ (1 - δ₂) * (P.card : ℝ) ^ (2 : ℕ)) := by ring
        _ = C₀ * (P.card : ℝ) ^ (3 - δ₂) := by
            rw [← Real.rpow_natCast (P.card : ℝ) 2, ← Real.rpow_add hPr_pos]; congr 2; ring
    have hsum_le : K * (C₀ ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (3 - δ₁ / 2) +
          C₀ * (P.card : ℝ) ^ (3 - δ₂)) ≤
        M₀ * (P.card : ℝ) ^ (3 - δ₁ / 2) + M₀ * (P.card : ℝ) ^ (3 - δ₂) := by
      rw [mul_add]
      refine add_le_add ?_ ?_
      · calc K * (C₀ ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (3 - δ₁ / 2))
            = (K * C₀ ^ (1 / 2 : ℝ)) * (P.card : ℝ) ^ (3 - δ₁ / 2) := by ring
          _ ≤ M₀ * (P.card : ℝ) ^ (3 - δ₁ / 2) := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) hKpos.le) (by positivity)
      · calc K * (C₀ * (P.card : ℝ) ^ (3 - δ₂))
            = (K * C₀) * (P.card : ℝ) ^ (3 - δ₂) := by ring
          _ ≤ M₀ * (P.card : ℝ) ^ (3 - δ₂) := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hKpos.le) (by positivity)
    exact (le_max_left (affineEnergy A : ℝ) (prodEnergy A : ℝ)).trans
      (hEnergy.trans ((mul_le_mul_of_nonneg_left
        (add_le_add hterm1 hterm2) hKpos.le).trans hsum_le))
  have hEA_sixth : (affineEnergy A : ℝ) ^ (1 / 6 : ℝ) * (A.card : ℝ) ^ (1 / 3 : ℝ) ≤
      M₀ ^ (1 / 6 : ℝ) * ((P.card : ℝ) ^ (5 / 6 - δ₁ / 12) + (P.card : ℝ) ^ (5 / 6 - δ₂ / 6)) := by
    have h6 : (affineEnergy A : ℝ) ^ (1 / 6 : ℝ) ≤
        M₀ ^ (1 / 6 : ℝ) * ((P.card : ℝ) ^ (3 - δ₁ / 2)) ^ (1 / 6 : ℝ) +
          M₀ ^ (1 / 6 : ℝ) * ((P.card : ℝ) ^ (3 - δ₂)) ^ (1 / 6 : ℝ) := by
      calc _ ≤ (M₀ * (P.card : ℝ) ^ (3 - δ₁ / 2) + M₀ * (P.card : ℝ) ^ (3 - δ₂)) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hEA (by norm_num)
        _ ≤ (M₀ * (P.card : ℝ) ^ (3 - δ₁ / 2)) ^ (1 / 6 : ℝ) +
              (M₀ * (P.card : ℝ) ^ (3 - δ₂)) ^ (1 / 6 : ℝ) :=
            rpow_sixth_add_le (by positivity) (by positivity)
        _ = _ := by rw [Real.mul_rpow hM₀ (by positivity), Real.mul_rpow hM₀ (by positivity)]
    have e1 : (3 - δ₁ / 2) * (1 / 6 : ℝ) + 1 / 3 = 5 / 6 - δ₁ / 12 := by ring
    have e2 : (3 - δ₂) * (1 / 6 : ℝ) + 1 / 3 = 5 / 6 - δ₂ / 6 := by ring
    calc _ ≤ (M₀ ^ (1 / 6 : ℝ) * ((P.card : ℝ) ^ (3 - δ₁ / 2)) ^ (1 / 6 : ℝ) +
            M₀ ^ (1 / 6 : ℝ) * ((P.card : ℝ) ^ (3 - δ₂)) ^ (1 / 6 : ℝ)) *
            (P.card : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul h6 (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_r (by norm_num))
            (by positivity) (by positivity)
      _ = M₀ ^ (1 / 6 : ℝ) * (((P.card : ℝ) ^ (3 - δ₁ / 2)) ^ (1 / 6 : ℝ) *
            (P.card : ℝ) ^ (1 / 3 : ℝ) + ((P.card : ℝ) ^ (3 - δ₂)) ^ (1 / 6 : ℝ) *
            (P.card : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by
          rw [← Real.rpow_mul hPr_pos.le, ← Real.rpow_add hPr_pos,
            ← Real.rpow_mul hPr_pos.le, ← Real.rpow_add hPr_pos, e1, e2]
  have h1 : (T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
        (affineEnergy A : ℝ) ^ (1 / 6 : ℝ) * (A.card : ℝ) ^ (1 / 3 : ℝ) ≤
      max (M₀ ^ (1 / 6 : ℝ)) 1 * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
          (P.card : ℝ) ^ (5 / 6 - δ₁ / 12) +
        (T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
          (P.card : ℝ) ^ (5 / 6 - δ₂ / 6)) := by
    have hm := mul_le_mul_of_nonneg_left hEA_sixth
      (by positivity : 0 ≤ (T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ))
    have hm' : M₀ ^ (1 / 6 : ℝ) * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
          (P.card : ℝ) ^ (5 / 6 - δ₁ / 12) +
        (T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
          (P.card : ℝ) ^ (5 / 6 - δ₂ / 6)) ≤
        max (M₀ ^ (1 / 6 : ℝ)) 1 * _ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have h2 : (T.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ≤
      max (M₀ ^ (1 / 6 : ℝ)) 1 * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ)) := by
    calc (T.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ)
        ≤ 1 * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hA_r (by positivity)
      _ ≤ max (M₀ ^ (1 / 6 : ℝ)) 1 * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hcomb : (T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
        (affineEnergy A : ℝ) ^ (1 / 6 : ℝ) * (A.card : ℝ) ^ (1 / 3 : ℝ) +
      (T.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ≤
      max (M₀ ^ (1 / 6 : ℝ)) 1 * ((T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
          (P.card : ℝ) ^ (5 / 6 - δ₁ / 12) +
        (T.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) *
          (P.card : ℝ) ^ (5 / 6 - δ₂ / 6) + (T.card : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ)) := by
    linarith
  exact hGrid.trans ((mul_le_mul_of_nonneg_left hcomb hC_grid.le).trans_eq (by ring))

private lemma proj_cor24_remove_axes {C₀ δ₁ : ℝ}
    (P : Finset (ℙ ℝ (Fin 3 → ℝ))) (h4leP : (4 : ℝ) ≤ (P.card : ℝ))
    (hPδ₁ : 4 * C₀ ≤ (P.card : ℝ) ^ δ₁)
    (h_thru : ∀ ℓ : ℙ ℝ (Fin 3 → ℝ),
      (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal ℓ →
      ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
        C₀ * (P.card : ℝ) ^ (1 - δ₁))
    [DecidablePred fun p : ℙ ℝ (Fin 3 → ℝ) ↦
      ¬ p.orthogonal (yAxisProjLine ℝ) ∧ ¬ p.orthogonal (infProjLine ℝ)] :
    let P' := P.filter fun p ↦ ¬ p.orthogonal (yAxisProjLine ℝ) ∧ ¬ p.orthogonal (infProjLine ℝ)
    (P.card : ℝ) / 2 ≤ (P'.card : ℝ) ∧ 2 ≤ P'.card := by
  intro P'
  classical
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by linarith
  have hPy : ((P.filter fun p ↦ p.orthogonal (yAxisProjLine ℝ)).card : ℝ) ≤
      C₀ * (P.card : ℝ) ^ (1 - δ₁) := by
    simpa only [ncard_filter_orthogonal_eq_card] using
      h_thru (yAxisProjLine ℝ) (orthogonal_projLineInter_left _)
  have hPi : ((P.filter fun p ↦ p.orthogonal (infProjLine ℝ)).card : ℝ) ≤
      C₀ * (P.card : ℝ) ^ (1 - δ₁) := by
    simpa only [ncard_filter_orthogonal_eq_card] using
      h_thru (infProjLine ℝ) (orthogonal_projLineInter_right _)
  have hsub_u : P ⊆ P' ∪ (P.filter fun p ↦ p.orthogonal (yAxisProjLine ℝ)) ∪
      (P.filter fun p ↦ p.orthogonal (infProjLine ℝ)) := fun p hp ↦ by
    by_cases hy : p.orthogonal (yAxisProjLine ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hy⟩))
    · by_cases hi : p.orthogonal (infProjLine ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hi⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hy, hi⟩))
  have hcard_u : (P.card : ℝ) ≤ (P'.card : ℝ) +
      ((P.filter fun p ↦ p.orthogonal (yAxisProjLine ℝ)).card : ℝ) +
      ((P.filter fun p ↦ p.orthogonal (infProjLine ℝ)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_u).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hdiv : 2 * (C₀ * (P.card : ℝ) ^ (1 - δ₁)) ≤ (P.card : ℝ) / 2 := by
    have hmul : 4 * C₀ * (P.card : ℝ) ≤ (P.card : ℝ) ^ δ₁ * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_right hPδ₁ hPpos.le
    have hpow : (P.card : ℝ) ^ (1 - δ₁) * (P.card : ℝ) ^ δ₁ = (P.card : ℝ) := by
      rw [← Real.rpow_add hPpos]; norm_num
    have h2 : 2 * C₀ * (P.card : ℝ) ^ (1 - δ₁) * (P.card : ℝ) ^ δ₁ ≤
        ((P.card : ℝ) / 2) * (P.card : ℝ) ^ δ₁ := by rw [mul_assoc (2 * C₀), hpow]; linarith
    linarith [le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hPpos δ₁)]
  have hhalf : (P.card : ℝ) / 2 ≤ (P'.card : ℝ) := by linarith
  have h2 : (2 : ℝ) ≤ (P'.card : ℝ) := by linarith
  exact ⟨hhalf, by exact_mod_cast h2⟩

private lemma proj_cor24_delta_le_one {C₀ δ₁ : ℝ}
    (P : Finset (ℙ ℝ (Fin 3 → ℝ))) (hPpos : (0 : ℝ) < (P.card : ℝ))
    (hN3_ge : 1 < δ₁ → C₀ + 1 ≤ (P.card : ℝ) ^ (δ₁ - 1))
    [DecidablePred fun p : ℙ ℝ (Fin 3 → ℝ) ↦
      ¬ p.orthogonal (yAxisProjLine ℝ) ∧ ¬ p.orthogonal (infProjLine ℝ)]
    (hP'_pos : 0 < (P.filter fun p ↦
      ¬ p.orthogonal (yAxisProjLine ℝ) ∧ ¬ p.orthogonal (infProjLine ℝ)).card)
    (h_thru : ∀ ℓ : ℙ ℝ (Fin 3 → ℝ),
      (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal ℓ →
      ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
        C₀ * (P.card : ℝ) ^ (1 - δ₁)) :
    δ₁ ≤ 1 := by
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hP'_pos
  have hq₀_ne : p₀ ≠ projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ)) := fun h ↦
    (Finset.mem_filter.mp hp₀).2.1 (h ▸ orthogonal_projLineInter_left _)
  have h1 : (1 : ℝ) ≤ C₀ * (P.card : ℝ) ^ (1 - δ₁) := by
    have hfin : {p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal (projLineThrough hq₀_ne)}.Finite :=
      P.finite_toSet.subset fun _ hp ↦ hp.1
    have hnc : 1 ≤ {p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal (projLineThrough hq₀_ne)}.ncard :=
      (Set.ncard_pos hfin).mpr
        ⟨p₀, (Finset.mem_filter.mp hp₀).1, orthogonal_left_projLineThrough hq₀_ne⟩
    exact (by exact_mod_cast hnc : (1 : ℝ) ≤ _).trans
      (h_thru _ (orthogonal_right_projLineThrough hq₀_ne))
  by_contra! hgt
  have hN3' := hN3_ge hgt
  have hpos : (0 : ℝ) < (P.card : ℝ) ^ (δ₁ - 1) := Real.rpow_pos_of_pos hPpos _
  have hinv : C₀ * (P.card : ℝ) ^ (1 - δ₁) < 1 := by
    rw [show 1 - δ₁ = -(δ₁ - 1) by ring, Real.rpow_neg hPpos.le, ← div_eq_mul_inv,
      div_lt_one hpos]
    linarith
  linarith

private lemma proj_cor24_nonVertical_spanned_lower
    {C₀ C₁ c₁ δ₁ δ₂ : ℝ} (hC₁ : 1 < C₁) (hc₁ : 0 < c₁)
    (hBeck : ∀ (P : Finset (ℝ × ℝ)) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))), 2 ≤ P.card →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → affineSpan ℝ ({p, q} : Set _) ∈ L) →
      (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
        (P.card : ℝ) / C₁ ≤
          (AffineSubspace.pointLineIncidences P {affineSpan ℝ ({p, q} : Set _)} : ℝ)) ∨
      c₁ * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ))
    (P : Finset (ℙ ℝ (Fin 3 → ℝ)))
    (P_aff : Finset (ℝ × ℝ))
    [DecidablePred fun p : ℙ ℝ (Fin 3 → ℝ) ↦
      ¬ p.orthogonal (yAxisProjLine ℝ) ∧ ¬ p.orthogonal (infProjLine ℝ)]
    (hP_aff_map : P_aff.map (affinePlaneToProj ℝ) =
      P.filter fun p ↦ ¬ p.orthogonal (yAxisProjLine ℝ) ∧ ¬ p.orthogonal (infProjLine ℝ))
    (hP'_half : (P.card : ℝ) / 2 ≤ (P_aff.card : ℝ)) (hP_aff_two : 2 ≤ P_aff.card)
    (h4c₁leP : 4 / c₁ ≤ (P.card : ℝ))
    (hPδ₁ : 2 * C₀ * C₁ + 1 ≤ (P.card : ℝ) ^ δ₁)
    (hPδ₂ : 2 * C₀ * C₁ + 1 ≤ (P.card : ℝ) ^ δ₂)
    (h_thru : ∀ ℓ : ℙ ℝ (Fin 3 → ℝ),
      (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal ℓ →
      ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
        C₀ * (P.card : ℝ) ^ (1 - δ₁))
    (h_other : ∀ ℓ : ℙ ℝ (Fin 3 → ℝ),
      ¬ (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal ℓ →
      ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
        C₀ * (P.card : ℝ) ^ (1 - δ₂))
    [DecidablePred fun ℓ : AffineSubspace ℝ (ℝ × ℝ) ↦ ¬ IsVerticalLine ℓ] :
    (c₁ / 8) * (P.card : ℝ) ^ 2 ≤
      (((spannedLines ℝ P_aff).filter fun ℓ ↦ ¬ IsVerticalLine ℓ).card : ℝ) := by
  classical
  have hPpos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le (by positivity) h4c₁leP
  have hBeck_lines : c₁ * (P_aff.card : ℝ) ^ 2 ≤ ((spannedLines ℝ P_aff).card : ℝ) := by
    refine (hBeck P_aff (spannedLines ℝ P_aff) hP_aff_two
      fun _ hp _ hq hpq ↦ affineSpan_pair_mem_spannedLines hp hq hpq).resolve_left
      fun ⟨p₁, hp₁, p₂, hp₂, hp₁₂, hrich⟩ ↦ ?_
    let ℓ : AffineSubspace ℝ (ℝ × ℝ) := affineSpan ℝ ({p₁, p₂} : Set _)
    have hℓ : ℓ ∈ spannedLines ℝ P_aff := affineSpan_pair_mem_spannedLines hp₁ hp₂ hp₁₂
    have hℓ_dim := (isAffineLine_of_mem_spannedLines hℓ).finrank_direction_eq_one
    have hinc_le : (AffineSubspace.pointLineIncidences P_aff {ℓ} : ℝ) ≤
        {p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal (affineLineToProj ℝ ℓ)}.ncard := by
      rw [ncard_filter_orthogonal_eq_card, AffineSubspace.pointLineIncidences_singleton_right]
      refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (affinePlaneToProj ℝ) (fun p hp ↦ ?_)
        fun _ _ _ _ h ↦ (affinePlaneToProj ℝ).injective h)
      obtain ⟨hpP, hpℓ⟩ := Finset.mem_filter.mp hp
      have hpP' : affinePlaneToProj ℝ p ∈ P.filter fun q ↦
          ¬ q.orthogonal (yAxisProjLine ℝ) ∧ ¬ q.orthogonal (infProjLine ℝ) :=
        hP_aff_map ▸ Finset.mem_map.mpr ⟨p, hpP, rfl⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpP').1,
        (orthogonal_affinePlaneToProj_affineLineToProj_iff hℓ_dim p).mpr hpℓ⟩
    have hC₁pos : 0 < C₁ := lt_trans zero_lt_one hC₁
    have hdiv_le : (P.card : ℝ) / (2 * C₁) ≤ (P_aff.card : ℝ) / C₁ := by
      rw [show (P.card : ℝ) / (2 * C₁) = ((P.card : ℝ) / 2) / C₁ by ring]
      exact div_le_div_of_nonneg_right hP'_half hC₁pos.le
    have hbound_lt : ∀ {δ : ℝ}, 2 * C₀ * C₁ + 1 ≤ (P.card : ℝ) ^ δ →
        C₀ * (P.card : ℝ) ^ (1 - δ) < (P.card : ℝ) / (2 * C₁) := fun {δ} hδ ↦ by
      have h1 : C₀ * (P.card : ℝ) ^ (1 - δ) * (P.card : ℝ) ^ δ = C₀ * (P.card : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hPpos]; norm_num
      have h2 : C₀ * (P.card : ℝ) < ((P.card : ℝ) / (2 * C₁)) * (P.card : ℝ) ^ δ := by
        have hd : 2 * C₀ * C₁ < (P.card : ℝ) ^ δ := by linarith
        calc C₀ * (P.card : ℝ) = ((2 * C₀ * C₁) / (2 * C₁)) * (P.card : ℝ) := by
              field_simp [hC₁pos.ne']
          _ < ((P.card : ℝ) ^ δ / (2 * C₁)) * (P.card : ℝ) :=
              mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hd (by positivity)) hPpos
          _ = ((P.card : ℝ) / (2 * C₁)) * (P.card : ℝ) ^ δ := by ring
      rw [← h1] at h2; exact lt_of_mul_lt_mul_right h2 (Real.rpow_pos_of_pos hPpos δ).le
    by_cases hq : (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal
        (affineLineToProj ℝ ℓ)
    · have hb := hinc_le.trans (h_thru _ hq); have hlt := hbound_lt hPδ₁; linarith
    · have hb := hinc_le.trans (h_other _ hq); have hlt := hbound_lt hPδ₂; linarith
  let L_vert := (spannedLines ℝ P_aff).filter IsVerticalLine
  let L_nv := (spannedLines ℝ P_aff).filter fun ℓ ↦ ¬ IsVerticalLine ℓ
  have hL_vert_le : L_vert.card ≤ P_aff.card := by
    refine (Finset.card_le_card (t := P_aff.image fun p ↦ verticalLine p.1)
      fun ℓ hℓ ↦ ?_).trans Finset.card_image_le
    obtain ⟨hℓ_sp, hℓ_vert⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨c, rfl⟩ := (isVerticalLine_iff _).mp hℓ_vert
    have hinc2 := (mem_spannedLines_iff_card_filter.mp hℓ_sp).2
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hinc2)
    obtain ⟨hpP, hpc⟩ := Finset.mem_filter.mp hp
    rw [mem_verticalLine_iff] at hpc
    exact Finset.mem_image.mpr ⟨p, hpP, hpc ▸ rfl⟩
  have hsp_le : (spannedLines ℝ P_aff).card ≤ L_vert.card + L_nv.card := by
    have hunion : spannedLines ℝ P_aff = L_vert ∪ L_nv := by
      ext ℓ; simp only [L_vert, L_nv, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hunion]; exact Finset.card_union_le _ _
  have hP_aff_le_sq : (P_aff.card : ℝ) ≤ (c₁ / 2) * (P_aff.card : ℝ) ^ 2 := by
    have h1 : 2 / c₁ ≤ (P_aff.card : ℝ) := by
      rw [show (2 : ℝ) / c₁ = (4 / c₁) / 2 by ring]; linarith
    have h2 : 1 ≤ (c₁ / 2) * (P_aff.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ c₁ / 2)
      rwa [show (2 / c₁) * (c₁ / 2) = 1 by field_simp [hc₁.ne'], mul_comm] at this
    calc (P_aff.card : ℝ) = 1 * (P_aff.card : ℝ) := (one_mul _).symm
      _ ≤ ((c₁ / 2) * (P_aff.card : ℝ)) * (P_aff.card : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = (c₁ / 2) * (P_aff.card : ℝ) ^ 2 := by ring
  have hL_nv_ge' : (c₁ / 2) * (P_aff.card : ℝ) ^ 2 ≤ (L_nv.card : ℝ) := by
    have hcast : ((spannedLines ℝ P_aff).card : ℝ) ≤
        (L_vert.card : ℝ) + (L_nv.card : ℝ) := by exact_mod_cast hsp_le
    have hvl : (L_vert.card : ℝ) ≤ (P_aff.card : ℝ) := by exact_mod_cast hL_vert_le
    linarith
  have hP_sq : (P.card : ℝ) ^ 2 / 4 ≤ (P_aff.card : ℝ) ^ 2 :=
    by linarith [pow_le_pow_left₀ (by positivity) hP'_half 2]
  have hL_nv_eq : L_nv = @Finset.filter _ (fun ℓ ↦ ¬ IsVerticalLine ℓ) _
      (spannedLines ℝ P_aff) := by
    ext ℓ; simp [L_nv]
  rw [← hL_nv_eq]
  calc (c₁ / 8) * (P.card : ℝ) ^ 2 = (c₁ / 2) * ((P.card : ℝ) ^ 2 / 4) := by ring
    _ ≤ (c₁ / 2) * (P_aff.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hP_sq (by positivity)
    _ ≤ (L_nv.card : ℝ) := hL_nv_ge'

private lemma proj_cor24_standard_lines {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {δ₁ δ₂ : ℝ}, 0 < δ₁ → 0 < δ₂ →
        ∃ N₀ : ℕ, ∀ (P : Finset (ℙ ℝ (Fin 3 → ℝ))),
          N₀ ≤ P.card →
          (∀ ℓ : ℙ ℝ (Fin 3 → ℝ),
            (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal ℓ →
            ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
              C₀ * (P.card : ℝ) ^ (1 - δ₁)) →
          (∀ ℓ : ℙ ℝ (Fin 3 → ℝ),
            ¬ (projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ))).orthogonal ℓ →
            ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
              C₀ * (P.card : ℝ) ^ (1 - δ₂)) →
          c * min ((P.card : ℝ) ^ (1 + δ₁ / 14)) ((P.card : ℝ) ^ (1 + δ₂ / 7)) ≤
            (max (projShadow P (yAxisProjLine ℝ)).card
              (projShadow P (infProjLine ℝ)).card : ℝ) := by
  classical
  obtain ⟨C₁, c₁, hC₁, hc₁, hBeck⟩ := AffineSubspace.exists_const_beck_two_extremes_prod
  obtain ⟨K, hKpos, hEnergy⟩ :=
    exists_const_max_affineEnergy_prodEnergy_le_of_nonVertical_vertical.{0}
  obtain ⟨C_grid, hC_grid, hGrid⟩ := exists_const_gridIncidences_le_real
  let K₂ : ℝ := C_grid * max ((K * max (C₀ ^ (1 / 2 : ℝ)) C₀) ^ (1 / 6 : ℝ)) 1
  have hK₂ : 0 < K₂ := by positivity
  let c₂ : ℝ := c₁ / (8 * K₂)
  have hc₂ : 0 < c₂ := by positivity
  let c : ℝ := min ((c₂ / 3) ^ (6 / 7 : ℝ)) ((c₂ / 3) ^ 2)
  refine ⟨c, lt_min (Real.rpow_pos_of_pos (by positivity) _) (sq_pos_of_pos (by positivity)),
    fun {δ₁ δ₂} hδ₁ hδ₂ ↦ ?_⟩
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_ge_rpow (max (4 * C₀) (2 * C₀ * C₁ + 1)) δ₁ hδ₁
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_ge_rpow (2 * C₀ * C₁ + 1) δ₂ hδ₂
  obtain ⟨N₃, hN₃⟩ : ∃ N : ℕ, 1 < δ₁ → C₀ + 1 ≤ (N : ℝ) ^ (δ₁ - 1) := by
    by_cases h : 1 < δ₁
    · obtain ⟨N, _, hN⟩ := exists_nat_ge_rpow (C₀ + 1) (δ₁ - 1) (sub_pos.mpr h)
      exact ⟨N, fun _ ↦ hN⟩
    · exact ⟨1, fun h' ↦ absurd h' h⟩
  let N₀ : ℕ := max (Nat.ceil (max 4 (4 / c₁))) (max (max N₁ N₂) N₃)
  refine ⟨N₀, fun P hPN₀ h_thru h_other ↦ ?_⟩
  have hNbase_le : (Nat.ceil (max 4 (4 / c₁)) : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast (le_max_left _ _).trans hPN₀
  have h4leP : (4 : ℝ) ≤ (P.card : ℝ) :=
    (le_max_left 4 (4 / c₁)).trans ((Nat.le_ceil _).trans hNbase_le)
  have h4c₁leP : 4 / c₁ ≤ (P.card : ℝ) :=
    (le_max_right 4 (4 / c₁)).trans ((Nat.le_ceil _).trans hNbase_le)
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by linarith
  have hPδ₁ : max (4 * C₀) (2 * C₀ * C₁ + 1) ≤ (P.card : ℝ) ^ δ₁ := hN₁.trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hPN₀) hδ₁.le)
  have hPδ₂ : 2 * C₀ * C₁ + 1 ≤ (P.card : ℝ) ^ δ₂ := hN₂.trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hPN₀) hδ₂.le)
  let P' := P.filter fun p ↦ ¬ p.orthogonal (yAxisProjLine ℝ) ∧ ¬ p.orthogonal (infProjLine ℝ)
  obtain ⟨hP'_half, hP'_two⟩ :=
    proj_cor24_remove_axes P h4leP ((le_max_left _ _).trans hPδ₁) h_thru
  have hδ₁_le : δ₁ ≤ 1 := proj_cor24_delta_le_one P hPpos (fun hgt ↦ by
    have hN₃_le : (N₃ : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast (le_max_right (max N₁ N₂) N₃).trans ((le_max_right _ _).trans hPN₀)
    exact (hN₃ hgt).trans (Real.rpow_le_rpow (Nat.cast_nonneg N₃) hN₃_le (sub_pos.mpr hgt).le))
    (by omega) h_thru
  let P_aff : Finset (ℝ × ℝ) :=
    (P.preimage (affinePlaneToProj ℝ) (affinePlaneToProj ℝ).injective.injOn).filter fun p ↦ p.1 ≠ 0
  have hP_aff_map : P_aff.map (affinePlaneToProj ℝ) = P' := by
    ext q; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_preimage, P_aff, P']
    constructor
    · rintro ⟨p, ⟨hpP, hp1⟩, rfl⟩
      exact ⟨hpP, (orthogonal_yAxisProjLine_affinePlaneToProj_iff p).not.mpr hp1,
        not_orthogonal_infProjLine_affinePlaneToProj p⟩
    · rintro ⟨hqP, hqy, hqi⟩
      obtain ⟨p, rfl⟩ := exists_affinePlaneToProj_eq_of_not_orthogonal_inf hqi
      exact ⟨p, ⟨hqP, (orthogonal_yAxisProjLine_affinePlaneToProj_iff p).not.mp hqy⟩, rfl⟩
  have hP_aff_card : P_aff.card = P'.card := by
    rw [← Finset.card_map (affinePlaneToProj ℝ), hP_aff_map]
  have hL_nv_ge := proj_cor24_nonVertical_spanned_lower hC₁ hc₁ hBeck P P_aff hP_aff_map
    (hP_aff_card ▸ hP'_half) (hP_aff_card ▸ hP'_two) h4c₁leP
    ((le_max_right _ _).trans hPδ₁) hPδ₂ h_thru h_other
  have hP_aff_sub : P_aff.map (affinePlaneToProj ℝ) ⊆ P := by
    rw [hP_aff_map]; exact Finset.filter_subset _ _
  have hP_aff_nz : ∀ p ∈ P_aff, p.1 ≠ 0 := fun p hp ↦ (Finset.mem_filter.mp hp).2
  obtain ⟨hA_card, hm_bd, hM_bd⟩ := cor24_affGroup_properties P P_aff hP_aff_sub hP_aff_nz
  have hI_lower := cor24_incidences_lower P P_aff hP_aff_sub hP_aff_nz
  have hE_bd := hEnergy ℝ 0 (affGroupOfPlane P_aff)
    (Nat.floor (C₀ * (P.card : ℝ) ^ (1 - δ₂)))
    (Nat.floor (C₀ * (P.card : ℝ) ^ (1 - δ₁)))
    (fun s b ↦ hM_bd _ s b fun ℓ hℓ ↦ Nat.le_floor ((h_other ℓ hℓ).trans_eq rfl))
    (fun c ↦ hm_bd _ c fun ℓ hℓ ↦ Nat.le_floor ((h_thru ℓ hℓ).trans_eq rfl))
    (fun h ↦ absurd rfl h)
  have hP_nat_pos : 0 < P.card := Nat.cast_pos.mp hPpos
  have hI_upper := cor24_energy_to_grid_bound hC₀ hKpos hC_grid P hP_nat_pos
    (shadowS P) (shadowT P) (affGroupOfPlane P_aff) hA_card hE_bd
    (hGrid (shadowS P) (shadowT P) (affGroupOfPlane P_aff))
  have hineq : c₂ * (P.card : ℝ) ^ 2 ≤
      ((shadowT P).card : ℝ) ^ (1 / 2 : ℝ) * ((shadowS P).card : ℝ) ^ (2 / 3 : ℝ) *
          (P.card : ℝ) ^ (5 / 6 - δ₁ / 12) +
        ((shadowT P).card : ℝ) ^ (1 / 2 : ℝ) * ((shadowS P).card : ℝ) ^ (2 / 3 : ℝ) *
          (P.card : ℝ) ^ (5 / 6 - δ₂ / 6) +
        ((shadowT P).card : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) := by
    have hI_lower' : (((spannedLines ℝ P_aff).filter fun ℓ ↦
          ¬ IsVerticalLine ℓ).card : ℝ) ≤
        (AffineSubspace.pointLineIncidences (shadowS P ×ˢ shadowT P)
          ((affGroupOfPlane P_aff).map toAffineLine) : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr hI_lower
    have hIc : (c₁ / 8) * (P.card : ℝ) ^ 2 ≤
        K₂ * (((shadowT P).card : ℝ) ^ (1 / 2 : ℝ) * ((shadowS P).card : ℝ) ^ (2 / 3 : ℝ) *
            (P.card : ℝ) ^ (5 / 6 - δ₁ / 12) +
          ((shadowT P).card : ℝ) ^ (1 / 2 : ℝ) * ((shadowS P).card : ℝ) ^ (2 / 3 : ℝ) *
            (P.card : ℝ) ^ (5 / 6 - δ₂ / 6) +
          ((shadowT P).card : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ)) :=
      hL_nv_ge.trans (hI_lower'.trans hI_upper)
    have hdiv := div_le_div_of_nonneg_right hIc hK₂.le
    rw [mul_div_cancel_left₀ _ hK₂.ne'] at hdiv
    simpa [c₂, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have halg := cor24_algebra hc₂ (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hδ₁_le hineq
  have hmax_le : max ((shadowS P).card : ℝ) ((shadowT P).card : ℝ) ≤
      (max (projShadow P (yAxisProjLine ℝ)).card (projShadow P (infProjLine ℝ)).card : ℝ) :=
    max_le (le_max_of_le_right (by exact_mod_cast card_shadowS_le P))
      (le_max_of_le_left (by exact_mod_cast card_shadowT_le P))
  exact halg.trans hmax_le

end Corollary24Helpers

/-- **Two-line projective shadow lower bound** for any hypothesis constant `C₀ > 0` (with output
constant `c > 0` independent of `δ₁, δ₂` and `P, l₁, l₂`): if `l₁ ≠ l₂` are distinct projective
lines in `ℙ ℝ (Fin 3 → ℝ)` and `P` is a sufficiently large finite point set (`N₀ ≤ P.card`) with at
most `C₀ |P|^{1 - δ₁}` points on any line through `l₁ ∩ l₂` and at most `C₀ |P|^{1 - δ₂}` points on
any other line, then
$$\max\{|L(P) \cap l_1|, |L(P) \cap l_2|\} \ge
  c \min\{|P|^{1 + \delta_1 / 14},\, |P|^{1 + \delta_2 / 7}\}.$$ -/
theorem exists_const_max_card_projShadow_ge_of_const {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {δ₁ δ₂ : ℝ}, 0 < δ₁ → 0 < δ₂ →
        ∃ N₀ : ℕ, ∀ (P : Finset (ℙ ℝ (Fin 3 → ℝ)))
          (l₁ l₂ : ℙ ℝ (Fin 3 → ℝ)) (hl : l₁ ≠ l₂),
          N₀ ≤ P.card →
          (∀ ℓ : ℙ ℝ (Fin 3 → ℝ), (projLineInter hl).orthogonal ℓ →
            ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
              C₀ * (P.card : ℝ) ^ (1 - δ₁)) →
          (∀ ℓ : ℙ ℝ (Fin 3 → ℝ), ¬ (projLineInter hl).orthogonal ℓ →
            ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
              C₀ * (P.card : ℝ) ^ (1 - δ₂)) →
          c * min ((P.card : ℝ) ^ (1 + δ₁ / 14)) ((P.card : ℝ) ^ (1 + δ₂ / 7)) ≤
            (max (projShadow P l₁).card (projShadow P l₂).card : ℝ) := by
  obtain ⟨c, hc, hstd⟩ := proj_cor24_standard_lines hC₀
  refine ⟨c, hc, fun {δ₁ δ₂} hδ₁ hδ₂ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hstd hδ₁ hδ₂
  refine ⟨N₀, fun P l₁ l₂ hl hPN₀ h_thru h_other ↦ ?_⟩
  obtain ⟨T, hl₁, hl₂⟩ := exists_linearEquiv_map_lines_eq hl
  let P' := P.map (projEquiv T).toEmbedding
  have hcard : P'.card = P.card := Finset.card_map _
  have hinter_eq : projEquiv T (projLineInter hl) =
      projLineInter (yAxisProjLine_ne_infProjLine (F := ℝ)) := by
    rw [projEquiv_projLineInter T hl]; simp only [hl₁, hl₂]
  have hres := hN₀ P' (hcard ▸ hPN₀)
    (fun ℓ' hℓ' ↦ by
      let ℓ := (projEquiv (dualLinearEquiv T)).symm ℓ'
      have hℓ_eq : projEquiv (dualLinearEquiv T) ℓ = ℓ' :=
        (projEquiv (dualLinearEquiv T)).apply_symm_apply ℓ'
      rw [← hℓ_eq, ncard_orthogonal_map_projEquiv, hcard]
      exact h_thru ℓ (by rwa [← orthogonal_projEquiv_dualLinearEquiv_iff T, hℓ_eq, hinter_eq]))
    (fun ℓ' hℓ' ↦ by
      let ℓ := (projEquiv (dualLinearEquiv T)).symm ℓ'
      have hℓ_eq : projEquiv (dualLinearEquiv T) ℓ = ℓ' :=
        (projEquiv (dualLinearEquiv T)).apply_symm_apply ℓ'
      rw [← hℓ_eq, ncard_orthogonal_map_projEquiv, hcard]
      exact h_other ℓ (by rwa [← orthogonal_projEquiv_dualLinearEquiv_iff T, hℓ_eq, hinter_eq]))
  have hs1 : (projShadow P' (yAxisProjLine ℝ)).card = (projShadow P l₁).card := by
    rw [← hl₁]; exact card_projShadow_map_projEquiv T P l₁
  have hs2 : (projShadow P' (infProjLine ℝ)).card = (projShadow P l₂).card := by
    rw [← hl₂]; exact card_projShadow_map_projEquiv T P l₂
  rwa [hcard, hs1, hs2] at hres

/-- **Two-line projective shadow lower bound** with unit hypothesis constant (`C₀ = 1`) and an
absolute output constant `c > 0`. -/
theorem exists_const_max_card_projShadow_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {δ₁ δ₂ : ℝ}, 0 < δ₁ → 0 < δ₂ →
        ∃ N₀ : ℕ, ∀ (P : Finset (ℙ ℝ (Fin 3 → ℝ)))
          (l₁ l₂ : ℙ ℝ (Fin 3 → ℝ)) (hl : l₁ ≠ l₂),
          N₀ ≤ P.card →
          (∀ ℓ : ℙ ℝ (Fin 3 → ℝ), (projLineInter hl).orthogonal ℓ →
            ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
              (P.card : ℝ) ^ (1 - δ₁)) →
          (∀ ℓ : ℙ ℝ (Fin 3 → ℝ), ¬ (projLineInter hl).orthogonal ℓ →
            ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
              (P.card : ℝ) ^ (1 - δ₂)) →
          c * min ((P.card : ℝ) ^ (1 + δ₁ / 14)) ((P.card : ℝ) ^ (1 + δ₂ / 7)) ≤
            (max (projShadow P l₁).card (projShadow P l₂).card : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_const_max_card_projShadow_ge_of_const (C₀ := 1) zero_lt_one
  refine ⟨c, hc, fun {δ₁ δ₂} hδ₁ hδ₂ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := h hδ₁ hδ₂
  exact ⟨N₀, fun P l₁ l₂ hl hP h1 h2 ↦
    hN₀ P l₁ l₂ hl hP (fun ℓ hℓ ↦ by simpa using h1 ℓ hℓ) (fun ℓ hℓ ↦ by simpa using h2 ℓ hℓ)⟩

end TwoLineShadow

/-! ### 2. Cartesian Product Shadow Bound -/

section CartesianShadow

open Projectivization

private def swapFin3LinearEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 1, v 0, v 2]
  invFun v := ![v 1, v 0, v 2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' r u := by ext i; fin_cases i <;> rfl

private lemma dualLinearEquiv_swapFin3 :
    dualLinearEquiv swapFin3LinearEquiv = swapFin3LinearEquiv := by
  ext w j
  have h := dualLinearEquiv_def swapFin3LinearEquiv (Pi.single j 1) w
  rw [dotProduct_comm, dotProduct_single, mul_one] at h
  rw [h]
  fin_cases j <;> simp [swapFin3LinearEquiv, dotProduct, Fin.sum_univ_three]

private lemma projEquiv_swap_affinePlaneToProj (p : ℝ × ℝ) :
    projEquiv swapFin3LinearEquiv (affinePlaneToProj ℝ p) =
      affinePlaneToProj ℝ (p.2, p.1) := by
  rw [affinePlaneToProj_apply, projEquiv_apply, affinePlaneToProj_apply]
  congr 1

private lemma projEquiv_swap_affineLineToProj {ℓ : AffineSubspace ℝ (ℝ × ℝ)}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) :
    projEquiv (dualLinearEquiv swapFin3LinearEquiv) (affineLineToProj ℝ ℓ) =
      affineLineToProj ℝ (ℓ.map (swapAffineEquiv ℝ).toAffineMap) := by
  rw [dualLinearEquiv_swapFin3]
  have hℓ' : Module.finrank ℝ (ℓ.map (swapAffineEquiv ℝ).toAffineMap).direction = 1 := by
    rw [AffineSubspace.finrank_direction_map_toAffineMap]; exact hℓ
  obtain ⟨p, hp⟩ := (ℓ.eq_bot_or_nonempty).resolve_left fun hbot ↦ by
    have : Module.finrank ℝ ℓ.direction = 0 := by
      rw [hbot, AffineSubspace.direction_bot, finrank_bot]
    omega
  obtain ⟨v, hv_ne, _⟩ := finrank_eq_one_iff'.mp hℓ
  let q : ℝ × ℝ := p + v.1
  have hqv : q -ᵥ p = v.1 := by simp [q, vsub_eq_sub]
  have hq_mem : q ∈ ℓ := by
    have hmem : v.1 ∈ ℓ.direction := v.2; rw [← hqv] at hmem
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem hp
  have hpq : p ≠ q := fun h ↦ hv_ne (Subtype.ext (by
    have : q -ᵥ p = 0 := vsub_eq_zero_iff_eq.mpr h.symm; rwa [hqv] at this))
  have hpq_map : (p.2, p.1) ≠ (q.2, q.1) :=
    fun h ↦ hpq (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have hL1 : projEquiv swapFin3LinearEquiv (affineLineToProj ℝ ℓ) =
      projLineThrough ((affinePlaneToProj ℝ).injective.ne hpq_map) := by
    refine eq_projLineThrough_of_orthogonal _ ?_ ?_
    · rw [← projEquiv_swap_affinePlaneToProj p]
      have := (orthogonal_projEquiv_dualLinearEquiv_iff swapFin3LinearEquiv
        (affinePlaneToProj ℝ p) (affineLineToProj ℝ ℓ)).mpr
        ((orthogonal_affinePlaneToProj_affineLineToProj_iff hℓ p).mpr hp)
      rwa [dualLinearEquiv_swapFin3] at this
    · rw [← projEquiv_swap_affinePlaneToProj q]
      have := (orthogonal_projEquiv_dualLinearEquiv_iff swapFin3LinearEquiv
        (affinePlaneToProj ℝ q) (affineLineToProj ℝ ℓ)).mpr
        ((orthogonal_affinePlaneToProj_affineLineToProj_iff hℓ q).mpr hq_mem)
      rwa [dualLinearEquiv_swapFin3] at this
  have hL2 : affineLineToProj ℝ (ℓ.map (swapAffineEquiv ℝ).toAffineMap) =
      projLineThrough ((affinePlaneToProj ℝ).injective.ne hpq_map) :=
    eq_projLineThrough_of_orthogonal _
      ((orthogonal_affinePlaneToProj_affineLineToProj_iff hℓ' _).mpr
        (AffineSubspace.mem_map.mpr ⟨p, hp, by simp⟩))
      ((orthogonal_affinePlaneToProj_affineLineToProj_iff hℓ' _).mpr
        (AffineSubspace.mem_map.mpr ⟨q, hq_mem, by simp⟩))
  exact hL1.trans hL2.symm

private lemma ncard_cartesian_orthogonal_le (A : Finset ℝ) (ℓ : ℙ ℝ (Fin 3 → ℝ)) :
    ({p : ℙ ℝ (Fin 3 → ℝ) |
        p ∈ (A ×ˢ A).map (affinePlaneToProj ℝ) ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
      (((A ×ˢ A).map (affinePlaneToProj ℝ)).card : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
  classical
  let P := (A ×ˢ A).map (affinePlaneToProj ℝ)
  have hP_card : P.card = A.card ^ 2 := by rw [Finset.card_map, Finset.card_product, sq]
  have hrpow : (P.card : ℝ) ^ (1 - (1 / 2 : ℝ)) = (A.card : ℝ) := by
    rw [hP_card, Nat.cast_pow, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
      ← Real.rpow_natCast (A.card : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  rw [hrpow, ncard_filter_orthogonal_eq_card]
  by_cases hinf : ℓ = infProjLine ℝ
  · subst hinf
    have hemp : P.filter (fun p ↦ p.orthogonal (infProjLine ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro _ hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
      exact not_orthogonal_infProjLine_affinePlaneToProj q
    rw [hemp, Finset.card_empty, Nat.cast_zero]; exact Nat.cast_nonneg _
  · obtain ⟨m, hm_dim, rfl⟩ := exists_affineLineToProj_eq_of_ne_inf hinf
    have hfilt : (P.filter fun p ↦ p.orthogonal (affineLineToProj ℝ m)).card =
        ((A ×ˢ A).filter fun q ↦ q ∈ m).card := by
      rw [Finset.filter_map, Finset.card_map]; congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_product, Function.comp_apply,
        orthogonal_affinePlaneToProj_affineLineToProj_iff hm_dim]
    rw [hfilt]
    have hle_nat : ((A ×ˢ A).filter fun q ↦ q ∈ m).card ≤ A.card := by
      rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hm_dim with
        ⟨c, rfl⟩ | ⟨s, b, rfl⟩
      · refine Finset.card_le_card_of_injOn Prod.snd
          (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2)
          fun q₁ hq₁ q₂ hq₂ heq ↦ Prod.ext (by
            have h1 := (Finset.mem_filter.mp hq₁).2
            have h2 := (Finset.mem_filter.mp hq₂).2
            rw [mem_verticalLine_iff] at h1 h2; exact h1.trans h2.symm) heq
      · refine Finset.card_le_card_of_injOn Prod.fst
          (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
          fun q₁ hq₁ q₂ hq₂ heq ↦ Prod.ext heq (by
            have h1 := (Finset.mem_filter.mp hq₁).2
            have h2 := (Finset.mem_filter.mp hq₂).2
            rw [mem_nonVerticalLine_iff] at h1 h2; rw [h1, h2, heq])
    exact_mod_cast hle_nat

/-- **Cartesian-product projective shadow lower bound**: for any finite `A : Finset ℝ` with
`A.card ≠ 1` and any `1`-dimensional affine line `ℓ` in `ℝ × ℝ` not of the form `y = x` or
`y = -x + k`, the projective shadow of `A × A` on `ℓ` has size at least `c * |A| ^ (2 + 1 / 14)`. -/
theorem exists_const_card_projShadow_cartesian_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ (A : Finset ℝ) (ℓ : AffineSubspace ℝ (ℝ × ℝ)),
        A.card ≠ 1 →
        Module.finrank ℝ ℓ.direction = 1 →
        ℓ ≠ nonVerticalLine 1 0 →
        (∀ k : ℝ, ℓ ≠ nonVerticalLine (-1) k) →
        c * (A.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤
          ((projShadow ((A ×ˢ A).map (affinePlaneToProj ℝ)) (affineLineToProj ℝ ℓ)).card : ℝ) := by
  obtain ⟨c₀, hc₀, hcor24⟩ := exists_const_max_card_projShadow_ge
  obtain ⟨N₀, hN₀⟩ := hcor24 (δ₁ := 1 / 2) (δ₂ := 1 / 2) (by norm_num) (by norm_num)
  let N₁ : ℕ := max 2 N₀
  let c : ℝ := min c₀ (2 / (N₁ : ℝ) ^ (2 + 1 / 14 : ℝ))
  refine ⟨c, lt_min hc₀ (by positivity), fun A ℓ hA1 hℓ hℓ_diag hℓ_anti ↦ ?_⟩
  rcases Nat.eq_zero_or_pos A.card with hA0 | _
  · rw [hA0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]; exact Nat.cast_nonneg _
  have hA2 : 2 ≤ A.card := by omega
  by_cases hAN : N₁ ≤ A.card
  · let P := (A ×ˢ A).map (affinePlaneToProj ℝ)
    have hP_card : P.card = A.card ^ 2 := by rw [Finset.card_map, Finset.card_product, sq]
    have hN₀_le_P : N₀ ≤ P.card := by
      rw [hP_card]; exact (le_max_right 2 N₀).trans (hAN.trans (Nat.le_self_pow two_ne_zero _))
    let ℓ' := ℓ.map (swapAffineEquiv ℝ).toAffineMap
    have hℓ_ne : affineLineToProj ℝ ℓ ≠ affineLineToProj ℝ ℓ' := by
      intro heq
      have hℓ'_dim : Module.finrank ℝ ℓ'.direction = 1 := by
        rw [AffineSubspace.finrank_direction_map_toAffineMap]; exact hℓ
      have hself : ℓ' = ℓ := (affineLineToProj_injOn hℓ hℓ'_dim heq).symm
      rw [map_swapAffineEquiv_eq_self_iff (by norm_num) hℓ] at hself
      rcases hself with h1 | ⟨k, h2⟩
      · exact hℓ_diag h1
      · exact hℓ_anti k h2
    have hP_swap : P.map (projEquiv swapFin3LinearEquiv).toEmbedding = P := by
      ext x; simp only [P, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩
        rw [projEquiv_swap_affinePlaneToProj]
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        exact ⟨(b, a), Finset.mk_mem_product hb ha, rfl⟩
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        exact ⟨affinePlaneToProj ℝ (b, a), ⟨(b, a), Finset.mk_mem_product hb ha, rfl⟩,
          projEquiv_swap_affinePlaneToProj (b, a)⟩
    have hshadow_eq : (projShadow P (affineLineToProj ℝ ℓ')).card =
        (projShadow P (affineLineToProj ℝ ℓ)).card := by
      rw [← projEquiv_swap_affineLineToProj hℓ]
      have := card_projShadow_map_projEquiv swapFin3LinearEquiv P (affineLineToProj ℝ ℓ)
      rwa [hP_swap] at this
    have hbound := hN₀ P (affineLineToProj ℝ ℓ) (affineLineToProj ℝ ℓ') hℓ_ne hN₀_le_P
      (fun m _ ↦ ncard_cartesian_orthogonal_le A m) (fun m _ ↦ ncard_cartesian_orthogonal_le A m)
    rw [hshadow_eq, max_self, hP_card, Nat.cast_pow] at hbound
    have hmin_eq : min (((A.card : ℝ) ^ (2 : ℕ)) ^ (1 + (1 / 2 : ℝ) / 14))
        (((A.card : ℝ) ^ (2 : ℕ)) ^ (1 + (1 / 2 : ℝ) / 7)) =
        (A.card : ℝ) ^ (2 + 1 / 14 : ℝ) := by
      have h1 : (((A.card : ℝ) ^ (2 : ℕ)) ^ (1 + (1 / 2 : ℝ) / 14)) =
          (A.card : ℝ) ^ (2 + 1 / 14 : ℝ) := by
        rw [← Real.rpow_natCast (A.card : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; norm_num
      have h2 : (((A.card : ℝ) ^ (2 : ℕ)) ^ (1 + (1 / 2 : ℝ) / 7)) =
          (A.card : ℝ) ^ (2 + 1 / 7 : ℝ) := by
        rw [← Real.rpow_natCast (A.card : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; norm_num
      rw [h1, h2, min_eq_left]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ A.card))
        (by norm_num)
    rw [hmin_eq] at hbound
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hbound
  · push Not at hAN
    have h2_proj : (2 : ℝ) ≤
        ((projShadow ((A ×ˢ A).map (affinePlaneToProj ℝ)) (affineLineToProj ℝ ℓ)).card : ℝ) := by
      exact_mod_cast (two_le_card_lineShadow_cartesian hA2 hℓ).trans
        (card_lineShadow_le_card_projShadow (A ×ˢ A) hℓ)
    have hpow_le : (A.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤ (N₁ : ℝ) ^ (2 + 1 / 14 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hAN.le) (by norm_num)
    have hsmall : (2 / (N₁ : ℝ) ^ (2 + 1 / 14 : ℝ)) * (A.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (hsmall.trans h2_proj)

/-- **Cartesian-product affine line shadow lower bound**: for any finite `A : Finset ℝ` with
`A.card ≠ 1` and any `1`-dimensional affine line `ℓ` in `ℝ × ℝ` not of the form `y = x` or
`y = -x + k`, $$|L(A \times A) \cap \ell| \ge c\, |A|^{2 + 1/14}.$$ -/
theorem exists_const_card_lineShadow_cartesian_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ (A : Finset ℝ) (ℓ : AffineSubspace ℝ (ℝ × ℝ)),
        A.card ≠ 1 →
        Module.finrank ℝ ℓ.direction = 1 →
        ℓ ≠ nonVerticalLine 1 0 →
        (∀ k : ℝ, ℓ ≠ nonVerticalLine (-1) k) →
        c * (A.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤ ((lineShadow ℝ (A ×ˢ A) ℓ).card : ℝ) := by
  obtain ⟨c₀, hc₀, hproj⟩ := exists_const_card_projShadow_cartesian_ge
  refine ⟨c₀ / 2, by positivity, fun A ℓ hA1 hℓ h1 h2 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos A.card with hA0 | _
  · rw [hA0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]; exact Nat.cast_nonneg _
  have hA2 : 2 ≤ A.card := by omega
  have hproj_le : (projShadow ((A ×ˢ A).map (affinePlaneToProj ℝ))
      (affineLineToProj ℝ ℓ)).card ≤ 2 * (lineShadow ℝ (A ×ˢ A) ℓ).card := by
    have hadd := card_projShadow_le_card_lineShadow_add_one (A ×ˢ A) hℓ
    have h2 := two_le_card_lineShadow_cartesian hA2 hℓ
    omega
  have hproj_real : ((projShadow ((A ×ˢ A).map (affinePlaneToProj ℝ))
      (affineLineToProj ℝ ℓ)).card : ℝ) ≤
      2 * ((lineShadow ℝ (A ×ˢ A) ℓ).card : ℝ) := by exact_mod_cast hproj_le
  linarith [(hproj A ℓ hA1 hℓ h1 h2).trans hproj_real]

end CartesianShadow

/-! ### 3. Intended-Domain Non-Vacuity and Edge-Case Sharpness Witnesses -/

section Witnesses

open Projectivization

/-- Intended-domain non-vacuity witness for the two-line projective shadow theorem above any
cardinality threshold `N₀`: for any `N₀ : ℕ`, taking `m = max 2 N₀` and the embedded grid
`{1, ..., m} × {1, ..., m}` in `ℙ ℝ (Fin 3 → ℝ)` yields `N₀ ≤ P.card`, at most `|P|^{1 - 1/2}`
points on every projective line, and nonzero shadows on both `yAxisProjLine ℝ` and
`infProjLine ℝ`. -/
theorem exists_projShadow_witness_real (N₀ : ℕ) :
    ∃ (P : Finset (ℙ ℝ (Fin 3 → ℝ))) (l₁ l₂ : ℙ ℝ (Fin 3 → ℝ)) (hl : l₁ ≠ l₂),
      N₀ ≤ P.card ∧
      (∀ ℓ : ℙ ℝ (Fin 3 → ℝ), (projLineInter hl).orthogonal ℓ →
        ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
          (P.card : ℝ) ^ (1 - (1 / 2 : ℝ))) ∧
      (∀ ℓ : ℙ ℝ (Fin 3 → ℝ), ¬ (projLineInter hl).orthogonal ℓ →
        ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
          (P.card : ℝ) ^ (1 - (1 / 2 : ℝ))) ∧
      0 < (projShadow P l₁).card ∧ 0 < (projShadow P l₂).card := by
  let m : ℕ := max 2 N₀
  let A : Finset ℝ := (Finset.Icc 1 m).image (fun k : ℕ ↦ (k : ℝ))
  have hm2 : 2 ≤ m := le_max_left 2 N₀
  have hA_card : A.card = m := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  let P : Finset (ℙ ℝ (Fin 3 → ℝ)) := (A ×ˢ A).map (affinePlaneToProj ℝ)
  have hP_card : P.card = m ^ 2 := by rw [Finset.card_map, Finset.card_product, hA_card, sq]
  have hN₀_le : N₀ ≤ P.card := by
    rw [hP_card]; exact (le_max_right 2 N₀).trans (Nat.le_self_pow two_ne_zero m)
  have hbd : ∀ ℓ : ℙ ℝ (Fin 3 → ℝ),
      ({p : ℙ ℝ (Fin 3 → ℝ) | p ∈ P ∧ p.orthogonal ℓ}.ncard : ℝ) ≤
        (P.card : ℝ) ^ (1 - (1 / 2 : ℝ)) := fun ℓ ↦ by
    simpa only [P, Finset.card_map, Finset.card_product, sq] using
      ncard_cartesian_orthogonal_le A ℓ
  have h1A : (1 : ℝ) ∈ A := Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
  have h2A : (2 : ℝ) ∈ A := Finset.mem_image.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, hm2⟩, by simp⟩
  have h12_ne : affinePlaneToProj ℝ (1, 1) ≠ affinePlaneToProj ℝ (2, 2) :=
    (affinePlaneToProj ℝ).injective.ne (by norm_num)
  let L₁₂ := projLineThrough h12_ne
  have hL12_sp : L₁₂ ∈ spannedProjLines P := projLineThrough_mem_spannedProjLines
    (Finset.mem_map.mpr ⟨(1, 1), Finset.mk_mem_product h1A h1A, rfl⟩)
    (Finset.mem_map.mpr ⟨(2, 2), Finset.mk_mem_product h2A h2A, rfl⟩) h12_ne
  have hL12_eq : L₁₂ = affineLineToProj ℝ (nonVerticalLine 1 0) := by
    refine (eq_projLineThrough_of_orthogonal h12_ne ?_ ?_).symm <;>
      rw [orthogonal_affinePlaneToProj_affineLineToProj_iff
        (finrank_direction_nonVerticalLine 1 0)] <;> simp
  have hne_y : L₁₂ ≠ yAxisProjLine ℝ := by
    rw [hL12_eq, affineLineToProj_nonVerticalLine, yAxisProjLine_def]
    intro h; obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h
    have := congrFun ha 1; norm_num at this
  have hne_inf : L₁₂ ≠ infProjLine ℝ :=
    hL12_eq ▸ affineLineToProj_ne_infProjLine (finrank_direction_nonVerticalLine 1 0)
  exact ⟨P, yAxisProjLine ℝ, infProjLine ℝ, yAxisProjLine_ne_infProjLine, hN₀_le,
    fun ℓ _ ↦ hbd ℓ, fun ℓ _ ↦ hbd ℓ,
    Finset.card_pos.mpr ⟨projLineInter hne_y, projLineInter_mem_projShadow hL12_sp hne_y⟩,
    Finset.card_pos.mpr ⟨projLineInter hne_inf, projLineInter_mem_projShadow hL12_sp hne_inf⟩⟩

/-- Intended-domain non-vacuity witness for the Cartesian-product affine shadow bound: for
`A = {0, 1, 2, 3}` and `ℓ = nonVerticalLine 2 1` (`y = 2x + 1`), `ℓ` satisfies all hypotheses and
receives a positive shadow `2 ≤ (lineShadow ℝ (A ×ˢ A) ℓ).card`. -/
theorem exists_lineShadow_cartesian_witness_real :
    ∃ (A : Finset ℝ) (ℓ : AffineSubspace ℝ (ℝ × ℝ)),
      A.card = 4 ∧ A.card ≠ 1 ∧
      Module.finrank ℝ ℓ.direction = 1 ∧
      ℓ ≠ nonVerticalLine 1 0 ∧
      (∀ k : ℝ, ℓ ≠ nonVerticalLine (-1) k) ∧
      2 ≤ (lineShadow ℝ (A ×ˢ A) ℓ).card := by
  let A : Finset ℝ := {0, 1, 2, 3}
  have hA4 : A.card = 4 := by
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  refine ⟨A, nonVerticalLine 2 1, hA4, by omega, finrank_direction_nonVerticalLine 2 1,
    (fun h ↦ absurd (nonVerticalLine_inj.mp h).1 (by norm_num)),
    (fun k h ↦ absurd (nonVerticalLine_inj.mp h).1 (by norm_num)),
    two_le_card_lineShadow_cartesian (by omega) (finrank_direction_nonVerticalLine 2 1)⟩

/-- Edge-case sharpness witness showing `A.card ≠ 1` is necessary for the Cartesian-product shadow
bound: when `A = {0}` has `A.card = 1`, `A × A` is a singleton, so `lineShadow ℝ (A ×ˢ A) ℓ = ∅`
for every non-excluded line `ℓ`, falsifying `c * |A| ^ (2 + 1 / 14) ≤ |L(A × A) ∩ ℓ|` for every
`c > 0`. -/
theorem exists_cartesian_singleton_lineShadow_empty :
    ∃ (A : Finset ℝ) (ℓ : AffineSubspace ℝ (ℝ × ℝ)),
      A.card = 1 ∧
      Module.finrank ℝ ℓ.direction = 1 ∧
      ℓ ≠ nonVerticalLine 1 0 ∧
      (∀ k : ℝ, ℓ ≠ nonVerticalLine (-1) k) ∧
      (lineShadow ℝ (A ×ˢ A) ℓ).card = 0 ∧
      ∀ c : ℝ, 0 < c →
        ¬ (c * (A.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤ ((lineShadow ℝ (A ×ˢ A) ℓ).card : ℝ)) := by
  let A : Finset ℝ := {0}
  have hprod : A ×ˢ A = {((0 : ℝ), (0 : ℝ))} := Finset.singleton_product_singleton
  refine ⟨A, nonVerticalLine 2 1, Finset.card_singleton 0,
    finrank_direction_nonVerticalLine 2 1,
    (fun h ↦ by norm_num [nonVerticalLine_inj] at h),
    (fun k h ↦ by norm_num [nonVerticalLine_inj] at h),
    by rw [hprod, lineShadow_singleton, Finset.card_empty], ?_⟩
  intro c hc hle
  rw [hprod, lineShadow_singleton, Finset.card_empty, Finset.card_singleton, Nat.cast_one,
    Nat.cast_zero, Real.one_rpow, mul_one] at hle
  linarith

end Witnesses

end Papers.arxiv_1911_03401
