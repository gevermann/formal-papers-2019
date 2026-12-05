module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Barak, Pravesh K. Kothari, and David
   Steurer, "Small-Set Expansion in Shortcode Graph and the 2-to-2 Conjecture",
   lipics-itcs-2019-9, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_9.Defs

import Papers.lipics_itcs_2019_9.Completeness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Set Expansion Implies Soundness for Degree-2 Shortcode Tests (§2)

Formalizes Section 2 and Theorem 9 of Barak, Kothari, and Steurer (LIPIcs ITCS 2019):

- **Lemma 14 (`uniqueSoundness_implies_shortcodeSoundness`)**: Hypothesis 13 (soundness of the
  unique degree-2 Shortcode consistency test, Test 3) implies Hypothesis 4 (soundness of the 2-to-2
  degree-2 Shortcode consistency test, Test 2), via the random linear shift `G_h(M) = F(M) + M h`.
- **Converse (`shortcodeSoundness_implies_uniqueSoundness`)**: Hypothesis 4 trivially implies
  Hypothesis 13, establishing equivalence of the 2-to-2 and unique Shortcode soundness hypotheses.
- **Lemma 15 (`shortcodeExpansion_implies_uniqueSoundness`)**: Hypothesis 8 (Shortcode Expansion
  Hypothesis) implies Hypothesis 13, by averaging over level sets `S_w = F⁻¹({w})` and decoding
  with an affine strategy constant on the resulting `r`-nice set.
- **Theorem 9 (`shortcodeExpansion_implies_shortcodeSoundness`)**: Hypothesis 8 implies
  Hypothesis 4.
-/

public section

namespace Papers.lipics_itcs_2019_9

open scoped Matrix

/-! ### 1. Lemma 14: From Unique Test to 2-to-2 Test (§2.1) -/

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod_two_vec_add_self {k : ℕ} (v : Fin k → ZMod 2) : v + v = 0 := by
  ext i
  exact zmod_two_add_self (v i)

/-- For any labeling `F` on `Mat_{ℓ, n}(𝔽₂)`, there exists a linear shift `h ∈ 𝔽₂ⁿ` such that
`G(M) = F(M) + M *ᵥ h` passes Test 3 (unique test) with probability at least half the probability
that `F` passes Test 2 (2-to-2 test). -/
theorem exists_shift_shortcodeUniqueTestProb_ge_half {ℓ n : ℕ}
    (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2)) :
    ∃ h : Fin n → ZMod 2,
      shortcodeUniqueTestProb (fun M ↦ F M + M *ᵥ h) ≥ shortcode2to2TestProb F / 2 := by
  classical
  let Triple := Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)
  let G : (Fin n → ZMod 2) → Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2) :=
    fun h M ↦ F M + M *ᵥ h
  have hshift_eq : ∀ (h : Fin n → ZMod 2) (M : Matrix (Fin ℓ) (Fin n) (ZMod 2))
      (a : Fin ℓ → ZMod 2) (b : Fin n → ZMod 2),
      G h (M + Matrix.vecMulVec a b) = G h M ↔
        F (M + Matrix.vecMulVec a b) + (b ⬝ᵥ h) • a = F M := by
    intro h M a b
    have hmul : (M + Matrix.vecMulVec a b) *ᵥ h = M *ᵥ h + (b ⬝ᵥ h) • a := by
      rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
      ext i
      simp [mul_comm]
    simp only [G, hmul]
    constructor
    · intro heq
      have h1 : F (M + Matrix.vecMulVec a b) + (b ⬝ᵥ h) • a + M *ᵥ h = F M + M *ᵥ h := by
        simpa [add_assoc, add_comm, add_left_comm] using heq
      exact add_right_cancel h1
    · intro heq
      calc
        F (M + Matrix.vecMulVec a b) + (M *ᵥ h + (b ⬝ᵥ h) • a) =
            (F (M + Matrix.vecMulVec a b) + (b ⬝ᵥ h) • a) + M *ᵥ h := by abel
        _ = F M + M *ᵥ h := by rw [heq]
  have hfiber : ∀ t : Triple, shortcode2to2Accepts F t.1 t.2.1 t.2.2 →
      Fintype.card (Fin n → ZMod 2) ≤
        2 * (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
          G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1).card := by
    rintro ⟨M, a, b⟩ hacc
    dsimp only
    by_cases hb : b = 0
    · subst hb
      have hall : (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
          G h (M + Matrix.vecMulVec a 0) = G h M) = Finset.univ := by
        ext h
        simp [Matrix.vecMulVec_zero]
      rw [hall, Finset.card_univ]
      omega
    · rcases (shortcode2to2Accepts_iff F M a b).mp hacc with heq | heq
      · have hsub : (Finset.univ.filter fun h : Fin n → ZMod 2 ↦ h ⬝ᵥ b = 0) ⊆
            (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
              G h (M + Matrix.vecMulVec a b) = G h M) := by
          intro h hh
          rw [Finset.mem_filter] at hh ⊢
          refine ⟨Finset.mem_univ _, (hshift_eq h M a b).mpr ?_⟩
          have hcomm : b ⬝ᵥ h = 0 := by rw [dotProduct_comm]; exact hh.2
          rw [heq, hcomm, zero_smul, add_zero]
        have hle := Finset.card_le_card hsub
        have hhalf := two_mul_card_dotProduct_eq_zero hb
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hhalf
        omega
      · have hsub : (Finset.univ.filter fun h : Fin n → ZMod 2 ↦ h ⬝ᵥ b = 1) ⊆
            (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
              G h (M + Matrix.vecMulVec a b) = G h M) := by
          intro h hh
          rw [Finset.mem_filter] at hh ⊢
          refine ⟨Finset.mem_univ _, (hshift_eq h M a b).mpr ?_⟩
          have hcomm : b ⬝ᵥ h = 1 := by rw [dotProduct_comm]; exact hh.2
          rw [heq, hcomm, one_smul, add_assoc, zmod_two_vec_add_self, add_zero]
        have hle := Finset.card_le_card hsub
        have hhalf := two_mul_card_dotProduct_eq_one hb
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hhalf
        omega
  let S2 : Finset Triple := Finset.univ.filter fun t : Triple ↦
    shortcode2to2Accepts F t.1 t.2.1 t.2.2
  let countU : (Fin n → ZMod 2) → ℕ := fun h ↦
    (Finset.univ.filter fun t : Triple ↦ G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1).card
  have hsum_le :
      Fintype.card (Fin n → ZMod 2) * S2.card ≤ 2 * ∑ h : Fin n → ZMod 2, countU h := by
    have h1 : Fintype.card (Fin n → ZMod 2) * S2.card =
        ∑ _t ∈ S2, Fintype.card (Fin n → ZMod 2) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ t ∈ S2, Fintype.card (Fin n → ZMod 2) ≤
        ∑ t ∈ S2, 2 * (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
          G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1).card :=
      Finset.sum_le_sum fun t ht ↦ hfiber t (Finset.mem_filter.mp ht).2
    have h3 : ∑ t ∈ S2, (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
          G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1).card ≤
        ∑ t : Triple, (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
          G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1).card :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hswap :
        ∑ t : Triple, (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
          G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1).card =
        ∑ h : Fin n → ZMod 2, countU h := by
      simp only [countU, Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    calc
      ∑ _t ∈ S2, Fintype.card (Fin n → ZMod 2)
          ≤ ∑ t ∈ S2, 2 * (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
              G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1).card := h2
      _ = 2 * ∑ t ∈ S2, (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
              G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1).card := by
            rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ t : Triple, (Finset.univ.filter fun h : Fin n → ZMod 2 ↦
              G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1).card :=
            Nat.mul_le_mul_left 2 h3
      _ = 2 * ∑ h : Fin n → ZMod 2, countU h := by rw [hswap]
  have hex : ∃ h : Fin n → ZMod 2, S2.card ≤ 2 * countU h := by
    by_contra hnot
    push Not at hnot
    have hlt : ∑ h : Fin n → ZMod 2, 2 * countU h <
        ∑ _h : Fin n → ZMod 2, S2.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun h _ ↦ hnot h
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    omega
  obtain ⟨h, hh⟩ := hex
  refine ⟨h, ?_⟩
  rw [ge_iff_le, shortcodeUniqueTestProb_eq, shortcode2to2TestProb_eq]
  have hden_pos : (0 : ℝ) < (Nat.card Triple : ℝ) := by
    exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨(0, 0, 0)⟩, inferInstance⟩
  have hS2_eq : Nat.card {t : Triple // shortcode2to2Accepts F t.1 t.2.1 t.2.2} = S2.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hU_eq : Nat.card {t : Triple // G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1} =
      countU h := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Nat.card {t : Triple // shortcode2to2Accepts F t.1 t.2.1 t.2.2} : ℝ) /
      (Nat.card Triple : ℝ)) / 2 ≤
    (Nat.card {t : Triple // G h (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = G h t.1} : ℝ) /
      (Nat.card Triple : ℝ)
  rw [hS2_eq, hU_eq, div_div, div_le_div_iff₀ (by positivity) hden_pos]
  have hcast : (S2.card : ℝ) ≤ 2 * (countU h : ℝ) := by exact_mod_cast hh
  nlinarith

/-- **Lemma 14**: Hypothesis 13 (soundness of Test 3, the unique degree-2 Shortcode consistency
test) implies Hypothesis 4 (soundness of Test 2, the 2-to-2 degree-2 Shortcode consistency test).
-/
theorem uniqueSoundness_implies_shortcodeSoundness :
    ShortcodeUniqueSoundnessConjecture → ShortcodeSoundnessConjecture := by
  rw [shortcodeUniqueSoundnessConjecture_iff, shortcodeSoundnessConjecture_iff]
  intro hU δ hδ
  obtain ⟨ε, hε, r, hr, ℓ₀, hℓ₀⟩ := hU (δ / 2) (by positivity)
  refine ⟨ε, hε, r, hr, ℓ₀, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hℓ₀ ℓ hℓ
  refine ⟨n₀, fun n hn F hF ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_shift_shortcodeUniqueTestProb_ge_half F
  have hG : shortcodeUniqueTestProb (fun M ↦ F M + M *ᵥ h) ≥ δ / 2 := by
    linarith
  obtain ⟨q, t, rL, sL, z, u, hagree⟩ := hn₀ n hn (fun M ↦ F M + M *ᵥ h) hG
  refine ⟨q, t, rL, sL, z + h, u, ?_⟩
  have heq_agree :
      shortcodeAgreeOn F (z + h) u (shortcodeConstraintSet q t rL sL) =
      shortcodeAgreeOn (fun M ↦ F M + M *ᵥ h) z u (shortcodeConstraintSet q t rL sL) := by
    rw [shortcodeAgreeOn_eq, shortcodeAgreeOn_eq]
    congr 2
    let e : {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) //
        M ∈ shortcodeConstraintSet q t rL sL ∧ F M = M *ᵥ (z + h) + u} ≃
      {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) //
        M ∈ shortcodeConstraintSet q t rL sL ∧ F M + M *ᵥ h = M *ᵥ z + u} :=
      { toFun := fun ⟨M, hM, hEq⟩ ↦ ⟨M, hM, by
          rw [hEq, Matrix.mulVec_add]
          calc
            M *ᵥ z + M *ᵥ h + u + M *ᵥ h = M *ᵥ z + u + (M *ᵥ h + M *ᵥ h) := by abel
            _ = M *ᵥ z + u := by rw [zmod_two_vec_add_self, add_zero]⟩
        invFun := fun ⟨M, hM, hEq⟩ ↦ ⟨M, hM, by
          rw [Matrix.mulVec_add]
          calc
            F M = F M + (M *ᵥ h + M *ᵥ h) := by rw [zmod_two_vec_add_self, add_zero]
            _ = (F M + M *ᵥ h) + M *ᵥ h := by abel
            _ = (M *ᵥ z + u) + M *ᵥ h := by rw [hEq]
            _ = M *ᵥ z + M *ᵥ h + u := by abel⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr e
  rw [heq_agree]
  exact hagree

/-- Converse of Lemma 14: Hypothesis 4 (2-to-2 Shortcode soundness) trivially implies
Hypothesis 13 (unique Shortcode soundness), since unique acceptance implies 2-to-2 acceptance. -/
theorem shortcodeSoundness_implies_uniqueSoundness :
    ShortcodeSoundnessConjecture → ShortcodeUniqueSoundnessConjecture := by
  rw [shortcodeSoundnessConjecture_iff, shortcodeUniqueSoundnessConjecture_iff]
  intro hS η hη
  obtain ⟨δ, hδ, r, hr, ℓ₀, hℓ₀⟩ := hS η hη
  refine ⟨δ, hδ, r, hr, ℓ₀, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hℓ₀ ℓ hℓ
  refine ⟨n₀, fun n hn F hF ↦ hn₀ n hn F ?_⟩
  have hle : shortcodeUniqueTestProb F ≤ shortcode2to2TestProb F := by
    rw [shortcodeUniqueTestProb_eq, shortcode2to2TestProb_eq]
    have hden_pos :
        (0 : ℝ) < (Nat.card
          (Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by
      exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨(0, 0, 0)⟩, inferInstance⟩
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    have hnat :
        Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
          F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = F t.1} ≤
        Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
          shortcode2to2Accepts F t.1 t.2.1 t.2.2} := by
      refine Nat.card_le_card_of_injective
        (fun x ↦ ⟨x.1, (shortcode2to2Accepts_iff _ _ _ _).mpr (Or.inl x.2)⟩) ?_
      rintro ⟨t₁, _⟩ ⟨t₂, _⟩ h
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h
    exact_mod_cast hnat
  linarith

/-! ### 2. Lemma 15 and Theorem 9: Expansion Implies Soundness (§2.2) -/

/-- Averaging over level sets `S_w = F⁻¹({w})`: if `F` passes Test 3 with probability at least `η`,
there exists `w ∈ 𝔽₂^ℓ` such that `S_w` is nonempty and has staying probability at least `η`. -/
theorem exists_levelSet_shortcodeStayProb_ge {ℓ n : ℕ}
    (F : Matrix (Fin ℓ) (Fin n) (ZMod 2) → (Fin ℓ → ZMod 2)) {η : ℝ}
    (hF : shortcodeUniqueTestProb F ≥ η) :
    ∃ w : Fin ℓ → ZMod 2,
      ({M | F M = w} : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2))).Nonempty ∧
      shortcodeStayProb {M | F M = w} ≥ η := by
  classical
  let Triple := Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)
  let numW : (Fin ℓ → ZMod 2) → ℕ := fun w ↦
    (Finset.univ.filter fun t : Triple ↦
      F t.1 = w ∧ F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = w).card
  let denW : (Fin ℓ → ZMod 2) → ℕ := fun w ↦
    (Finset.univ.filter fun t : Triple ↦ F t.1 = w).card
  have hsum_num :
      ∑ w : Fin ℓ → ZMod 2, numW w =
      Nat.card {t : Triple // F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = F t.1} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [numW, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = F t.1
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single (F t.1)]
      · simp
      · intro w _ hw
        simp [Ne.symm hw]
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hne : ¬(F t.1 = w ∧ F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = w) := by
        rintro ⟨rfl, h2⟩
        exact h h2
      simp [hne]
  have hsum_den :
      ∑ w : Fin ℓ → ZMod 2, denW w = Nat.card Triple := by
    rw [Nat.card_eq_fintype_card]
    simp only [denW, Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      ∑ t : Triple, ∑ w : Fin ℓ → ZMod 2, (if F t.1 = w then 1 else 0) =
          ∑ _t : Triple, 1 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_eq_single (F t.1)]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      _ = Fintype.card Triple := by simp
  have hden_pos : (0 : ℝ) < (Nat.card Triple : ℝ) := by
    exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨(0, 0, 0)⟩, inferInstance⟩
  have hineq_sum :
      η * ∑ w : Fin ℓ → ZMod 2, (denW w : ℝ) ≤ ∑ w : Fin ℓ → ZMod 2, (numW w : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_num, hsum_den]
    rw [ge_iff_le, shortcodeUniqueTestProb_eq, le_div_iff₀ hden_pos] at hF
    linarith
  have hex : ∃ w : Fin ℓ → ZMod 2, 0 < denW w ∧ η * (denW w : ℝ) ≤ (numW w : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt_all : ∀ w : Fin ℓ → ZMod 2, (numW w : ℝ) ≤ η * (denW w : ℝ) := by
      intro w
      by_cases hd : 0 < denW w
      · exact le_of_lt (hnot w hd)
      · have hd0 : denW w = 0 := Nat.eq_zero_of_not_pos hd
        have hn0 : numW w = 0 := by
          have hsub :
              (Finset.univ.filter fun t : Triple ↦
                F t.1 = w ∧ F (t.1 + Matrix.vecMulVec t.2.1 t.2.2) = w) ⊆
              (Finset.univ.filter fun t : Triple ↦ F t.1 = w) :=
            fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
          have hle := Finset.card_le_card hsub
          change numW w ≤ denW w at hle
          omega
        simp [hd0, hn0]
    have hex_pos : ∃ w : Fin ℓ → ZMod 2, 0 < denW w := by
      refine ⟨F 0, ?_⟩
      refine Finset.card_pos.mpr ⟨(0, 0, 0), ?_⟩
      simp
    obtain ⟨w₀, hw₀⟩ := hex_pos
    have hstrict :
        ∑ w : Fin ℓ → ZMod 2, (numW w : ℝ) < ∑ w : Fin ℓ → ZMod 2, η * (denW w : ℝ) :=
      Finset.sum_lt_sum (fun w _ ↦ hlt_all w) ⟨w₀, Finset.mem_univ _, hnot w₀ hw₀⟩
    rw [← Finset.mul_sum] at hstrict
    linarith
  obtain ⟨w, hdw_pos, hwn⟩ := hex
  have hne : ({M | F M = w} : Set (Matrix (Fin ℓ) (Fin n) (ZMod 2))).Nonempty := by
    obtain ⟨⟨M, _, _⟩, hM⟩ := Finset.card_pos.mp hdw_pos
    exact ⟨M, (Finset.mem_filter.mp hM).2⟩
  refine ⟨w, hne, ?_⟩
  rw [ge_iff_le, shortcodeStayProb_eq]
  have hnum_eq :
      Nat.card {t : Triple // t.1 ∈ ({M | F M = w} : Set _) ∧
        t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ ({M | F M = w} : Set _)} = numW w := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hden_eq :
      Nat.card {t : Triple // t.1 ∈ ({M | F M = w} : Set _)} = denW w := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hnum_eq, hden_eq, le_div_iff₀ (by exact_mod_cast hdw_pos)]
  exact hwn

/-- Padding a constraint set from `(r₁, r₂)` constraints with `r₁ ≤ r` and `r₂ ≤ r` to `(r, r)`
constraints by appending trivial zero constraints preserves the exact constraint set. -/
private lemma pad_shortcodeConstraintSet {ℓ n r₁ r₂ r : ℕ} (h₁ : r₁ ≤ r) (h₂ : r₂ ≤ r)
    (q : Fin r₂ → Fin n → ZMod 2) (t : Fin r₂ → Fin ℓ → ZMod 2)
    (rL : Fin r₁ → Fin ℓ → ZMod 2) (sL : Fin r₁ → Fin n → ZMod 2) :
    ∃ (q' : Fin r → Fin n → ZMod 2) (t' : Fin r → Fin ℓ → ZMod 2)
      (rL' : Fin r → Fin ℓ → ZMod 2) (sL' : Fin r → Fin n → ZMod 2),
      shortcodeConstraintSet q' t' rL' sL' = shortcodeConstraintSet q t rL sL := by
  let q' : Fin r → Fin n → ZMod 2 := fun i ↦ if h : i.1 < r₂ then q ⟨i.1, h⟩ else 0
  let t' : Fin r → Fin ℓ → ZMod 2 := fun i ↦ if h : i.1 < r₂ then t ⟨i.1, h⟩ else 0
  let rL' : Fin r → Fin ℓ → ZMod 2 := fun j ↦ if h : j.1 < r₁ then rL ⟨j.1, h⟩ else 0
  let sL' : Fin r → Fin n → ZMod 2 := fun j ↦ if h : j.1 < r₁ then sL ⟨j.1, h⟩ else 0
  refine ⟨q', t', rL', sL', ?_⟩
  ext M
  simp only [mem_shortcodeConstraintSet]
  constructor
  · rintro ⟨hq', hr'⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := hq' ⟨i.1, Nat.lt_of_lt_of_le i.2 h₂⟩
      simpa [q', t', i.2] using hi
    · have hj := hr' ⟨j.1, Nat.lt_of_lt_of_le j.2 h₁⟩
      simpa [rL', sL', j.2] using hj
  · rintro ⟨hq, hr⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hi : i.1 < r₂
      · simpa [q', t', hi] using hq ⟨i.1, hi⟩
      · simp [q', t', hi]
    · by_cases hj : j.1 < r₁
      · simpa [rL', sL', hj] using hr ⟨j.1, hj⟩
      · simp [rL', sL', hj]

/-- **Lemma 15**: Hypothesis 8 (Shortcode Expansion Hypothesis) implies Hypothesis 13
(soundness of the unique degree-2 Shortcode consistency test). -/
theorem shortcodeExpansion_implies_uniqueSoundness :
    ShortcodeExpansionConjecture → ShortcodeUniqueSoundnessConjecture := by
  rw [shortcodeExpansionConjecture_iff, shortcodeUniqueSoundnessConjecture_iff]
  intro hExp η hη
  obtain ⟨δ, hδ, r₀, hr₀⟩ := hExp η hη
  let r := max r₀ 1
  refine ⟨δ, hδ, r, by omega, 1, fun ℓ hℓ ↦ ⟨1, fun n hn F hF ↦ ?_⟩⟩
  obtain ⟨w, hne, hstay⟩ := exists_levelSet_shortcodeStayProb_ge F hF
  obtain ⟨r', hr'le, T, hTnice, _, hdens⟩ := hr₀ ℓ n hℓ hn {M | F M = w} hne hstay
  obtain ⟨r₁, r₂, hr12, q, t, rL, sL, _, _, rfl⟩ := (isShortcodeNiceSet_iff r' T).mp hTnice
  have h1 : r₁ ≤ r := by omega
  have h2 : r₂ ≤ r := by omega
  obtain ⟨q', t', rL', sL', hpad⟩ := pad_shortcodeConstraintSet h1 h2 q t rL sL
  refine ⟨q', t', rL', sL', 0, w, ?_⟩
  rw [hpad, ge_iff_le, shortcodeAgreeOn_eq]
  rw [ge_iff_le, subsetDensity_eq] at hdens
  have hcard_eq :
      Nat.card {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) //
        M ∈ shortcodeConstraintSet q t rL sL ∧ F M = M *ᵥ 0 + w} =
      Nat.card {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) //
        M ∈ ({M | F M = w} : Set _) ∧ M ∈ shortcodeConstraintSet q t rL sL} := by
    let e : {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) //
        M ∈ shortcodeConstraintSet q t rL sL ∧ F M = M *ᵥ 0 + w} ≃
      {M : Matrix (Fin ℓ) (Fin n) (ZMod 2) //
        M ∈ ({M | F M = w} : Set _) ∧ M ∈ shortcodeConstraintSet q t rL sL} :=
      { toFun := fun ⟨M, hM, hEq⟩ ↦ ⟨M, by simpa using hEq, hM⟩
        invFun := fun ⟨M, hEq, hM⟩ ↦ ⟨M, hM, by simpa using hEq⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr e
  rw [hcard_eq]
  exact hdens

/-- **Theorem 9**: The degree-2 Shortcode Expansion Hypothesis (Hypothesis 8) implies the degree-2
Shortcode Soundness Hypothesis (Hypothesis 4). -/
theorem shortcodeExpansion_implies_shortcodeSoundness :
    ShortcodeExpansionConjecture → ShortcodeSoundnessConjecture :=
  fun h ↦ uniqueSoundness_implies_shortcodeSoundness
    (shortcodeExpansion_implies_uniqueSoundness h)

end Papers.lipics_itcs_2019_9

end
