module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, "Forging
   quantum data: classically defeating an IQP-based quantum test", arXiv:1912.05547,
   https://arxiv.org/abs/1912.05547, DOI: https://doi.org/10.22331/q-2023-09-11-1107. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_05547.ClassicalAttack

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-degenerate `X`-program witness and Theorem 3.1 exact-probability counterexample

This module constructs a concrete, non-degenerate `9 × 4` binary `X`-program `witnessXProgram`
with secret vector `witnessSecret = (1, 0, 0, 0)` embedding the `[7, 4, 3]` binary quadratic
residue code `binaryQRCode 7` together with two nontrivial noise rows orthogonal to
`witnessSecret`, and proves:

1. **Joint non-vacuity (`witness_hasUniqueEmbeddedQRCode`)**: `witnessXProgram` satisfies
   `HasUniqueEmbeddedQRCode witnessXProgram witnessSecret` with strictly fewer active rows
   (`7 < 9`) and full column rank `4`, inhabiting all hypotheses of Fact 2.1, Fact 2.2, and
   Theorem 3.1 on a genuine intended-domain `X`-program.
2. **Concrete Case-1 counterexample (`witness_extractKey_counterexample_ne_half`)**: at the
   paper's canonical choice `L = 2n = 8` rows in Algorithm 1, the exact key-recovery probability
   is `257 / 512 ≠ 1 / 2`, refuting the literal equality `= 1 / 2` in Theorem 3.1
   (`thm:correctprob`, `main.tex:356-362`) while confirming the sharp repaired identity
   `1 / 2 + 1 / 2^(L + 1) > 1 / 2`.
-/

public section

namespace Papers.arxiv_1912_05547

open Matrix TauCeti
open scoped ENNReal

/-- A `7 × 4` full-column-rank generator matrix (encoding `d ↦ qr7Generator *ᵥ d`) for the
`[7, 4, 3]` binary quadratic residue code `binaryQRCode 7`, with column `0` equal to the
all-ones vector `1` and columns `1, 2, 3` equal to `qrVec 7 0`, `qrVec 7 1`, `qrVec 7 2`. -/
def qr7Generator : Matrix (ZMod 7) (Fin 4) (ZMod 2) :=
  Matrix.of fun r j ↦
    match j with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => if r = 1 ∨ r = 2 ∨ r = 4 then 1 else 0
    | ⟨2, _⟩ => if r = 2 ∨ r = 3 ∨ r = 5 then 1 else 0
    | ⟨3, _⟩ => if r = 3 ∨ r = 4 ∨ r = 6 then 1 else 0

/-- A concrete `9 × 4` binary `X`-program embedding `qr7Generator` in rows `0..6` together with
two nonzero noise rows `(0, 1, 0, 0)` and `(0, 0, 1, 0)` orthogonal to `witnessSecret`. -/
def witnessXProgram : Matrix (Fin 9) (Fin 4) (ZMod 2) :=
  Matrix.of fun r j ↦
    if r.val < 7 then qr7Generator (r.val : ZMod 7) j
    else if r.val = 7 then if j = 1 then 1 else 0
    else if j = 2 then 1 else 0

/-- The secret vector `s = (1, 0, 0, 0)` for `witnessXProgram`. -/
def witnessSecret : Fin 4 → ZMod 2 :=
  Pi.single 0 1

private lemma isSquare_zmod7_iff (x : ZMod 7) :
    (x ≠ 0 ∧ IsSquare x) ↔ (x = 1 ∨ x = 2 ∨ x = 4) := by
  constructor
  · rintro ⟨hx0, y, hy⟩
    fin_cases y
    · exact absurd (hy.trans (by decide)) hx0
    · exact Or.inl (hy.trans (by decide))
    · exact Or.inr (Or.inr (hy.trans (by decide)))
    · exact Or.inr (Or.inl (hy.trans (by decide)))
    · exact Or.inr (Or.inl (hy.trans (by decide)))
    · exact Or.inr (Or.inr (hy.trans (by decide)))
    · exact Or.inl (hy.trans (by decide))
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, 1, by decide⟩
    · exact ⟨by decide, 3, by decide⟩
    · exact ⟨by decide, 2, by decide⟩

private lemma qr7Generator_col_eq_one : qr7Generator.col 0 = (1 : ZMod 7 → ZMod 2) := by
  ext r
  rfl

private lemma qr7Generator_col_one : qr7Generator.col 1 = qrVec 7 0 := by
  ext r
  have h1 : (r - 0 ≠ 0 ∧ IsSquare (r - 0)) ↔ (r = 1 ∨ r = 2 ∨ r = 4) := by
    simpa [sub_zero] using isSquare_zmod7_iff r
  by_cases hr : r = 1 ∨ r = 2 ∨ r = 4
  · have hq : qrVec 7 0 r = 1 := (qrVec_apply_eq_one_iff 7 0 r).mpr (h1.mpr hr)
    simp [qr7Generator, hr, hq]
  · have hq : qrVec 7 0 r = 0 := (qrVec_apply_eq_zero_iff 7 0 r).mpr (fun h ↦ hr (h1.mp h))
    simp [qr7Generator, hr, hq]

private lemma qr7Generator_col_two : qr7Generator.col 2 = qrVec 7 1 := by
  ext r
  have h1 : (r - 1 ≠ 0 ∧ IsSquare (r - 1)) ↔ (r = 2 ∨ r = 3 ∨ r = 5) := by
    rw [isSquare_zmod7_iff, sub_eq_iff_eq_add, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    have h11 : (1 : ZMod 7) + 1 = 2 := rfl
    have h21 : (2 : ZMod 7) + 1 = 3 := rfl
    have h41 : (4 : ZMod 7) + 1 = 5 := rfl
    rw [h11, h21, h41]
  by_cases hr : r = 2 ∨ r = 3 ∨ r = 5
  · have hq : qrVec 7 1 r = 1 := (qrVec_apply_eq_one_iff 7 1 r).mpr (h1.mpr hr)
    simp [qr7Generator, hr, hq]
  · have hq : qrVec 7 1 r = 0 := (qrVec_apply_eq_zero_iff 7 1 r).mpr (fun h ↦ hr (h1.mp h))
    simp [qr7Generator, hr, hq]

private lemma qr7Generator_col_three : qr7Generator.col 3 = qrVec 7 2 := by
  ext r
  have h1 : (r - 2 ≠ 0 ∧ IsSquare (r - 2)) ↔ (r = 3 ∨ r = 4 ∨ r = 6) := by
    rw [isSquare_zmod7_iff, sub_eq_iff_eq_add, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    have h12 : (1 : ZMod 7) + 2 = 3 := rfl
    have h22 : (2 : ZMod 7) + 2 = 4 := rfl
    have h42 : (4 : ZMod 7) + 2 = 6 := rfl
    rw [h12, h22, h42]
  by_cases hr : r = 3 ∨ r = 4 ∨ r = 6
  · have hq : qrVec 7 2 r = 1 := (qrVec_apply_eq_one_iff 7 2 r).mpr (h1.mpr hr)
    simp [qr7Generator, hr, hq]
  · have hq : qrVec 7 2 r = 0 := (qrVec_apply_eq_zero_iff 7 2 r).mpr (fun h ↦ hr (h1.mp h))
    simp [qr7Generator, hr, hq]

private lemma qr7Generator_mulVec_injective : Function.Injective (qr7Generator.mulVec) := by
  intro d₁ d₂ h
  have hsub : qr7Generator *ᵥ (d₁ - d₂) = 0 := by
    rw [mulVec_sub, h, sub_self]
  have h0 : (d₁ - d₂) 0 = 0 := by
    have hr := congrFun hsub 0
    have hev : (qr7Generator *ᵥ (d₁ - d₂)) 0 = (d₁ - d₂) 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have c0 : qr7Generator 0 0 = 1 := by decide
      have c1 : qr7Generator 0 1 = 0 := by decide
      have c2 : qr7Generator 0 2 = 0 := by decide
      have c3 : qr7Generator 0 3 = 0 := by decide
      simp [c0, c1, c2, c3]
    rw [hev] at hr
    exact hr
  have h1 : (d₁ - d₂) 1 = 0 := by
    have hr := congrFun hsub 1
    have hev : (qr7Generator *ᵥ (d₁ - d₂)) 1 = (d₁ - d₂) 0 + (d₁ - d₂) 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have c0 : qr7Generator 1 0 = 1 := by decide
      have c1 : qr7Generator 1 1 = 1 := by decide
      have c2 : qr7Generator 1 2 = 0 := by decide
      have c3 : qr7Generator 1 3 = 0 := by decide
      simp [c0, c1, c2, c3]
    rw [hev, h0, zero_add] at hr
    exact hr
  have h2 : (d₁ - d₂) 2 = 0 := by
    have hr := congrFun hsub 2
    have hev : (qr7Generator *ᵥ (d₁ - d₂)) 2 = (d₁ - d₂) 0 + (d₁ - d₂) 1 + (d₁ - d₂) 2 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have c0 : qr7Generator 2 0 = 1 := by decide
      have c1 : qr7Generator 2 1 = 1 := by decide
      have c2 : qr7Generator 2 2 = 1 := by decide
      have c3 : qr7Generator 2 3 = 0 := by decide
      simp [c0, c1, c2, c3]
    rw [hev, h0, h1, zero_add, zero_add] at hr
    exact hr
  have h3 : (d₁ - d₂) 3 = 0 := by
    have hr := congrFun hsub 3
    have hev : (qr7Generator *ᵥ (d₁ - d₂)) 3 = (d₁ - d₂) 0 + (d₁ - d₂) 2 + (d₁ - d₂) 3 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have c0 : qr7Generator 3 0 = 1 := by decide
      have c1 : qr7Generator 3 1 = 0 := by decide
      have c2 : qr7Generator 3 2 = 1 := by decide
      have c3 : qr7Generator 3 3 = 1 := by decide
      simp [c0, c1, c2, c3]
    rw [hev, h0, h2, zero_add, zero_add] at hr
    exact hr
  ext j
  have hj : (d₁ - d₂) j = 0 := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact sub_eq_zero.mp hj

/-- `qr7Generatorᵀ` is a generator matrix for `binaryQRCode 7`. -/
theorem isGeneratorMatrix_qr7Generator :
    (binaryQRCode 7).IsGeneratorMatrix qr7Generatorᵀ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [LinearCode.isGeneratorMatrix_def]
  have hle : qr7Generatorᵀ.generatedBy ≤ binaryQRCode 7 := by
    rw [Matrix.generatedBy_le_iff]
    intro j
    have hrow : qr7Generatorᵀ.row j = qr7Generator.col j := rfl
    rw [hrow]
    fin_cases j
    · change qr7Generator.col 0 ∈ binaryQRCode 7
      rw [qr7Generator_col_eq_one]
      exact one_mem_binaryQRCode (q := 7) (by decide)
    · change qr7Generator.col 1 ∈ binaryQRCode 7
      rw [qr7Generator_col_one]
      exact qrVec_mem_binaryQRCode 7 0
    · change qr7Generator.col 2 ∈ binaryQRCode 7
      rw [qr7Generator_col_two]
      exact qrVec_mem_binaryQRCode 7 1
    · change qr7Generator.col 3 ∈ binaryQRCode 7
      rw [qr7Generator_col_three]
      exact qrVec_mem_binaryQRCode 7 2
  have hfin_qr : Module.finrank (ZMod 2) (binaryQRCode 7) = 4 := by
    simpa using finrank_binaryQRCode (q := 7) (by decide)
  have hfin_gen : Module.finrank (ZMod 2) qr7Generatorᵀ.generatedBy = 4 := by
    have hker : LinearMap.ker qr7Generatorᵀ.vecMulLinear = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro d₁ d₂ h
      apply qr7Generator_mulVec_injective
      simpa only [Matrix.vecMulLinear_apply, vecMul_transpose] using h
    have hnull := LinearMap.finrank_range_add_finrank_ker qr7Generatorᵀ.vecMulLinear
    rw [← Matrix.generatedBy_def, hker, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
    exact hnull
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_gen.trans hfin_qr.symm)

private lemma witnessXProgram_dot_secret (r : Fin 9) :
    witnessXProgram r ⬝ᵥ witnessSecret = if r.val < 7 then 1 else 0 := by
  simp only [witnessSecret, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  fin_cases r <;> decide

/-- The embedded submatrix `P_s` of `witnessXProgram` at `witnessSecret` has exactly `7` rows
(strictly fewer than the `9` rows of `witnessXProgram`). -/
theorem witness_activeRows_card :
    Fintype.card {r : Fin 9 // witnessXProgram r ⬝ᵥ witnessSecret = 1} = 7 := by
  have heq :
      (Finset.univ.filter fun r : Fin 9 ↦ witnessXProgram r ⬝ᵥ witnessSecret = 1) =
        Finset.univ.filter fun r : Fin 9 ↦ r.val < 7 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, witnessXProgram_dot_secret]
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [Fintype.card_subtype, heq]
  decide

/-- `witnessXProgram` embeds the `[7, 4, 3]` binary quadratic residue code at `witnessSecret`. -/
theorem witness_hasEmbeddedQRCode :
    HasEmbeddedQRCode witnessXProgram witnessSecret := by
  rw [hasEmbeddedQRCode_iff, isQRCodeMatrix_iff]
  have hlt (r : {r : Fin 9 // witnessXProgram r ⬝ᵥ witnessSecret = 1}) : r.1.val < 7 := by
    have h := r.2
    rw [witnessXProgram_dot_secret] at h
    split_ifs at h with hlt
    · exact hlt
    · exact absurd h (by decide)
  let e : {r : Fin 9 // witnessXProgram r ⬝ᵥ witnessSecret = 1} ≃ ZMod 7 :=
    { toFun := fun r ↦ (r.1.val : ZMod 7)
      invFun := fun z ↦ ⟨⟨z.val, lt_trans z.val_lt (by omega)⟩, by
        rw [witnessXProgram_dot_secret, ite_eq_left z.val_lt]⟩
      left_inv := fun r ↦ by
        ext
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt r)]
      right_inv := fun z ↦ by
        simp only [ZMod.natCast_zmod_val] }
  refine ⟨7, by decide, by decide, e, ?_⟩
  have hsub : (submatrixByVec witnessXProgram witnessSecret)ᵀ = qr7Generatorᵀ.submatrix id e := by
    ext j r
    rw [Matrix.transpose_apply, submatrixByVec_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, id_eq]
    simp only [witnessXProgram, Matrix.of_apply, ite_eq_left (hlt r)]
    rfl
  rw [LinearCode.isGeneratorMatrix_def, hsub, Matrix.generatedBy_submatrix_equiv,
    (LinearCode.isGeneratorMatrix_def _ _).mp isGeneratorMatrix_qr7Generator]
  ext x
  rw [Submodule.mem_map, TauCeti.mem_reindex]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, fun _ ↦ rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, funext hyx⟩

/-- **Joint non-vacuity witness**: `witnessXProgram` has `witnessSecret` as its unique embedded
quadratic residue code secret vector, inhabiting all hypotheses of Fact 2.1, Fact 2.2, and
Theorem 3.1 simultaneously on a concrete `9 × 4` `X`-program. -/
theorem witness_hasUniqueEmbeddedQRCode :
    HasUniqueEmbeddedQRCode witnessXProgram witnessSecret := by
  rw [hasUniqueEmbeddedQRCode_iff]
  refine ⟨witness_hasEmbeddedQRCode, fun s' hs' ↦ ?_⟩
  by_contra hne
  have hge7 : 7 ≤ Fintype.card {r : Fin 9 // witnessXProgram r ⬝ᵥ s' = 1} :=
    seven_le_card_of_isQRCodeMatrix ((hasEmbeddedQRCode_iff _ _).mp hs')
  have hmem : qr7Generator *ᵥ s' ∈ binaryQRCode 7 := by
    rw [← (LinearCode.isGeneratorMatrix_def _ _).mp isGeneratorMatrix_qr7Generator,
      Matrix.mem_generatedBy_iff]
    exact ⟨s', by rw [vecMul_transpose]⟩
  have hne1 : qr7Generator *ᵥ s' ≠ (1 : ZMod 7 → ZMod 2) := by
    have hone : qr7Generator *ᵥ witnessSecret = (1 : ZMod 7 → ZMod 2) := by
      ext r
      simp [Matrix.mulVec, dotProduct, witnessSecret, Pi.single_apply, qr7Generator]
    intro h
    exact hne (qr7Generator_mulVec_injective (h.trans hone.symm))
  have hlt7 : hammingNorm (qr7Generator *ᵥ s') < 7 := by
    have hle7 : hammingNorm (qr7Generator *ᵥ s') ≤ 7 := by
      simpa [hammingNorm, ZMod.card] using
        (Finset.card_filter_le (Finset.univ : Finset (ZMod 7)) fun r ↦ (qr7Generator *ᵥ s') r ≠ 0)
    by_contra hge
    have heq7 : hammingNorm (qr7Generator *ᵥ s') = 7 := by omega
    apply hne1
    ext r
    have hfilter :
        Finset.univ.filter (fun i : ZMod 7 ↦ (qr7Generator *ᵥ s') i ≠ 0) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by simpa [hammingNorm] using heq7.ge)
    have hr : (qr7Generator *ᵥ s') r ≠ 0 := by
      have hm : r ∈ Finset.univ.filter (fun i : ZMod 7 ↦ (qr7Generator *ᵥ s') i ≠ 0) := by
        rw [hfilter]; exact Finset.mem_univ r
      exact (Finset.mem_filter.mp hm).2
    have hv : (qr7Generator *ᵥ s') r = 0 ∨ (qr7Generator *ᵥ s') r = 1 := by
      generalize (qr7Generator *ᵥ s') r = a
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact hv.resolve_left hr
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmod4 := hammingNorm_mod_four_of_mem_binaryQRCode (q := 7) (by decide) hmem
  have hle4 : hammingNorm (qr7Generator *ᵥ s') ≤ 4 := by omega
  -- Split active rows of `witnessXProgram` for `s'` into rows `0..6` (`≤ 4`) and `7..8` (`≤ 2`).
  have hsplit :
      (Finset.univ.filter fun r : Fin 9 ↦ witnessXProgram r ⬝ᵥ s' = 1).card ≤
        (Finset.univ.filter fun r : Fin 9 ↦ r.val < 7 ∧ witnessXProgram r ⬝ᵥ s' = 1).card +
          (Finset.univ.filter fun r : Fin 9 ↦ ¬ r.val < 7).card := by
    have hsub :
        (Finset.univ.filter fun r : Fin 9 ↦ witnessXProgram r ⬝ᵥ s' = 1) ⊆
          (Finset.univ.filter fun r : Fin 9 ↦ r.val < 7 ∧ witnessXProgram r ⬝ᵥ s' = 1) ∪
            (Finset.univ.filter fun r : Fin 9 ↦ ¬ r.val < 7) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hr ⊢
      by_cases hlt : r.val < 7
      · exact Or.inl ⟨hlt, hr⟩
      · exact Or.inr hlt
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htop7 :
      (Finset.univ.filter fun r : Fin 9 ↦ r.val < 7 ∧ witnessXProgram r ⬝ᵥ s' = 1).card =
        hammingNorm (qr7Generator *ᵥ s') := by
    rw [hammingNorm]
    refine Finset.card_bij (fun r _ ↦ (r.val : ZMod 7)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hrow : witnessXProgram r = qr7Generator (r.val : ZMod 7) := by
        ext j
        simp [witnessXProgram, hr.1]
      change qr7Generator (r.val : ZMod 7) ⬝ᵥ s' ≠ 0
      rw [← hrow, hr.2]
      decide
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hv := congrArg ZMod.val h
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hv
      exact Fin.ext hv
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨⟨z.val, lt_trans z.val_lt (by omega)⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨z.val_lt, ?_⟩
      have hrow : witnessXProgram ⟨z.val, lt_trans z.val_lt (by omega)⟩ = qr7Generator z := by
        ext j
        simp [witnessXProgram, z.val_lt]
      rw [hrow]
      change (qr7Generator *ᵥ s') z = 1
      have hv : (qr7Generator *ᵥ s') z = 0 ∨ (qr7Generator *ᵥ s') z = 1 := by
        generalize (qr7Generator *ᵥ s') z = a
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hv.resolve_left hz
  have hnoise : (Finset.univ.filter fun r : Fin 9 ↦ ¬ r.val < 7).card = 2 := by decide
  rw [Fintype.card_subtype] at hge7
  omega

/-- `witnessXProgram` has full column rank `4`. -/
theorem witness_full_rank : witnessXProgram.rank = 4 := by
  have hsub_rank : (submatrixByVec witnessXProgram witnessSecret).rank = 4 := by
    have hinj : Function.Injective (submatrixByVec witnessXProgram witnessSecret).mulVec := by
      intro d₁ d₂ h
      apply qr7Generator_mulVec_injective
      ext z
      let r : {r : Fin 9 // witnessXProgram r ⬝ᵥ witnessSecret = 1} :=
        ⟨⟨z.val, lt_trans z.val_lt (by omega)⟩, by
          rw [witnessXProgram_dot_secret, ite_eq_left z.val_lt]⟩
      have hr := congrFun h r
      have hrow : witnessXProgram r.1 = qr7Generator z := by
        ext j
        simp [r, witnessXProgram, z.val_lt]
      change qr7Generator z ⬝ᵥ d₁ = qr7Generator z ⬝ᵥ d₂
      simpa [submatrixByVec_mulVec_apply, hrow] using hr
    have hker : LinearMap.ker (submatrixByVec witnessXProgram witnessSecret).mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact hinj
    have hnull :=
      LinearMap.finrank_range_add_finrank_ker
        (submatrixByVec witnessXProgram witnessSecret).mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
    rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun (ZMod 2) _) (Pi.basisFun (ZMod 2) _)]
    exact hnull
  exact rank_eq_card_of_rank_submatrixByVec witnessXProgram witnessSecret hsub_rank

/-- Concrete instantiation of Fact 2.1 on `witnessXProgram`. -/
theorem witness_quantum_prob :
    (iqpMeasurementPMF witnessXProgram (Real.pi / 8)).toOuterMeasure
        {x : Fin 4 → Bool | boolVecToZMod2 x ⬝ᵥ witnessSecret = 0} =
      ENNReal.ofReal (Real.cos (Real.pi / 8) ^ 2) :=
  quantum_strategy_pmf_prob witnessXProgram witnessSecret witness_hasEmbeddedQRCode

/-- Concrete instantiation of Fact 2.2 on `witnessXProgram`. -/
theorem witness_classical_prob :
    (classicalStrategyPMF witnessXProgram).toOuterMeasure
        {y : Fin 4 → ZMod 2 | y ⬝ᵥ witnessSecret = 0} = 3 / 4 :=
  classical_strategy_prob witnessXProgram witnessSecret witness_hasEmbeddedQRCode

/-- **Case-1 counterexample to the literal `= 1 / 2` equality in Theorem 3.1 (`thm:correctprob`,
`main.tex:356-362`)**: on the concrete `9 × 4` `X`-program `witnessXProgram` with `L = 2n = 8`
rows (the canonical choice in Algorithm 1 Step 3), Algorithm 1 recovers `witnessSecret` with
exact probability `257 / 512` (`1 / 2 + 1 / 512`), which is strictly greater than `1 / 2`. -/
theorem witness_extractKey_counterexample_ne_half :
    extractKeyPMF witnessXProgram 8 (some witnessSecret) = 257 / 512 ∧
      extractKeyPMF witnessXProgram 8 (some witnessSecret) ≠ 1 / 2 := by
  have hexact := extractKey_prob_exact witnessXProgram witnessSecret
    witness_hasUniqueEmbeddedQRCode 8
  have hval : (1 / 2 + (1 / 2 : ℝ≥0∞) ^ (8 + 1)) = 257 / 512 := by
    have h512 : (512 : ℝ≥0∞) ≠ 0 := by norm_num
    have h512top : (512 : ℝ≥0∞) ≠ ⊤ := by norm_num
    apply (ENNReal.mul_right_inj h512 h512top).mp
    rw [mul_add, one_div, ← ENNReal.inv_pow]
    have hpow : (2 : ℝ≥0∞) ^ (8 + 1) = 512 := by norm_num
    rw [hpow, ENNReal.mul_inv_cancel h512 h512top]
    have h256 : (512 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 256 := by
      have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      apply (ENNReal.mul_left_inj h20 h2top).mp
      rw [mul_assoc, ENNReal.inv_mul_cancel h20 h2top, mul_one]
      norm_num
    rw [h256, div_eq_mul_inv, ← mul_assoc, mul_comm (512 : ℝ≥0∞) 257, mul_assoc,
      ENNReal.mul_inv_cancel h512 h512top, mul_one]
    norm_num
  refine ⟨hexact.trans hval,
    extractKey_prob_ne_half witnessXProgram witnessSecret witness_hasUniqueEmbeddedQRCode 8⟩

/-- Concrete instantiation of exact `1 / 2` recovery over `d` alone when the fixed vectors `es`
include an odd-weight encoding (here `es i = witnessSecret`, whose encoding is `1` of weight `7`).
-/
theorem witness_fixed_es_exact_half :
    extractKeyFixedEsPMF witnessXProgram (fun _ : Fin 8 ↦ witnessSecret) (some witnessSecret) =
      1 / 2 := by
  refine extractKey_fixed_es_prob_eq_half witnessXProgram witnessSecret
    witness_hasUniqueEmbeddedQRCode (fun _ : Fin 8 ↦ witnessSecret) ⟨0, ?_⟩
  have h1 : submatrixByVec witnessXProgram witnessSecret *ᵥ witnessSecret = 1 := by
    ext r
    simpa [submatrixByVec_mulVec_apply] using r.2
  rw [h1]
  have hwt :
      hammingNorm (1 : {r : Fin 9 // witnessXProgram r ⬝ᵥ witnessSecret = 1} → ZMod 2) = 7 := by
    simp [hammingNorm, witness_activeRows_card]
  rw [hwt]
  decide

end Papers.arxiv_1912_05547
