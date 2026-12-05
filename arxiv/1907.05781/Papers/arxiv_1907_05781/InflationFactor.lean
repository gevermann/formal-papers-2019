module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Roverato and Robert Castelo, "Path Weights in Concentration Graphs", arXiv:1907.05781v2,
https://arxiv.org/abs/1907.05781 (Biometrika, 107:705-722, 2020, DOI: 10.1093/biomet/asaa010).
Original paper copyright (c) 2019–2020 Alberto Roverato and Robert Castelo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_1907_05781.Defs

import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Inflation Factors and the Inflated Correlation Matrix

This module proves determinant identities, scaling invariance, Hadamard bounds, monotonicity,
unit-value characterizations, and entry formulas for generalized inflation factors and the inflated
correlation matrix (Sections 3, 4, and 6.1 of Roverato and Castelo, `arXiv:1907.05781v2`).

## Main declarations

- `det_partialCov_singleton`, `inflationFactor_principalSubmatrix`: singleton partial covariance
  determinant and submatrix reduction for `IF_A^B`.
- `inflationFactor_eq_det_div_det_partialCov_left`,
  `inflationFactor_eq_det_div_det_partialCov_right`,
  `inflationFactor_eq_det_union_div_mul_det_partialCov`,
  `inflationFactorCompl_eq_det_inv`: determinant ratios for `IF_A^B` and `IF_A`.
- `inflationFactor_diagonal_mul_mul_diagonal`, `inflationFactor_corrMatrix`,
  `inflationFactor_inflatedCorrMatrix`, `prod_diag_div_det_eq_inv_det_corrMatrix`: diagonal
  scaling invariance and `(∏ v, S v v) / S.det = (corrMatrix S).det⁻¹` (Eq. (7)).
- `det_principalSubmatrix_le_prod_diag`, `det_principalSubmatrix_eq_prod_diag_iff`,
  `det_le_prod_diag`, `det_eq_prod_diag_iff`, `prod_partialCovEntry_le_det`: Hadamard bounds,
  diagonal equality iff, and `∏ v, σ_{vv·{v}ᶜ} ≤ S.det`.
- `inflationFactor_mono_right`, `inflationFactor_mono_left`,
  `inflationFactor_le_inflationFactorCompl`: monotonicity via Koteljanskii's inequality.
- `det_add_eq_det_iff`, `inflationFactor_eq_one_iff_block_zero`,
  `inflationFactorCompl_eq_one_iff_block_zero`: `IF_A^B = 1 ↔ S_{AB} = 0`.
- `inflatedCorrMatrix_diag`, `inflatedCorrMatrix_apply_eq`, `inflatedCorrMatrix_pair_apply`,
  `det_inflatedCorrMatrix`, `one_le_det_inflatedCorrMatrix`,
  `det_inflatedCorrMatrix_eq_one_iff`: entries and determinant of `Ω^V` (Lemma 4.1).
- `inflatedCorrMatrix_partialCov_eq`, `inflatedCorrMatrix_partialCov_eq_inv`,
  `partialCov_inflatedCorrMatrix_eq_inv`: `Ω^A_{AA·Aᶜ} = (Ω^V)_{AA·Aᶜ} = ((I - R)_{AA})⁻¹`.
- `abs_inflatedCorrMatrix_mono`, `inflatedCorrMatrix_mono_of_nonneg`,
  `exists_posDef_inflatedCorrMatrix_lt`: subset monotonicity and counterexample.
- `one_le_det_partialCov_inflatedCorrMatrix`, `det_principalSubmatrix_inflatedCorrMatrix_div`,
  `det_partialCov_inflatedCorrMatrix_le`, `one_le_det_principalSubmatrix_inflatedCorrMatrix`:
  `1 ≤ det(Ω^P_{PP·Pᶜ}) ≤ det(Ω^V_{PP})` and `det(Ω^V_{PP}) / det(Ω^P_{PP·Pᶜ}) = IF_P`.

## Source correspondence

- Section 3: Lemma 3.1 (Eqs. (4)–(5)), Eq. (7), scale invariance, Hadamard bounds, monotonicity.
- Section 4: Lemma 4.1 (Eq. (10)), subset monotonicity, and `Ω^A_{AA·Aᶜ} = (Ω^V)_{AA·Aᶜ}`.
- Section 6.1: determinant bounds for `Ω^V_{PP}`.

## Formalization notes

- Section 4 (line 293 of `roverato-castelo-final-arxiv.tex`, `arXiv:1907.05781v2`) states
  `ϱ^V_{uv} ≥ ϱ^A_{uv}` for `u, v ∈ A ⊆ V`. This holds in absolute value
  (`abs_inflatedCorrMatrix_mono`) and when `0 ≤ S_{uv}` (`inflatedCorrMatrix_mono_of_nonneg`),
  but reverses when `S_{uv} < 0` and the inflation increases
  (`exists_posDef_inflatedCorrMatrix_lt`).
-/

public section

open Matrix
open scoped Matrix MatrixOrder Papers.arxiv_1907_05781

namespace Papers.arxiv_1907_05781

section InflationFactorLemmas

variable {V : Type*} [DecidableEq V]

/-- The determinant of a `1 × 1` partial covariance matrix `S_{{v}{v}·B}` equals `σ_{vv·B}`. -/
theorem det_partialCov_singleton (S : Matrix V V ℝ) (B : Finset V) (v : V) :
    (partialCov S {v} B).det = partialCovEntry S B v v := by
  let _ : Unique ({v} : Finset V) :=
    { default := ⟨v, Finset.mem_singleton_self v⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx) }
  rw [det_unique]
  exact partialCov_apply S {v} B default default

omit [DecidableEq V] in
private lemma blockSubmatrix_conjTranspose_of_isHermitian {S : Matrix V V ℝ}
    (hS : S.IsHermitian) (A B : Finset V) :
    (blockSubmatrix S A B)ᴴ = blockSubmatrix S B A := by
  ext b a
  simp only [conjTranspose_apply, blockSubmatrix_apply, star_trivial]
  exact congrFun (congrFun hS b.1) a.1

/-- First partial-covariance formula for the inflation factor:
`IF_A^B = det(S_{AA}) / det(S_{AA·B})`. -/
theorem inflationFactor_eq_det_div_det_partialCov_left {S : Matrix V V ℝ}
    (hS : S.PosDef) {A B : Finset V} (hAB : Disjoint A B) :
    inflationFactor S A B =
      (principalSubmatrix S A).det / (partialCov S A B).det := by
  have hB : (principalSubmatrix S B).det ≠ 0 := (det_principalSubmatrix_pos hS B).ne'
  rw [inflationFactor_def, det_principalSubmatrix_union hS hAB, mul_div_mul_right _ _ hB]

/-- Second partial-covariance formula for the inflation factor:
`IF_A^B = det(S_{BB}) / det(S_{BB·A})`. -/
theorem inflationFactor_eq_det_div_det_partialCov_right {S : Matrix V V ℝ}
    (hS : S.PosDef) {A B : Finset V} (hAB : Disjoint A B) :
    inflationFactor S A B =
      (principalSubmatrix S B).det / (partialCov S B A).det := by
  rw [inflationFactor_comm, inflationFactor_eq_det_div_det_partialCov_left hS hAB.symm]

/-- Symmetric joint-determinant formula for the inflation factor:
`IF_A^B = det(S_{A ∪ B, A ∪ B}) / (det(S_{AA·B}) * det(S_{BB·A}))`. -/
theorem inflationFactor_eq_det_union_div_mul_det_partialCov {S : Matrix V V ℝ}
    (hS : S.PosDef) {A B : Finset V} (hAB : Disjoint A B) :
    inflationFactor S A B =
      (principalSubmatrix S (A ∪ B)).det /
        ((partialCov S A B).det * (partialCov S B A).det) := by
  have hP : (partialCov S A B).det ≠ 0 := (posDef_partialCov hS hAB).det_pos.ne'
  rw [inflationFactor_eq_det_div_det_partialCov_right hS hAB,
    det_principalSubmatrix_union hS hAB]
  field_simp [hP]

/-- Single-variable inflation factor: for `v ∉ B`, `IF_{v}^B = σ_{vv} / σ_{vv·B}`. -/
theorem inflationFactor_singleton_left {S : Matrix V V ℝ} (hS : S.PosDef)
    {B : Finset V} {v : V} (hv : v ∉ B) :
    inflationFactor S {v} B = S v v / partialCovEntry S B v v := by
  rw [inflationFactor_eq_det_div_det_partialCov_left hS (Finset.disjoint_singleton_left.mpr hv),
    det_principalSubmatrix_singleton, det_partialCov_singleton]

/-- Inflation factor of a principal submatrix `S_{AA}`:
`IF_Q^R(S_{AA}) = IF_{Q}^{R}(S)` after mapping `Q, R ⊆ A` back to `V`. -/
theorem inflationFactor_principalSubmatrix (S : Matrix V V ℝ) (A : Finset V) (Q R : Finset A) :
    inflationFactor (principalSubmatrix S A) Q R =
      inflationFactor S (Q.image Subtype.val) (R.image Subtype.val) := by
  have hdet (T : Finset A) :
      (principalSubmatrix (principalSubmatrix S A) T).det =
        (principalSubmatrix S (T.image Subtype.val)).det := by
    let e : T ≃ (T.image Subtype.val : Finset V) :=
      { toFun := fun t ↦ ⟨t.1.1, Finset.mem_image_of_mem _ t.2⟩
        invFun := fun x ↦
          let hxA : x.1 ∈ A := by
            obtain ⟨a, _, hax⟩ := Finset.mem_image.mp x.2
            exact hax ▸ a.2
          let hxT : (⟨x.1, hxA⟩ : A) ∈ T := by
            obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp x.2
            exact (Subtype.ext hax.symm : (⟨x.1, hxA⟩ : A) = a) ▸ ha
          ⟨⟨x.1, hxA⟩, hxT⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← det_submatrix_equiv_self e (principalSubmatrix S (T.image Subtype.val))]
    congr 1
    ext t₁ t₂
    simp [principalSubmatrix_apply, e]
  rw [inflationFactor_def, inflationFactor_def, hdet Q, hdet R, hdet (Q ∪ R), Finset.image_union]

end InflationFactorLemmas

section InflationFactorComplAndScaling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Concentration-matrix formula for the complementary inflation factor:
`IF_A = det(K_{AA}) * det(K_{AᶜAᶜ}) / det(K)`, where `K = S⁻¹`. -/
theorem inflationFactorCompl_eq_det_inv {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) :
    inflationFactorCompl S A =
      (principalSubmatrix S⁻¹ A).det * (principalSubmatrix S⁻¹ Aᶜ).det / S⁻¹.det := by
  have hinv : S⁻¹.PosDef := hS.inv
  rw [inflationFactorCompl_def,
    inflationFactor_eq_det_union_div_mul_det_partialCov hS disjoint_compl_right,
    Finset.union_compl, det_principalSubmatrix_univ,
    partialCov_compl_eq_inv_principalSubmatrix hS A]
  have hAc_eq : partialCov S Aᶜ A = (principalSubmatrix S⁻¹ Aᶜ)⁻¹ := by
    simpa only [compl_compl] using partialCov_compl_eq_inv_principalSubmatrix hS Aᶜ
  rw [hAc_eq, det_nonsing_inv, det_nonsing_inv, Ring.inverse_eq_inv']
  let : Invertible S := hS.isUnit.invertible
  rw [show S.det = (S⁻¹).det⁻¹ by rw [det_nonsing_inv, Ring.inverse_eq_inv', inv_inv]]
  field_simp [(det_principalSubmatrix_pos hinv A).ne',
    (det_principalSubmatrix_pos hinv Aᶜ).ne', hinv.det_pos.ne']

/-- Single-variable complementary inflation factor: `IF_{v} = σ_{vv} / σ_{vv·{v}ᶜ}`. -/
theorem inflationFactorCompl_singleton {S : Matrix V V ℝ} (hS : S.PosDef) (v : V) :
    inflationFactorCompl S {v} = S v v / partialCovEntry S ({v}ᶜ) v v := by
  rw [inflationFactorCompl_def]
  exact inflationFactor_singleton_left hS (Finset.notMem_compl.mpr (Finset.mem_singleton_self v))

/-- Scale invariance of the generalized inflation factor under congruence by an invertible
diagonal matrix: `IF_A^B(diag(d) S diag(d)) = IF_A^B(S)` whenever `A` and `B` are disjoint and
`d` has no zero entries. -/
theorem inflationFactor_diagonal_mul_mul_diagonal (S : Matrix V V ℝ) {d : V → ℝ}
    (hd : ∀ v, d v ≠ 0) {A B : Finset V} (hAB : Disjoint A B) :
    inflationFactor (diagonal d * S * diagonal d) A B = inflationFactor S A B := by
  have hsub (C : Finset V) :
      principalSubmatrix (diagonal d * S * diagonal d) C =
        diagonal (fun c : C ↦ d c.1) * principalSubmatrix S C *
          diagonal (fun c : C ↦ d c.1) := by
    ext i j
    simp [principalSubmatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hdet (C : Finset V) :
      (principalSubmatrix (diagonal d * S * diagonal d) C).det =
        (∏ c ∈ C, d c ^ 2) * (principalSubmatrix S C).det := by
    rw [hsub C, det_mul, det_mul, det_diagonal, Finset.prod_coe_sort C d,
      mul_right_comm, ← sq, ← Finset.prod_pow]
  have hdA : ∏ a ∈ A, d a ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero 2 (hd a)
  have hdB : ∏ b ∈ B, d b ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ pow_ne_zero 2 (hd b)
  rw [inflationFactor_def, inflationFactor_def, hdet A, hdet B, hdet (A ∪ B),
    Finset.prod_union hAB]
  by_cases hdetAB : (principalSubmatrix S (A ∪ B)).det = 0
  · simp [hdetAB]
  · field_simp [hdA, hdB, hdetAB]

/-- The inflation factor of the correlation matrix equals the inflation factor of `S`. -/
theorem inflationFactor_corrMatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    {A B : Finset V} (hAB : Disjoint A B) :
    inflationFactor (corrMatrix S) A B = inflationFactor S A B := by
  rw [corrMatrix_def]
  exact inflationFactor_diagonal_mul_mul_diagonal S
    (fun v ↦ inv_ne_zero (Real.sqrt_pos.mpr hS.diag_pos).ne') hAB

/-- The inflation factor of the inflated correlation matrix equals the inflation factor of `S`. -/
theorem inflationFactor_inflatedCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    {A B : Finset V} (hAB : Disjoint A B) :
    inflationFactor (inflatedCorrMatrix S) A B = inflationFactor S A B := by
  rw [inflatedCorrMatrix_eq hS]
  exact inflationFactor_diagonal_mul_mul_diagonal S
    (fun v ↦ (Real.sqrt_pos.mpr hS.inv.diag_pos).ne') hAB

/-- Global variance collinearity identity `(∏ v, S v v) / S.det = (corrMatrix S).det⁻¹`. -/
theorem prod_diag_div_det_eq_inv_det_corrMatrix {S : Matrix V V ℝ} (hS : S.PosDef) :
    (∏ v : V, S v v) / S.det = (corrMatrix S).det⁻¹ := by
  have hdet : (corrMatrix S).det = S.det / ∏ v : V, S v v := by
    rw [corrMatrix_def, det_mul, det_mul, det_diagonal, mul_right_comm, ← sq,
      ← Finset.prod_pow]
    have hprod : (∏ v : V, (Real.sqrt (S v v))⁻¹ ^ 2) = (∏ v : V, S v v)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [inv_pow, Real.sq_sqrt hS.diag_pos.le]
    rw [hprod, inv_mul_eq_div]
  rw [hdet, inv_div]

end InflationFactorComplAndScaling

section HadamardAndCharacterization

variable {V : Type*} [DecidableEq V]

/-- **Hadamard's inequality** on any principal submatrix of a positive-definite real matrix:
`det(M_{ss}) ≤ ∏ v ∈ s, M v v`. -/
theorem det_principalSubmatrix_le_prod_diag {M : Matrix V V ℝ} (hM : M.PosDef)
    (s : Finset V) :
    (principalSubmatrix M s).det ≤ ∏ v ∈ s, M v v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    have hdisj : Disjoint ({v} : Finset V) s := Finset.disjoint_singleton_left.mpr hv
    rw [Finset.insert_eq v s, det_principalSubmatrix_union hM hdisj, det_partialCov_singleton,
      ← Finset.insert_eq v s, Finset.prod_insert hv]
    let x : s → ℝ := fun b ↦ M b.1 v
    have hrow : (fun b : s ↦ M v b.1) = x :=
      funext fun b ↦ congrFun (congrFun hM.isHermitian b.1) v
    have hq_nonneg : 0 ≤ x ⬝ᵥ ((principalSubmatrix M s)⁻¹ *ᵥ x) := by
      simpa only [star_trivial] using
        (posDef_principalSubmatrix hM s).inv.posSemidef.dotProduct_mulVec_nonneg x
    have hcov_le : partialCovEntry M s v v ≤ M v v := by
      rw [partialCovEntry_def, hrow]
      linarith
    exact mul_le_mul hcov_le ih (det_principalSubmatrix_pos hM s).le hM.diag_pos.le

/-- **Hadamard equality characterization** on any principal submatrix of a positive-definite real
matrix: `det(M_{ss}) = ∏ v ∈ s, M v v ↔ M_{ss}.IsDiag`. -/
theorem det_principalSubmatrix_eq_prod_diag_iff {M : Matrix V V ℝ} (hM : M.PosDef)
    (s : Finset V) :
    (principalSubmatrix M s).det = ∏ v ∈ s, M v v ↔
      (principalSubmatrix M s).IsDiag := by
  constructor
  · induction s using Finset.induction_on with
    | empty => intro _; exact isDiag_of_subsingleton _
    | @insert v s hv ih =>
      intro heq
      have hdisj : Disjoint ({v} : Finset V) s := Finset.disjoint_singleton_left.mpr hv
      rw [Finset.insert_eq v s, det_principalSubmatrix_union hM hdisj, det_partialCov_singleton,
        ← Finset.insert_eq v s, Finset.prod_insert hv] at heq
      let x : s → ℝ := fun b ↦ M b.1 v
      have hrow : (fun b : s ↦ M v b.1) = x :=
        funext fun b ↦ congrFun (congrFun hM.isHermitian b.1) v
      have hN : (principalSubmatrix M s)⁻¹.PosDef := (posDef_principalSubmatrix hM s).inv
      have hcov_le : partialCovEntry M s v v ≤ M v v := by
        have hq : 0 ≤ x ⬝ᵥ ((principalSubmatrix M s)⁻¹ *ᵥ x) := by
          simpa only [star_trivial] using hN.posSemidef.dotProduct_mulVec_nonneg x
        rw [partialCovEntry_def, hrow]; linarith
      have hdet_pos : 0 < (principalSubmatrix M s).det := det_principalSubmatrix_pos hM s
      have hdet_le : (principalSubmatrix M s).det ≤ ∏ u ∈ s, M u u :=
        det_principalSubmatrix_le_prod_diag hM s
      have hcov_eq : partialCovEntry M s v v = M v v := by
        by_contra hne
        have h1 : partialCovEntry M s v v * (principalSubmatrix M s).det <
            M v v * (principalSubmatrix M s).det :=
          mul_lt_mul_of_pos_right (lt_of_le_of_ne hcov_le hne) hdet_pos
        have h2 : M v v * (principalSubmatrix M s).det ≤ M v v * ∏ u ∈ s, M u u :=
          mul_le_mul_of_nonneg_left hdet_le hM.diag_pos.le
        exact (h1.trans_le h2).ne heq
      have hdet_eq : (principalSubmatrix M s).det = ∏ u ∈ s, M u u :=
        mul_left_cancel₀ hM.diag_pos.ne' (hcov_eq ▸ heq)
      have hx_zero : x = 0 := by
        have hq0 : x ⬝ᵥ ((principalSubmatrix M s)⁻¹ *ᵥ x) = 0 := by
          rw [partialCovEntry_def, hrow] at hcov_eq; linarith
        by_contra hx
        have hpos : 0 < x ⬝ᵥ ((principalSubmatrix M s)⁻¹ *ᵥ x) := by
          simpa only [star_trivial] using hN.dotProduct_mulVec_pos hx
        linarith
      have hs_diag : (principalSubmatrix M s).IsDiag := ih hdet_eq
      intro a b hab
      simp only [principalSubmatrix_apply]
      by_cases ha : a.1 = v <;> by_cases hb : b.1 = v
      · exact (hab (Subtype.ext (ha.trans hb.symm))).elim
      · have hb_s : b.1 ∈ s := (Finset.mem_insert.mp b.2).resolve_left hb
        rw [ha]
        exact (congrFun hrow ⟨b.1, hb_s⟩).trans (congrFun hx_zero ⟨b.1, hb_s⟩)
      · have ha_s : a.1 ∈ s := (Finset.mem_insert.mp a.2).resolve_left ha
        rw [hb]; exact congrFun hx_zero ⟨a.1, ha_s⟩
      · have ha_s : a.1 ∈ s := (Finset.mem_insert.mp a.2).resolve_left ha
        have hb_s : b.1 ∈ s := (Finset.mem_insert.mp b.2).resolve_left hb
        have hsub := hs_diag (i := ⟨a.1, ha_s⟩) (j := ⟨b.1, hb_s⟩)
          (fun h ↦ hab (Subtype.ext (congrArg (fun z : s ↦ z.1) h)))
        simpa only [principalSubmatrix_apply] using hsub
  · intro hdiag
    rw [← hdiag.diagonal_diag, det_diagonal]
    simp only [diag_apply, principalSubmatrix_apply]
    exact Finset.prod_coe_sort s (fun v ↦ M v v)

section FintypeHadamard

variable [Fintype V]

/-- **Hadamard's inequality** for a positive-definite real matrix: `M.det ≤ ∏ v, M v v`. -/
theorem det_le_prod_diag {M : Matrix V V ℝ} (hM : M.PosDef) :
    M.det ≤ ∏ v : V, M v v := by
  simpa [det_principalSubmatrix_univ] using det_principalSubmatrix_le_prod_diag hM Finset.univ

/-- **Hadamard equality characterization** for a positive-definite real matrix:
`M.det = ∏ v, M v v ↔ M.IsDiag`. -/
theorem det_eq_prod_diag_iff {M : Matrix V V ℝ} (hM : M.PosDef) :
    M.det = ∏ v : V, M v v ↔ M.IsDiag := by
  have h := det_principalSubmatrix_eq_prod_diag_iff hM Finset.univ
  rw [det_principalSubmatrix_univ] at h
  refine h.trans ⟨fun hd u v huv ↦ ?_, fun hd u v huv ↦ ?_⟩
  · have hsub := hd (i := ⟨u, Finset.mem_univ u⟩) (j := ⟨v, Finset.mem_univ v⟩)
      (fun he ↦ huv (congrArg (fun z : (Finset.univ : Finset V) ↦ z.1) he))
    simpa only [principalSubmatrix_apply] using hsub
  · change principalSubmatrix M Finset.univ u v = 0
    rw [principalSubmatrix_apply]
    exact hd (fun he ↦ huv (Subtype.ext he))

/-- Lower Hadamard bound for the determinant via single-variable partial variances:
`∏ v, σ_{vv·{v}ᶜ} ≤ S.det`. -/
theorem prod_partialCovEntry_le_det {S : Matrix V V ℝ} (hS : S.PosDef) :
    ∏ v : V, partialCovEntry S ({v}ᶜ) v v ≤ S.det := by
  have hinv : S⁻¹.PosDef := hS.inv
  have hle : S⁻¹.det ≤ ∏ v : V, S⁻¹ v v := det_le_prod_diag hinv
  have hrec : (∏ v : V, S⁻¹ v v)⁻¹ ≤ (S⁻¹.det)⁻¹ := inv_anti₀ hinv.det_pos hle
  rw [det_nonsing_inv, Ring.inverse_eq_inv', inv_inv, ← Finset.prod_inv_distrib] at hrec
  refine le_of_eq_of_le ?_ hrec
  refine Finset.prod_congr rfl fun v _ ↦ partialCovEntry_compl_self hS v

end FintypeHadamard

/-- **Monotonicity of the inflation factor** in the conditioning set via Koteljanskii's
inequality: if `B₁ ⊆ B₂` and `Disjoint A B₂`, then `IF_A^{B₁} ≤ IF_A^{B₂}`. -/
theorem inflationFactor_mono_right {S : Matrix V V ℝ} (hS : S.PosDef)
    {A B₁ B₂ : Finset V} (hB : B₁ ⊆ B₂) (hAB₂ : Disjoint A B₂) :
    inflationFactor S A B₁ ≤ inflationFactor S A B₂ := by
  have hAB₁ : Disjoint A B₁ := hAB₂.mono_right hB
  let e : B₁ ⊕ (A ⊕ (B₂ \ B₁ : Finset V)) ≃ (A ∪ B₂ : Finset V) :=
    { toFun := Sum.elim (fun b ↦ ⟨b.1, Finset.mem_union_right A (hB b.2)⟩)
        (Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left B₂ a.2⟩)
          (fun d ↦ ⟨d.1, Finset.mem_union_right A (Finset.sdiff_subset d.2)⟩))
      invFun := fun x ↦
        if hxb : x.1 ∈ B₁ then Sum.inl ⟨x.1, hxb⟩
        else if hxa : x.1 ∈ A then Sum.inr (Sum.inl ⟨x.1, hxa⟩)
        else Sum.inr (Sum.inr ⟨x.1,
          Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.2).resolve_left hxa, hxb⟩⟩)
      left_inv := fun z ↦ by
        rcases z with b | (a | d)
        · simp [b.2]
        · simp [Finset.disjoint_left.mp hAB₁ a.2, a.2]
        · simp [(Finset.mem_sdiff.mp d.2).2,
            Finset.disjoint_right.mp hAB₂ (Finset.sdiff_subset d.2)]
      right_inv := fun x ↦ by
        by_cases hxb : x.1 ∈ B₁
        · simp [hxb]
        · by_cases hxa : x.1 ∈ A <;> simp [hxb, hxa] }
  let e₁ : B₁ ⊕ A ≃ (A ∪ B₁ : Finset V) :=
    (Equiv.sumComm B₁ A).trans (disjointUnionEquiv hAB₁)
  let e₂ : B₁ ⊕ (B₂ \ B₁ : Finset V) ≃ B₂ :=
    { toFun := Sum.elim (fun b ↦ ⟨b.1, hB b.2⟩) (fun d ↦ ⟨d.1, Finset.sdiff_subset d.2⟩)
      invFun := fun b ↦
        if h : b.1 ∈ B₁ then Sum.inl ⟨b.1, h⟩ else Sum.inr ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, h⟩⟩
      left_inv := fun z ↦ by
        rcases z with b | d
        · simp [b.2]
        · simp [(Finset.mem_sdiff.mp d.2).2]
      right_inv := fun b ↦ by by_cases h : b.1 ∈ B₁ <;> simp [h] }
  have hsym : ∀ u v : V, S u v = S v u := fun u v ↦ congrFun (congrFun hS.isHermitian v) u
  have hM_eq : (principalSubmatrix S (A ∪ B₂)).submatrix e e =
      fromBlocks (principalSubmatrix S B₁)
        (fromCols (blockSubmatrix S B₁ A) (blockSubmatrix S B₁ (B₂ \ B₁)))
        (fromCols (blockSubmatrix S B₁ A) (blockSubmatrix S B₁ (B₂ \ B₁)))ᴴ
        (fromBlocks (principalSubmatrix S A) (blockSubmatrix S A (B₂ \ B₁))
          (blockSubmatrix S A (B₂ \ B₁))ᴴ (principalSubmatrix S (B₂ \ B₁))) := by
    ext z₁ z₂
    rcases z₁ with b₁ | (a₁ | d₁) <;> rcases z₂ with b₂ | (a₂ | d₂) <;>
      simp [e, principalSubmatrix_apply, blockSubmatrix_apply, hsym]
  have hM₁_eq : (principalSubmatrix S (A ∪ B₁)).submatrix e₁ e₁ =
      fromBlocks (principalSubmatrix S B₁) (blockSubmatrix S B₁ A)
        (blockSubmatrix S B₁ A)ᴴ (principalSubmatrix S A) := by
    ext z₁ z₂
    rcases z₁ with b₁ | a₁ <;> rcases z₂ with b₂ | a₂ <;>
      simp [e₁, principalSubmatrix_apply, blockSubmatrix_apply, hsym]
  have hM₂_eq : (principalSubmatrix S B₂).submatrix e₂ e₂ =
      fromBlocks (principalSubmatrix S B₁) (blockSubmatrix S B₁ (B₂ \ B₁))
        (blockSubmatrix S B₁ (B₂ \ B₁))ᴴ (principalSubmatrix S (B₂ \ B₁)) := by
    ext z₁ z₂
    rcases z₁ with b₁ | d₁ <;> rcases z₂ with b₂ | d₂ <;>
      simp [e₂, principalSubmatrix_apply, blockSubmatrix_apply, hsym]
  have hpsd : ((principalSubmatrix S (A ∪ B₂)).submatrix e e).PosSemidef :=
    ((posDef_principalSubmatrix hS (A ∪ B₂)).submatrix e.injective).posSemidef
  rw [hM_eq] at hpsd
  have hkot := hpsd.det_mul_det_fromBlocks_le
  rw [← hM_eq, ← hM₁_eq, ← hM₂_eq, det_submatrix_equiv_self e, det_submatrix_equiv_self e₁,
    det_submatrix_equiv_self e₂] at hkot
  rw [inflationFactor_def, inflationFactor_def, div_le_div_iff₀
    (det_principalSubmatrix_pos hS (A ∪ B₁)) (det_principalSubmatrix_pos hS (A ∪ B₂))]
  nlinarith [det_principalSubmatrix_pos hS A]

/-- Monotonicity of the inflation factor in its first subset argument. -/
theorem inflationFactor_mono_left {S : Matrix V V ℝ} (hS : S.PosDef)
    {A₁ A₂ B : Finset V} (hA : A₁ ⊆ A₂) (hA₂B : Disjoint A₂ B) :
    inflationFactor S A₁ B ≤ inflationFactor S A₂ B := by
  rw [inflationFactor_comm, inflationFactor_comm S A₂ B]
  exact inflationFactor_mono_right hS hA hA₂B.symm

/-- For disjoint `A` and `B`, `IF_A^B ≤ IF_A`. -/
theorem inflationFactor_le_inflationFactorCompl [Fintype V] {S : Matrix V V ℝ}
    (hS : S.PosDef) {A B : Finset V} (hAB : Disjoint A B) :
    inflationFactor S A B ≤ inflationFactorCompl S A := by
  rw [inflationFactorCompl_def]
  exact inflationFactor_mono_right hS
    (fun b hb ↦ Finset.mem_compl.mpr (Finset.disjoint_right.mp hAB hb)) disjoint_compl_right

/-- For `A` positive definite and `B` positive semidefinite, `det(A + B) = det(A)` if and only
if `B = 0`. -/
theorem det_add_eq_det_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).det = A.det ↔ B = 0 := by
  refine ⟨fun hdet ↦ ?_, fun h0 ↦ by simp [h0]⟩
  let N := CFC.sqrt B * A⁻¹ * CFC.sqrt B
  have hroot : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hN : N.PosSemidef := by
    simpa only [N, hroot.eq] using hA.inv.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt B)
  have hpencil : (1 + N).det = (1 + A⁻¹ * B).det := by
    simpa [N] using hB.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul A⁻¹ (-1)
  have hfactor : A + B = A * (1 + A⁻¹ * B) := by
    simp [mul_add, ← Matrix.mul_assoc, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have hNdet : (1 + N).det = 1 := by
    rw [hfactor, det_mul, ← hpencil] at hdet
    exact mul_left_cancel₀ hA.det_pos.ne' (hdet.trans (mul_one A.det).symm)
  have hspec : 1 + N = 1 - (-1 : ℝ) • N := by simp
  rw [hspec, hN.isHermitian.det_one_sub_smul] at hNdet
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hNdet
  have heig_zero : ∀ i, hN.isHermitian.eigenvalues i = 0 := fun i ↦ by
    have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i, (1 - (-1 : ℝ) * hN.isHermitian.eigenvalues j) :=
      Finset.one_le_prod₀ fun j _ ↦ by linarith [hN.eigenvalues_nonneg j]
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun j ↦ 1 - (-1 : ℝ) * hN.isHermitian.eigenvalues j) (Finset.mem_univ i)
    rw [hNdet] at hsplit
    nlinarith [hN.eigenvalues_nonneg i]
  have hdiag_zero : ∀ j : n, N j j = 0 := by
    have hsum : ∑ j : n, N j j = 0 := by
      change N.trace = 0
      rw [hN.isHermitian.trace_eq_sum_eigenvalues]
      simp [heig_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hN.diag_nonneg] at hsum
    exact fun j ↦ hsum j (Finset.mem_univ j)
  have hsqrt_zero : CFC.sqrt B = 0 := by
    ext i j
    let y : n → ℝ := fun k ↦ CFC.sqrt B k j
    have hy_quad : y ⬝ᵥ (A⁻¹ *ᵥ y) = 0 := by
      have hsym : ∀ k, CFC.sqrt B j k = CFC.sqrt B k j := fun k ↦ by
        simpa using congrFun (congrFun hroot k) j
      simpa [N, y, Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul,
        mul_assoc, hsym] using hdiag_zero j
    have hy0 : y = 0 := by
      by_contra hy
      have hpos : 0 < y ⬝ᵥ (A⁻¹ *ᵥ y) := by
        simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hy
      linarith
    exact congrFun hy0 i
  rw [← CFC.sqrt_mul_sqrt_self B hB.nonneg, hsqrt_zero, Matrix.zero_mul]

/-- Characterization of unit inflation factor: for disjoint `A` and `B`,
`IF_A^B = 1 ↔ S_{AB} = 0`. -/
theorem inflationFactor_eq_one_iff_block_zero {S : Matrix V V ℝ} (hS : S.PosDef)
    {A B : Finset V} (hAB : Disjoint A B) :
    inflationFactor S A B = 1 ↔ blockSubmatrix S A B = 0 := by
  have hP : (partialCov S A B).PosDef := posDef_partialCov hS hAB
  have hB : (principalSubmatrix S B).PosDef := posDef_principalSubmatrix hS B
  let E : Matrix A A ℝ :=
    blockSubmatrix S A B * (principalSubmatrix S B)⁻¹ * blockSubmatrix S B A
  have hsym : (blockSubmatrix S A B)ᴴ = blockSubmatrix S B A :=
    blockSubmatrix_conjTranspose_of_isHermitian hS.isHermitian A B
  have hE_psd : E.PosSemidef := by
    simpa only [E, ← hsym] using hB.inv.posSemidef.mul_mul_conjTranspose_same (blockSubmatrix S A B)
  have hadd : principalSubmatrix S A = partialCov S A B + E := by
    simp [E, partialCov_def]
  rw [inflationFactor_eq_det_div_det_partialCov_left hS hAB, div_eq_one_iff_eq hP.det_pos.ne',
    hadd, det_add_eq_det_iff hP hE_psd]
  constructor
  · intro hE0
    have hBA0 : blockSubmatrix S B A = 0 := by
      ext b a
      let y : B → ℝ := fun k ↦ blockSubmatrix S B A k a
      have hy_quad : y ⬝ᵥ ((principalSubmatrix S B)⁻¹ *ᵥ y) = 0 := by
        have hsym_a : ∀ k : B, S a.1 k.1 = S k.1 a.1 :=
          fun k ↦ congrFun (congrFun hS.isHermitian k.1) a.1
        have hEaa := congrFun (congrFun hE0 a) a
        simp only [E, Matrix.mul_apply, blockSubmatrix_apply, Finset.sum_mul, mul_assoc,
          hsym_a, Matrix.zero_apply] at hEaa
        rw [Finset.sum_comm] at hEaa
        simpa only [y, dotProduct, mulVec, blockSubmatrix_apply, Finset.mul_sum,
          mul_assoc] using hEaa
      have hy0 : y = 0 := by
        by_contra hy
        have hpos : 0 < y ⬝ᵥ ((principalSubmatrix S B)⁻¹ *ᵥ y) := by
          simpa only [star_trivial] using hB.inv.dotProduct_mulVec_pos hy
        linarith
      exact congrFun hy0 b
    have hAB_eq : blockSubmatrix S A B = (blockSubmatrix S B A)ᴴ := by
      rw [← hsym, conjTranspose_conjTranspose]
    rw [hAB_eq, hBA0, conjTranspose_zero]
  · intro hAB0
    simp [E, hAB0]

/-- Characterization of unit complementary inflation factor: `IF_A = 1 ↔ S_{AAᶜ} = 0`. -/
theorem inflationFactorCompl_eq_one_iff_block_zero [Fintype V] {S : Matrix V V ℝ}
    (hS : S.PosDef) (A : Finset V) :
    inflationFactorCompl S A = 1 ↔ blockSubmatrix S A Aᶜ = 0 := by
  rw [inflationFactorCompl_def]
  exact inflationFactor_eq_one_iff_block_zero hS disjoint_compl_right

end HadamardAndCharacterization

section InflatedCorrMatrixLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal entries of the inflated correlation matrix equal single-variable inflation factors:
`ϱ^V_{vv} = IF_v`. -/
theorem inflatedCorrMatrix_diag {S : Matrix V V ℝ} (hS : S.PosDef) (v : V) :
    inflatedCorrMatrix S v v = inflationFactorCompl S {v} := by
  have hK : 0 < S⁻¹ v v := hS.inv.diag_pos
  rw [inflatedCorrMatrix_eq hS, Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc
    Real.sqrt (S⁻¹ v v) * S v v * Real.sqrt (S⁻¹ v v)
        = S v v * (Real.sqrt (S⁻¹ v v) * Real.sqrt (S⁻¹ v v)) := by ring
    _ = S v v * S⁻¹ v v := by rw [Real.mul_self_sqrt hK.le]
    _ = S v v / partialCovEntry S ({v}ᶜ) v v := by
        rw [partialCovEntry_compl_self hS v, div_inv_eq_mul]
    _ = inflationFactorCompl S {v} := (inflationFactorCompl_singleton hS v).symm

/-- Entrywise representation of the inflated correlation matrix:
`ϱ^V_{uv} = ρ_{uv} √(IF_u IF_v)` for all `u, v : V`. -/
theorem inflatedCorrMatrix_apply_eq {S : Matrix V V ℝ} (hS : S.PosDef) (u v : V) :
    inflatedCorrMatrix S u v =
      corrMatrix S u v *
        Real.sqrt (inflationFactorCompl S {u} * inflationFactorCompl S {v}) := by
  have hu_pos : 0 < S u u := hS.diag_pos
  have hv_pos : 0 < S v v := hS.diag_pos
  rw [inflatedCorrMatrix_eq hS, Matrix.mul_diagonal, Matrix.diagonal_mul,
    corrMatrix_apply_eq_div_sqrt hS, inflationFactorCompl_singleton hS u,
    inflationFactorCompl_singleton hS v, partialCovEntry_compl_self hS u,
    partialCovEntry_compl_self hS v, div_inv_eq_mul, div_inv_eq_mul, Real.sqrt_mul hu_pos.le,
    Real.sqrt_mul (mul_nonneg hS.diag_pos.le hS.inv.diag_pos.le),
    Real.sqrt_mul hS.diag_pos.le, Real.sqrt_mul hS.diag_pos.le]
  have hsu : Real.sqrt (S u u) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hsv : Real.sqrt (S v v) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  field_simp [hsu, hsv]

/-- For distinct `u ≠ v`, `1 - ρ_{uv}^2 > 0`. -/
theorem one_sub_sq_corrMatrix_pos {S : Matrix V V ℝ} (hS : S.PosDef) {u v : V}
    (huv : u ≠ v) : 0 < 1 - corrMatrix S u v ^ 2 := by
  have hpair := det_principalSubmatrix_pos (posDef_corrMatrix hS) {u, v}
  rw [det_principalSubmatrix_pair _ huv, corrMatrix_diag hS u, corrMatrix_diag hS v,
    show corrMatrix S v u = corrMatrix S u v from
      congrFun (congrFun (posDef_corrMatrix hS).isHermitian u) v] at hpair
  linarith [sq (corrMatrix S u v)]

/-- Pairwise inflation factor formula: for `u ≠ v`, `IF_{u}^{v} = (1 - ρ_{uv}^2)⁻¹`. -/
theorem inflationFactor_pair {S : Matrix V V ℝ} (hS : S.PosDef) {u v : V}
    (huv : u ≠ v) :
    inflationFactor S {u} {v} = (1 - corrMatrix S u v ^ 2)⁻¹ := by
  rw [← inflationFactor_corrMatrix hS (Finset.disjoint_singleton.mpr huv), inflationFactor_def,
    det_principalSubmatrix_singleton, det_principalSubmatrix_singleton,
    Finset.singleton_union, det_principalSubmatrix_pair _ huv,
    corrMatrix_diag hS u, corrMatrix_diag hS v,
    show corrMatrix S v u = corrMatrix S u v from
      congrFun (congrFun (posDef_corrMatrix hS).isHermitian u) v]
  ring_nf

/-- When `|V| = 2`, the off-diagonal inflated correlation satisfies
`ϱ^V_{uv} = ρ_{uv} / (1 - ρ_{uv}^2)`. -/
theorem inflatedCorrMatrix_pair_apply {S : Matrix V V ℝ} (hS : S.PosDef)
    (hcard : Fintype.card V = 2) {u v : V} (huv : u ≠ v) :
    inflatedCorrMatrix S u v =
      corrMatrix S u v / (1 - corrMatrix S u v ^ 2) := by
  have huniv : ({u, v} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card {u, v} (by rw [Finset.card_pair huv, hcard])
  have hcompl {a b : V} (hab : a ≠ b) (hba : ({a, b} : Finset V) = Finset.univ) :
      ({a}ᶜ : Finset V) = {b} := by
    ext x
    have hx : x ∈ ({a, b} : Finset V) := hba ▸ Finset.mem_univ x
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp [hab]
    · simp [Finset.mem_singleton.mp hx', hab.symm]
  have hIFu : inflationFactorCompl S {u} = (1 - corrMatrix S u v ^ 2)⁻¹ := by
    rw [inflationFactorCompl_def, hcompl huv huniv, inflationFactor_pair hS huv]
  have hIFv : inflationFactorCompl S {v} = (1 - corrMatrix S u v ^ 2)⁻¹ := by
    rw [inflationFactorCompl_def, hcompl huv.symm (Finset.pair_comm u v ▸ huniv),
      inflationFactor_pair hS huv.symm, show corrMatrix S v u = corrMatrix S u v from
        congrFun (congrFun (posDef_corrMatrix hS).isHermitian u) v]
  rw [inflatedCorrMatrix_apply_eq hS u v, hIFu, hIFv, ← sq,
    Real.sqrt_sq (inv_nonneg.mpr (one_sub_sq_corrMatrix_pos hS huv).le), div_eq_mul_inv]

/-- Determinant of the inflated correlation matrix:
`det(Ω^V) = det(S) / ∏ v, σ_{vv·{v}ᶜ}`. -/
theorem det_inflatedCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef) :
    (inflatedCorrMatrix S).det = S.det / ∏ v : V, partialCovEntry S ({v}ᶜ) v v := by
  rw [inflatedCorrMatrix_eq hS, det_mul, det_mul, det_diagonal, mul_right_comm, ← sq,
    ← Finset.prod_pow]
  have hprod : (∏ v : V, Real.sqrt (S⁻¹ v v) ^ 2) = (∏ v : V, partialCovEntry S ({v}ᶜ) v v)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Real.sq_sqrt hS.inv.diag_pos.le, partialCovEntry_compl_self hS v, inv_inv]
  rw [hprod, inv_mul_eq_div]

/-- The determinant of the inflated correlation matrix satisfies `1 ≤ det(Ω^V)`. -/
theorem one_le_det_inflatedCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef) :
    1 ≤ (inflatedCorrMatrix S).det := by
  have hprod_pos : 0 < ∏ v : V, partialCovEntry S ({v}ᶜ) v v :=
    Finset.prod_pos fun v _ ↦
      partialCovEntry_self_pos hS (Finset.notMem_compl.mpr (Finset.mem_singleton_self v))
  rw [det_inflatedCorrMatrix hS, one_le_div hprod_pos]
  exact prod_partialCovEntry_le_det hS

/-- `det(Ω^V) = 1` if and only if `S` is diagonal. -/
theorem det_inflatedCorrMatrix_eq_one_iff {S : Matrix V V ℝ} (hS : S.PosDef) :
    (inflatedCorrMatrix S).det = 1 ↔ S.IsDiag := by
  have hR : (1 - partialCorrMatrix S).PosDef := posDef_one_sub_partialCorrMatrix hS
  have hdet_inv : (inflatedCorrMatrix S).det = (1 - partialCorrMatrix S).det⁻¹ := by
    rw [inflatedCorrMatrix_def, det_nonsing_inv, Ring.inverse_eq_inv']
  have hdiag1 : ∏ v : V, (1 - partialCorrMatrix S) v v = 1 :=
    Finset.prod_eq_one fun v _ ↦ by simp [partialCorrMatrix_apply]
  have hR_iff : (1 - partialCorrMatrix S).det = 1 ↔ (1 - partialCorrMatrix S).IsDiag := by
    simpa [hdiag1] using det_eq_prod_diag_iff hR
  have hIsDiag_iff : (1 - partialCorrMatrix S).IsDiag ↔ S⁻¹.IsDiag := by
    constructor <;> intro hd u v huv
    · have h0 := hd huv
      simp only [Matrix.sub_apply, Matrix.one_apply_ne huv, partialCorrMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ (huv h).elim), zero_sub, neg_div, neg_neg] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right
        (Real.sqrt_pos.mpr (mul_pos hS.inv.diag_pos hS.inv.diag_pos)).ne'
    · simp [Matrix.sub_apply, Matrix.one_apply_ne huv, partialCorrMatrix_apply, huv, hd huv]
  have hInv_iff : S⁻¹.IsDiag ↔ S.IsDiag := by
    have hdiag_inv {M : Matrix V V ℝ} (hM : M.PosDef) (hd : M.IsDiag) : M⁻¹.IsDiag := by
      have hM_inv : M⁻¹ = diagonal (fun v ↦ (M v v)⁻¹) := by
        apply inv_eq_right_inv
        nth_rewrite 1 [← hd.diagonal_diag]
        rw [diagonal_mul_diagonal]
        ext u v
        by_cases huv : u = v
        · subst huv; simp [mul_inv_cancel₀ hM.diag_pos.ne']
        · simp [huv]
      rw [hM_inv]
      exact isDiag_diagonal _
    refine ⟨fun h ↦ ?_, hdiag_inv hS⟩
    let : Invertible S := hS.isUnit.invertible
    exact Matrix.inv_inv_of_invertible S ▸ hdiag_inv hS.inv h
  rw [hdet_inv, inv_eq_one, hR_iff, hIsDiag_iff, hInv_iff]

end InflatedCorrMatrixLemmas

section Section4RemarksAndDeterminantComparison

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The partial correlation matrix of `S_{AA·Aᶜ}` equals the `A`-principal submatrix of `R`. -/
theorem partialCorrMatrix_partialCov_compl {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) :
    partialCorrMatrix (partialCov S A Aᶜ) =
      principalSubmatrix (partialCorrMatrix S) A := by
  have hPinv : (partialCov S A Aᶜ)⁻¹ = principalSubmatrix S⁻¹ A := by
    rw [partialCov_compl_eq_inv_principalSubmatrix hS A]
    let : Invertible (principalSubmatrix S⁻¹ A) :=
      (posDef_principalSubmatrix hS.inv A).isUnit.invertible
    exact Matrix.inv_inv_of_invertible _
  ext u v
  rw [partialCorrMatrix_apply, principalSubmatrix_apply, partialCorrMatrix_apply, hPinv]
  by_cases huv : u = v
  · subst huv; simp
  · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    simp [huv, huv', principalSubmatrix_apply]

/-- The inflated correlation matrix of `S_{AA·Aᶜ}` equals `((I - R)_{AA})⁻¹`. -/
theorem inflatedCorrMatrix_partialCov_eq_inv {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) :
    inflatedCorrMatrix (partialCov S A Aᶜ) =
      (principalSubmatrix (1 - partialCorrMatrix S) A)⁻¹ := by
  rw [inflatedCorrMatrix_def, partialCorrMatrix_partialCov_compl hS A]
  congr 1
  ext u v
  by_cases huv : u = v
  · subst huv; simp [principalSubmatrix_apply]
  · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    simp [principalSubmatrix_apply, huv, huv']

/-- The partial covariance `(Ω^V)_{AA·Aᶜ}` of the inflated correlation matrix equals
`((I - R)_{AA})⁻¹`. -/
theorem partialCov_inflatedCorrMatrix_eq_inv {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) :
    partialCov (inflatedCorrMatrix S) A Aᶜ =
      (principalSubmatrix (1 - partialCorrMatrix S) A)⁻¹ := by
  rw [partialCov_compl_eq_inv_principalSubmatrix (posDef_inflatedCorrMatrix hS) A,
    inflatedCorrMatrix_inv hS]

/-- The inflated correlation matrix of `S_{AA·Aᶜ}` equals the partial covariance
`(Ω^V)_{AA·Aᶜ}` of the inflated correlation matrix. -/
theorem inflatedCorrMatrix_partialCov_eq {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) :
    inflatedCorrMatrix (partialCov S A Aᶜ) =
      partialCov (inflatedCorrMatrix S) A Aᶜ := by
  rw [inflatedCorrMatrix_partialCov_eq_inv hS A, partialCov_inflatedCorrMatrix_eq_inv hS A]

/-- Entry formula for the inflated correlation matrix of a marginal principal submatrix `S_{AA}`:
`ϱ^A_{uv} = ρ_{uv} √(IF_u^{A \ {u}} IF_v^{A \ {v}})`. -/
theorem inflatedCorrMatrix_principalSubmatrix_apply {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) (u v : A) :
    inflatedCorrMatrix (principalSubmatrix S A) u v =
      corrMatrix S u.1 v.1 *
        Real.sqrt (inflationFactor S {u.1} (A \ {u.1}) * inflationFactor S {v.1} (A \ {v.1})) := by
  have hA : (principalSubmatrix S A).PosDef := posDef_principalSubmatrix hS A
  have him_compl (w : A) : ({w}ᶜ : Finset A).image Subtype.val = A \ {w.1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_singleton, Finset.mem_sdiff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, fun h ↦ ha (Subtype.ext h)⟩
    · rintro ⟨hxA, hxw⟩
      exact ⟨⟨x, hxA⟩, fun h ↦ hxw (congrArg Subtype.val h), rfl⟩
  have hIF (w : A) :
      inflationFactorCompl (principalSubmatrix S A) {w} =
        inflationFactor S {w.1} (A \ {w.1}) := by
    rw [inflationFactorCompl_def, inflationFactor_principalSubmatrix, Finset.image_singleton,
      him_compl]
  rw [inflatedCorrMatrix_apply_eq hA u v, hIF u, hIF v]
  simp [corrMatrix_apply]

private lemma sqrt_inflationFactor_sdiff_le {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) (u v : A) :
    Real.sqrt (inflationFactor S {u.1} (A \ {u.1}) * inflationFactor S {v.1} (A \ {v.1})) ≤
      Real.sqrt (inflationFactorCompl S {u.1} * inflationFactorCompl S {v.1}) := by
  have hsub (w : A) : A \ {w.1} ⊆ ({w.1}ᶜ : Finset V) :=
    fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hdisj (w : A) : Disjoint ({w.1} : Finset V) (A \ {w.1}) :=
    Finset.disjoint_singleton_left.mpr (by simp)
  have hle (w : A) : inflationFactor S {w.1} (A \ {w.1}) ≤ inflationFactorCompl S {w.1} := by
    rw [inflationFactorCompl_def]
    exact inflationFactor_mono_right hS (hsub w) disjoint_compl_right
  have hnonneg (w : A) : 0 ≤ inflationFactor S {w.1} (A \ {w.1}) :=
    le_trans zero_le_one (one_le_inflationFactor hS (hdisj w))
  exact Real.sqrt_le_sqrt (mul_le_mul (hle u) (hle v) (hnonneg v) ((hnonneg u).trans (hle u)))

/-- Subset monotonicity of inflated correlations in absolute value:
for `u, v ∈ A ⊆ V`, `|ϱ^A_{uv}| ≤ |ϱ^V_{uv}|`. -/
theorem abs_inflatedCorrMatrix_mono {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) (u v : A) :
    |inflatedCorrMatrix (principalSubmatrix S A) u v| ≤
      |inflatedCorrMatrix S u.1 v.1| := by
  rw [inflatedCorrMatrix_principalSubmatrix_apply hS A u v,
    inflatedCorrMatrix_apply_eq hS u.1 v.1, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (sqrt_inflationFactor_sdiff_le hS A u v) (abs_nonneg _)

/-- Signed subset monotonicity of inflated correlations for nonnegative covariances:
if `0 ≤ S u.1 v.1`, then `ϱ^A_{uv} ≤ ϱ^V_{uv}`. -/
theorem inflatedCorrMatrix_mono_of_nonneg {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) {u v : A} (huv : 0 ≤ S u.1 v.1) :
    inflatedCorrMatrix (principalSubmatrix S A) u v ≤
      inflatedCorrMatrix S u.1 v.1 := by
  have hcorr_nonneg : 0 ≤ corrMatrix S u.1 v.1 := by
    rw [corrMatrix_apply_eq_div_sqrt hS]
    exact div_nonneg huv (Real.sqrt_nonneg _)
  rw [inflatedCorrMatrix_principalSubmatrix_apply hS A u v,
    inflatedCorrMatrix_apply_eq hS u.1 v.1]
  exact mul_le_mul_of_nonneg_left (sqrt_inflationFactor_sdiff_le hS A u v) hcorr_nonneg

/-- Counterexample showing that the signed inequality `ϱ^A_{uv} ≤ ϱ^V_{uv}` can fail when
`S_{uv} < 0`: for `S = 4 I_3 - J_3` on `Fin 3` and `A = {0, 1}`,
`ϱ^V_{01} = -1/2 < -3/8 = ϱ^A_{01}`. -/
theorem exists_posDef_inflatedCorrMatrix_lt :
    ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (_ : S.PosDef) (A : Finset (Fin 3)) (u v : A),
      inflatedCorrMatrix S u.1 v.1 < inflatedCorrMatrix (principalSubmatrix S A) u v := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then (3 : ℝ) else (-1 : ℝ)
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ)
  have hS : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [S, eq_comm]) fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ (S *ᵥ x) =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
      simp [S, dotProduct, mulVec, Fin.sum_univ_three]
      ring
    rw [hsum]
    by_contra hle
    have h0 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
  have hSinv : S⁻¹ = K := inv_eq_right_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, K, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
  let A : Finset (Fin 3) := {0, 1}
  let u : A := ⟨0, by simp [A]⟩
  let v : A := ⟨1, by simp [A]⟩
  have hV_val : inflatedCorrMatrix S 0 1 = -(1 / 2 : ℝ) := by
    rw [inflatedCorrMatrix_eq hS, Matrix.mul_diagonal, Matrix.diagonal_mul, hSinv]
    simp only [K, S, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hsq : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 :=
      Real.mul_self_sqrt (by norm_num)
    linarith
  have hA_val : inflatedCorrMatrix (principalSubmatrix S A) u v = -(3 / 8 : ℝ) := by
    have hA_pos : (principalSubmatrix S A).PosDef := posDef_principalSubmatrix hS A
    have hcard : Fintype.card A = 2 := by rw [Fintype.card_coe]; exact Finset.card_pair (by decide)
    have hcorr : corrMatrix (principalSubmatrix S A) u v = -(1 / 3 : ℝ) := by
      rw [corrMatrix_apply_eq_div_sqrt hA_pos, principalSubmatrix_apply, principalSubmatrix_apply,
        principalSubmatrix_apply]
      simp only [u, v, S, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      rw [show (3 : ℝ) * 3 = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [inflatedCorrMatrix_pair_apply hA_pos hcard (by simp [u, v]), hcorr]
    norm_num
  exact ⟨S, hS, A, u, v, by rw [hV_val, hA_val]; norm_num⟩

/-- For any subset `P ⊆ V`, `1 ≤ det(Ω^P_{PP·Pᶜ})`. -/
theorem one_le_det_partialCov_inflatedCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    (P : Finset V) :
    1 ≤ (partialCov (inflatedCorrMatrix S) P Pᶜ).det := by
  rw [← inflatedCorrMatrix_partialCov_eq hS P]
  exact one_le_det_inflatedCorrMatrix (posDef_partialCov hS disjoint_compl_right)

/-- Ratio of determinants of inflated correlation submatrices:
`det(Ω^V_{PP}) / det(Ω^P_{PP·Pᶜ}) = IF_P`. -/
theorem det_principalSubmatrix_inflatedCorrMatrix_div {S : Matrix V V ℝ} (hS : S.PosDef)
    (P : Finset V) :
    (principalSubmatrix (inflatedCorrMatrix S) P).det /
        (partialCov (inflatedCorrMatrix S) P Pᶜ).det =
      inflationFactorCompl S P := by
  rw [← inflationFactor_eq_det_div_det_partialCov_left
      (posDef_inflatedCorrMatrix hS) disjoint_compl_right,
    inflationFactor_inflatedCorrMatrix hS disjoint_compl_right, inflationFactorCompl_def]

/-- For any subset `P ⊆ V`, `det(Ω^P_{PP·Pᶜ}) ≤ det(Ω^V_{PP})`. -/
theorem det_partialCov_inflatedCorrMatrix_le {S : Matrix V V ℝ} (hS : S.PosDef)
    (P : Finset V) :
    (partialCov (inflatedCorrMatrix S) P Pᶜ).det ≤
      (principalSubmatrix (inflatedCorrMatrix S) P).det := by
  have hcov_pos : 0 < (partialCov (inflatedCorrMatrix S) P Pᶜ).det :=
    (posDef_partialCov (posDef_inflatedCorrMatrix hS) disjoint_compl_right).det_pos
  have hIF : 1 ≤ inflationFactorCompl S P := by
    rw [inflationFactorCompl_def]
    exact one_le_inflationFactor hS disjoint_compl_right
  rw [← det_principalSubmatrix_inflatedCorrMatrix_div hS P, one_le_div hcov_pos] at hIF
  exact hIF

/-- For any subset `P ⊆ V`, `1 ≤ det(Ω^V_{PP})`. -/
theorem one_le_det_principalSubmatrix_inflatedCorrMatrix {S : Matrix V V ℝ}
    (hS : S.PosDef) (P : Finset V) :
    1 ≤ (principalSubmatrix (inflatedCorrMatrix S) P).det :=
  (one_le_det_partialCov_inflatedCorrMatrix hS P).trans
    (det_partialCov_inflatedCorrMatrix_le hS P)

end Section4RemarksAndDeterminantComparison

end Papers.arxiv_1907_05781
