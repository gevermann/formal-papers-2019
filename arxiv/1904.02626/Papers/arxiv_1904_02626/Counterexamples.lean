module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_1904_02626.ConcreteBarcodes

import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Genuine-Carrier Counterexamples, Disjoint-Union Additivity, and Joint Non-Vacuity

1. Counterexamples on `SphereSpace 1`, `SphereSpace 2`, and `PitchforkSpace` (`pitchforkHeight`,
   `splitHeight`) to the six compiled formula discrepancies, including positive-degree examples.
2. Additivity of `IsCriticalGrid`, `bhFDim`, `bhTDim`, `bhDelta`, `bhGamma`, and all four CSKM
   barcode multisets under `Sum.elim`, instantiated on `CombinedModelSpace` (`combinedHeight`) to
   witness simultaneous degree-`0` positivity of all barcode, diagram, and box-quotient invariants.

## Main declarations

* `counterexample_prop1_1_*`, `counterexample_prop1_2_*`, `counterexample_eq1_*`,
  `counterexample_eq6_sphereTwo`, `counterexample_eq11_*`, `counterexample_eq13_*`.
* `IsCriticalGrid.sum`, `bhFDim_sum`, `bhTDim_sum`, `bhDelta_sum`, `bhGamma_sum`,
  `cskm{Closed,Open,ClosedOpen,OpenClosed}Barcodes_sum`.
* `CombinedModelSpace`, `combinedHeight`, `compactSpace_combinedModelSpace`,
  `isCriticalGrid_combinedHeight`, `instIsHomologicallyTameCombined`,
  `cskm{Closed,Open,ClosedOpen,OpenClosed}Barcodes_combinedHeight`,
  `nonvacuous_combinedHeight_zero`.

## Source correspondence

* `arXiv:1904.02626v2`, Sections 1–2 (`main.tex` lines 143–348):
  concrete realizations and joint witnesses for Propositions 1.1–1.2 and Equations `(1)`–`(13)`.
* Discrepancy witnesses covered in `README.md`:
  * Proposition 1.1(b, c, d) (`main.tex` lines 146–148): `counterexample_prop1_1_*`.
  * Proposition 1.2(C, D) (`main.tex` lines 157–158): `counterexample_prop1_2_*`.
  * Equation `(1)` (`main.tex` lines 208–210): `counterexample_eq1_*`.
  * Equations `(6)`, `(11)`, `(13)` (`main.tex` lines 306–310, 334, 345):
    `counterexample_eq6_sphereTwo`, `counterexample_eq11_*`, `counterexample_eq13_*`.
-/

public noncomputable section

universe u

namespace Papers.arxiv_1904_02626

/-! ### 1. Genuine-carrier counterexamples on spheres and pitchfork graphs -/

section Counterexamples

variable (k : Type) [Field k]

private lemma card_filter_singleton {α : Type*} (x : α) (P : α → Prop) [DecidablePred P] :
    (({x} : Multiset α).filter P).card = if P x then 1 else 0 := by
  rw [← Multiset.cons_zero, Multiset.filter_cons, Multiset.filter_zero]; split_ifs <;> rfl

private lemma eq_and_ne {α : Type*} {x y a b : α} (hx : x = a) (hy : y = b) (hne : a ≠ b) :
    x = a ∧ y = b ∧ x ≠ y := ⟨hx, hy, hx.symm ▸ hy.symm ▸ hne⟩

/-- On `SphereSpace 2` at `r = 1` and `(-1, 1) ∈ upperHalfPlane`, `cskmDgmOpen = 1` vs `0`. -/
theorem counterexample_prop1_1_b_sphereTwo :
    ((-1 : ℝ), (1 : ℝ)) ∈ upperHalfPlane ∧ cskmDgmOpen (sphereHeight 2) k 1 (-1, 1) = 1 ∧
      bhDelta (sphereHeight 2) k (1 - 1) (diagSwap (-1, 1)) = 0 ∧
      cskmDgmOpen (sphereHeight 2) k 1 (-1, 1) ≠
        bhDelta (sphereHeight 2) k (1 - 1) (diagSwap (-1, 1)) := by
  refine ⟨by rw [mem_upperHalfPlane_iff]; norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [cskmDgmOpen_def, cskmOpenBarcodes_sphereHeight_two, ite_eq_left rfl,
      Multiset.count_singleton_self]
  · rw [diagSwap_apply, bhDelta_eq_count_cskmOpenBarcodes_of_gt (sphereHeight 2) k (1 - 1)
      (by norm_num), cskmOpenBarcodes_of_lt_zero (sphereHeight 2) k (by norm_num),
      Multiset.count_zero]

/-- On `SphereSpace 1` at `r = 0` and `(-1, 1) ∈ upperHalfPlane`, `cskmDgmOpen = 1` vs `0`. -/
theorem counterexample_prop1_1_b_sphereOne :
    ((-1 : ℝ), (1 : ℝ)) ∈ upperHalfPlane ∧ cskmDgmOpen (sphereHeight 1) k 0 (-1, 1) = 1 ∧
      bhDelta (sphereHeight 1) k (0 - 1) (diagSwap (-1, 1)) = 0 ∧
      cskmDgmOpen (sphereHeight 1) k 0 (-1, 1) ≠
        bhDelta (sphereHeight 1) k (0 - 1) (diagSwap (-1, 1)) := by
  refine ⟨by rw [mem_upperHalfPlane_iff]; norm_num,
    eq_and_ne ?_ (bhDelta_of_lt_zero (sphereHeight 1) k (by norm_num) _) (by decide)⟩
  rw [cskmDgmOpen_def, cskmOpenBarcodes_sphereHeight_one, ite_eq_left rfl,
    Multiset.count_singleton_self]

/-- For `pitchforkHeight` at `r = 0` and `(0, 1) ∈ upperHalfPlane`, `cskmDgmClosedOpen = 1` vs `0`.
-/
theorem counterexample_prop1_1_c_pitchfork :
    ((0 : ℝ), (1 : ℝ)) ∈ upperHalfPlane ∧ cskmDgmClosedOpen pitchforkHeight k 0 (0, 1) = 1 ∧
      bhDelta pitchforkHeight k 0 (0, 1) = 0 ∧
      cskmDgmClosedOpen pitchforkHeight k 0 (0, 1) ≠ bhDelta pitchforkHeight k 0 (0, 1) := by
  refine ⟨by rw [mem_upperHalfPlane_iff]; norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [cskmDgmClosedOpen_def, cskmClosedOpenBarcodes_pitchforkHeight, ite_eq_left rfl,
      Multiset.count_singleton_self]
  · rw [bhDelta_eq_count_cskmClosedBarcodes_of_le pitchforkHeight k 0 zero_le_one,
      cskmClosedBarcodes_pitchforkHeight, ite_eq_left rfl, Multiset.count_eq_zero]; simp

/-- For `splitHeight` at `r = 0` and `(-1, 0) ∈ upperHalfPlane`, `cskmDgmOpenClosed = 1` vs `0`. -/
theorem counterexample_prop1_1_d_split :
    ((-1 : ℝ), (0 : ℝ)) ∈ upperHalfPlane ∧ cskmDgmOpenClosed splitHeight k 0 (-1, 0) = 1 ∧
      bhDelta splitHeight k (0 - 1) (diagSwap (-1, 0)) = 0 ∧
      cskmDgmOpenClosed splitHeight k 0 (-1, 0) ≠
        bhDelta splitHeight k (0 - 1) (diagSwap (-1, 0)) := by
  refine ⟨by rw [mem_upperHalfPlane_iff]; norm_num,
    eq_and_ne ?_ (bhDelta_of_lt_zero splitHeight k (by norm_num) _) (by decide)⟩
  rw [cskmDgmOpenClosed_def, cskmOpenClosedBarcodes_splitHeight, ite_eq_left rfl,
    Multiset.count_singleton_self]

/-- On `SphereSpace 2` at `r = 3` and `(-1, 1) ∈ upperHalfPlane`, `cskmDgmOpenClosed = 0` vs `1`. -/
theorem counterexample_prop1_1_d_sphereTwo :
    ((-1 : ℝ), (1 : ℝ)) ∈ upperHalfPlane ∧ cskmDgmOpenClosed (sphereHeight 2) k 3 (-1, 1) = 0 ∧
      bhDelta (sphereHeight 2) k (3 - 1) (diagSwap (-1, 1)) = 1 ∧
      cskmDgmOpenClosed (sphereHeight 2) k 3 (-1, 1) ≠
        bhDelta (sphereHeight 2) k (3 - 1) (diagSwap (-1, 1)) := by
  refine ⟨by rw [mem_upperHalfPlane_iff]; norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [cskmDgmOpenClosed_def, cskmOpenClosedBarcodes_sphereHeight_two, Multiset.count_zero]
  · rw [diagSwap_apply, bhDelta_eq_count_cskmOpenBarcodes_of_gt (sphereHeight 2) k (3 - 1)
      (by norm_num), show (3 : ℤ) - 1 - 1 = 1 by ring, cskmOpenBarcodes_sphereHeight_two,
      ite_eq_left rfl, Multiset.count_singleton_self]

/-- On `SphereSpace 2` at `r = 2` (`-2 < 0 < 1/2 < 2`), `cskmMuOpenClosed (2 - 1) = 0` vs
`finrank (bhFBoxQuot ... 2) = 1`. -/
theorem counterexample_prop1_2_C_sphereTwo :
    (-2 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 ∧
      cskmMuOpenClosed (sphereHeight 2) k (2 - 1) (-2) 0 (1 / 2) 2 = 0 ∧
      Module.finrank k (bhFBoxQuot (sphereHeight 2) k 2 (1 / 2) 2 (-2) 0) = 1 ∧
      cskmMuOpenClosed (sphereHeight 2) k (2 - 1) (-2) 0 (1 / 2) 2 ≠
        Module.finrank k (bhFBoxQuot (sphereHeight 2) k 2 (1 / 2) 2 (-2) 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [cskmMuOpenClosed_def, cskmOpenClosedBarcodes_sphereHeight_two]; simp
  · rw [← cskmMuOpen_sub_one_eq_finrank_bhFBoxQuot (sphereHeight 2) k 2 (by norm_num) (by norm_num)
      (by norm_num), show (2 : ℤ) - 1 = 1 by ring, cskmMuOpen_def,
      cskmOpenBarcodes_sphereHeight_two, ite_eq_left rfl, card_filter_singleton]; norm_num

/-- For `splitHeight` at `r = 1` (`-2 < -1/2 < -1/4 < 1/2`), `cskmMuOpenClosed (1 - 1) = 1` vs
`finrank (bhFBoxQuot ... 1) = 0`. -/
theorem counterexample_prop1_2_C_split :
    (-2 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < -1 / 4 ∧ (-1 / 4 : ℝ) < 1 / 2 ∧
      cskmMuOpenClosed splitHeight k (1 - 1) (-2) (-1 / 2) (-1 / 4) (1 / 2) = 1 ∧
      Module.finrank k (bhFBoxQuot splitHeight k 1 (-1 / 4) (1 / 2) (-2) (-1 / 2)) = 0 ∧
      cskmMuOpenClosed splitHeight k (1 - 1) (-2) (-1 / 2) (-1 / 4) (1 / 2) ≠
        Module.finrank k (bhFBoxQuot splitHeight k 1 (-1 / 4) (1 / 2) (-2) (-1 / 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [show (1 : ℤ) - 1 = 0 by ring, cskmMuOpenClosed_def, cskmOpenClosedBarcodes_splitHeight,
      ite_eq_left rfl, card_filter_singleton]; norm_num
  · rw [← cskmMuOpen_sub_one_eq_finrank_bhFBoxQuot splitHeight k 1 (by norm_num) (by norm_num)
      (by norm_num), cskmMuOpen_def, cskmOpenBarcodes_splitHeight]; simp

/-- On `SphereSpace 2` at `r = 1` (`-2 < 0 < 1/2 < 2`), `cskmMuOpen 1 = 1` vs unshifted
`finrank (bhFBoxQuot ... 1) = 0`. -/
theorem counterexample_prop1_2_D_sphereTwo :
    (-2 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 ∧
      cskmMuOpen (sphereHeight 2) k 1 (-2) 0 (1 / 2) 2 = 1 ∧
      Module.finrank k (bhFBoxQuot (sphereHeight 2) k 1 (1 / 2) 2 (-2) 0) = 0 ∧
      cskmMuOpen (sphereHeight 2) k 1 (-2) 0 (1 / 2) 2 ≠
        Module.finrank k (bhFBoxQuot (sphereHeight 2) k 1 (1 / 2) 2 (-2) 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [cskmMuOpen_def, cskmOpenBarcodes_sphereHeight_two, ite_eq_left rfl, card_filter_singleton]
    norm_num
  · rw [← cskmMuOpen_sub_one_eq_finrank_bhFBoxQuot (sphereHeight 2) k 1 (by norm_num) (by norm_num)
      (by norm_num), show (1 : ℤ) - 1 = 0 by ring, cskmMuOpen_def,
      cskmOpenBarcodes_sphereHeight_two, ite_eq_right one_ne_zero.symm]; simp

/-- For `pitchforkHeight` at `r = 0` (`-1 < 0 < 1/2 < 1`), `cskmMuClosedOpen = 1` and
`finrank bhTUpperBoxQuot = 1`, whereas `cskmMuClosedOpenPrinted = 0`. -/
theorem counterexample_eq1_closedOpen_pitchfork :
    (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      cskmMuClosedOpen pitchforkHeight k 0 (-1) 0 (1 / 2) 1 = 1 ∧
      Module.finrank k (bhTUpperBoxQuot pitchforkHeight k 0 (by norm_num : (-1 : ℝ) ≤ 0)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)) = 1 ∧
      cskmMuClosedOpenPrinted pitchforkHeight k 0 (-1) 0 (1 / 2) 1 = 0 ∧
      cskmMuClosedOpenPrinted pitchforkHeight k 0 (-1) 0 (1 / 2) 1 ≠
        cskmMuClosedOpen pitchforkHeight k 0 (-1) 0 (1 / 2) 1 := by
  have hmu : cskmMuClosedOpen pitchforkHeight k 0 (-1) 0 (1 / 2) 1 = 1 := by
    rw [cskmMuClosedOpen_def, cskmClosedOpenBarcodes_pitchforkHeight, ite_eq_left rfl,
      card_filter_singleton]; norm_num
  have hpr : cskmMuClosedOpenPrinted pitchforkHeight k 0 (-1) 0 (1 / 2) 1 = 0 := by
    rw [cskmMuClosedOpenPrinted_def, cskmClosedOpenBarcodes_pitchforkHeight, ite_eq_left rfl,
      card_filter_singleton]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, hmu,
    by rw [← cskmMuClosedOpen_eq_finrank_bhTUpperBoxQuot, hmu], hpr, by omega⟩

/-- On `SphereSpace 2` at `r = 1` (`-1 < -1/2 < 1/2 < 1`), `cskmMuOpen = 1` and
`finrank (bhFBoxQuot ... 2) = 1`, whereas `cskmMuOpenPrinted = 0`. -/
theorem counterexample_eq1_open_sphereTwo :
    (-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      cskmMuOpen (sphereHeight 2) k 1 (-1) (-1 / 2) (1 / 2) 1 = 1 ∧
      Module.finrank k (bhFBoxQuot (sphereHeight 2) k 2 (1 / 2) 1 (-1) (-1 / 2)) = 1 ∧
      cskmMuOpenPrinted (sphereHeight 2) k 1 (-1) (-1 / 2) (1 / 2) 1 = 0 ∧
      cskmMuOpenPrinted (sphereHeight 2) k 1 (-1) (-1 / 2) (1 / 2) 1 ≠
        cskmMuOpen (sphereHeight 2) k 1 (-1) (-1 / 2) (1 / 2) 1 := by
  have hmu : cskmMuOpen (sphereHeight 2) k 1 (-1) (-1 / 2) (1 / 2) 1 = 1 := by
    rw [cskmMuOpen_def, cskmOpenBarcodes_sphereHeight_two, ite_eq_left rfl, card_filter_singleton]
    norm_num
  have hpr : cskmMuOpenPrinted (sphereHeight 2) k 1 (-1) (-1 / 2) (1 / 2) 1 = 0 := by
    rw [cskmMuOpenPrinted_def, cskmOpenBarcodes_sphereHeight_two, ite_eq_left rfl,
      card_filter_singleton]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, hmu, by
    rw [show (2 : ℤ) = 1 + 1 from rfl, ← cskmMuOpen_eq_finrank_bhFBoxQuot (sphereHeight 2) k 1
      (by norm_num) (by norm_num) (by norm_num), hmu], hpr, by omega⟩

/-- For `splitHeight` at `r = 0` (`-1 < -1/2 < 0 < 1`), `cskmMuOpenClosed = 1` and
`finrank bhTLowerBoxQuot = 1`, whereas `cskmMuOpenClosedPrinted = 0`. -/
theorem counterexample_eq1_openClosed_split :
    (-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧
      cskmMuOpenClosed splitHeight k 0 (-1) (-1 / 2) 0 1 = 1 ∧
      Module.finrank k (bhTLowerBoxQuot splitHeight k 0 (by norm_num : (-1 : ℝ) ≤ -1 / 2)
        (by norm_num : (-1 / 2 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)) = 1 ∧
      cskmMuOpenClosedPrinted splitHeight k 0 (-1) (-1 / 2) 0 1 = 0 ∧
      cskmMuOpenClosedPrinted splitHeight k 0 (-1) (-1 / 2) 0 1 ≠
        cskmMuOpenClosed splitHeight k 0 (-1) (-1 / 2) 0 1 := by
  have hmu : cskmMuOpenClosed splitHeight k 0 (-1) (-1 / 2) 0 1 = 1 := by
    rw [cskmMuOpenClosed_def, cskmOpenClosedBarcodes_splitHeight, ite_eq_left rfl,
      card_filter_singleton]; norm_num
  have hpr : cskmMuOpenClosedPrinted splitHeight k 0 (-1) (-1 / 2) 0 1 = 0 := by
    rw [cskmMuOpenClosedPrinted_def, cskmOpenClosedBarcodes_splitHeight, ite_eq_left rfl,
      card_filter_singleton]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, hmu,
    by rw [← cskmMuOpenClosed_eq_finrank_bhTLowerBoxQuot, hmu], hpr, by omega⟩

/-- On `SphereSpace 2` at `r = 2` (`a = 1 > b = -1`), `bhFDim = 1` vs `0` under strict open bounds.
-/
theorem counterexample_eq6_sphereTwo :
    (-1 : ℝ) < 1 ∧ bhFDim (sphereHeight 2) k 2 1 (-1) = 1 ∧
      ((cskmClosedBarcodes (sphereHeight 2) k 2).filter
          (fun p ↦ p.1 ≤ (1 : ℝ) ∧ (-1 : ℝ) ≤ p.2)).card +
        ((cskmOpenBarcodes (sphereHeight 2) k (2 - 1)).filter
          (fun p ↦ (-1 : ℝ) < p.1 ∧ p.2 < (1 : ℝ))).card = 0 ∧
      bhFDim (sphereHeight 2) k 2 1 (-1) ≠
        ((cskmClosedBarcodes (sphereHeight 2) k 2).filter
            (fun p ↦ p.1 ≤ (1 : ℝ) ∧ (-1 : ℝ) ≤ p.2)).card +
          ((cskmOpenBarcodes (sphereHeight 2) k (2 - 1)).filter
            (fun p ↦ (-1 : ℝ) < p.1 ∧ p.2 < (1 : ℝ))).card := by
  refine ⟨by norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [bhFDim_eq_cskmBarcodes, show (2 : ℤ) - 1 = 1 by ring, cskmClosedBarcodes_sphereHeight_two,
      ite_eq_right (by decide : (2 : ℤ) ≠ 0), cskmOpenBarcodes_sphereHeight_two, ite_eq_left rfl,
      Multiset.filter_zero, Multiset.card_zero, zero_add, card_filter_singleton]; norm_num
  · rw [show (2 : ℤ) - 1 = 1 by ring, cskmClosedBarcodes_sphereHeight_two,
      ite_eq_right (by decide : (2 : ℤ) ≠ 0), cskmOpenBarcodes_sphereHeight_two, ite_eq_left rfl,
      Multiset.filter_zero, Multiset.card_zero, zero_add, card_filter_singleton]; norm_num

/-- For `pitchforkHeight` at `r = 0`, `bhGamma (0, 1) = 1` vs `0` in `cskmOpenBarcodes (0 - 1)`. -/
theorem counterexample_eq11_pitchfork :
    (0 : ℝ) < 1 ∧ bhGamma pitchforkHeight k 0 (0, 1) = 1 ∧
      (cskmOpenBarcodes pitchforkHeight k (0 - 1)).count (0, 1) = 0 ∧
      bhGamma pitchforkHeight k 0 (0, 1) ≠
        (cskmOpenBarcodes pitchforkHeight k (0 - 1)).count (0, 1) := by
  refine ⟨zero_lt_one, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt pitchforkHeight k 0 zero_lt_one,
      cskmClosedOpenBarcodes_pitchforkHeight, ite_eq_left rfl, Multiset.count_singleton_self]
  · rw [cskmOpenBarcodes_pitchforkHeight, Multiset.count_zero]

/-- On `SphereSpace 2` at `r = 2`, `bhGamma (-1, 1) = 0` vs `1` in `cskmOpenBarcodes (2 - 1)`. -/
theorem counterexample_eq11_sphereTwo :
    (-1 : ℝ) < 1 ∧ bhGamma (sphereHeight 2) k 2 (-1, 1) = 0 ∧
      (cskmOpenBarcodes (sphereHeight 2) k (2 - 1)).count (-1, 1) = 1 ∧
      bhGamma (sphereHeight 2) k 2 (-1, 1) ≠
        (cskmOpenBarcodes (sphereHeight 2) k (2 - 1)).count (-1, 1) := by
  refine ⟨by norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt (sphereHeight 2) k 2 (by norm_num),
      cskmClosedOpenBarcodes_sphereHeight_two, Multiset.count_zero]
  · rw [show (2 : ℤ) - 1 = 1 by ring, cskmOpenBarcodes_sphereHeight_two, ite_eq_left rfl,
      Multiset.count_singleton_self]

/-- For `splitHeight` at `r = 0`, `bhGamma (0, -1) = 1` vs `0` in `cskmOpenBarcodes (0 - 1)`. -/
theorem counterexample_eq13_split :
    (-1 : ℝ) < 0 ∧ bhGamma splitHeight k 0 (0, -1) = 1 ∧
      (cskmOpenBarcodes splitHeight k (0 - 1)).count (-1, 0) = 0 ∧
      bhGamma splitHeight k 0 (0, -1) ≠
        (cskmOpenBarcodes splitHeight k (0 - 1)).count (-1, 0) := by
  refine ⟨by norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt splitHeight k 0 (by norm_num),
      cskmOpenClosedBarcodes_splitHeight, ite_eq_left rfl, Multiset.count_singleton_self]
  · rw [cskmOpenBarcodes_splitHeight, Multiset.count_zero]

/-- On `SphereSpace 2` at `r = 2`, `bhGamma (1, -1) = 0` vs `1` in `cskmOpenBarcodes (2 - 1)`. -/
theorem counterexample_eq13_sphereTwo :
    (-1 : ℝ) < 1 ∧ bhGamma (sphereHeight 2) k 2 (1, -1) = 0 ∧
      (cskmOpenBarcodes (sphereHeight 2) k (2 - 1)).count (-1, 1) = 1 ∧
      bhGamma (sphereHeight 2) k 2 (1, -1) ≠
        (cskmOpenBarcodes (sphereHeight 2) k (2 - 1)).count (-1, 1) := by
  refine ⟨by norm_num, eq_and_ne ?_ ?_ (by decide)⟩
  · rw [bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt (sphereHeight 2) k 2 (by norm_num),
      cskmOpenClosedBarcodes_sphereHeight_two, Multiset.count_zero]
  · rw [show (2 : ℤ) - 1 = 1 by ring, cskmOpenBarcodes_sphereHeight_two, ite_eq_left rfl,
      Multiset.count_singleton_self]

end Counterexamples

/-! ### 2. Disjoint-union additivity under `Sum.elim` -/

section SumEquiv

private lemma zSingularLinearMap_congr {k : Type u} [Ring k] {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] {g₁ g₂ : C(A, B)} (h : ∀ a, g₁ a = g₂ a) (r : ℤ) :
    zSingularLinearMap k g₁ r = zSingularLinearMap k g₂ r :=
  congrArg (fun g ↦ zSingularLinearMap k g r) (ContinuousMap.ext h)

private lemma moduleFinite_prod {k : Type u} [Ring k] {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [Module.Finite k M] [Module.Finite k N] : Module.Finite k (M × N) := by
  refine Module.finite_def.mpr ?_
  have htop : (⊤ : Submodule k (M × N)) =
      LinearMap.range (LinearMap.inl k M N) ⊔ LinearMap.range (LinearMap.inr k M N) := by
    rw [← LinearMap.range_coprod]
    exact (LinearMap.range_eq_top.mpr fun ⟨m, n⟩ ↦ ⟨(m, n), by simp⟩).symm
  rw [htop]
  exact (Module.Finite.iff_fg.mp (Module.Finite.range (LinearMap.inl k M N))).sup
    (Module.Finite.iff_fg.mp (Module.Finite.range (LinearMap.inr k M N)))

private def inlRange (A B : Type u) : Set (A ⊕ B) :=
  {w | Sum.elim (fun _ ↦ True) (fun _ ↦ False) w}

private def inrRange (A B : Type u) : Set (A ⊕ B) :=
  {w | Sum.elim (fun _ ↦ False) (fun _ ↦ True) w}

private def inlHomeomorph (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] :
    A ≃ₜ ↥(inlRange A B) where
  toFun a := ⟨Sum.inl a, trivial⟩
  invFun := fun ⟨w, hw⟩ ↦ match w, hw with | Sum.inl a, _ => a | Sum.inr _, h => False.elim h
  left_inv _ := rfl
  right_inv := by rintro ⟨a | b, h⟩ <;> [rfl; exact False.elim h]
  continuous_toFun := continuous_inl.subtype_mk fun _ ↦ trivial
  continuous_invFun := by
    rw [continuous_def]; intro s hs
    convert (isOpen_sum_iff.mpr ⟨hs, isOpen_empty⟩ :
      IsOpen {w : A ⊕ B | Sum.elim (· ∈ s) (fun _ ↦ False) w}).preimage continuous_subtype_val
      using 1; ext ⟨a | b, h⟩ <;> [rfl; exact False.elim h]

private def inrHomeomorph (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] :
    B ≃ₜ ↥(inrRange A B) where
  toFun b := ⟨Sum.inr b, trivial⟩
  invFun := fun ⟨w, hw⟩ ↦ match w, hw with | Sum.inr b, _ => b | Sum.inl _, h => False.elim h
  left_inv _ := rfl
  right_inv := by rintro ⟨a | b, h⟩ <;> [exact False.elim h; rfl]
  continuous_toFun := continuous_inr.subtype_mk fun _ ↦ trivial
  continuous_invFun := by
    rw [continuous_def]; intro s hs
    convert (isOpen_sum_iff.mpr ⟨isOpen_empty, hs⟩ :
      IsOpen {w : A ⊕ B | Sum.elim (fun _ ↦ False) (· ∈ s) w}).preimage continuous_subtype_val
      using 1; ext ⟨a | b, h⟩ <;> [exact False.elim h; rfl]

private def sumUnivEquiv (k : Type u) [Ring k] (A B : Type u)
    [TopologicalSpace A] [TopologicalSpace B] (r : ℤ) :
    (↥(zSingularHomology k A r) × ↥(zSingularHomology k B r)) ≃ₗ[k]
      ↥(zSingularHomology k (A ⊕ B) r) :=
  have hdisj : Disjoint (inlRange A B) (inrRange A B) :=
    Set.disjoint_iff.mpr fun w ⟨h1, h2⟩ ↦ by cases w <;> [exact h2; exact h1]
  have huniv : inlRange A B ∪ inrRange A B = Set.univ :=
    Set.ext fun w ↦ by cases w <;> simp [inlRange, inrRange]
  ((zSingularLinearEquivOfHomeomorph k (inlHomeomorph A B) r).prodCongr
      (zSingularLinearEquivOfHomeomorph k (inrHomeomorph A B) r)).trans
    ((zSingularDisjointUnionLinearEquiv k
      (U := inlRange A B) (V := inrRange A B) (W := Set.univ)
      (isOpen_sum_iff.mpr ⟨isOpen_univ, isOpen_empty⟩)
      (isOpen_sum_iff.mpr ⟨isOpen_empty, isOpen_univ⟩) hdisj huniv r).trans
      (zSingularLinearEquivOfHomeomorph k (Homeomorph.Set.univ (A ⊕ B)) r))

private lemma zSingularLinearMap_add_congr {k : Type u} [Ring k] {A B C : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f₁ f₂ : C(A, C)} {g₁ g₂ : C(B, C)} (r : ℤ)
    (u : zSingularHomology k A r) (v : zSingularHomology k B r)
    (hf : ∀ a, f₁ a = f₂ a) (hg : ∀ b, g₁ b = g₂ b) :
    zSingularLinearMap k f₁ r u + zSingularLinearMap k g₁ r v =
      zSingularLinearMap k f₂ r u + zSingularLinearMap k g₂ r v := by
  rw [zSingularLinearMap_congr hf r, zSingularLinearMap_congr hg r]

private lemma sumUnivEquiv_toLinearMap (k : Type u) [Ring k] (A B : Type u)
    [TopologicalSpace A] [TopologicalSpace B] (r : ℤ) :
    (sumUnivEquiv k A B r).toLinearMap =
      (zSingularLinearMap k ⟨Sum.inl, continuous_inl⟩ r).coprod
        (zSingularLinearMap k ⟨Sum.inr, continuous_inr⟩ r) := by
  refine LinearMap.ext fun ⟨u, v⟩ ↦ ?_; dsimp [sumUnivEquiv]
  rw [zSingularDisjointUnionLinearEquiv_apply, map_add]
  simp only [zSingularInclusion_def, zSingularLinearEquivOfHomeomorph_apply,
    ← zSingularLinearMap_comp_apply]
  apply zSingularLinearMap_add_congr <;> intro _ <;> rfl

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def sumPreimageHomeomorph (f : X → ℝ) (g : Y → ℝ) (T : Set ℝ) :
    (↥(f ⁻¹' T) ⊕ ↥(g ⁻¹' T)) ≃ₜ ↥(Sum.elim f g ⁻¹' T) where
  toFun := Sum.elim (fun x ↦ ⟨Sum.inl x.1, x.2⟩) (fun y ↦ ⟨Sum.inr y.1, y.2⟩)
  invFun := fun ⟨w, hw⟩ ↦ match w, hw with
    | Sum.inl x, hx => Sum.inl ⟨x, hx⟩ | Sum.inr y, hy => Sum.inr ⟨y, hy⟩
  left_inv := by rintro (x | y) <;> rfl
  right_inv := by rintro ⟨x | y, _⟩ <;> rfl
  continuous_toFun := continuous_sum_dom.mpr
    ⟨(continuous_inl.comp continuous_subtype_val).subtype_mk fun x ↦ x.2,
     (continuous_inr.comp continuous_subtype_val).subtype_mk fun y ↦ y.2⟩
  continuous_invFun := by
    rw [continuous_def]; intro s hs; obtain ⟨hsL, hsR⟩ := isOpen_sum_iff.mp hs
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hsL
    obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hsR
    convert (isOpen_sum_iff.mpr ⟨hU, hV⟩ :
      IsOpen {w : X ⊕ Y | Sum.elim (· ∈ U) (· ∈ V) w}).preimage continuous_subtype_val using 1
    ext ⟨x | y, h⟩ <;> [exact (Set.ext_iff.mp hUeq ⟨x, h⟩).symm;
      exact (Set.ext_iff.mp hVeq ⟨y, h⟩).symm]

private def sumPreimageEquiv (k : Type u) [Ring k] (f : X → ℝ) (g : Y → ℝ) (T : Set ℝ) (r : ℤ) :
    (↥(zSingularHomology k ↥(f ⁻¹' T) r) × ↥(zSingularHomology k ↥(g ⁻¹' T) r)) ≃ₗ[k]
      ↥(zSingularHomology k ↥(Sum.elim f g ⁻¹' T) r) :=
  (sumUnivEquiv k ↥(f ⁻¹' T) ↥(g ⁻¹' T) r).trans
    (zSingularLinearEquivOfHomeomorph k (sumPreimageHomeomorph f g T) r)

private lemma sumPreimageEquiv_naturality (k : Type u) [Ring k] (f : X → ℝ) (g : Y → ℝ)
    {T₁ T₂ : Set ℝ} (hT : T₁ ⊆ T₂) (r : ℤ) :
    (zSingularInclusion k (Set.preimage_mono (f := Sum.elim f g) hT) r).comp
        (sumPreimageEquiv k f g T₁ r).toLinearMap =
      (sumPreimageEquiv k f g T₂ r).toLinearMap.comp
        ((zSingularInclusion k (Set.preimage_mono (f := f) hT) r).prodMap
          (zSingularInclusion k (Set.preimage_mono (f := g) hT) r)) := by
  let hXY := Set.preimage_mono (f := Sum.elim f g) hT
  let hX := Set.preimage_mono (f := f) hT; let hY := Set.preimage_mono (f := g) hT
  refine LinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sumPreimageEquiv,
    LinearEquiv.trans_apply, LinearMap.prodMap_apply]
  change zSingularInclusion k hXY r
      (zSingularLinearEquivOfHomeomorph k (sumPreimageHomeomorph f g T₁) r
        ((sumUnivEquiv k ↥(f ⁻¹' T₁) ↥(g ⁻¹' T₁) r).toLinearMap (u, v))) =
    zSingularLinearEquivOfHomeomorph k (sumPreimageHomeomorph f g T₂) r
      ((sumUnivEquiv k ↥(f ⁻¹' T₂) ↥(g ⁻¹' T₂) r).toLinearMap
        (zSingularInclusion k hX r u, zSingularInclusion k hY r v))
  rw [sumUnivEquiv_toLinearMap, sumUnivEquiv_toLinearMap, LinearMap.coprod_apply,
    LinearMap.coprod_apply]
  simp only [map_add, zSingularInclusion_def, zSingularLinearEquivOfHomeomorph_apply,
    ← zSingularLinearMap_comp_apply]
  apply zSingularLinearMap_add_congr <;> intro _ <;> rfl

private lemma sumPreimageEquiv_subtype (k : Type u) [Ring k] (f : X → ℝ) (g : Y → ℝ)
    (T : Set ℝ) (r : ℤ) :
    (zSingularSubtype k (Sum.elim f g ⁻¹' T) r).comp
        (sumPreimageEquiv k f g T r).toLinearMap =
      (sumUnivEquiv k X Y r).toLinearMap.comp
        ((zSingularSubtype k (f ⁻¹' T) r).prodMap (zSingularSubtype k (g ⁻¹' T) r)) := by
  refine LinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sumPreimageEquiv,
    LinearEquiv.trans_apply, LinearMap.prodMap_apply]
  change zSingularSubtype k _ r (zSingularLinearEquivOfHomeomorph k _ r
      ((sumUnivEquiv k ↥(f ⁻¹' T) ↥(g ⁻¹' T) r).toLinearMap (u, v))) =
    (sumUnivEquiv k X Y r).toLinearMap (_, _)
  rw [sumUnivEquiv_toLinearMap, sumUnivEquiv_toLinearMap, LinearMap.coprod_apply,
    LinearMap.coprod_apply]
  simp only [map_add, zSingularSubtype_def, zSingularLinearEquivOfHomeomorph_apply,
    ← zSingularLinearMap_comp_apply]
  apply zSingularLinearMap_add_congr <;> intro _ <;> rfl

private lemma pyramidBand_eq_preimage {Z : Type*} (h : Z → ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (i j : Fin (m + 2)) : pyramidBand h s i j = h ⁻¹' pyramidBand id s i j := by
  have hL : pyramidLowerSet h s i = h ⁻¹' pyramidLowerSet id s i := by
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  have hU : pyramidUpperSet h s j = h ⁻¹' pyramidUpperSet id s j := by
    refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp
  rw [pyramidBand_def, pyramidBand_def, hL, hU, Set.preimage_inter]

private lemma bijective_inclusion_congr {k : Type u} [Ring k] {Z : Type u} [TopologicalSpace Z]
    {A A' B B' : Set Z} (hA : A = A') (hB : B = B') (h : A ⊆ B) (h' : A' ⊆ B') (r : ℤ)
    (hbij : Function.Bijective (zSingularInclusion k h' r)) :
    Function.Bijective (zSingularInclusion k h r) := by subst hA hB; exact hbij

private lemma bijective_preimage_sum {k : Type u} [Ring k] {f : X → ℝ} {g : Y → ℝ}
    {T₁ T₂ : Set ℝ} (hT : T₁ ⊆ T₂) (r : ℤ)
    (hf : Function.Bijective (zSingularInclusion k (Set.preimage_mono (f := f) hT) r))
    (hg : Function.Bijective (zSingularInclusion k (Set.preimage_mono (f := g) hT) r)) :
    Function.Bijective (zSingularInclusion k (Set.preimage_mono (f := Sum.elim f g) hT) r) := by
  have hc : Function.Bijective
      ((zSingularInclusion k (Set.preimage_mono (f := Sum.elim f g) hT) r).comp
        (sumPreimageEquiv k f g T₁ r).toLinearMap) := by
    rw [sumPreimageEquiv_naturality k f g hT r]
    exact (sumPreimageEquiv k f g T₂ r).bijective.comp (hf.prodMap hg)
  exact (Function.Bijective.of_comp_iff _ (sumPreimageEquiv k f g T₁ r).bijective).mp hc

/-- Disjoint unions preserve shared critical grids: if `s` is a critical grid for both `f : X → ℝ`
and `g : Y → ℝ`, then `s` is a critical grid for `Sum.elim f g : X ⊕ Y → ℝ`. -/
theorem IsCriticalGrid.sum {k : Type u} [Ring k] {f : X → ℝ} {g : Y → ℝ} {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hf : IsCriticalGrid k f s) (hg : IsCriticalGrid k g s) :
    IsCriticalGrid k (Sum.elim f g) s where
  strictMono := hf.strictMono
  lower_bound := by rintro (x | y) <;> [exact hf.lower_bound x; exact hg.lower_bound y]
  upper_bound := by rintro (x | y) <;> [exact hf.upper_bound x; exact hg.upper_bound y]
  moduleFinite_band i j hij r := by
    let T := pyramidBand id s i j
    have := hf.moduleFinite_band i j hij r; have := hg.moduleFinite_band i j hij r
    have : Module.Finite k ↥(zSingularHomology k ↥(f ⁻¹' T) r) := Module.Finite.equiv
      (zSingularLinearEquivOfHomeomorph k
        (Homeomorph.setCongr (pyramidBand_eq_preimage f s i j)) r)
    have : Module.Finite k ↥(zSingularHomology k ↥(g ⁻¹' T) r) := Module.Finite.equiv
      (zSingularLinearEquivOfHomeomorph k
        (Homeomorph.setCongr (pyramidBand_eq_preimage g s i j)) r)
    have := moduleFinite_prod (k := k)
      (M := ↥(zSingularHomology k ↥(f ⁻¹' T) r)) (N := ↥(zSingularHomology k ↥(g ⁻¹' T) r))
    exact Module.Finite.equiv ((sumPreimageEquiv k f g T r).trans
      (zSingularLinearEquivOfHomeomorph k
        (Homeomorph.setCongr (pyramidBand_eq_preimage (Sum.elim f g) s i j)) r).symm)
  bijective_sublevel j {a} ha r :=
    bijective_inclusion_congr rfl (pyramidBand_zero_castSucc (Sum.elim f g) s j.succ) _ _ r
      (bijective_preimage_sum (Set.Iic_subset_Iio.mpr ha.2) r
        (bijective_inclusion_congr rfl (pyramidBand_zero_castSucc f s j.succ).symm _ _ r
          (hf.bijective_sublevel j ha r))
        (bijective_inclusion_congr rfl (pyramidBand_zero_castSucc g s j.succ).symm _ _ r
          (hg.bijective_sublevel j ha r)))
  bijective_superlevel i {b} hb r :=
    bijective_inclusion_congr rfl (pyramidBand_succ_last (Sum.elim f g) s i.castSucc) _ _ r
      (bijective_preimage_sum (Set.Ici_subset_Ioi.mpr hb.1) r
        (bijective_inclusion_congr rfl (pyramidBand_succ_last f s i.castSucc).symm _ _ r
          (hf.bijective_superlevel i hb r))
        (bijective_inclusion_congr rfl (pyramidBand_succ_last g s i.castSucc).symm _ _ r
          (hg.bijective_superlevel i hb r)))

private lemma range_subtype_sum (k : Type u) [Ring k] (f : X → ℝ) (g : Y → ℝ)
    (T : Set ℝ) (r : ℤ) :
    LinearMap.range (zSingularSubtype k (Sum.elim f g ⁻¹' T) r) =
      ((LinearMap.range (zSingularSubtype k (f ⁻¹' T) r)).prod
        (LinearMap.range (zSingularSubtype k (g ⁻¹' T) r))).map
        (sumUnivEquiv k X Y r).toLinearMap := by
  let eT := sumPreimageEquiv k f g T r; let eU := sumUnivEquiv k X Y r
  have hsub := sumPreimageEquiv_subtype k f g T r; ext z
  simp only [LinearMap.mem_range, Submodule.mem_map, Submodule.mem_prod,
    LinearEquiv.coe_toLinearMap]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨(zSingularSubtype k (f ⁻¹' T) r (eT.symm w).1,
      zSingularSubtype k (g ⁻¹' T) r (eT.symm w).2), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩, ?_⟩
  · simpa [eT, eU, hw] using (LinearMap.congr_fun hsub (eT.symm w)).symm
  · rintro ⟨⟨a, b⟩, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, rfl⟩
    exact ⟨eT (u, v), LinearMap.congr_fun hsub (u, v)⟩

private lemma finrank_ker_inclusion_sum (f : X → ℝ) (g : Y → ℝ) (k : Type u) [Field k]
    {T₁ T₂ : Set ℝ} (hT : T₁ ⊆ T₂) (r : ℤ)
    (hfin_f : Module.Finite k ↥(zSingularHomology k ↥(f ⁻¹' T₁) r))
    (hfin_g : Module.Finite k ↥(zSingularHomology k ↥(g ⁻¹' T₁) r)) :
    Module.finrank k ↥(LinearMap.ker
        (zSingularInclusion k (Set.preimage_mono (f := Sum.elim f g) hT) r)) =
      Module.finrank k ↥(LinearMap.ker (zSingularInclusion k (Set.preimage_mono (f := f) hT) r)) +
        Module.finrank k
          ↥(LinearMap.ker (zSingularInclusion k (Set.preimage_mono (f := g) hT) r)) := by
  have := hfin_f; have := hfin_g
  let e₁ := sumPreimageEquiv k f g T₁ r; let e₂ := sumPreimageEquiv k f g T₂ r
  let lf := zSingularInclusion k (Set.preimage_mono (f := f) hT) r
  let lg := zSingularInclusion k (Set.preimage_mono (f := g) hT) r
  let lfg := zSingularInclusion k (Set.preimage_mono (f := Sum.elim f g) hT) r
  have hnat := sumPreimageEquiv_naturality k f g hT r
  have hker : LinearMap.ker lfg =
      ((LinearMap.ker lf).prod (LinearMap.ker lg)).map e₁.toLinearMap := by
    ext z; simp only [LinearMap.mem_ker, Submodule.mem_map, Submodule.mem_prod,
      LinearEquiv.coe_toLinearMap]
    refine ⟨fun hz ↦ ⟨e₁.symm z, ?_, e₁.apply_symm_apply z⟩, ?_⟩
    · have h0 : (lfg.comp e₁.toLinearMap) (e₁.symm z) = 0 := by
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e₁.apply_symm_apply, hz]
      rw [hnat, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h0
      exact Prod.mk.inj (e₂.injective (h0.trans (map_zero _).symm))
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have h0 : lfg (e₁ (u, v)) = e₂ (lf u, lg v) := LinearMap.congr_fun hnat (u, v)
      rw [h0, hu, hv, Prod.mk_zero_zero, map_zero]
  rw [(LinearEquiv.ofEq _ _ hker).finrank_eq, (e₁.submoduleMap _).symm.finrank_eq,
    (Submodule.prodEquiv (LinearMap.ker lf) (LinearMap.ker lg)).finrank_eq, Module.finrank_prod]

end SumEquiv

section TameSumAdditivity

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (f : X → ℝ) (g : Y → ℝ) (k : Type u) [Field k]
  [IsHomologicallyTame k f] [IsHomologicallyTame k g]

/-- Additivity of the intersection dimension `bhFDim` under `Sum.elim`. -/
theorem bhFDim_sum (r : ℤ) (a b : ℝ) :
    bhFDim (Sum.elim f g) k r a b = bhFDim f k r a b + bhFDim g k r a b := by
  let e := sumUnivEquiv k X Y r
  have hF : bhFSubmodule (Sum.elim f g) k r a b =
      ((bhFSubmodule f k r a b).prod (bhFSubmodule g k r a b)).map e.toLinearMap := by
    rw [bhFSubmodule_def, bhSublevelImage_def, bhSuperlevelImage_def, sublevelSet_def,
      superlevelSet_def, range_subtype_sum k f g (Set.Iic a) r,
      range_subtype_sum k f g (Set.Ici b) r]; ext z
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_prod,
      LinearEquiv.coe_toLinearMap]
    refine ⟨?_, fun ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hz⟩ ↦
      ⟨⟨(u, v), ⟨hu1, hv1⟩, hz⟩, ⟨(u, v), ⟨hu2, hv2⟩, hz⟩⟩⟩
    rintro ⟨⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩, ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, heq⟩⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.injective heq)
    exact ⟨(u₂, v₂), ⟨⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩⟩, rfl⟩
  rw [bhFDim_def, bhFDim_def, bhFDim_def, (LinearEquiv.ofEq _ _ hF).finrank_eq,
    (e.submoduleMap _).symm.finrank_eq,
    (Submodule.prodEquiv (bhFSubmodule f k r a b) (bhFSubmodule g k r a b)).finrank_eq,
    Module.finrank_prod]

/-- Additivity of the transition-kernel dimension `bhTDim` under `Sum.elim`. -/
theorem bhTDim_sum (r : ℤ) (a b : ℝ) :
    bhTDim (Sum.elim f g) k r a b = bhTDim f k r a b + bhTDim g k r a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [bhTDim_of_lt _ k r hab, bhTDim_of_lt _ k r hab, bhTDim_of_lt _ k r hab,
      bhSublevelKer_of_le _ k r hab.le, bhSublevelKer_of_le _ k r hab.le,
      bhSublevelKer_of_le _ k r hab.le, sublevelHomologyMap_def, sublevelHomologyMap_def,
      sublevelHomologyMap_def]
    exact finrank_ker_inclusion_sum f g k (Set.Iic_subset_Iic.mpr hab.le) r
      (instModuleFiniteSublevelOfTame k (f := f) a r)
      (instModuleFiniteSublevelOfTame k (f := g) a r)
  · simp
  · rw [bhTDim_of_gt _ k r hba, bhTDim_of_gt _ k r hba, bhTDim_of_gt _ k r hba,
      bhSuperlevelKer_of_ge _ k r hba.le, bhSuperlevelKer_of_ge _ k r hba.le,
      bhSuperlevelKer_of_ge _ k r hba.le, superlevelHomologyMap_def, superlevelHomologyMap_def,
      superlevelHomologyMap_def]
    exact finrank_ker_inclusion_sum f g k (Set.Ici_subset_Ici.mpr hba.le) r
      (instModuleFiniteSuperlevelOfTame k (f := f) a r)
      (instModuleFiniteSuperlevelOfTame k (f := g) a r)

variable [IsHomologicallyTame k (Sum.elim f g)]

/-- Additivity of the first pointwise multiplicity `bhDelta` under `Sum.elim`. -/
theorem bhDelta_sum (r : ℤ) (p : ℝ × ℝ) :
    bhDelta (Sum.elim f g) k r p = bhDelta f k r p + bhDelta g k r p := by
  rcases p with ⟨a, b⟩
  obtain ⟨ε, hfg, hf, hg, hε : 0 < ε⟩ :=
    ((eventually_finrank_bhFBoxQuot_eq_bhDelta (Sum.elim f g) k r a b).and
      ((eventually_finrank_bhFBoxQuot_eq_bhDelta f k r a b).and
        ((eventually_finrank_bhFBoxQuot_eq_bhDelta g k r a b).and self_mem_nhdsWithin))).exists
  have h1 := cast_finrank_bhFBoxQuot (Sum.elim f g) k r (a := a - ε) (b := a) (c := b)
    (d := b + ε) (by linarith) (by linarith)
  have h2 := cast_finrank_bhFBoxQuot f k r (a := a - ε) (b := a) (c := b)
    (d := b + ε) (by linarith) (by linarith)
  have h3 := cast_finrank_bhFBoxQuot g k r (a := a - ε) (b := a) (c := b)
    (d := b + ε) (by linarith) (by linarith)
  rw [hfg, bhFDim_sum, bhFDim_sum, bhFDim_sum, bhFDim_sum] at h1
  rw [hf] at h2; rw [hg] at h3; push_cast at h1; omega

private lemma exists_common_ioo {ε₁ ε₂ ε₃ : ℝ} (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (h₃ : 0 < ε₃) :
    ∃ ε : ℝ, 0 < ε ∧ ε ∈ Set.Ioo 0 ε₁ ∧ ε ∈ Set.Ioo 0 ε₂ ∧ ε ∈ Set.Ioo 0 ε₃ := by
  have hm : 0 < min ε₁ (min ε₂ ε₃) := lt_min h₁ (lt_min h₂ h₃)
  exact ⟨min ε₁ (min ε₂ ε₃) / 2, half_pos hm, ⟨half_pos hm, (half_lt_self hm).trans_le
    (min_le_left _ _)⟩, ⟨half_pos hm, (half_lt_self hm).trans_le ((min_le_right _ _).trans
    (min_le_left _ _))⟩, ⟨half_pos hm, (half_lt_self hm).trans_le ((min_le_right _ _).trans
    (min_le_right _ _))⟩⟩

/-- Additivity of the off-diagonal pointwise multiplicity `bhGamma` under `Sum.elim`. -/
theorem bhGamma_sum (r : ℤ) (p : ℝ × ℝ) :
    bhGamma (Sum.elim f g) k r p = bhGamma f k r p + bhGamma g k r p := by
  rcases p with ⟨a, b⟩; rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ε₁, h₁, _, s₁⟩ := eventually_finrank_bhTUpperBoxQuot_eq_bhGamma (Sum.elim f g) k r hab
    obtain ⟨ε₂, h₂, _, s₂⟩ := eventually_finrank_bhTUpperBoxQuot_eq_bhGamma f k r hab
    obtain ⟨ε₃, h₃, _, s₃⟩ := eventually_finrank_bhTUpperBoxQuot_eq_bhGamma g k r hab
    obtain ⟨ε, hε, m₁, m₂, m₃⟩ := exists_common_ioo h₁ h₂ h₃
    have c1 := cast_finrank_bhTUpperBoxQuot (Sum.elim f g) k r
      (sub_le_self a hε.le) (by linarith [m₁.2] : a ≤ b - ε) (sub_le_self b hε.le)
    have c2 := cast_finrank_bhTUpperBoxQuot f k r
      (sub_le_self a hε.le) (by linarith [m₂.2] : a ≤ b - ε) (sub_le_self b hε.le)
    have c3 := cast_finrank_bhTUpperBoxQuot g k r
      (sub_le_self a hε.le) (by linarith [m₃.2] : a ≤ b - ε) (sub_le_self b hε.le)
    rw [s₁ m₁, bhTDim_sum, bhTDim_sum, bhTDim_sum, bhTDim_sum] at c1
    rw [s₂ m₂] at c2; rw [s₃ m₃] at c3; push_cast at c1; omega
  · simp
  · obtain ⟨ε₁, h₁, _, s₁⟩ := eventually_finrank_bhTLowerBoxQuot_eq_bhGamma (Sum.elim f g) k r hba
    obtain ⟨ε₂, h₂, _, s₂⟩ := eventually_finrank_bhTLowerBoxQuot_eq_bhGamma f k r hba
    obtain ⟨ε₃, h₃, _, s₃⟩ := eventually_finrank_bhTLowerBoxQuot_eq_bhGamma g k r hba
    obtain ⟨ε, hε, m₁, m₂, m₃⟩ := exists_common_ioo h₁ h₂ h₃
    have c1 := cast_finrank_bhTLowerBoxQuot (Sum.elim f g) k r (le_add_of_nonneg_right hε.le)
      (by linarith [m₁.2] : b + ε ≤ a) (le_add_of_nonneg_right hε.le)
    have c2 := cast_finrank_bhTLowerBoxQuot f k r (le_add_of_nonneg_right hε.le)
      (by linarith [m₂.2] : b + ε ≤ a) (le_add_of_nonneg_right hε.le)
    have c3 := cast_finrank_bhTLowerBoxQuot g k r (le_add_of_nonneg_right hε.le)
      (by linarith [m₃.2] : b + ε ≤ a) (le_add_of_nonneg_right hε.le)
    rw [s₁ m₁, bhTDim_sum, bhTDim_sum, bhTDim_sum, bhTDim_sum] at c1
    rw [s₂ m₂] at c2; rw [s₃ m₃] at c3; push_cast at c1; omega

private lemma multiset_eq_add_of_count {M₁ M₂ M₃ : Multiset (ℝ × ℝ)} {P : ℝ × ℝ → Prop}
    (hsupp : ∀ p, ¬ P p → p ∉ M₁ ∧ p ∉ M₂ ∧ p ∉ M₃)
    (hcnt : ∀ p, P p → M₁.count p = M₂.count p + M₃.count p) : M₁ = M₂ + M₃ := by
  refine Multiset.ext.mpr fun p ↦ ?_; rw [Multiset.count_add]
  by_cases hp : P p; · exact hcnt p hp
  · obtain ⟨h1, h2, h3⟩ := hsupp p hp
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2, Multiset.count_eq_zero.mpr h3]

/-- Additivity of closed CSKM barcodes `cskmClosedBarcodes` under `Sum.elim`. -/
theorem cskmClosedBarcodes_sum (r : ℤ) :
    cskmClosedBarcodes (Sum.elim f g) k r =
      cskmClosedBarcodes f k r + cskmClosedBarcodes g k r :=
  multiset_eq_add_of_count (P := fun p ↦ p.1 ≤ p.2)
    (fun _ hp ↦ ⟨fun h ↦ hp (fst_le_snd_of_mem_cskmClosedBarcodes h),
      fun h ↦ hp (fst_le_snd_of_mem_cskmClosedBarcodes h),
      fun h ↦ hp (fst_le_snd_of_mem_cskmClosedBarcodes h)⟩)
    (fun ⟨a, b⟩ hab ↦ by rw [← bhDelta_eq_count_cskmClosedBarcodes_of_le _ k r hab,
      ← bhDelta_eq_count_cskmClosedBarcodes_of_le _ k r hab,
      ← bhDelta_eq_count_cskmClosedBarcodes_of_le _ k r hab, bhDelta_sum])

/-- Additivity of open CSKM barcodes `cskmOpenBarcodes` under `Sum.elim`. -/
theorem cskmOpenBarcodes_sum (r : ℤ) :
    cskmOpenBarcodes (Sum.elim f g) k r = cskmOpenBarcodes f k r + cskmOpenBarcodes g k r :=
  multiset_eq_add_of_count (P := fun p ↦ p.1 < p.2)
    (fun _ hp ↦ ⟨fun h ↦ hp (fst_lt_snd_of_mem_cskmOpenBarcodes h),
      fun h ↦ hp (fst_lt_snd_of_mem_cskmOpenBarcodes h),
      fun h ↦ hp (fst_lt_snd_of_mem_cskmOpenBarcodes h)⟩)
    (fun ⟨a, b⟩ hab ↦ by
      have h1 := bhDelta_eq_count_cskmOpenBarcodes_of_gt (Sum.elim f g) k (r + 1) hab
      have h2 := bhDelta_eq_count_cskmOpenBarcodes_of_gt f k (r + 1) hab
      have h3 := bhDelta_eq_count_cskmOpenBarcodes_of_gt g k (r + 1) hab
      rw [add_sub_cancel_right] at h1 h2 h3; rw [← h1, ← h2, ← h3, bhDelta_sum])

/-- Additivity of closed-open CSKM barcodes `cskmClosedOpenBarcodes` under `Sum.elim`. -/
theorem cskmClosedOpenBarcodes_sum (r : ℤ) :
    cskmClosedOpenBarcodes (Sum.elim f g) k r =
      cskmClosedOpenBarcodes f k r + cskmClosedOpenBarcodes g k r :=
  multiset_eq_add_of_count (P := fun p ↦ p.1 < p.2)
    (fun _ hp ↦ ⟨fun h ↦ hp (fst_lt_snd_of_mem_cskmClosedOpenBarcodes h),
      fun h ↦ hp (fst_lt_snd_of_mem_cskmClosedOpenBarcodes h),
      fun h ↦ hp (fst_lt_snd_of_mem_cskmClosedOpenBarcodes h)⟩)
    (fun ⟨a, b⟩ hab ↦ by rw [← bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt _ k r hab,
      ← bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt _ k r hab,
      ← bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt _ k r hab, bhGamma_sum])

/-- Additivity of open-closed CSKM barcodes `cskmOpenClosedBarcodes` under `Sum.elim`. -/
theorem cskmOpenClosedBarcodes_sum (r : ℤ) :
    cskmOpenClosedBarcodes (Sum.elim f g) k r =
      cskmOpenClosedBarcodes f k r + cskmOpenClosedBarcodes g k r :=
  multiset_eq_add_of_count (P := fun p ↦ p.1 < p.2)
    (fun _ hp ↦ ⟨fun h ↦ hp (fst_lt_snd_of_mem_cskmOpenClosedBarcodes h),
      fun h ↦ hp (fst_lt_snd_of_mem_cskmOpenClosedBarcodes h),
      fun h ↦ hp (fst_lt_snd_of_mem_cskmOpenClosedBarcodes h)⟩)
    (fun ⟨a, b⟩ hab ↦ by rw [← bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt _ k r hab,
      ← bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt _ k r hab,
      ← bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt _ k r hab, bhGamma_sum])

end TameSumAdditivity

/-! ### 3. Combined compact 1-dimensional model and joint non-vacuity in degree `0` -/

section CombinedModel

/-- The compact 1-dimensional disjoint union `(PitchforkSpace ⊕ PitchforkSpace) ⊕ SphereSpace 1`. -/
abbrev CombinedModelSpace : Type := (PitchforkSpace ⊕ PitchforkSpace) ⊕ SphereSpace 1

/-- Height map combining `pitchforkHeight`, `splitHeight`, and `sphereHeight 1`. -/
def combinedHeight : CombinedModelSpace → ℝ :=
  Sum.elim (Sum.elim pitchforkHeight splitHeight) (sphereHeight 1)

/-- Unfolding identity for `combinedHeight`. -/
theorem combinedHeight_def :
    combinedHeight = Sum.elim (Sum.elim pitchforkHeight splitHeight) (sphereHeight 1) := by rfl

/-- `CombinedModelSpace` is a compact topological space. -/
theorem compactSpace_combinedModelSpace : CompactSpace CombinedModelSpace := by
  have hcP : IsCompact pitchforkSet := by
    have hEq : pitchforkSet = (fun t : ℝ ↦ ((0 : ℝ), t)) '' Set.Icc (-1) 1 ∪
        (fun t : ℝ ↦ (1 - t, t)) '' Set.Icc 0 1 := by
      ext ⟨x, y⟩; simp only [pitchforkSet_def, Set.mem_union, Set.mem_image, Prod.mk.injEq]
      exact ⟨fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inl ⟨y, hy, hx.symm, rfl⟩)
          (fun ⟨hy, hxy⟩ ↦ Or.inr ⟨y, hy, by linarith, rfl⟩),
        fun h ↦ h.elim (fun ⟨t, ht, hx, hy⟩ ↦ Or.inl ⟨hx.symm, hy ▸ ht⟩)
          (fun ⟨t, ht, hx, hy⟩ ↦ Or.inr ⟨hy ▸ ht, by linarith⟩)⟩
    rw [hEq]; exact (isCompact_Icc.image (continuous_const.prodMk continuous_id)).union
      (isCompact_Icc.image ((continuous_const.sub continuous_id).prodMk continuous_id))
  have : CompactSpace PitchforkSpace := isCompact_iff_compactSpace.mp hcP; infer_instance

private instance instIsHomologicallyTamePitchforkSplit (k : Type) [Field k] :
    IsHomologicallyTame k (Sum.elim pitchforkHeight splitHeight) where
  continuous_map := continuous_pitchforkHeight.sumElim continuous_splitHeight
  exists_criticalGrid :=
    ⟨2, ![-1, 0, 1], (isCriticalGrid_pitchforkHeight k).sum (isCriticalGrid_splitHeight k)⟩

/-- `![-1, 0, 1]` is a critical grid for `combinedHeight` over any field `k`. -/
theorem isCriticalGrid_combinedHeight (k : Type) [Field k] :
    IsCriticalGrid k combinedHeight ![-1, 0, 1] :=
  ((isCriticalGrid_pitchforkHeight k).sum (isCriticalGrid_splitHeight k)).sum
    (isCriticalGrid_sphereHeight_one_triple k)

/-- `combinedHeight` is homologically tame over any field `k`. -/
instance instIsHomologicallyTameCombined (k : Type) [Field k] :
    IsHomologicallyTame k combinedHeight where
  continuous_map :=
    (continuous_pitchforkHeight.sumElim continuous_splitHeight).sumElim (continuous_sphereHeight 1)
  exists_criticalGrid := ⟨2, ![-1, 0, 1], isCriticalGrid_combinedHeight k⟩

private instance instTameCombinedSum (k : Type) [Field k] :
    IsHomologicallyTame k (Sum.elim (Sum.elim pitchforkHeight splitHeight) (sphereHeight 1)) :=
  instIsHomologicallyTameCombined k

/-- Closed CSKM barcodes of `combinedHeight`: three copies of `(-1, 1)` at `r = 0` and `0` else. -/
theorem cskmClosedBarcodes_combinedHeight (k : Type) [Field k] (r : ℤ) :
    cskmClosedBarcodes combinedHeight k r =
      if r = 0 then {(-1, 1)} + {(-1, 1)} + {(-1, 1)} else 0 := by
  change cskmClosedBarcodes (Sum.elim (Sum.elim pitchforkHeight splitHeight) (sphereHeight 1))
    k r = _
  rw [cskmClosedBarcodes_sum, cskmClosedBarcodes_sum, cskmClosedBarcodes_pitchforkHeight,
    cskmClosedBarcodes_splitHeight, cskmClosedBarcodes_sphereHeight_one]; split_ifs <;> simp

/-- Open CSKM barcodes of `combinedHeight`: `{(-1, 1)}` at `r = 0` and `0` otherwise. -/
theorem cskmOpenBarcodes_combinedHeight (k : Type) [Field k] (r : ℤ) :
    cskmOpenBarcodes combinedHeight k r = if r = 0 then {(-1, 1)} else 0 := by
  change cskmOpenBarcodes (Sum.elim (Sum.elim pitchforkHeight splitHeight) (sphereHeight 1)) k r = _
  rw [cskmOpenBarcodes_sum, cskmOpenBarcodes_sum, cskmOpenBarcodes_pitchforkHeight,
    cskmOpenBarcodes_splitHeight, cskmOpenBarcodes_sphereHeight_one]; split_ifs <;> simp

/-- Closed-open CSKM barcodes of `combinedHeight`: `{(0, 1)}` at `r = 0` and `0` otherwise. -/
theorem cskmClosedOpenBarcodes_combinedHeight (k : Type) [Field k] (r : ℤ) :
    cskmClosedOpenBarcodes combinedHeight k r = if r = 0 then {(0, 1)} else 0 := by
  change cskmClosedOpenBarcodes (Sum.elim (Sum.elim pitchforkHeight splitHeight) (sphereHeight 1))
    k r = _
  rw [cskmClosedOpenBarcodes_sum, cskmClosedOpenBarcodes_sum,
    cskmClosedOpenBarcodes_pitchforkHeight, cskmClosedOpenBarcodes_splitHeight,
    cskmClosedOpenBarcodes_sphereHeight_one]; split_ifs <;> simp

/-- Open-closed CSKM barcodes of `combinedHeight`: `{(-1, 0)}` at `r = 0` and `0` otherwise. -/
theorem cskmOpenClosedBarcodes_combinedHeight (k : Type) [Field k] (r : ℤ) :
    cskmOpenClosedBarcodes combinedHeight k r = if r = 0 then {(-1, 0)} else 0 := by
  change cskmOpenClosedBarcodes (Sum.elim (Sum.elim pitchforkHeight splitHeight) (sphereHeight 1))
    k r = _
  rw [cskmOpenClosedBarcodes_sum, cskmOpenClosedBarcodes_sum,
    cskmOpenClosedBarcodes_pitchforkHeight, cskmOpenClosedBarcodes_splitHeight,
    cskmOpenClosedBarcodes_sphereHeight_one]; split_ifs <;> simp

/-- Joint intended-domain non-vacuity on `CombinedModelSpace`: over any field `k`, all four
degree-`0` CSKM barcode families, persistence diagrams on `upperHalfPlane`, Burghelea–Haller box
quotients on strict planar boxes, and the unbounded outer `EReal` box measure are positive. -/
theorem nonvacuous_combinedHeight_zero (k : Type) [Field k] :
    CompactSpace CombinedModelSpace ∧
      cskmClosedBarcodes combinedHeight k 0 ≠ 0 ∧ cskmOpenBarcodes combinedHeight k 0 ≠ 0 ∧
      cskmClosedOpenBarcodes combinedHeight k 0 ≠ 0 ∧
      cskmOpenClosedBarcodes combinedHeight k 0 ≠ 0 ∧
      cskmDgmClosed combinedHeight k 0 (-1, 1) = 3 ∧ cskmDgmOpen combinedHeight k 0 (-1, 1) = 1 ∧
      cskmDgmClosedOpen combinedHeight k 0 (0, 1) = 1 ∧
      cskmDgmOpenClosed combinedHeight k 0 (-1, 0) = 1 ∧
      Module.finrank k (bhFBoxQuot combinedHeight k 0 (-2) (-1 / 2) (1 / 2) 2) = 3 ∧
      Module.finrank k (bhTUpperBoxQuot combinedHeight k 0
        (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 2)) = 1 ∧
      Module.finrank k (bhTLowerBoxQuot combinedHeight k 0
        (by norm_num : (-2 : ℝ) ≤ -1 / 2) (by norm_num : (-1 / 2 : ℝ) ≤ -1 / 4)
        (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 2)) = 1 ∧
      Module.finrank k (bhFBoxQuot combinedHeight k 1 (1 / 2) 2 (-2) (-1 / 2)) = 1 ∧
      cskmMuClosedEReal combinedHeight k 0 ⊥ (-1) 1 ⊤ = 3 := by
  have hdC : cskmDgmClosed combinedHeight k 0 (-1, 1) = 3 := by
    rw [cskmDgmClosed_def, cskmClosedBarcodes_combinedHeight, ite_eq_left rfl, Multiset.count_add,
      Multiset.count_add, Multiset.count_singleton_self]
  have hdO : cskmDgmOpen combinedHeight k 0 (-1, 1) = 1 := by
    rw [cskmDgmOpen_def, cskmOpenBarcodes_combinedHeight, ite_eq_left rfl,
      Multiset.count_singleton_self]
  have hdCO : cskmDgmClosedOpen combinedHeight k 0 (0, 1) = 1 := by
    rw [cskmDgmClosedOpen_def, cskmClosedOpenBarcodes_combinedHeight, ite_eq_left rfl,
      Multiset.count_singleton_self]
  have hdOC : cskmDgmOpenClosed combinedHeight k 0 (-1, 0) = 1 := by
    rw [cskmDgmOpenClosed_def, cskmOpenClosedBarcodes_combinedHeight, ite_eq_left rfl,
      Multiset.count_singleton_self]
  refine ⟨compactSpace_combinedModelSpace,
    fun h ↦ by rw [cskmDgmClosed_def, h, Multiset.count_zero] at hdC; omega,
    fun h ↦ by rw [cskmDgmOpen_def, h, Multiset.count_zero] at hdO; omega,
    fun h ↦ by rw [cskmDgmClosedOpen_def, h, Multiset.count_zero] at hdCO; omega,
    fun h ↦ by rw [cskmDgmOpenClosed_def, h, Multiset.count_zero] at hdOC; omega,
    hdC, hdO, hdCO, hdOC, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cskmMuClosed_eq_finrank_bhFBoxQuot combinedHeight k 0 (by norm_num) (by norm_num)
      (by norm_num), cskmMuClosed_def, cskmClosedBarcodes_combinedHeight, ite_eq_left rfl,
      Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
      card_filter_singleton]; norm_num
  · rw [← cskmMuClosedOpen_eq_finrank_bhTUpperBoxQuot, cskmMuClosedOpen_def,
      cskmClosedOpenBarcodes_combinedHeight, ite_eq_left rfl, card_filter_singleton]; norm_num
  · rw [← cskmMuOpenClosed_eq_finrank_bhTLowerBoxQuot, cskmMuOpenClosed_def,
      cskmOpenClosedBarcodes_combinedHeight, ite_eq_left rfl, card_filter_singleton]; norm_num
  · rw [show (1 : ℤ) = 0 + 1 from rfl, ← cskmMuOpen_eq_finrank_bhFBoxQuot combinedHeight k 0
      (by norm_num) (by norm_num) (by norm_num), cskmMuOpen_def, cskmOpenBarcodes_combinedHeight,
      ite_eq_left rfl, card_filter_singleton]; norm_num
  · rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by push_cast; rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
      cskmMuClosedEReal_bot_top_eq_bhFDim combinedHeight k 0 (by norm_num),
      bhFDim_eq_cskmClosedBarcodes_of_le combinedHeight k 0 (by norm_num),
      cskmClosedBarcodes_combinedHeight, ite_eq_left rfl, Multiset.filter_add, Multiset.filter_add,
      Multiset.card_add, Multiset.card_add, card_filter_singleton]; norm_num

end CombinedModel

end Papers.arxiv_1904_02626
