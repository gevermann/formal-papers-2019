module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Around a Conjecture
   of K. Tran", arXiv:1910.00278, https://arxiv.org/abs/1910.00278. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnalyticZeroLimit.Basic
public import PaperLib.Analysis.Complex.AnalyticZeroLimit.Sokal
public import PaperLib.Analysis.Complex.TranConjecture
public import PaperLib.RingTheory.Polynomial.QDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Tactic

/-!
# Core Definitions, Discriminant Formulas, and General Lemmas for `arXiv:1910.00278`

This module formalizes Sections 1–3, the curve and rational-map infrastructure of Section 4,
and the conjecture equivalences of Sections 1 and 5 from Innocent Ndikubwayo's *Around a Conjecture
of K. Tran* (`arXiv:1910.00278v1`):

1. **Conjectures (Sections 1 and 5)**: equivalences connecting the $n \ge 1$ form of Tran's
   conjecture, `Polynomial.TranConjectureAt`, `Polynomial.ShapiroThreeTermConjectureAt`, and
   `Polynomial.NdikubwayoSignConjectureAt`.
2. **Discriminants, $q$-discriminants, and Sokal's theorem (Section 2)**: ordinary discriminant and
   resultant formulas (`sec2_discr_roots`, `sec2_resultant_eq_prod_eval`, `sec2_discr_eq_resultant`,
   `sec2_qDiscr_sqrt`, `sec2_qDiscr_dff`, `sec2_qDiscr_one_and_ratio`), quadratic, cubic, and
   trinomial formulas (`example_dis`, `qDiscr_quadratic`, `qDiscr_cubic`), Ismail's root-evaluation
   product formula (`prop_call` and quotient/division variants), Tran's trinomial formula
   (`prop_cal_exact`, `prop_cal`), and Sokal's analytic zero-limit theorem (`thm_xxx`).
3. **General results (Section 3)**: formal and analytic generating-function identities
   (`lemma_nyi_formal`, `lemma_nyi_analytic`), repaired trinomial $q$-discriminant formulas
   (`thm_ipt1_repaired`, `cor_corr_repaired`), and unimodular reality (`lemma_go2`).
4. **Curves, rational maps, and reduced polynomials (Section 4)**: the curves `C1`, `C2`, `C3`,
   `Gamma32`, `Omega32`, `C4`, `C5`, `Omega43`, rational maps `ratio32`, `ratio43` with
   trigonometric parameterizations `trig32`, `trig43`, reduced real polynomials `H32`, `H43` with
   unfolding, membership, degree, leading-coefficient, constant-term, and evaluation APIs, and the
   `(3, 2)` Vieta remark (`remark_kab1_vieta`).

## Source correspondence

- `After_Review-6-clean.tex` (`arXiv:1910.00278v1`):
  - Section 1 & Section 5: `conjectureTran_iff_tranConjectureAt`,
    `shapiroThreeTermConjectureAt_iff_rootSet`, `ndikubwayoSignConjectureAt_iff_cases`.
  - Section 2: `sec2_discr_roots`, `sec2_resultant_eq_prod_eval` (repaired sign),
    `sec2_discr_eq_resultant`, `sec2_qDiscr_sqrt`, `sec2_qDiscr_dff`, `sec2_qDiscr_one_and_ratio`,
    `example_dis`, `qDiscr_quadratic`, `qDiscr_cubic`, `prop_call`, `prop_call_quot`,
    `prop_cal_exact`, `prop_cal`, `thm_xxx`.
  - Section 3: `lemma_nyi_formal`, `lemma_nyi_analytic`, `thm_ipt1_repaired`,
    `cor_corr_repaired`, `lemma_go2`.
  - Section 4: `C1`, `C2`, `C3`, `Gamma32`, `Omega32`, `ratio32`, `trig32`, `ratio32_exp_eq_trig32`,
    `C4`, `C5`, `Omega43`, `ratio43`, `trig43`, `ratio43_exp_eq_trig43`, `H32`, `H43`,
    `remark_kab1_vieta`.
-/

@[expose] public section

open scoped BigOperators PowerSeries Topology

namespace Papers.arxiv_1910_00278

open Polynomial

/-! ### Section 1 & Section 5: Conjecture Equivalences -/

section Conjectures

/-- Equivalence between the `n ≥ 1` indexing of Tran's conjecture and
`Polynomial.TranConjectureAt k`. -/
theorem conjectureTran_iff_tranConjectureAt (k : ℕ) :
    (∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        1 ≤ n → (threeTermRecSeq A B k 1 n).IsRoot z → A.eval z ≠ 0 →
          (B.eval z ^ k / A.eval z).im = 0 ∧
            0 ≤ (-1 : ℝ) ^ k * (B.eval z ^ k / A.eval z).re ∧
            (-1 : ℝ) ^ k * (B.eval z ^ k / A.eval z).re ≤
              (k : ℝ) ^ k / (k - 1 : ℝ) ^ (k - 1)) ↔
      TranConjectureAt k := by
  constructor
  · intro h A B n z hz hAz
    cases n with
    | zero => exact absurd hz (not_isRoot_threeTermRecSeq_zero A B k 1 z)
    | succ m => exact h A B (m + 1) z (Nat.succ_pos m) hz hAz
  · intro h A B n z _ hz hAz
    exact h A B n z hz hAz

/-- Re-export of the `Polynomial.rootSet` form of Shapiro's three-term conjecture at `(k, l)`. -/
theorem shapiroThreeTermConjectureAt_iff_rootSet (k l : ℕ) :
    ShapiroThreeTermConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        z ∈ (threeTermRecSeq A B k l n).rootSet ℂ →
          A.eval z ≠ 0 → B.eval z ≠ 0 → (B.eval z ^ k / A.eval z ^ l).im = 0 :=
  Polynomial.shapiroThreeTermConjectureAt_iff_rootSet k l

/-- Re-export of the numerical-semigroup characterization of Shapiro's three-term conjecture at
`(k, l)` when `1 ≤ k` and `1 ≤ l`. -/
theorem shapiroThreeTermConjectureAt_iff_mem_closure {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ShapiroThreeTermConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        n ∈ AddSubmonoid.closure ({k, l} : Set ℕ) → (threeTermRecSeq A B k l n).IsRoot z →
          A.eval z ≠ 0 → B.eval z ≠ 0 → (B.eval z ^ k / A.eval z ^ l).im = 0 :=
  Polynomial.shapiroThreeTermConjectureAt_iff_mem_closure hk hl

/-- Re-export of the `Polynomial.rootSet` form of Ndikubwayo's sign conjecture at `(k, l)`. -/
theorem ndikubwayoSignConjectureAt_iff_rootSet (k l : ℕ) :
    NdikubwayoSignConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        z ∈ (threeTermRecSeq A B k l n).rootSet ℂ →
          A.eval z ≠ 0 → B.eval z ≠ 0 →
            (B.eval z ^ k / A.eval z ^ l).im = 0 ∧
              (Even k → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) ∧
              (Odd k →
                if Odd l then 0 ≤ -(B.eval z ^ k / A.eval z ^ l).re
                else 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) :=
  Polynomial.ndikubwayoSignConjectureAt_iff_rootSet k l

/-- Re-export of the numerical-semigroup characterization of Ndikubwayo's sign conjecture at
`(k, l)` when `1 ≤ k` and `1 ≤ l`. -/
theorem ndikubwayoSignConjectureAt_iff_mem_closure {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    NdikubwayoSignConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        n ∈ AddSubmonoid.closure ({k, l} : Set ℕ) → (threeTermRecSeq A B k l n).IsRoot z →
          A.eval z ≠ 0 → B.eval z ≠ 0 →
            (B.eval z ^ k / A.eval z ^ l).im = 0 ∧
              (Even k → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) ∧
              (Odd k →
                if Odd l then 0 ≤ -(B.eval z ^ k / A.eval z ^ l).re
                else 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) :=
  Polynomial.ndikubwayoSignConjectureAt_iff_mem_closure hk hl

/-- Equivalence splitting `Polynomial.NdikubwayoSignConjectureAt k l` into its explicit parity
clauses for `(Even k)`, `(Odd k ∧ Odd l)`, and `(Odd k ∧ Even l)`. -/
theorem ndikubwayoSignConjectureAt_iff_cases (k l : ℕ) :
    NdikubwayoSignConjectureAt k l ↔
      ∀ (A B : ℂ[X]) (n : ℕ) (z : ℂ),
        threeTermRecSeq A B k l n ≠ 0 → (threeTermRecSeq A B k l n).IsRoot z →
          A.eval z ≠ 0 → B.eval z ≠ 0 →
            (B.eval z ^ k / A.eval z ^ l).im = 0 ∧
              (Even k → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) ∧
              (Odd k → Odd l → 0 ≤ -(B.eval z ^ k / A.eval z ^ l).re) ∧
              (Odd k → Even l → 0 ≤ (B.eval z ^ k / A.eval z ^ l).re) := by
  rw [ndikubwayoSignConjectureAt_def]
  constructor
  · intro h A B n z hP hz hAz hBz
    obtain ⟨him, hev, hodd⟩ := h A B n z hP hz hAz hBz
    refine ⟨him, hev, fun hk hl ↦ ?_, fun hk hl ↦ ?_⟩
    · have h' := hodd hk
      rwa [ite_eq_left hl] at h'
    · have h' := hodd hk
      rwa [ite_eq_right (Nat.not_odd_iff_even.mpr hl)] at h'
  · intro h A B n z hP hz hAz hBz
    obtain ⟨him, hev, h1, h2⟩ := h A B n z hP hz hAz hBz
    refine ⟨him, hev, fun hk ↦ ?_⟩
    split_ifs with hl
    · exact h1 hk hl
    · exact h2 hk (Nat.not_odd_iff_even.mp hl)

/-- Ndikubwayo's sign conjecture at `(k, l)` implies Shapiro's conjecture at `(k, l)`. -/
theorem ndikubwayoSignConjectureAt_implies_shapiroThreeTermConjectureAt {k l : ℕ}
    (h : NdikubwayoSignConjectureAt k l) : ShapiroThreeTermConjectureAt k l :=
  h.shapiroThreeTermConjectureAt

/-- Tran's conjecture at `k` implies Shapiro's conjecture at `(k, 1)`. -/
theorem tranConjectureAt_implies_shapiroThreeTermConjectureAt {k : ℕ} (h : TranConjectureAt k) :
    ShapiroThreeTermConjectureAt k 1 :=
  h.shapiroThreeTermConjectureAt

end Conjectures

/-! ### Section 2: Discriminants, $q$-Discriminants, and Sokal's Theorem -/

section Section2

/-- Ordinary discriminant root-product formula (`Def \cite{Ge}`): for any `P : ℂ[X]` and
degree-sized root enumeration `x : Fin P.natDegree → ℂ`,
`P.discr = P.leadingCoeff ^ (2 * P.natDegree - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2`.
-/
theorem sec2_discr_roots {P : ℂ[X]} {x : Fin P.natDegree → ℂ} (hx : IsRootEnumeration P x) :
    P.discr =
      P.leadingCoeff ^ (2 * P.natDegree - 2) *
        ∏ i : Fin P.natDegree, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := by
  simpa using discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hx

/-- Resultant root-evaluation formulas (Equation (2.1), with the repaired `(-1) ^ (m * n)`
commutation sign): for `P Q : ℂ[X]` with degree-sized root enumerations `x` and `y`,
`P.resultant Q P.natDegree Q.natDegree` equals `P.leadingCoeff ^ Q.natDegree * ∏ i, Q.eval (x i)`
and `(-1) ^ (P.natDegree * Q.natDegree) * Q.leadingCoeff ^ P.natDegree * ∏ j, P.eval (y j)`. -/
theorem sec2_resultant_eq_prod_eval {P Q : ℂ[X]} {x : Fin P.natDegree → ℂ}
    {y : Fin Q.natDegree → ℂ} (hx : IsRootEnumeration P x) (hy : IsRootEnumeration Q y) :
    P.resultant Q P.natDegree Q.natDegree =
        P.leadingCoeff ^ Q.natDegree * ∏ i : Fin P.natDegree, Q.eval (x i) ∧
      P.resultant Q P.natDegree Q.natDegree =
        (-1 : ℂ) ^ (P.natDegree * Q.natDegree) * Q.leadingCoeff ^ P.natDegree *
          ∏ j : Fin Q.natDegree, P.eval (y j) := by
  have hleft : ∀ (A B : ℂ[X]) (r : Fin A.natDegree → ℂ), IsRootEnumeration A r →
      A.resultant B A.natDegree B.natDegree =
        A.leadingCoeff ^ B.natDegree * ∏ i : Fin A.natDegree, B.eval (r i) := by
    intro A B r hr
    have hroots : A.roots = Finset.univ.val.map r := by
      simpa [isRootEnumeration_iff] using hr
    rw [resultant_eq_prod_eval A B B.natDegree le_rfl (by simpa using hr.splits (by simp)),
      hroots, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    rfl
  refine ⟨hleft P Q x hx, ?_⟩
  rw [resultant_comm, hleft Q P y hy, mul_assoc]

/-- Discriminant-resultant identity (Equation (2.2)): for `P : ℂ[X]` of positive degree,
`P.discr = (-1) ^ (P.natDegree * (P.natDegree - 1) / 2) / P.leadingCoeff *
  P.resultant P.derivative P.natDegree (P.natDegree - 1)`. -/
theorem sec2_discr_eq_resultant {P : ℂ[X]} (hP : 0 < P.degree) :
    P.discr =
      (-1 : ℂ) ^ (P.natDegree * (P.natDegree - 1) / 2) / P.leadingCoeff *
        P.resultant P.derivative P.natDegree (P.natDegree - 1) := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hres := resultant_deriv hP
  have hs_sq : ((-1 : ℂ) ^ (P.natDegree * (P.natDegree - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hres]
  calc P.discr
      = (((-1 : ℂ) ^ (P.natDegree * (P.natDegree - 1) / 2)) ^ 2 * P.discr) *
          P.leadingCoeff / P.leadingCoeff := by
        rw [hs_sq, one_mul, mul_div_cancel_right₀ _ hlc]
    _ = (-1 : ℂ) ^ (P.natDegree * (P.natDegree - 1) / 2) / P.leadingCoeff *
          ((-1 : ℂ) ^ (P.natDegree * (P.natDegree - 1) / 2) * P.leadingCoeff * P.discr) := by
        ring

/-- Square-root root-product formula for the $q$-discriminant (Definition 2): for
`P : ℂ[X]`, `q ≠ 0`, `u ^ 2 = q`, and a degree-sized root enumeration `x : Fin P.natDegree → ℂ`,
`P.qDiscr q` equals
`q ^ (n * (n - 1) / 2) * P.leadingCoeff ^ (2 * n - 2) *
  ∏ i < j, (u⁻¹ * x i - u * x j) * (u * x i - u⁻¹ * x j)`. -/
theorem sec2_qDiscr_sqrt {P : ℂ[X]} {q u : ℂ} (hq : q ≠ 0) (hu : u ^ 2 = q)
    {x : Fin P.natDegree → ℂ} (hx : IsRootEnumeration P x) :
    P.qDiscr q =
      q ^ (P.natDegree * (P.natDegree - 1) / 2) * P.leadingCoeff ^ (2 * P.natDegree - 2) *
        ∏ i : Fin P.natDegree, ∏ j ∈ Finset.Ioi i,
          (u⁻¹ * x i - u * x j) * (u * x i - u⁻¹ * x j) := by
  have hid := qDiscr_eq_pow_prod_sqrt_field hq hu hx
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hid
  have hdvd : 2 ∣ P.natDegree * (P.natDegree - 1) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self P.natDegree
    exact ⟨k, by omega⟩
  have hu_pow : u ^ (P.natDegree * (P.natDegree - 1)) =
      q ^ (P.natDegree * (P.natDegree - 1) / 2) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
    rw [pow_mul, hu]
  rw [hid, hu_pow, mul_comm (P.leadingCoeff ^ (2 * P.natDegree - 2))]

/-- Laurent root-product formula for the $q$-discriminant (Equation (2.3)): for `P : ℂ[X]`,
`q ≠ 0`, and a degree-sized root enumeration `x : Fin P.natDegree → ℂ`,
`P.qDiscr q = q ^ (n * (n - 1) / 2) * P.leadingCoeff ^ (2 * n - 2) *
  ∏ i < j, (x i ^ 2 + x j ^ 2 - (q⁻¹ + q) * (x i * x j))`. -/
theorem sec2_qDiscr_dff {P : ℂ[X]} {q : ℂ} (hq : q ≠ 0)
    {x : Fin P.natDegree → ℂ} (hx : IsRootEnumeration P x) :
    P.qDiscr q =
      q ^ (P.natDegree * (P.natDegree - 1) / 2) * P.leadingCoeff ^ (2 * P.natDegree - 2) *
        ∏ i : Fin P.natDegree, ∏ j ∈ Finset.Ioi i,
          (x i ^ 2 + x j ^ 2 - (q⁻¹ + q) * (x i * x j)) := by
  have hid := qDiscr_eq_q_pow_prod_field hq hx
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hid
  rw [hid, mul_comm (P.leadingCoeff ^ (2 * P.natDegree - 2))]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- At `q = 1`, `P.qDiscr 1 = P.discr`, and for any `P ≠ 0` with root enumeration `x`,
`P.qDiscr q = 0` holds if and only if `x i = q * x j` for some `i ≠ j`. -/
theorem sec2_qDiscr_one_and_ratio {P : ℂ[X]} (hP : P ≠ 0) (q : ℂ)
    {x : Fin P.natDegree → ℂ} (hx : IsRootEnumeration P x) :
    P.qDiscr 1 = P.discr ∧
      (P.qDiscr q = 0 ↔ ∃ i j : Fin P.natDegree, i ≠ j ∧ x i = q * x j) :=
  ⟨qDiscr_one P, qDiscr_eq_zero_iff_exists_root_ratio' q hP hx⟩

/-- Ordinary discriminant of the polynomial `C f * X ^ 3 + C g * X ^ 2 + 1` over `ℂ[X]`. -/
theorem example_dis (f g : ℂ[X]) (hf : f ≠ 0) :
    (C f * X ^ 3 + C g * X ^ 2 + 1 : ℂ[X][X]).discr = -27 * f ^ 2 - 4 * g ^ 3 := by
  rw [← qDiscr_one, qDiscr_trinomial_three_two (1 : ℂ[X]) f g hf, QAnalogue.qInt_one_left,
    QAnalogue.qInt_one_left]
  norm_num
  ring

/-- The $q$-discriminant of a quadratic polynomial `C a * X ^ 2 + C b * X + C c` over `ℂ`. -/
theorem qDiscr_quadratic (a b c q : ℂ) (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).qDiscr q = b ^ 2 * q - (q + 1) ^ 2 * a * c := by
  let P : ℂ[X] := C a * X ^ 2 + C b * X + C c
  have hP_deg : P.degree = 2 := by
    rw [← Nat.cast_two, degree_eq_iff_natDegree_eq_of_pos two_pos]
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · dsimp [P]
      compute_degree!
    · rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      simp [ha]
  have h0 : P.coeff 0 = c := by simp [P]
  have h1 : P.coeff 1 = b := by simp [P]
  have h2 : P.coeff 2 = a := by
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    simp
  simpa only [P, h0, h1, h2] using qDiscr_of_degree_eq_two q hP_deg

/-- The $q$-discriminant of a cubic polynomial `C a * X ^ 3 + C b * X ^ 2 + C c * X + C d`
over `ℂ`. -/
theorem qDiscr_cubic (a b c d q : ℂ) (ha : a ≠ 0) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).qDiscr q =
      -(a ^ 2 * d ^ 2 * (1 + q + q ^ 2) ^ 3) -
        b ^ 2 * q ^ 2 * (-(c ^ 2 * q) + b * d * (1 + q) ^ 2) +
        a * c * q *
          (-(c ^ 2 * q * (1 + q) ^ 2) +
            b * d * (1 + 5 * q + 6 * q ^ 2 + 5 * q ^ 3 + q ^ 4)) := by
  let P : ℂ[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  have hP_deg : P.degree = 3 := by
    rw [← Nat.cast_three, degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 3)]
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · dsimp [P]
      compute_degree!
    · simp [P, ha]
  have h0 : P.coeff 0 = d := by simp [P]
  have h1 : P.coeff 1 = c := by simp [P]
  have h2 : P.coeff 2 = b := by simp [P]
  have h3 : P.coeff 3 = a := by simp [P]
  simpa only [P, h0, h1, h2, h3] using qDiscr_of_degree_eq_three q hP_deg

/-- Ismail's product formula for the $q$-discriminant in `QAnalogue.polyQDeriv` form for any
polynomial `P : ℂ[X]` of positive degree and degree-sized root enumeration `r`. -/
theorem prop_call {P : ℂ[X]} (hP : 0 < P.natDegree) (q : ℂ) {r : Fin P.natDegree → ℂ}
    (hr : IsRootEnumeration P r) :
    P.leadingCoeff * P.qDiscr q =
      (-1) ^ (P.natDegree * (P.natDegree - 1) / 2) * P.leadingCoeff ^ (P.natDegree - 1) *
        ∏ i : Fin P.natDegree, (QAnalogue.polyQDeriv q P).eval (r i) := by
  simpa using leadingCoeff_mul_qDiscr_eq_prod_eval_polyQDeriv_of_isRootEnumeration q hP hr

/-- Ismail's product formula for `P.qDiscr q` in `QAnalogue.polyQDeriv` form when
`2 ≤ P.natDegree`. -/
theorem prop_call_of_two_le {P : ℂ[X]} (hP : 2 ≤ P.natDegree) (q : ℂ) {r : Fin P.natDegree → ℂ}
    (hr : IsRootEnumeration P r) :
    P.qDiscr q =
      (-1) ^ (P.natDegree * (P.natDegree - 1) / 2) * P.leadingCoeff ^ (P.natDegree - 2) *
        ∏ i : Fin P.natDegree, (QAnalogue.polyQDeriv q P).eval (r i) := by
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hP
    omega
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPne
  have hid := prop_call (by omega : 0 < P.natDegree) q hr
  have hpow : P.leadingCoeff ^ (P.natDegree - 1) =
      P.leadingCoeff * P.leadingCoeff ^ (P.natDegree - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow] at hid
  exact mul_left_cancel₀ hlc (by linear_combination hid)

/-- Ismail's product formula in difference-quotient form when `q ≠ 1` and all roots `r i` are
nonzero. -/
theorem prop_call_quot {P : ℂ[X]} (hP : 0 < P.natDegree) {q : ℂ} (hq : q ≠ 1)
    {r : Fin P.natDegree → ℂ} (hr : IsRootEnumeration P r) (hr0 : ∀ i, r i ≠ 0) :
    P.leadingCoeff * P.qDiscr q =
      (-1) ^ (P.natDegree * (P.natDegree - 1) / 2) * P.leadingCoeff ^ (P.natDegree - 1) *
        ∏ i : Fin P.natDegree, (P.eval (r i) - P.eval (q * r i)) / (r i - q * r i) := by
  rw [prop_call hP q hr]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdiff := congrArg (Polynomial.eval (r i)) (QAnalogue.one_sub_mul_X_mul_polyQDeriv q P)
  simp only [eval_mul, eval_C, eval_X, eval_sub, QAnalogue.eval_polyQScale] at hdiff
  have hdenom : r i - q * r i ≠ 0 := by
    rw [show r i - q * r i = (1 - q) * r i by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hq.symm) (hr0 i)
  symm
  rw [div_eq_iff hdenom, ← hdiff]
  ring

/-- Ismail's difference-quotient formula for `P.qDiscr q` when `2 ≤ P.natDegree`, `q ≠ 1`, and
all roots `r i` are nonzero. -/
theorem prop_call_quot_of_two_le {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {q : ℂ} (hq : q ≠ 1)
    {r : Fin P.natDegree → ℂ} (hr : IsRootEnumeration P r) (hr0 : ∀ i, r i ≠ 0) :
    P.qDiscr q =
      (-1) ^ (P.natDegree * (P.natDegree - 1) / 2) * P.leadingCoeff ^ (P.natDegree - 2) *
        ∏ i : Fin P.natDegree, (P.eval (r i) - P.eval (q * r i)) / (r i - q * r i) := by
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hP
    omega
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPne
  have hid := prop_call_quot (by omega : 0 < P.natDegree) hq hr hr0
  have hpow : P.leadingCoeff ^ (P.natDegree - 1) =
      P.leadingCoeff * P.leadingCoeff ^ (P.natDegree - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow] at hid
  exact mul_left_cancel₀ hlc (by linear_combination hid)

/-- Exact signed version of Tran's $q$-discriminant formula for `C A * X ^ n + C B * X + 1`
when `2 ≤ n`, `A ≠ 0`, and `q ≠ 1`. -/
theorem prop_cal_exact (A B q : ℂ) {n : ℕ} (hn : 2 ≤ n) (hA : A ≠ 0) (hq : q ≠ 1) :
    (C A * X ^ n + C B * X + 1).qDiscr q =
      (-1 : ℂ) ^ (n * (n + 1) / 2 + 1) *
        (A ^ (n - 2) *
          (B ^ n * q ^ (n - 1) * (1 - q ^ (n - 1)) ^ (n - 1) / (1 - q) ^ (n - 1) +
            (-1) ^ (n - 1) * (1 - q ^ n) ^ n / (1 - q) ^ n * A)) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hqInt : ∀ m : ℕ, QAnalogue.qInt q m = (1 - q ^ m) / (1 - q) := fun m ↦
    eq_div_of_mul_eq h1q (by rw [mul_comm]; exact QAnalogue.one_sub_mul_qInt q m)
  rw [qDiscr_trinomial_one_right q A B hn hA, hqInt (n - 1), hqInt n, div_pow, div_pow]
  ring

/-- Sign-existential form of Tran's $q$-discriminant formula for `C A * X ^ n + C B * X + 1`
when `2 ≤ n`, `A ≠ 0`, and `q ≠ 1`. -/
theorem prop_cal (A B q : ℂ) {n : ℕ} (hn : 2 ≤ n) (hA : A ≠ 0) (hq : q ≠ 1) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (C A * X ^ n + C B * X + 1).qDiscr q =
        s * (A ^ (n - 2) *
          (B ^ n * q ^ (n - 1) * (1 - q ^ (n - 1)) ^ (n - 1) / (1 - q) ^ (n - 1) +
            (-1) ^ (n - 1) * (1 - q ^ n) ^ n / (1 - q) ^ n * A)) :=
  ⟨(-1 : ℂ) ^ (n * (n + 1) / 2 + 1), neg_one_pow_eq_or _ _, prop_cal_exact A B q hn hA hq⟩

/-- Sokal's analytic zero-limit theorem on an open preconnected domain `D ⊆ ℂ`. -/
theorem thm_xxx {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ z ∈ D, α i z ≠ 0) (hβ_ne : ∀ i, ∃ z ∈ D, β i z ≠ 0)
    (hnondeg : ¬ ∃ (i i' : Fin n) (ω : ℂ), i ≠ i' ∧ ‖ω‖ = 1 ∧
      (∀ z ∈ D, β i z = ω * β i' z) ∧
      (interior {z ∈ D | ∀ j : Fin n, ‖β j z‖ ≤ ‖β i z‖}).Nonempty) :
    Complex.analyticZeroLiminf D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) =
        Complex.analyticZeroLimsup D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) ∧
      ∀ z ∈ D,
        z ∈ Complex.analyticZeroLim D (fun m w ↦ ∑ i : Fin n, α i w * β i w ^ m) ↔
          (∃ i : Fin n, (∀ j : Fin n, j ≠ i → ‖β j z‖ < ‖β i z‖) ∧ α i z = 0) ∨
            (∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ l : Fin n, ‖β l z‖ ≤ ‖β i z‖) :=
  ⟨Complex.analyticZeroLiminf_eq_analyticZeroLimsup_of_analyticOnNhd hD_open hD_conn hn α β
      hα_an hβ_an hα_ne hβ_ne hnondeg,
    fun _ hz ↦ Complex.mem_analyticZeroLim_iff_of_analyticOnNhd hD_open hD_conn hn α β
      hα_an hβ_an hα_ne hβ_ne hnondeg hz⟩

end Section2

/-! ### Section 3: General Generating-Function and Trinomial $q$-Discriminant Results -/

section Section3

/-- Formal power-series generating-function identity for `Polynomial.threeTermRecSeq` with
`1 ≤ l < k`. -/
theorem lemma_nyi_formal (A B : ℂ[X]) {k l : ℕ} (hl : 1 ≤ l) (hlk : l < k) :
    (threeTermDenom A B k l : ℂ[X]⟦X⟧) * PowerSeries.mk (threeTermRecSeq A B k l) = 1 :=
  coe_threeTermDenom_mul_mk A B (hl.trans hlk.le) hl

/-- Analytic generating-function identity around `t = 0` for `Polynomial.threeTermRecSeq` evaluated
at `z : ℂ` when `1 ≤ l < k`. -/
theorem lemma_nyi_analytic (A B : ℂ[X]) {k l : ℕ} (hl : 1 ≤ l) (hlk : l < k) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun n ↦ (threeTermRecSeq A B k l n).eval z * t ^ n)
        (1 / (1 + B.eval z * t ^ l + A.eval z * t ^ k)) :=
  hasSum_threeTermRecSeq_eval A B (hl.trans hlk.le) hl z

/-- Repaired trinomial $q$-discriminant formula for `C A * X ^ k + C B * X ^ l + 1` with coprime
`1 ≤ l < k`, `A ≠ 0`, and `q ≠ 1`. -/
theorem thm_ipt1_repaired (A B q : ℂ) {k l : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (hcop : Nat.Coprime k l) (hA : A ≠ 0) (hq : q ≠ 1) :
    (C A * X ^ k + C B * X ^ l + 1).qDiscr q =
      (-1) ^ (k * (k + 1) / 2) *
        ((q ^ k - 1) ^ k * A ^ l - B ^ k * (1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l)) *
        (A ^ (k - l - 1) / (1 - q) ^ k) := by
  rw [qDiscr_trinomial_field q A B hl hlk hcop hA hq]
  ring

/-- Repaired `(k, l) = (3, 2)` trinomial $q$-discriminant formula when `A ≠ 0` and `q ≠ 1`. -/
theorem cor_corr_repaired (A B q : ℂ) (hA : A ≠ 0) (hq : q ≠ 1) :
    (C A * X ^ 3 + C B * X ^ 2 + 1).qDiscr q =
      (A ^ 2 * (q ^ 3 - 1) ^ 3 + B ^ 3 * (q - 1) * q ^ 2 * (q ^ 2 - 1) ^ 2) / (1 - q) ^ 3 := by
  rw [thm_ipt1_repaired A B q (k := 3) (l := 2) (by decide) (by decide) (by decide) hA hq]
  norm_num
  ring

/-- On the unit circle `‖q‖ = 1`, the rational expression
`(1 - q ^ k) ^ k / ((1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l))` is real-valued for all
integers `k, l : ℤ`. -/
theorem lemma_go2 (k l : ℤ) {q : ℂ} (hq : ‖q‖ = 1) :
    (((1 - q ^ k) ^ k) / ((1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l))).im = 0 := by
  set denom : ℂ := (1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l)
  by_cases hd : denom = 0
  · simp [denom, hd]
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
  have hq_star : starRingEnd ℂ q = q⁻¹ := by
    rw [← Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hq]
    simp
  have hpow_star : ∀ m : ℤ, starRingEnd ℂ (q ^ m) = q ^ (-m) := fun m ↦ by
    rw [map_zpow₀, hq_star, inv_zpow, zpow_neg]
  have h1_star : ∀ m : ℤ, starRingEnd ℂ ((1 - q ^ m) ^ m) =
      (-1 : ℂ) ^ m * q ^ (-(m * m)) * (1 - q ^ m) ^ m := fun m ↦ by
    have hbase : starRingEnd ℂ (1 - q ^ m) = (-(q ^ (-m))) * (1 - q ^ m) := by
      rw [map_sub, map_one, hpow_star, neg_mul, mul_sub, mul_one, ← zpow_add₀ hq0,
        neg_add_cancel, zpow_zero]
      ring
    rw [map_zpow₀, hbase, mul_zpow, neg_eq_neg_one_mul (q ^ (-m)), mul_zpow, ← zpow_mul, neg_mul]
  have hdiff_star : starRingEnd ℂ ((q ^ l - q ^ k) ^ (k - l)) =
      (-1 : ℂ) ^ (k - l) * q ^ ((-l - k) * (k - l)) * (q ^ l - q ^ k) ^ (k - l) := by
    have hbase : starRingEnd ℂ (q ^ l - q ^ k) = (-(q ^ (-l - k))) * (q ^ l - q ^ k) := by
      rw [map_sub, hpow_star, hpow_star, neg_mul, mul_sub, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      ring_nf
    rw [map_zpow₀, hbase, mul_zpow, neg_eq_neg_one_mul (q ^ (-l - k)), mul_zpow, ← zpow_mul]
  let z : ℂ := ((1 - q ^ k) ^ k) / denom
  have hz_star : starRingEnd ℂ z = z := by
    dsimp [z, denom]
    rw [map_div₀, map_mul, h1_star k, h1_star l, hdiff_star]
    have hsign_eq : (-1 : ℂ) ^ k = (-1 : ℂ) ^ l * (-1 : ℂ) ^ (k - l) := by
      rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
      congr 1
      omega
    have hq_eq : q ^ (-(k * k)) = q ^ (-(l * l)) * q ^ ((-l - k) * (k - l)) := by
      rw [← zpow_add₀ hq0]
      congr 1
      ring
    have hnum_eq :
        (-1 : ℂ) ^ k * q ^ (-(k * k)) * (1 - q ^ k) ^ k =
          ((-1 : ℂ) ^ l * (-1 : ℂ) ^ (k - l)) * (q ^ (-(l * l)) * q ^ ((-l - k) * (k - l))) *
            (1 - q ^ k) ^ k := by
      rw [← hsign_eq, ← hq_eq]
    have hcoeff_ne : ((-1 : ℂ) ^ l * (-1 : ℂ) ^ (k - l)) *
        (q ^ (-(l * l)) * q ^ ((-l - k) * (k - l))) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ ?_) (zpow_ne_zero _ ?_))
        (mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0)) <;>
        exact neg_ne_zero.mpr one_ne_zero
    calc
      (-1 : ℂ) ^ k * q ^ (-(k * k)) * (1 - q ^ k) ^ k /
          ((-1 : ℂ) ^ l * q ^ (-(l * l)) * (1 - q ^ l) ^ l *
            ((-1 : ℂ) ^ (k - l) * q ^ ((-l - k) * (k - l)) * (q ^ l - q ^ k) ^ (k - l)))
        = (((-1 : ℂ) ^ l * (-1 : ℂ) ^ (k - l)) *
              (q ^ (-(l * l)) * q ^ ((-l - k) * (k - l))) * (1 - q ^ k) ^ k) /
            (((-1 : ℂ) ^ l * (-1 : ℂ) ^ (k - l)) *
              (q ^ (-(l * l)) * q ^ ((-l - k) * (k - l))) *
              ((1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l))) := by
            rw [← hnum_eq]
            congr 1
            ring
      _ = (1 - q ^ k) ^ k / ((1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l)) :=
            mul_div_mul_left _ _ hcoeff_ne
  exact Complex.conj_eq_iff_im.mp hz_star

end Section3

/-! ### Section 4: Curves, Rational Maps, and Reduced Real Polynomials -/

section Case32Defs

/-- First arc `C_1 = {z ∈ ℂ : ‖z‖ = 1 ∧ z.re ≤ -1/2}` of the `(3, 2)` root-ratio curve. -/
def C1 : Set ℂ :=
  {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ -1 / 2}

/-- Unfolding identity for `C1`. -/
theorem C1_def : C1 = {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ -1 / 2} := rfl

/-- Membership characterization for `C1`. -/
@[simp]
theorem mem_C1_iff {z : ℂ} : z ∈ C1 ↔ ‖z‖ = 1 ∧ z.re ≤ -1 / 2 := Iff.rfl

/-- Coordinate characterization of membership in `C1`. -/
theorem mem_C1_iff_coords {z : ℂ} : z ∈ C1 ↔ z.re ^ 2 + z.im ^ 2 = 1 ∧ z.re ≤ -1 / 2 := by
  rw [mem_C1_iff, and_congr_left_iff]
  intro _
  have hsq : ‖z‖ = 1 ↔ ‖z‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg z]⟩
  rw [hsq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Second arc `C_2 = {z ∈ ℂ : ‖z + 1‖ = 1 ∧ -1/2 ≤ z.re}` of the `(3, 2)` root-ratio curve. -/
def C2 : Set ℂ :=
  {z : ℂ | ‖z + 1‖ = 1 ∧ -1 / 2 ≤ z.re}

/-- Unfolding identity for `C2`. -/
theorem C2_def : C2 = {z : ℂ | ‖z + 1‖ = 1 ∧ -1 / 2 ≤ z.re} := rfl

/-- Membership characterization for `C2`. -/
@[simp]
theorem mem_C2_iff {z : ℂ} : z ∈ C2 ↔ ‖z + 1‖ = 1 ∧ -1 / 2 ≤ z.re := Iff.rfl

/-- Coordinate characterization of membership in `C2`. -/
theorem mem_C2_iff_coords {z : ℂ} :
    z ∈ C2 ↔ (z.re + 1) ^ 2 + z.im ^ 2 = 1 ∧ -1 / 2 ≤ z.re := by
  rw [mem_C2_iff, and_congr_left_iff]
  intro _
  have hsq : ‖z + 1‖ = 1 ↔ ‖z + 1‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg (z + 1)]⟩
  rw [hsq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im, add_zero, sq, sq]

/-- Third arc `C_3 = {z ∈ ℂ : z.re = -1/2 ∧ √3/2 ≤ |z.im|}` of the `(3, 2)` root-ratio
curve. -/
def C3 : Set ℂ :=
  {z : ℂ | z.re = -1 / 2 ∧ Real.sqrt 3 / 2 ≤ |z.im|}

/-- Unfolding identity for `C3`. -/
theorem C3_def : C3 = {z : ℂ | z.re = -1 / 2 ∧ Real.sqrt 3 / 2 ≤ |z.im|} := rfl

/-- Membership characterization for `C3`. -/
@[simp]
theorem mem_C3_iff {z : ℂ} : z ∈ C3 ↔ z.re = -1 / 2 ∧ Real.sqrt 3 / 2 ≤ |z.im| := Iff.rfl

/-- Union curve `Gamma32 = C1 ∪ C2 ∪ C3` for `(k, l) = (3, 2)`. -/
def Gamma32 : Set ℂ :=
  C1 ∪ C2 ∪ C3

/-- Unfolding identity for `Gamma32`. -/
theorem Gamma32_def : Gamma32 = C1 ∪ C2 ∪ C3 := rfl

/-- Membership characterization for `Gamma32`. -/
@[simp]
theorem mem_Gamma32_iff {z : ℂ} : z ∈ Gamma32 ↔ z ∈ C1 ∨ z ∈ C2 ∨ z ∈ C3 := by
  simp [Gamma32_def, or_assoc]

/-- Parameterized arc `Omega32 = {exp (I * θ) | 2π/3 ≤ θ ≤ 4π/3}` on the unit circle. -/
def Omega32 : Set ℂ :=
  {q : ℂ | ∃ θ : ℝ, 2 * Real.pi / 3 ≤ θ ∧ θ ≤ 4 * Real.pi / 3 ∧
    q = Complex.exp (Complex.I * θ)}

/-- Unfolding identity for `Omega32`. -/
theorem Omega32_def :
    Omega32 = {q : ℂ | ∃ θ : ℝ, 2 * Real.pi / 3 ≤ θ ∧ θ ≤ 4 * Real.pi / 3 ∧
      q = Complex.exp (Complex.I * θ)} := rfl

/-- Membership characterization for `Omega32`. -/
@[simp]
theorem mem_Omega32_iff {q : ℂ} :
    q ∈ Omega32 ↔ ∃ θ : ℝ, 2 * Real.pi / 3 ≤ θ ∧ θ ≤ 4 * Real.pi / 3 ∧
      q = Complex.exp (Complex.I * θ) :=
  Iff.rfl

/-- Rational map `ratio32 q = -(1 + q + q ^ 2) ^ 3 / (q ^ 2 * (1 + q) ^ 2)` representing
`B ^ 3 / A ^ 2` for `(k, l) = (3, 2)`. -/
noncomputable def ratio32 (q : ℂ) : ℂ :=
  -(1 + q + q ^ 2) ^ 3 / (q ^ 2 * (1 + q) ^ 2)

/-- Unfolding identity for `ratio32`. -/
theorem ratio32_def (q : ℂ) : ratio32 q = -(1 + q + q ^ 2) ^ 3 / (q ^ 2 * (1 + q) ^ 2) := rfl

/-- Trigonometric parameterization `trig32 θ = -(2 * cos θ + 1) ^ 3 / (2 * cos θ + 2)` of
`ratio32` along the unit circle. -/
noncomputable def trig32 (θ : ℝ) : ℝ :=
  -(2 * Real.cos θ + 1) ^ 3 / (2 * Real.cos θ + 2)

/-- Unfolding identity for `trig32`. -/
theorem trig32_def (θ : ℝ) : trig32 θ = -(2 * Real.cos θ + 1) ^ 3 / (2 * Real.cos θ + 2) := rfl

private lemma exp_I_mul_add_inv (θ : ℝ) :
    Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹ = (2 * Real.cos θ : ℂ) := by
  have h1 : Complex.exp (Complex.I * θ) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : (Complex.exp (Complex.I * θ))⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [← Complex.exp_neg,
      show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h2, h1]
  ring

/-- Along `q = exp (I * θ)` with `2 * Real.cos θ + 2 ≠ 0`, `ratio32 q` equals `trig32 θ`. -/
theorem ratio32_exp_eq_trig32 (θ : ℝ) (h : 2 * Real.cos θ + 2 ≠ 0) :
    ratio32 (Complex.exp (Complex.I * θ)) = (trig32 θ : ℂ) := by
  let q : ℂ := Complex.exp (Complex.I * θ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hcos : q + q⁻¹ = (2 * Real.cos θ : ℂ) := exp_I_mul_add_inv θ
  rw [ratio32_def, trig32_def]
  have hnum : 1 + q + q ^ 2 = q * (2 * (Real.cos θ : ℂ) + 1) := by
    calc
      1 + q + q ^ 2 = q * (q + q⁻¹ + 1) := by
        field_simp [hq0]
        ring
      _ = q * (2 * (Real.cos θ : ℂ) + 1) := by rw [hcos]
  have hden : q ^ 2 * (1 + q) ^ 2 = q ^ 3 * (2 * (Real.cos θ : ℂ) + 2) := by
    calc
      q ^ 2 * (1 + q) ^ 2 = q ^ 3 * (q + q⁻¹ + 2) := by
        field_simp [hq0]
        ring
      _ = q ^ 3 * (2 * (Real.cos θ : ℂ) + 2) := by rw [hcos]
  change -(1 + q + q ^ 2) ^ 3 / (q ^ 2 * (1 + q) ^ 2) = _
  rw [hnum, hden, mul_pow]
  have hden_ne : (2 * (Real.cos θ : ℂ) + 2) ≠ 0 := by exact_mod_cast h
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  push_cast
  field_simp [hq3, hden_ne]

end Case32Defs

section Case43Defs

/-- First component `C_4 = {z ∈ ℂ : ‖z‖ = 1 ∧ -1/3 ≤ z.re}` of the `(4, 3)` root-ratio
curve. -/
def C4 : Set ℂ :=
  {z : ℂ | ‖z‖ = 1 ∧ -1 / 3 ≤ z.re}

/-- Unfolding identity for `C4`. -/
theorem C4_def : C4 = {z : ℂ | ‖z‖ = 1 ∧ -1 / 3 ≤ z.re} := rfl

/-- Membership characterization for `C4`. -/
@[simp]
theorem mem_C4_iff {z : ℂ} : z ∈ C4 ↔ ‖z‖ = 1 ∧ -1 / 3 ≤ z.re := Iff.rfl

/-- Coordinate characterization of membership in `C4`. -/
theorem mem_C4_iff_coords {z : ℂ} : z ∈ C4 ↔ z.re ^ 2 + z.im ^ 2 = 1 ∧ -1 / 3 ≤ z.re := by
  rw [mem_C4_iff, and_congr_left_iff]
  intro _
  have hsq : ‖z‖ = 1 ↔ ‖z‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg z]⟩
  rw [hsq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Quartic curve `C_5` of the `(4, 3)` root-ratio distribution. -/
def C5 : Set ℂ :=
  {z : ℂ |
    1 + 2 * z.re + 2 * z.re ^ 2 + 2 * z.re ^ 3 + z.re ^ 4 -
      2 * z.im ^ 2 + 2 * z.re * z.im ^ 2 + 2 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4 = 0}

/-- Unfolding identity for `C5`. -/
theorem C5_def :
    C5 = {z : ℂ |
      1 + 2 * z.re + 2 * z.re ^ 2 + 2 * z.re ^ 3 + z.re ^ 4 -
        2 * z.im ^ 2 + 2 * z.re * z.im ^ 2 + 2 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4 = 0} := rfl

/-- Membership characterization for `C5`. -/
@[simp]
theorem mem_C5_iff {z : ℂ} :
    z ∈ C5 ↔
      1 + 2 * z.re + 2 * z.re ^ 2 + 2 * z.re ^ 3 + z.re ^ 4 -
        2 * z.im ^ 2 + 2 * z.re * z.im ^ 2 + 2 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4 = 0 :=
  Iff.rfl

/-- Parameterized arcs `Omega43 = {exp (I * θ) | θ ∈ [π/2, 2π/3] ∪ [4π/3, 3π/2]}` on the unit
circle. -/
def Omega43 : Set ℂ :=
  {q : ℂ | ∃ θ : ℝ,
    ((Real.pi / 2 ≤ θ ∧ θ ≤ 2 * Real.pi / 3) ∨
      (4 * Real.pi / 3 ≤ θ ∧ θ ≤ 3 * Real.pi / 2)) ∧
    q = Complex.exp (Complex.I * θ)}

/-- Unfolding identity for `Omega43`. -/
theorem Omega43_def :
    Omega43 = {q : ℂ | ∃ θ : ℝ,
      ((Real.pi / 2 ≤ θ ∧ θ ≤ 2 * Real.pi / 3) ∨
        (4 * Real.pi / 3 ≤ θ ∧ θ ≤ 3 * Real.pi / 2)) ∧
      q = Complex.exp (Complex.I * θ)} := rfl

/-- Membership characterization for `Omega43`. -/
@[simp]
theorem mem_Omega43_iff {q : ℂ} :
    q ∈ Omega43 ↔ ∃ θ : ℝ,
      ((Real.pi / 2 ≤ θ ∧ θ ≤ 2 * Real.pi / 3) ∨
        (4 * Real.pi / 3 ≤ θ ∧ θ ≤ 3 * Real.pi / 2)) ∧
      q = Complex.exp (Complex.I * θ) :=
  Iff.rfl

/-- Rational map `ratio43 q = (q ^ 4 - 1) ^ 4 / ((q - 1) * q ^ 3 * (q ^ 3 - 1) ^ 3)` representing
`B ^ 4 / A ^ 3` for `(k, l) = (4, 3)`. -/
noncomputable def ratio43 (q : ℂ) : ℂ :=
  (q ^ 4 - 1) ^ 4 / ((q - 1) * q ^ 3 * (q ^ 3 - 1) ^ 3)

/-- Unfolding identity for `ratio43`. -/
theorem ratio43_def (q : ℂ) :
    ratio43 q = (q ^ 4 - 1) ^ 4 / ((q - 1) * q ^ 3 * (q ^ 3 - 1) ^ 3) := rfl

/-- Equivalent presentation of `ratio43` showing the corrected sign relative to
`(q ^ 3 - 1) ^ 3 * (q ^ 3 - q ^ 4)`. -/
theorem ratio43_eq_neg_div (q : ℂ) :
    ratio43 q = -((q ^ 4 - 1) ^ 4 / ((q ^ 3 - 1) ^ 3 * (q ^ 3 - q ^ 4))) := by
  rw [ratio43_def, ← div_neg]
  congr 1
  ring

/-- Cancelled rational form of `ratio43 q` valid for all `q ≠ 1`. -/
theorem ratio43_eq_poly_div {q : ℂ} (hq : q ≠ 1) :
    ratio43 q = (1 + q + q ^ 2 + q ^ 3) ^ 4 / (q ^ 3 * (1 + q + q ^ 2) ^ 3) := by
  rw [ratio43_def]
  have h4 : q ^ 4 - 1 = (q - 1) * (1 + q + q ^ 2 + q ^ 3) := by ring
  have h3 : q ^ 3 - 1 = (q - 1) * (1 + q + q ^ 2) := by ring
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  rw [h4, h3, mul_pow, mul_pow]
  have hden : (q - 1) * q ^ 3 * ((q - 1) ^ 3 * (1 + q + q ^ 2) ^ 3) =
      (q - 1) ^ 4 * (q ^ 3 * (1 + q + q ^ 2) ^ 3) := by ring
  rw [hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 4 hq1)

/-- Trigonometric parameterization `trig43 θ` of `ratio43` along the unit circle. -/
noncomputable def trig43 (θ : ℝ) : ℝ :=
  (Real.cos (4 * θ) - 1) ^ 2 / ((Real.cos (3 * θ) - 1) * (Real.cos (2 * θ) - Real.cos θ))

/-- Unfolding identity for `trig43`. -/
theorem trig43_def (θ : ℝ) :
    trig43 θ =
      (Real.cos (4 * θ) - 1) ^ 2 / ((Real.cos (3 * θ) - 1) * (Real.cos (2 * θ) - Real.cos θ)) :=
  rfl

/-- Simplified cosine identity for `trig43 θ` whenever `Real.cos θ ≠ 1`. -/
theorem trig43_eq (θ : ℝ) (h2 : Real.cos θ ≠ 1) :
    trig43 θ = 64 * (1 + Real.cos θ) ^ 2 * Real.cos θ ^ 4 / (2 * Real.cos θ + 1) ^ 3 := by
  rw [trig43_def]
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    have hs := Real.sin_sq_add_cos_sq θ
    linear_combination -2 * Real.cos θ * hs
  have hcos4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  rw [hcos2, hcos3, hcos4]
  have hnum : (8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 - 1) ^ 2 =
      (Real.cos θ - 1) ^ 2 * (64 * (1 + Real.cos θ) ^ 2 * Real.cos θ ^ 4) := by ring
  have hden : (4 * Real.cos θ ^ 3 - 3 * Real.cos θ - 1) *
      (2 * Real.cos θ ^ 2 - 1 - Real.cos θ) =
      (Real.cos θ - 1) ^ 2 * (2 * Real.cos θ + 1) ^ 3 := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (sub_ne_zero.mpr h2))

/-- Along `q = exp (I * θ)` with `2 * Real.cos θ + 1 ≠ 0` and `Real.cos θ ≠ 1`, `ratio43 q` equals
`trig43 θ`. -/
theorem ratio43_exp_eq_trig43 (θ : ℝ) (h1 : 2 * Real.cos θ + 1 ≠ 0) (h2 : Real.cos θ ≠ 1) :
    ratio43 (Complex.exp (Complex.I * θ)) = (trig43 θ : ℂ) := by
  let q : ℂ := Complex.exp (Complex.I * θ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq_ne1 : q ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    have hqre : q.re = Real.cos θ := by
      dsimp [q]
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hqre, Complex.one_re] at hre
    exact h2 hre
  have hcos : q + q⁻¹ = (2 * Real.cos θ : ℂ) := exp_I_mul_add_inv θ
  rw [ratio43_eq_poly_div hq_ne1, trig43_eq θ h2]
  have hnum_sq : (1 + q + q ^ 2 + q ^ 3) ^ 2 =
      q ^ 3 * (8 * (1 + (Real.cos θ : ℂ)) * (Real.cos θ : ℂ) ^ 2) := by
    have hsq_id : (1 + q + q ^ 2 + q ^ 3) ^ 2 =
        q ^ 3 * ((q + q⁻¹ + 2) * (q + q⁻¹) ^ 2) := by
      field_simp [hq0]
      ring
    rw [hsq_id, hcos]
    push_cast
    ring
  have hnum : (1 + q + q ^ 2 + q ^ 3) ^ 4 =
      q ^ 6 * (64 * (1 + (Real.cos θ : ℂ)) ^ 2 * (Real.cos θ : ℂ) ^ 4) := by
    rw [show (1 + q + q ^ 2 + q ^ 3) ^ 4 = ((1 + q + q ^ 2 + q ^ 3) ^ 2) ^ 2 by ring, hnum_sq,
      mul_pow]
    ring
  have hden : q ^ 3 * (1 + q + q ^ 2) ^ 3 = q ^ 6 * (2 * (Real.cos θ : ℂ) + 1) ^ 3 := by
    have hden_id : 1 + q + q ^ 2 = q * (q + q⁻¹ + 1) := by
      field_simp [hq0]
      ring
    rw [hden_id, mul_pow, hcos]
    push_cast
    ring
  rw [hnum, hden]
  have hq6 : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
  have h1c : (2 * (Real.cos θ : ℂ) + 1) ≠ 0 := by exact_mod_cast h1
  push_cast
  field_simp [hq6, h1c]

end Case43Defs

/-! ### Reduced Real Polynomials `H32` and `H43` -/

section ReducedPolynomials

/-- Reduced real polynomial `H32 n` for the `(3, 2)` recurrence `P_n(1, w)`. -/
noncomputable def H32 (n : ℕ) : ℝ[X] :=
  ∑ d ∈ Finset.range (n / 2 - (n + 2) / 3 + 1),
    C ((-1 : ℝ) ^ ((n + 2) / 3 + d) *
      (Nat.choose ((n + 2) / 3 + d) ((2 * n) % 3 + 3 * d) : ℝ)) * X ^ d

/-- Unfolding identity for `H32`. -/
theorem H32_def (n : ℕ) :
    H32 n =
      ∑ d ∈ Finset.range (n / 2 - (n + 2) / 3 + 1),
        C ((-1 : ℝ) ^ ((n + 2) / 3 + d) *
          (Nat.choose ((n + 2) / 3 + d) ((2 * n) % 3 + 3 * d) : ℝ)) * X ^ d :=
  rfl

/-- Explicit coefficient formula for `H32 n`. -/
theorem H32_coeff (n d : ℕ) :
    (H32 n).coeff d =
      if d ≤ n / 2 - (n + 2) / 3 then
        (-1 : ℝ) ^ ((n + 2) / 3 + d) *
          (Nat.choose ((n + 2) / 3 + d) ((2 * n) % 3 + 3 * d) : ℝ)
      else 0 := by
  rw [H32_def, finsetSum_coeff]
  by_cases hd : d ≤ n / 2 - (n + 2) / 3
  · rw [ite_eq_left hd, Finset.sum_eq_single d]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hkd
      rw [coeff_C_mul_X_pow, ite_eq_right hkd.symm]
    · intro hd'
      exact (hd' (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k < n / 2 - (n + 2) / 3 + 1 := Finset.mem_range.mp hk
    have hne : d ≠ k := by omega
    rw [coeff_C_mul_X_pow, ite_eq_right hne]

private lemma three_mul_add_two_div_three (n : ℕ) :
    3 * ((n + 2) / 3) - n = (2 * n) % 3 := by
  omega

private lemma le_half_of_ne_one {n : ℕ} (hn : n ≠ 1) : (n + 2) / 3 ≤ n / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  · have h2 : 2 ≤ n := by omega
    omega

private lemma choose_H32_top_pos {n : ℕ} (hn : n ≠ 1) :
    0 < Nat.choose (n / 2) (3 * (n / 2) - n) := by
  refine Nat.choose_pos ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  · have h2 : 2 ≤ n := by omega
    omega

/-- Exact degree of `H32 n` when `n ≠ 1`. -/
theorem H32_natDegree {n : ℕ} (hn : n ≠ 1) :
    (H32 n).natDegree = n / 2 - (n + 2) / 3 := by
  set D : ℕ := n / 2 - (n + 2) / 3
  have hle : (H32 n).natDegree ≤ D := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [H32_coeff]
    exact ite_eq_right (not_le.mpr hN)
  have hD_le : D ≤ (H32 n).natDegree := by
    refine le_natDegree_of_ne_zero ?_
    rw [H32_coeff, ite_eq_left (le_refl D)]
    have hdiv : (n + 2) / 3 ≤ n / 2 := le_half_of_ne_one hn
    have h3 : n ≤ 3 * ((n + 2) / 3) := by omega
    have hm : (n + 2) / 3 + D = n / 2 := by omega
    have hj : (2 * n) % 3 + 3 * D = 3 * (n / 2) - n := by
      rw [← three_mul_add_two_div_three n]
      omega
    rw [hm, hj]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    exact Nat.cast_ne_zero.mpr (choose_H32_top_pos hn).ne'
  exact le_antisymm hle hD_le

/-- Leading coefficient of `H32 n` when `n ≠ 1`. -/
theorem H32_leadingCoeff {n : ℕ} (hn : n ≠ 1) :
    (H32 n).leadingCoeff =
      (-1 : ℝ) ^ (n / 2) * (Nat.choose (n / 2) (3 * (n / 2) - n) : ℝ) := by
  rw [leadingCoeff, H32_natDegree hn, H32_coeff, ite_eq_left le_rfl]
  have hdiv : (n + 2) / 3 ≤ n / 2 := le_half_of_ne_one hn
  have h3 : n ≤ 3 * ((n + 2) / 3) := by omega
  have hm : (n + 2) / 3 + (n / 2 - (n + 2) / 3) = n / 2 := by omega
  have hj : (2 * n) % 3 + 3 * (n / 2 - (n + 2) / 3) = 3 * (n / 2) - n := by
    rw [← three_mul_add_two_div_three n]
    omega
  rw [hm, hj]

/-- Nonvanishing of `H32 n` when `n ≠ 1`. -/
theorem H32_ne_zero {n : ℕ} (hn : n ≠ 1) : H32 n ≠ 0 := by
  intro h0
  have hlc := H32_leadingCoeff hn
  rw [h0, leadingCoeff_zero] at hlc
  have hne : (-1 : ℝ) ^ (n / 2) * (Nat.choose (n / 2) (3 * (n / 2) - n) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (choose_H32_top_pos hn).ne')
  exact hne hlc.symm

/-- Constant coefficient of `H32 n`. -/
theorem H32_coeff_zero (n : ℕ) :
    (H32 n).coeff 0 =
      (-1 : ℝ) ^ ((n + 2) / 3) * (Nat.choose ((n + 2) / 3) ((2 * n) % 3) : ℝ) := by
  rw [H32_coeff, ite_eq_left (Nat.zero_le _), add_zero, mul_zero, add_zero]

/-- Nonvanishing of `(H32 n).coeff 0` when `n ≠ 1`. -/
theorem H32_coeff_zero_ne_zero {n : ℕ} (hn : n ≠ 1) : (H32 n).coeff 0 ≠ 0 := by
  rw [H32_coeff_zero]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  have hpos : 0 < Nat.choose ((n + 2) / 3) ((2 * n) % 3) := by
    refine Nat.choose_pos ?_
    rcases (by omega : n = 0 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | h4
    · decide
    · decide
    · decide
    · omega
  exact Nat.cast_ne_zero.mpr hpos.ne'

/-- Evaluation identity expressing `threeTermRecSeq (1 : ℂ) w 3 2 n` in terms of `H32 n`. -/
theorem threeTermRecSeq_one_three_two_eq (w : ℂ) {n : ℕ} (hn : n ≠ 1) :
    threeTermRecSeq (1 : ℂ) w 3 2 n =
      w ^ ((2 * n) % 3) * ((H32 n).map Complex.ofRealHom).eval (w ^ 3) := by
  rw [threeTermRecSeq_eq_sum_binomial (1 : ℂ) w (by decide) (by decide) n]
  have hinner : ∀ m ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (m + 1),
        if j * 2 + (m - j) * 3 = n then
          (-1 : ℂ) ^ m * (Nat.choose m j : ℂ) * w ^ j * 1 ^ (m - j)
        else 0) =
      if 2 * m ≤ n ∧ n ≤ 3 * m then
        (-1 : ℂ) ^ m * (Nat.choose m (3 * m - n) : ℂ) * w ^ (3 * m - n)
      else 0 := by
    intro m _
    by_cases hcond : 2 * m ≤ n ∧ n ≤ 3 * m
    · rw [ite_eq_left hcond, Finset.sum_eq_single (3 * m - n)]
      · have heq : (3 * m - n) * 2 + (m - (3 * m - n)) * 3 = n := by omega
        rw [ite_eq_left heq, one_pow, mul_one]
      · intro j hj hne
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne' : ¬ (j * 2 + (m - j) * 3 = n) := by omega
        exact ite_eq_right hne'
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne' : ¬ (j * 2 + (m - j) * 3 = n) := by omega
      exact ite_eq_right hne'
  rw [Finset.sum_congr rfl hinner]
  have hdiv : (n + 2) / 3 ≤ n / 2 := le_half_of_ne_one hn
  set L : ℕ := (n + 2) / 3
  set R : ℕ := n / 2
  have hfilter : (∑ m ∈ Finset.range (n + 1),
      if 2 * m ≤ n ∧ n ≤ 3 * m then
        (-1 : ℂ) ^ m * (Nat.choose m (3 * m - n) : ℂ) * w ^ (3 * m - n)
      else 0) =
      ∑ d ∈ Finset.range (R - L + 1),
        (-1 : ℂ) ^ (L + d) * (Nat.choose (L + d) (3 * (L + d) - n) : ℂ) *
          w ^ (3 * (L + d) - n) := by
    rw [← Finset.sum_filter]
    let f : ℕ ↪ ℕ := ⟨fun d ↦ L + d, fun a b hab ↦ Nat.add_left_cancel hab⟩
    have hf : ∀ d, f d = L + d := fun _ ↦ rfl
    have hpred : (Finset.range (n + 1)).filter (fun m ↦ 2 * m ≤ n ∧ n ≤ 3 * m) =
        (Finset.range (R - L + 1)).map f := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, hf]
      constructor
      · rintro ⟨_, h1, h2⟩
        have hmL : L ≤ m := by dsimp [L]; omega
        have hmR : m ≤ R := by dsimp [R]; omega
        refine ⟨m - L, by omega, by omega⟩
      · rintro ⟨d, hd, rfl⟩
        have h1 : 2 * (L + d) ≤ n := by dsimp [L, R] at *; omega
        have h2 : n ≤ 3 * (L + d) := by dsimp [L] at *; omega
        exact ⟨by omega, h1, h2⟩
    rw [hpred, Finset.sum_map]
    simp only [hf]
  rw [hfilter, H32_def, Polynomial.map_sum, ← coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hj_eq : 3 * (L + d) - n = (2 * n) % 3 + 3 * d := by
    dsimp [L]
    rw [← three_mul_add_two_div_three n]
    have h3 : n ≤ 3 * ((n + 2) / 3) := by omega
    omega
  rw [hj_eq, pow_add (-1 : ℂ), pow_add w, pow_mul w 3 d, coe_evalRingHom, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_C, eval_pow, eval_X,
    map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

/-- Reduced real polynomial `H43 n` for the `(4, 3)` recurrence `P_n(1, w)`. -/
noncomputable def H43 (n : ℕ) : ℝ[X] :=
  ∑ d ∈ Finset.range (n / 3 - (n + 3) / 4 + 1),
    C ((-1 : ℝ) ^ ((n + 3) / 4 + d) *
      (Nat.choose ((n + 3) / 4 + d) ((3 * n) % 4 + 4 * d) : ℝ)) * X ^ d

/-- Unfolding identity for `H43`. -/
theorem H43_def (n : ℕ) :
    H43 n =
      ∑ d ∈ Finset.range (n / 3 - (n + 3) / 4 + 1),
        C ((-1 : ℝ) ^ ((n + 3) / 4 + d) *
          (Nat.choose ((n + 3) / 4 + d) ((3 * n) % 4 + 4 * d) : ℝ)) * X ^ d :=
  rfl

/-- Explicit coefficient formula for `H43 n`. -/
theorem H43_coeff (n d : ℕ) :
    (H43 n).coeff d =
      if d ≤ n / 3 - (n + 3) / 4 then
        (-1 : ℝ) ^ ((n + 3) / 4 + d) *
          (Nat.choose ((n + 3) / 4 + d) ((3 * n) % 4 + 4 * d) : ℝ)
      else 0 := by
  rw [H43_def, finsetSum_coeff]
  by_cases hd : d ≤ n / 3 - (n + 3) / 4
  · rw [ite_eq_left hd, Finset.sum_eq_single d]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hkd
      rw [coeff_C_mul_X_pow, ite_eq_right hkd.symm]
    · intro hd'
      exact (hd' (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k < n / 3 - (n + 3) / 4 + 1 := Finset.mem_range.mp hk
    have hne : d ≠ k := by omega
    rw [coeff_C_mul_X_pow, ite_eq_right hne]

private lemma four_mul_add_three_div_four (n : ℕ) :
    4 * ((n + 3) / 4) - n = (3 * n) % 4 := by
  omega

private lemma le_third_of_ne {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) :
    (n + 3) / 4 ≤ n / 3 := by
  rcases (by omega : n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n) with rfl | rfl | rfl | h6
  · decide
  · decide
  · decide
  · omega

private lemma choose_H43_top_pos {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) :
    0 < Nat.choose (n / 3) (4 * (n / 3) - n) := by
  refine Nat.choose_pos ?_
  rcases (by omega : n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n) with rfl | rfl | rfl | h6
  · decide
  · decide
  · decide
  · omega

/-- Exact degree of `H43 n` when `n ≠ 1`, `n ≠ 2`, and `n ≠ 5`. -/
theorem H43_natDegree {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) :
    (H43 n).natDegree = n / 3 - (n + 3) / 4 := by
  set D : ℕ := n / 3 - (n + 3) / 4
  have hle : (H43 n).natDegree ≤ D := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [H43_coeff]
    exact ite_eq_right (not_le.mpr hN)
  have hD_le : D ≤ (H43 n).natDegree := by
    refine le_natDegree_of_ne_zero ?_
    rw [H43_coeff, ite_eq_left (le_refl D)]
    have hdiv : (n + 3) / 4 ≤ n / 3 := le_third_of_ne hn
    have h4 : n ≤ 4 * ((n + 3) / 4) := by omega
    have hm : (n + 3) / 4 + D = n / 3 := by omega
    have hj : (3 * n) % 4 + 4 * D = 4 * (n / 3) - n := by
      rw [← four_mul_add_three_div_four n]
      omega
    rw [hm, hj]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    exact Nat.cast_ne_zero.mpr (choose_H43_top_pos hn).ne'
  exact le_antisymm hle hD_le

/-- Leading coefficient of `H43 n` when `n ≠ 1`, `n ≠ 2`, and `n ≠ 5`. -/
theorem H43_leadingCoeff {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) :
    (H43 n).leadingCoeff =
      (-1 : ℝ) ^ (n / 3) * (Nat.choose (n / 3) (4 * (n / 3) - n) : ℝ) := by
  rw [leadingCoeff, H43_natDegree hn, H43_coeff, ite_eq_left le_rfl]
  have hdiv : (n + 3) / 4 ≤ n / 3 := le_third_of_ne hn
  have h4 : n ≤ 4 * ((n + 3) / 4) := by omega
  have hm : (n + 3) / 4 + (n / 3 - (n + 3) / 4) = n / 3 := by omega
  have hj : (3 * n) % 4 + 4 * (n / 3 - (n + 3) / 4) = 4 * (n / 3) - n := by
    rw [← four_mul_add_three_div_four n]
    omega
  rw [hm, hj]

/-- Nonvanishing of `H43 n` when `n ≠ 1`, `n ≠ 2`, and `n ≠ 5`. -/
theorem H43_ne_zero {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) : H43 n ≠ 0 := by
  intro h0
  have hlc := H43_leadingCoeff hn
  rw [h0, leadingCoeff_zero] at hlc
  have hne : (-1 : ℝ) ^ (n / 3) * (Nat.choose (n / 3) (4 * (n / 3) - n) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (choose_H43_top_pos hn).ne')
  exact hne hlc.symm

/-- Constant coefficient of `H43 n`. -/
theorem H43_coeff_zero (n : ℕ) :
    (H43 n).coeff 0 =
      (-1 : ℝ) ^ ((n + 3) / 4) * (Nat.choose ((n + 3) / 4) ((3 * n) % 4) : ℝ) := by
  rw [H43_coeff, ite_eq_left (Nat.zero_le _), add_zero, mul_zero, add_zero]

/-- Nonvanishing of `(H43 n).coeff 0` when `n ≠ 1`, `n ≠ 2`, and `n ≠ 5`. -/
theorem H43_coeff_zero_ne_zero {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) : (H43 n).coeff 0 ≠ 0 := by
  rw [H43_coeff_zero]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  have hpos : 0 < Nat.choose ((n + 3) / 4) ((3 * n) % 4) := by
    refine Nat.choose_pos ?_
    rcases (by omega : n = 0 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n) with
      rfl | rfl | rfl | rfl | rfl | rfl | h9
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · omega
  exact Nat.cast_ne_zero.mpr hpos.ne'

/-- Evaluation identity expressing `threeTermRecSeq (1 : ℂ) w 4 3 n` in terms of `H43 n`. -/
theorem threeTermRecSeq_one_four_three_eq (w : ℂ) {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) :
    threeTermRecSeq (1 : ℂ) w 4 3 n =
      w ^ ((3 * n) % 4) * ((H43 n).map Complex.ofRealHom).eval (w ^ 4) := by
  rw [threeTermRecSeq_eq_sum_binomial (1 : ℂ) w (by decide) (by decide) n]
  have hinner : ∀ m ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (m + 1),
        if j * 3 + (m - j) * 4 = n then
          (-1 : ℂ) ^ m * (Nat.choose m j : ℂ) * w ^ j * 1 ^ (m - j)
        else 0) =
      if 3 * m ≤ n ∧ n ≤ 4 * m then
        (-1 : ℂ) ^ m * (Nat.choose m (4 * m - n) : ℂ) * w ^ (4 * m - n)
      else 0 := by
    intro m _
    by_cases hcond : 3 * m ≤ n ∧ n ≤ 4 * m
    · rw [ite_eq_left hcond, Finset.sum_eq_single (4 * m - n)]
      · have heq : (4 * m - n) * 3 + (m - (4 * m - n)) * 4 = n := by omega
        rw [ite_eq_left heq, one_pow, mul_one]
      · intro j hj hne
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne' : ¬ (j * 3 + (m - j) * 4 = n) := by omega
        exact ite_eq_right hne'
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne' : ¬ (j * 3 + (m - j) * 4 = n) := by omega
      exact ite_eq_right hne'
  rw [Finset.sum_congr rfl hinner]
  have hdiv : (n + 3) / 4 ≤ n / 3 := le_third_of_ne hn
  set L : ℕ := (n + 3) / 4
  set R : ℕ := n / 3
  have hfilter : (∑ m ∈ Finset.range (n + 1),
      if 3 * m ≤ n ∧ n ≤ 4 * m then
        (-1 : ℂ) ^ m * (Nat.choose m (4 * m - n) : ℂ) * w ^ (4 * m - n)
      else 0) =
      ∑ d ∈ Finset.range (R - L + 1),
        (-1 : ℂ) ^ (L + d) * (Nat.choose (L + d) (4 * (L + d) - n) : ℂ) *
          w ^ (4 * (L + d) - n) := by
    rw [← Finset.sum_filter]
    let f : ℕ ↪ ℕ := ⟨fun d ↦ L + d, fun a b hab ↦ Nat.add_left_cancel hab⟩
    have hf : ∀ d, f d = L + d := fun _ ↦ rfl
    have hpred : (Finset.range (n + 1)).filter (fun m ↦ 3 * m ≤ n ∧ n ≤ 4 * m) =
        (Finset.range (R - L + 1)).map f := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, hf]
      constructor
      · rintro ⟨_, h1, h2⟩
        have hmL : L ≤ m := by dsimp [L]; omega
        have hmR : m ≤ R := by dsimp [R]; omega
        refine ⟨m - L, by omega, by omega⟩
      · rintro ⟨d, hd, rfl⟩
        have h1 : 3 * (L + d) ≤ n := by dsimp [L, R] at *; omega
        have h2 : n ≤ 4 * (L + d) := by dsimp [L] at *; omega
        exact ⟨by omega, h1, h2⟩
    rw [hpred, Finset.sum_map]
    simp only [hf]
  rw [hfilter, H43_def, Polynomial.map_sum, ← coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hj_eq : 4 * (L + d) - n = (3 * n) % 4 + 4 * d := by
    dsimp [L]
    rw [← four_mul_add_three_div_four n]
    have h4 : n ≤ 4 * ((n + 3) / 4) := by omega
    omega
  rw [hj_eq, pow_add (-1 : ℂ), pow_add w, pow_mul w 4 d, coe_evalRingHom, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_C, eval_pow, eval_X,
    map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

end ReducedPolynomials

section VietaRemark

/-- Vieta remark following Lemma 7 (Remark 2): for `A₀ ≠ 0` and any root enumeration `t : Fin 3 → ℂ`
of `C A₀ * X ^ 3 + C B₀ * X ^ 2 + 1`, all roots `t i` are nonzero,
`t 0 * t 1 + t 0 * t 2 + t 1 * t 2 = 0`, and with `q₂ = t 1 / t 0`, `q₃ = t 2 / t 0`, `ξ₂ = q₂⁻¹`,
`ξ₃ = q₃⁻¹`, both `q₂ * q₃ + q₂ + q₃ = 0 ↔ ξ₂ + ξ₃ + 1 = 0` and `ξ₂ + ξ₃ + 1 = 0` hold. -/
theorem remark_kab1_vieta {A₀ B₀ : ℂ} (hA₀ : A₀ ≠ 0) {t : Fin 3 → ℂ}
    (ht : IsRootEnumeration (C A₀ * X ^ 3 + C B₀ * X ^ 2 + 1) t) :
    (∀ i : Fin 3, t i ≠ 0) ∧
      t 0 * t 1 + t 0 * t 2 + t 1 * t 2 = 0 ∧
      (let q₂ := t 1 / t 0; let q₃ := t 2 / t 0; let ξ₂ := q₂⁻¹; let ξ₃ := q₃⁻¹
       (q₂ * q₃ + q₂ + q₃ = 0 ↔ ξ₂ + ξ₃ + 1 = 0) ∧ ξ₂ + ξ₃ + 1 = 0) := by
  let P : ℂ[X] := C A₀ * X ^ 3 + C B₀ * X ^ 2 + 1
  have ht' : IsRootEnumeration P t := ht
  have hP_deg : P.natDegree = 3 := by
    refine le_antisymm (by dsimp [P]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    dsimp [P]
    simp only [coeff_C_mul_X_pow, coeff_one]
    norm_num
    exact hA₀
  have hP_lc : P.leadingCoeff = A₀ := by
    rw [leadingCoeff, hP_deg]
    dsimp [P]
    simp only [coeff_C_mul_X_pow, coeff_one]
    norm_num
  have hfac := ht'.eq_C_mul_prod_X_sub_C (by
    rw [Algebra.algebraMap_self, Polynomial.map_id, hP_deg, Fintype.card_fin])
  simp only [Algebra.algebraMap_self, Polynomial.map_id, hP_lc, Fin.prod_univ_three] at hfac
  have hprod_eq : C A₀ * ((X - C (t 0)) * (X - C (t 1)) * (X - C (t 2))) = P := by
    simpa [mul_assoc] using hfac.symm
  have hpoly3 : (X - C (t 0)) * (X - C (t 1)) * (X - C (t 2)) =
      X ^ 3 + C (-(t 0 + t 1 + t 2)) * X ^ 2 + C (t 0 * t 1 + t 0 * t 2 + t 1 * t 2) * X +
        C (-(t 0 * t 1 * t 2)) := by
    simp only [map_neg, map_add, map_mul]; ring
  have hprod_exp :
      C A₀ * X ^ 3 + C (A₀ * -(t 0 + t 1 + t 2)) * X ^ 2 +
          C (A₀ * (t 0 * t 1 + t 0 * t 2 + t 1 * t 2)) * X +
          C (A₀ * -(t 0 * t 1 * t 2)) = P := by
    rw [← hprod_eq, hpoly3]
    simp only [map_neg, map_add, map_mul]; ring
  have h0 : -(A₀ * (t 0 * t 1 * t 2)) = 1 := by
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hprod_exp
    dsimp [P] at hc
    simp only [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_one] at hc
    simpa [mul_neg] using hc
  have ht_ne : ∀ i : Fin 3, t i ≠ 0 := by
    intro i hi
    match i with
    | 0 => simp [hi] at h0
    | 1 => simp [hi] at h0
    | 2 => simp [hi] at h0
  have hE2 : t 0 * t 1 + t 0 * t 2 + t 1 * t 2 = 0 := by
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hprod_exp
    dsimp [P] at hc
    simp only [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_one] at hc
    have hmul : A₀ * (t 0 * t 1 + t 0 * t 2 + t 1 * t 2) = 0 := by simpa using hc
    exact (mul_eq_zero.mp hmul).resolve_left hA₀
  have hq2 : t 1 / t 0 ≠ 0 := div_ne_zero (ht_ne 1) (ht_ne 0)
  have hq3 : t 2 / t 0 ≠ 0 := div_ne_zero (ht_ne 2) (ht_ne 0)
  have hq_eq : (t 1 / t 0) * (t 2 / t 0) + (t 1 / t 0) + (t 2 / t 0) = 0 := by
    field_simp [ht_ne 0]
    linear_combination hE2
  have hrel : (t 1 / t 0) * (t 2 / t 0) + (t 1 / t 0) + (t 2 / t 0) =
      (t 1 / t 0) * (t 2 / t 0) * ((t 1 / t 0)⁻¹ + (t 2 / t 0)⁻¹ + 1) := by
    field_simp [ht_ne 0, ht_ne 1, ht_ne 2]; ring
  have hiff : (t 1 / t 0) * (t 2 / t 0) + (t 1 / t 0) + (t 2 / t 0) = 0 ↔
      (t 1 / t 0)⁻¹ + (t 2 / t 0)⁻¹ + 1 = 0 := by
    rw [hrel, mul_eq_zero, or_iff_right (mul_ne_zero hq2 hq3)]
  exact ⟨ht_ne, hE2, hiff, hiff.mp hq_eq⟩

end VietaRemark

end Papers.arxiv_1910_00278
