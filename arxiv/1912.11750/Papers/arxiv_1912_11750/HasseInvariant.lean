module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, Bruce McOsker, "A new proof of
   Legendre's theorem on the Diophantine equation $ax^2+by^2+cz^2=0$", arXiv:1912.11750 (v5),
   https://arxiv.org/abs/1912.11750. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.HilbertSymbol.Basic

import TauCeti.Algebra.Ring.Int.Units
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# p-adic Hilbert Symbols and the Hasse Invariant for Diagonal Ternary Forms

Formalizes the Hilbert-symbol and Hasse-invariant part of Section 2 (`\label{Sec:Hasse&Jacobi}`) of
arXiv:1912.11750v5 on top of `TauCeti.hilbertSymbol` and `TauCeti`'s $p$-adic quadratic-form
infrastructure:

1. **Integer $p$-adic Hilbert symbol** `intHilbertSymbol`: equals $1$ when $m x^2 + n y^2 = 1$ has
   a solution in $\mathbb{Q}_p$ and $-1$ otherwise, bridged to `TauCeti.hilbertSymbol` on
   $\mathbb{Q}_p^\times$.
2. **Hasse invariant** `hasseInvariant` (`(2.1)`, `\label{Hasse}`):
   $S_p(f) = (a, -1)_p (b, -1)_p (c, -1)_p (a, b)_p (b, c)_p (c, a)_p$, proved equal to
   $(-1, -1)_p$ if and only if $a x^2 + b y^2 + c z^2 = 0$ has a nonzero solution in
   $\mathbb{Q}_p^3$.
3. **Hilbert-symbol computation rules** (Lemmas 2.1–2.3): symmetry, square invariance, diagonal
   rule, bimultiplicativity, odd-prime unit and Legendre-symbol evaluations, and dyadic formulas for
   $(m, 2)_2$ and $(m, n)_2$.

## Main declarations

* `Papers.arxiv_1912_11750.intHilbertSymbol`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_def`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_eq_tauCeti`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_neg_one_neg_one_of_eq_two`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_neg_one_neg_one_of_ne_two`.
* `Papers.arxiv_1912_11750.hasseInvariant`,
  `Papers.arxiv_1912_11750.hasseInvariant_def`,
  `Papers.arxiv_1912_11750.hasseInvariant_eq_iff_exists_padic_sol`,
  `Papers.arxiv_1912_11750.hasseInvariant_eq_iff_not_anisotropic`.
* `Papers.arxiv_1912_11750.intHilbertSymbol_comm`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_sq_right`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_self`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_mul_right`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_mul_left`.
* `Papers.arxiv_1912_11750.intHilbertSymbol_eq_one_of_odd_prime`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_prime_right_of_odd_prime`.
* `Papers.arxiv_1912_11750.intHilbertSymbol_two_right_eq_negOnePow`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_two_right_eq_ite`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_two_of_odd_eq_negOnePow`,
  `Papers.arxiv_1912_11750.intHilbertSymbol_two_of_odd_eq_ite`.

## Source correspondence

* `main.tex` (Section 2, `\label{Sec:Hasse&Jacobi}`):
  * Hilbert symbol definition (line 180): `intHilbertSymbol`, `intHilbertSymbol_eq_one_iff`,
    `intHilbertSymbol_eq_neg_one_iff`, `intHilbertSymbol_eq_tauCeti`.
  * Equation `(2.1)` (`\label{Hasse}`, lines 182–189): `hasseInvariant`, `hasseInvariant_def`,
    `hasseInvariant_eq_iff_exists_padic_sol`, `hasseInvariant_eq_iff_not_anisotropic`.
  * Lemma 2.1 (`\label{L1}`, `(1-a)`–`(1-c)`, lines 194–203): `intHilbertSymbol_comm`,
    `intHilbertSymbol_sq_right`, `intHilbertSymbol_self`, `intHilbertSymbol_mul_right`.
  * Lemma 2.2 (`\label{L2}`, `(2-a)`–`(2-b)`, lines 206–215):
    `intHilbertSymbol_eq_one_of_odd_prime`, `intHilbertSymbol_prime_right_of_odd_prime`.
  * Lemma 2.3 (`\label{L3}`, `(3-a)`–`(3-b)`, lines 218–230):
    `intHilbertSymbol_two_right_eq_negOnePow`, `intHilbertSymbol_two_right_eq_ite`,
    `intHilbertSymbol_two_of_odd_eq_negOnePow`, `intHilbertSymbol_two_of_odd_eq_ite`.
-/

public section

namespace Papers.arxiv_1912_11750

open TauCeti

section FieldBridge

private lemma hilbertSymbol_eq_one_iff_exists_sq_add_sq_eq_sq {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (a b : Fˣ) :
    hilbertSymbol a b = 1 ↔
      ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : F) * x ^ 2 + (b : F) * y ^ 2 = z ^ 2 := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  rw [hilbertSymbol_eq_one_iff]
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨v, 1, u, Or.inr (Or.inl one_ne_zero), ?_⟩
    linear_combination huv
  · rintro ⟨x, y, z, hne, heq⟩
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by
        intro hx0
        subst hx0
        have hz0 : z = 0 := by simpa using heq.symm
        rcases hne with h | h | h <;> contradiction
      have ha_sq : IsSquare a := by
        refine ⟨Units.mk0 (z / x) (fun hzx ↦ ?_), Units.ext ?_⟩
        · have hz0 : z = 0 := (div_eq_zero_iff.mp hzx).resolve_right hx
          have hax : (a : F) * x ^ 2 = 0 := by simpa [hz0] using heq
          exact mul_ne_zero a.ne_zero (pow_ne_zero 2 hx) hax
        · simp only [Units.val_mul, Units.val_mk0]
          field_simp
          linear_combination heq
      exact (hilbertSymbol_eq_one_iff a b).mp (hilbertSymbol_eq_one_of_isSquare_left ha_sq b)
    · refine ⟨z / y, x / y, ?_⟩
      field_simp
      linear_combination heq

private lemma exists_mul_sq_add_mul_sq_eq_one_iff_hilbertSymbol_eq_one {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (a b : Fˣ) :
    (∃ x y : F, (a : F) * x ^ 2 + (b : F) * y ^ 2 = 1) ↔ hilbertSymbol a b = 1 := by
  rw [hilbertSymbol_eq_one_iff_exists_sq_add_sq_eq_sq h2 a b]
  constructor
  · rintro ⟨x, y, hxy⟩
    exact ⟨x, y, 1, Or.inr (Or.inr one_ne_zero), by simpa only [one_pow] using hxy⟩
  · rintro ⟨x, y, z, hne, hxyz⟩
    by_cases hz : z = 0
    · subst hz
      have hy : y ≠ 0 := by
        intro hy0
        subst hy0
        have hx0 : x = 0 := by
          have : (a : F) * x ^ 2 = 0 := by simpa using hxyz
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left a.ne_zero)
        subst hx0
        rcases hne with h | h | h <;> exact h rfl
      have hx : x ≠ 0 := by
        intro hx0
        subst hx0
        have : (b : F) * y ^ 2 = 0 := by simpa using hxyz
        exact hy (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left b.ne_zero))
      set s : F := x / y
      have hs0 : s ≠ 0 := div_ne_zero hx hy
      have hs2 : -(b : F) / (a : F) = s ^ 2 := by
        dsimp only [s]
        field_simp [a.ne_zero, hy]
        linear_combination -hxyz
      refine ⟨((a : F)⁻¹ + 1) / 2, ((a : F)⁻¹ - 1) / (2 * s), ?_⟩
      have hba : (b : F) = -(a : F) * s ^ 2 := by
        field_simp [a.ne_zero] at hs2
        linear_combination -hs2
      rw [hba]
      field_simp [h2, a.ne_zero, hs0]
      ring
    · refine ⟨x / z, y / z, ?_⟩
      field_simp [hz]
      linear_combination hxyz

end FieldBridge

section IntegerHilbertSymbol

/-- For integers `m, n` and a prime `p`, `intHilbertSymbol p m n` equals `1` if `m x² + n y² = 1`
admits a solution `(x, y) ∈ ℚ_p²`, and `-1` otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def intHilbertSymbol (p : ℕ) [Fact p.Prime] (m n : ℤ) : ℤ :=
  let _ := Classical.propDecidable (∃ x y : ℚ_[p], (m : ℚ_[p]) * x ^ 2 + (n : ℚ_[p]) * y ^ 2 = 1)
  if ∃ x y : ℚ_[p], (m : ℚ_[p]) * x ^ 2 + (n : ℚ_[p]) * y ^ 2 = 1 then 1 else -1

/-- Definitional unfolding of `intHilbertSymbol`. -/
theorem intHilbertSymbol_def (p : ℕ) [Fact p.Prime] (m n : ℤ)
    [Decidable (∃ x y : ℚ_[p], (m : ℚ_[p]) * x ^ 2 + (n : ℚ_[p]) * y ^ 2 = 1)] :
    intHilbertSymbol p m n =
      if ∃ x y : ℚ_[p], (m : ℚ_[p]) * x ^ 2 + (n : ℚ_[p]) * y ^ 2 = 1 then 1 else -1 := by
  rw [intHilbertSymbol]
  split_ifs with h <;> simp

/-- `intHilbertSymbol p m n = 1` iff `m x² + n y² = 1` is solvable over `ℚ_p`. -/
@[simp, grind =]
theorem intHilbertSymbol_eq_one_iff (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    intHilbertSymbol p m n = 1 ↔ ∃ x y : ℚ_[p], (m : ℚ_[p]) * x ^ 2 + (n : ℚ_[p]) * y ^ 2 = 1 := by
  classical
  rw [intHilbertSymbol_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `intHilbertSymbol p m n = -1` iff `m x² + n y² = 1` has no solution over `ℚ_p`. -/
@[simp, grind =]
theorem intHilbertSymbol_eq_neg_one_iff (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    intHilbertSymbol p m n = -1 ↔
      ¬ ∃ x y : ℚ_[p], (m : ℚ_[p]) * x ^ 2 + (n : ℚ_[p]) * y ^ 2 = 1 := by
  classical
  rw [intHilbertSymbol_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `intHilbertSymbol p m n` takes only the values `1` or `-1`. -/
theorem intHilbertSymbol_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    intHilbertSymbol p m n = 1 ∨ intHilbertSymbol p m n = -1 := by
  classical
  rw [intHilbertSymbol_def]
  split_ifs <;> simp

/-- The square of `intHilbertSymbol p m n` is always `1`. -/
@[simp, grind =]
theorem intHilbertSymbol_sq (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    intHilbertSymbol p m n ^ 2 = 1 := by
  rcases intHilbertSymbol_eq_one_or_neg_one p m n with h | h <;> simp [h]

private noncomputable def padicIntUnit (p : ℕ) [Fact p.Prime] {m : ℤ} (hm : m ≠ 0) : ℚ_[p]ˣ :=
  Units.mk0 (m : ℚ_[p]) (Int.cast_ne_zero.mpr hm)

/-- For nonzero integers `m, n`, `intHilbertSymbol p m n` coincides with `TauCeti.hilbertSymbol`
over `ℚ_p`. -/
theorem intHilbertSymbol_eq_tauCeti (p : ℕ) [Fact p.Prime] {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    intHilbertSymbol p m n =
      (hilbertSymbol (Units.mk0 (m : ℚ_[p]) (Int.cast_ne_zero.mpr hm))
        (Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.mpr hn)) : ℤ) := by
  have hiff : (∃ x y : ℚ_[p], (m : ℚ_[p]) * x ^ 2 + (n : ℚ_[p]) * y ^ 2 = 1) ↔
      hilbertSymbol (Units.mk0 (m : ℚ_[p]) (Int.cast_ne_zero.mpr hm))
        (Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.mpr hn)) = 1 := by
    simpa [Units.val_mk0] using exists_mul_sq_add_mul_sq_eq_one_iff_hilbertSymbol_eq_one two_ne_zero
      (Units.mk0 (m : ℚ_[p]) (Int.cast_ne_zero.mpr hm))
      (Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.mpr hn))
  rcases Int.units_eq_one_or
      (hilbertSymbol (Units.mk0 (m : ℚ_[p]) (Int.cast_ne_zero.mpr hm))
        (Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.mpr hn))) with h | h
  · rw [h, Units.val_one, intHilbertSymbol_eq_one_iff]
    exact hiff.mpr h
  · rw [h, Units.val_neg, Units.val_one, intHilbertSymbol_eq_neg_one_iff]
    intro hsol
    have h1 := hiff.mp hsol
    rw [h] at h1
    exact absurd h1 (by decide)

private lemma padicIntUnit_neg_one (p : ℕ) [Fact p.Prime] :
    padicIntUnit p (by norm_num : (-1 : ℤ) ≠ 0) = (-1 : ℚ_[p]ˣ) := by
  ext
  simp [padicIntUnit]

private lemma padicIntUnit_mul (p : ℕ) [Fact p.Prime] {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    padicIntUnit p (mul_ne_zero hm hn) = padicIntUnit p hm * padicIntUnit p hn := by
  ext
  simp [padicIntUnit]

/-- At `p = 2`, the Hilbert symbol `(-1, -1)_2` equals `-1`. -/
@[simp, grind =]
theorem intHilbertSymbol_neg_one_neg_one_of_eq_two :
    intHilbertSymbol 2 (-1) (-1) = -1 := by
  rw [intHilbertSymbol_eq_tauCeti 2 (by norm_num) (by norm_num)]
  have hu : Units.mk0 ((-1 : ℤ) : ℚ_[2]) (Int.cast_ne_zero.mpr (by norm_num)) = (-1 : ℚ_[2]ˣ) :=
    Units.ext (by simp)
  rw [hu, hilbertSymbol_neg_one_neg_one_padicTwo]
  rfl

/-- At every odd prime `p ≠ 2`, the Hilbert symbol `(-1, -1)_p` equals `1`. -/
theorem intHilbertSymbol_neg_one_neg_one_of_ne_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    intHilbertSymbol p (-1) (-1) = 1 := by
  have hpndvd : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
    intro hd
    have h1 : p ∣ 1 := Int.natCast_dvd.mp (by simpa using dvd_neg.mp hd)
    exact (Fact.out : p.Prime).not_dvd_one h1
  rw [intHilbertSymbol_eq_tauCeti p (by norm_num) (by norm_num)]
  have htc := TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hp hpndvd hpndvd
  rw [htc]
  rfl

end IntegerHilbertSymbol

section HasseInvariant

/-- The Hasse invariant `S_p(f) = (a, -1)_p (b, -1)_p (c, -1)_p (a, b)_p (b, c)_p (c, a)_p` for
the diagonal ternary quadratic form `f(x, y, z) = a x² + b y² + c z²` at a prime `p`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hasseInvariant (p : ℕ) [Fact p.Prime] (a b c : ℤ) : ℤ :=
  intHilbertSymbol p a (-1) * intHilbertSymbol p b (-1) * intHilbertSymbol p c (-1) *
    intHilbertSymbol p a b * intHilbertSymbol p b c * intHilbertSymbol p c a

/-- Definitional unfolding of `hasseInvariant`. -/
theorem hasseInvariant_def (p : ℕ) [Fact p.Prime] (a b c : ℤ) :
    hasseInvariant p a b c =
      intHilbertSymbol p a (-1) * intHilbertSymbol p b (-1) * intHilbertSymbol p c (-1) *
        intHilbertSymbol p a b * intHilbertSymbol p b c * intHilbertSymbol p c a :=
  rfl

/-- For nonzero integers `a, b, c` and a prime `p`, the diagonal ternary form
`a x² + b y² + c z²` is isotropic over `ℚ_p` if and only if its Hasse invariant `S_p(f)` equals
`(-1, -1)_p`. -/
theorem hasseInvariant_eq_iff_not_anisotropic (p : ℕ) [Fact p.Prime] {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ (QuadraticMap.weightedSumSquares ℚ_[p] ![(a : ℚ_[p]), (b : ℚ_[p]), (c : ℚ_[p])]).Anisotropic ↔
      hasseInvariant p a b c = intHilbertSymbol p (-1) (-1) := by
  let _ : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
  let w : Fin 3 → ℚ_[p]ˣ := ![padicIntUnit p ha, padicIntUnit p hb, padicIntUnit p hc]
  have hw : (fun i : Fin 3 ↦ (w i : ℚ_[p])) = ![(a : ℚ_[p]), (b : ℚ_[p]), (c : ℚ_[p])] := by
    ext i
    fin_cases i <;> rfl
  have hpres : TauCeti.presentedForm ⟨3, w⟩ =
      QuadraticMap.weightedSumSquares ℚ_[p] ![(a : ℚ_[p]), (b : ℚ_[p]), (c : ℚ_[p])] := by
    rw [TauCeti.presentedForm_eq_weightedSumSquares_coe, hw]
  rw [← hpres, TauCeti.not_anisotropic_presentedForm_three_iff w]
  have h2 : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  have hneg_prod : -(w 0 * w 1 * w 2) = (-1 : ℚ_[p]ˣ) * w 0 * w 1 * w 2 := by
    simp [mul_assoc]
  rw [hneg_prod]
  simp only [hilbertSymbol_mul_right h2]
  have hcomm0 : hilbertSymbol (-1) (w 0) = hilbertSymbol (w 0) (-1) := hilbertSymbol_comm _ _
  have hcomm1 : hilbertSymbol (-1) (w 1) = hilbertSymbol (w 1) (-1) := hilbertSymbol_comm _ _
  have hcomm2 : hilbertSymbol (-1) (w 2) = hilbertSymbol (w 2) (-1) := hilbertSymbol_comm _ _
  have hcomm20 : hilbertSymbol (w 0) (w 2) = hilbertSymbol (w 2) (w 0) := hilbertSymbol_comm _ _
  have hs : (hasseInvariant p a b c = intHilbertSymbol p (-1) (-1)) ↔
      ((hilbertSymbol (w 0) (-1) * hilbertSymbol (w 1) (-1) * hilbertSymbol (w 2) (-1) *
        hilbertSymbol (w 0) (w 1) * hilbertSymbol (w 1) (w 2) * hilbertSymbol (w 2) (w 0) :
        ℤˣ) : ℤ) = ((hilbertSymbol (-1 : ℚ_[p]ˣ) (-1) : ℤˣ) : ℤ) := by
    rw [hasseInvariant_def,
      intHilbertSymbol_eq_tauCeti p ha (by norm_num),
      intHilbertSymbol_eq_tauCeti p hb (by norm_num),
      intHilbertSymbol_eq_tauCeti p hc (by norm_num),
      intHilbertSymbol_eq_tauCeti p ha hb,
      intHilbertSymbol_eq_tauCeti p hb hc,
      intHilbertSymbol_eq_tauCeti p hc ha,
      intHilbertSymbol_eq_tauCeti p (by norm_num) (by norm_num)]
    have hu0 : Units.mk0 (a : ℚ_[p]) (Int.cast_ne_zero.mpr ha) = w 0 := rfl
    have hu1 : Units.mk0 (b : ℚ_[p]) (Int.cast_ne_zero.mpr hb) = w 1 := rfl
    have hu2 : Units.mk0 (c : ℚ_[p]) (Int.cast_ne_zero.mpr hc) = w 2 := rfl
    have huneg : Units.mk0 ((-1 : ℤ) : ℚ_[p]) (Int.cast_ne_zero.mpr (by norm_num)) =
        (-1 : ℚ_[p]ˣ) := Units.ext (by simp)
    rw [hu0, hu1, hu2, huneg]
    push_cast
    rfl
  rw [hs, Units.val_inj]
  have h_iff : (hilbertSymbol (w 0) (w 1) * hilbertSymbol (w 0) (w 2) * hilbertSymbol (w 1) (w 2) =
      hilbertSymbol (-1 : ℚ_[p]ˣ) (-1) * hilbertSymbol (-1) (w 0) * hilbertSymbol (-1) (w 1) *
        hilbertSymbol (-1) (w 2)) ↔
      (hilbertSymbol (w 0) (-1) * hilbertSymbol (w 1) (-1) * hilbertSymbol (w 2) (-1) *
        hilbertSymbol (w 0) (w 1) * hilbertSymbol (w 1) (w 2) * hilbertSymbol (w 2) (w 0) =
        hilbertSymbol (-1 : ℚ_[p]ˣ) (-1)) := by
    rw [hcomm0, hcomm1, hcomm2, hcomm20]
    have key : hilbertSymbol (w 0) (w 1) * hilbertSymbol (w 2) (w 0) * hilbertSymbol (w 1) (w 2) *
        (hilbertSymbol (-1 : ℚ_[p]ˣ) (-1) * hilbertSymbol (w 0) (-1) * hilbertSymbol (w 1) (-1) *
          hilbertSymbol (w 2) (-1)) =
        hilbertSymbol (w 0) (-1) * hilbertSymbol (w 1) (-1) * hilbertSymbol (w 2) (-1) *
          hilbertSymbol (w 0) (w 1) * hilbertSymbol (w 1) (w 2) * hilbertSymbol (w 2) (w 0) *
          hilbertSymbol (-1 : ℚ_[p]ˣ) (-1) := by
      ac_rfl
    exact Int.units_eq_iff_eq_of_mul_eq_mul key
  exact h_iff

/-- For nonzero integers `a, b, c` and a prime `p`, `a x² + b y² + c z² = 0` has a nonzero solution
in `ℚ_p³` if and only if `hasseInvariant p a b c = intHilbertSymbol p (-1) (-1)`. -/
theorem hasseInvariant_eq_iff_exists_padic_sol (p : ℕ) [Fact p.Prime] {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∃ x y z : ℚ_[p], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * y ^ 2 + (c : ℚ_[p]) * z ^ 2 = 0) ↔
      hasseInvariant p a b c = intHilbertSymbol p (-1) (-1) := by
  rw [← hasseInvariant_eq_iff_not_anisotropic p ha hb hc,
    QuadraticMap.not_anisotropic_iff_exists]
  constructor
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨![x, y, z], fun h0 ↦ ?_, ?_⟩
    · have h0' : x = 0 ∧ y = 0 ∧ z = 0 :=
        ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2⟩
      rcases hne with h | h | h
      · exact h h0'.1
      · exact h h0'.2.1
      · exact h h0'.2.2
    · simpa [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, pow_two, mul_assoc,
        add_assoc] using heq
  · rintro ⟨v, hv0, hveq⟩
    refine ⟨v 0, v 1, v 2, ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      exact hv0 (funext fun i ↦ by fin_cases i <;> simp [hnot])
    · simpa [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, pow_two, mul_assoc,
        add_assoc] using hveq

end HasseInvariant

section BasicProperties

/-- Symmetry of the `p`-adic Hilbert symbol `(m, n)_p = (n, m)_p` for nonzero `m, n`. -/
theorem intHilbertSymbol_comm (p : ℕ) [Fact p.Prime] {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    intHilbertSymbol p m n = intHilbertSymbol p n m := by
  rw [intHilbertSymbol_eq_tauCeti p hm hn, intHilbertSymbol_eq_tauCeti p hn hm,
    hilbertSymbol_comm]

/-- A nonzero square in the second argument gives Hilbert symbol `(m, n²)_p = 1`. -/
theorem intHilbertSymbol_sq_right (p : ℕ) [Fact p.Prime] {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    intHilbertSymbol p m (n ^ 2) = 1 := by
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  rw [intHilbertSymbol_eq_tauCeti p hm hn2]
  have hsq : Units.mk0 ((n ^ 2 : ℤ) : ℚ_[p]) (Int.cast_ne_zero.mpr hn2) =
      1 * (Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.mpr hn)) ^ 2 := by
    ext
    simp
  rw [hsq, hilbertSymbol_mul_sq_right, hilbertSymbol_one_right]
  rfl

/-- Diagonal Hilbert symbol `(m, m)_p = (m, -1)_p` for nonzero `m`. -/
theorem intHilbertSymbol_self (p : ℕ) [Fact p.Prime] {m : ℤ} (hm : m ≠ 0) :
    intHilbertSymbol p m m = intHilbertSymbol p m (-1) := by
  rw [intHilbertSymbol_eq_tauCeti p hm hm,
    intHilbertSymbol_eq_tauCeti p hm (by norm_num)]
  have hu : Units.mk0 ((-1 : ℤ) : ℚ_[p]) (Int.cast_ne_zero.mpr (by norm_num)) = (-1 : ℚ_[p]ˣ) :=
    Units.ext (by simp)
  rw [hu, hilbertSymbol_self]

/-- Multiplicativity of the `p`-adic Hilbert symbol in the second argument for nonzero
`k, m, n`. -/
theorem intHilbertSymbol_mul_right (p : ℕ) [Fact p.Prime] {k m n : ℤ}
    (hk : k ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    intHilbertSymbol p k (m * n) = intHilbertSymbol p k m * intHilbertSymbol p k n := by
  rw [intHilbertSymbol_eq_tauCeti p hk (mul_ne_zero hm hn),
    intHilbertSymbol_eq_tauCeti p hk hm,
    intHilbertSymbol_eq_tauCeti p hk hn]
  have hmul : Units.mk0 (((m * n : ℤ) : ℚ_[p])) (Int.cast_ne_zero.mpr (mul_ne_zero hm hn)) =
      Units.mk0 (m : ℚ_[p]) (Int.cast_ne_zero.mpr hm) *
        Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.mpr hn) := by
    ext
    simp
  rw [hmul, hilbertSymbol_mul_right two_ne_zero, Units.val_mul]

/-- Multiplicativity of the `p`-adic Hilbert symbol in the first argument for nonzero
`k, m, n`. -/
theorem intHilbertSymbol_mul_left (p : ℕ) [Fact p.Prime] {k m n : ℤ}
    (hk : k ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    intHilbertSymbol p (k * m) n = intHilbertSymbol p k n * intHilbertSymbol p m n := by
  rw [intHilbertSymbol_comm p (mul_ne_zero hk hm) hn,
    intHilbertSymbol_mul_right p hn hk hm,
    intHilbertSymbol_comm p hn hk, intHilbertSymbol_comm p hn hm]

end BasicProperties

section OddPrimeEvaluations

private lemma not_dvd_of_isCoprime_prime {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm : IsCoprime m (p : ℤ)) : ¬ (p : ℤ) ∣ m := by
  intro hd
  rcases hm with ⟨a, b, hab⟩
  have hd1 : (p : ℤ) ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hd a) (dvd_mul_of_dvd_right dvd_rfl b)
  exact hp.not_dvd_one (Int.natCast_dvd.mp (by simpa using hd1))

private lemma ne_zero_of_isCoprime_prime {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm : IsCoprime m (p : ℤ)) : m ≠ 0 := by
  intro h0
  subst h0
  exact not_dvd_of_isCoprime_prime hp hm (dvd_zero (p : ℤ))

/-- For an odd prime `p ≥ 3` and integers `m, n` coprime to `p`, `(m, n)_p = 1`. -/
theorem intHilbertSymbol_eq_one_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {m n : ℤ} (hm : IsCoprime m (p : ℤ)) (hn : IsCoprime n (p : ℤ)) :
    intHilbertSymbol p m n = 1 := by
  have hprime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hm0 : m ≠ 0 := ne_zero_of_isCoprime_prime hprime hm
  have hn0 : n ≠ 0 := ne_zero_of_isCoprime_prime hprime hn
  have hmndvd : ¬ (p : ℤ) ∣ m := not_dvd_of_isCoprime_prime hprime hm
  have hnndvd : ¬ (p : ℤ) ∣ n := not_dvd_of_isCoprime_prime hprime hn
  rw [intHilbertSymbol_eq_tauCeti p hm0 hn0]
  have htc := TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hp2 hmndvd hnndvd
  rw [htc]
  rfl

/-- For an odd prime `p ≥ 3` and an integer `m` coprime to `p`, `(m, p)_p = (m / p)`. -/
theorem intHilbertSymbol_prime_right_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {m : ℤ} (hm : IsCoprime m (p : ℤ)) :
    intHilbertSymbol p m (p : ℤ) = legendreSym p m := by
  have hprime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hm0 : m ≠ 0 := ne_zero_of_isCoprime_prime hprime hm
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hprime.ne_zero
  have hmndvd : ¬ (p : ℤ) ∣ m := not_dvd_of_isCoprime_prime hprime hm
  rw [intHilbertSymbol_eq_tauCeti p hm0 hp0]
  have htc := TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym hp2 hmndvd
  have hu2 : Units.mk0 ((p : ℕ) : ℚ_[p]) (Nat.cast_ne_zero.mpr hprime.ne_zero) =
      Units.mk0 ((p : ℤ) : ℚ_[p]) (Int.cast_ne_zero.mpr hp0) := by
    ext
    simp
  rw [← hu2]
  exact htc

end OddPrimeEvaluations

section DyadicEvaluations

private lemma padicTwo_not_two_dvd_of_odd {m : ℤ} (hm : Odd m) : ¬ (2 : ℤ) ∣ m := by
  intro hd
  obtain ⟨k, hk⟩ := hm
  rw [hk] at hd
  omega

private lemma padicTwo_int_unit_eps {m : ℤ} (hm : Odd m) :
    serreEps (PadicInt.isUnit_intCast_iff.mpr (padicTwo_not_two_dvd_of_odd hm)).unit =
      if m % 4 = 3 then 1 else 0 := by
  set hu := PadicInt.isUnit_intCast_iff.mpr (padicTwo_not_two_dvd_of_odd hm)
  have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hto3 : PadicInt.toZModPow 3 (hu.unit : ℤ_[2]) = (m : ZMod (2 ^ 3)) := by
    rw [IsUnit.unit_spec, map_intCast]
  have hmod8 : (m : ZMod (2 ^ 3)) = ((m % 8 : ℤ) : ZMod (2 ^ 3)) := by
    have h8 : (m : ℤ) = 8 * (m / 8) + m % 8 := by omega
    conv_lhs => rw [h8]
    push_cast
    have : (8 : ZMod (2 ^ 3)) = 0 := by decide
    simp [this]
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0_iff := serreEps_eq_zero_iff hu.unit
  have h1_iff := serreEps_eq_one_iff hu.unit
  rw [hto3, hmod8] at h0_iff h1_iff
  rcases hcases (serreEps hu.unit) with h0 | h1
  · have hc := h0_iff.mp h0
    rw [h0]
    rcases hm8 with h | h | h | h <;> rw [h] at hc
    · rw [ite_eq_right (by omega)]
    · exact absurd hc (by decide)
    · rw [ite_eq_right (by omega)]
    · exact absurd hc (by decide)
  · have hc := h1_iff.mp h1
    rw [h1]
    rcases hm8 with h | h | h | h <;> rw [h] at hc
    · exact absurd hc (by decide)
    · rw [ite_eq_left (by omega)]
    · exact absurd hc (by decide)
    · rw [ite_eq_left (by omega)]

private lemma padicTwo_int_unit_omega {m : ℤ} (hm : Odd m) :
    serreOmega (PadicInt.isUnit_intCast_iff.mpr (padicTwo_not_two_dvd_of_odd hm)).unit =
      if m % 8 = 3 ∨ m % 8 = 5 then 1 else 0 := by
  set hu := PadicInt.isUnit_intCast_iff.mpr (padicTwo_not_two_dvd_of_odd hm)
  have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hto3 : PadicInt.toZModPow 3 (hu.unit : ℤ_[2]) = (m : ZMod (2 ^ 3)) := by
    rw [IsUnit.unit_spec, map_intCast]
  have hmod8 : (m : ZMod (2 ^ 3)) = ((m % 8 : ℤ) : ZMod (2 ^ 3)) := by
    have h8 : (m : ℤ) = 8 * (m / 8) + m % 8 := by omega
    conv_lhs => rw [h8]
    push_cast
    have : (8 : ZMod (2 ^ 3)) = 0 := by decide
    simp [this]
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0_iff := serreOmega_eq_zero_iff hu.unit
  have h1_iff := serreOmega_eq_one_iff hu.unit
  rw [hto3, hmod8] at h0_iff h1_iff
  rcases hcases (serreOmega hu.unit) with h0 | h1
  · have hc := h0_iff.mp h0
    rw [h0]
    rcases hm8 with h | h | h | h <;> rw [h] at hc
    · rw [ite_eq_right (by omega)]
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · rw [ite_eq_right (by omega)]
  · have hc := h1_iff.mp h1
    rw [h1]
    rcases hm8 with h | h | h | h <;> rw [h] at hc
    · exact absurd hc (by decide)
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_left (by omega)]
    · exact absurd hc (by decide)

private lemma odd_int_sq_sub_one_div_eight_negOnePow {m : ℤ} (hm : Odd m) :
    (((m ^ 2 - 1) / 8).negOnePow : ℤ) = if m % 8 = 3 ∨ m % 8 = 5 then -1 else 1 := by
  obtain ⟨q, r, hr0, hr8, hmq⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 8 ∧ m = 8 * q + r :=
    ⟨m / 8, m % 8, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by omega⟩
  have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hr_eq : r = m % 8 := by omega
  rw [hr_eq] at hmq
  have hdiv (c : ℤ) (hc : m ^ 2 - 1 = 8 * c) : (m ^ 2 - 1) / 8 = c := by
    rw [hc, Int.mul_ediv_cancel_left _ (by norm_num)]
  rcases hm8 with h | h | h | h <;> rw [h] at hmq
  · rw [hdiv (8 * q ^ 2 + 2 * q) (by rw [hmq]; ring),
      Int.negOnePow_even _ ⟨4 * q ^ 2 + q, by ring⟩]
    simp [h]
  · rw [hdiv (8 * q ^ 2 + 6 * q + 1) (by rw [hmq]; ring),
      Int.negOnePow_odd _ ⟨4 * q ^ 2 + 3 * q, by ring⟩]
    simp [h]
  · rw [hdiv (8 * q ^ 2 + 10 * q + 3) (by rw [hmq]; ring),
      Int.negOnePow_odd _ ⟨4 * q ^ 2 + 5 * q + 1, by ring⟩]
    simp [h]
  · rw [hdiv (8 * q ^ 2 + 14 * q + 6) (by rw [hmq]; ring),
      Int.negOnePow_even _ ⟨4 * q ^ 2 + 7 * q + 3, by ring⟩]
    simp [h]

/-- For every odd integer `m`, `(m, 2)_2 = -1` if `m ≡ 3, 5 (mod 8)` and `(m, 2)_2 = 1`
otherwise. -/
theorem intHilbertSymbol_two_right_eq_ite {m : ℤ} (hm : Odd m) :
    intHilbertSymbol 2 m 2 = if m % 8 = 3 ∨ m % 8 = 5 then -1 else 1 := by
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  set hu := PadicInt.isUnit_intCast_iff.mpr (padicTwo_not_two_dvd_of_odd hm)
  rw [intHilbertSymbol_eq_tauCeti 2 hm0 (by norm_num)]
  have hform := TauCeti.hilbertSymbol_padicTwo
    (a := Units.mk0 (m : ℚ_[2]) (Int.cast_ne_zero.mpr hm0))
    (b := Units.mk0 ((2 : ℤ) : ℚ_[2]) (Int.cast_ne_zero.mpr (by norm_num)))
    (α := 0) (β := 1) (u := hu.unit) (v := (1 : ℤ_[2]ˣ))
    (by simp [IsUnit.unit_spec]) (by simp)
  rw [hform, padicTwo_int_unit_omega hm]
  simp only [serreEps_one, mul_zero, serreOmega_one, Int.cast_zero, add_zero, zero_add,
    Int.cast_one, one_mul]
  split_ifs with h
  · simp
  · simp

/-- For every odd integer `m`, `(m, 2)_2 = (-1) ^ ((m² - 1) / 8)`. -/
theorem intHilbertSymbol_two_right_eq_negOnePow {m : ℤ} (hm : Odd m) :
    intHilbertSymbol 2 m 2 = (((m ^ 2 - 1) / 8).negOnePow : ℤ) := by
  rw [intHilbertSymbol_two_right_eq_ite hm, odd_int_sq_sub_one_div_eight_negOnePow hm]

/-- For odd integers `m, n`, `(m, n)_2 = -1` if `m ≡ n ≡ 3 (mod 4)` and `1` otherwise. -/
theorem intHilbertSymbol_two_of_odd_eq_ite {m n : ℤ} (hm : Odd m) (hn : Odd n) :
    intHilbertSymbol 2 m n = if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1 := by
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  have hn0 : n ≠ 0 := by obtain ⟨k, hk⟩ := hn; omega
  set hum := PadicInt.isUnit_intCast_iff.mpr (padicTwo_not_two_dvd_of_odd hm)
  set hun := PadicInt.isUnit_intCast_iff.mpr (padicTwo_not_two_dvd_of_odd hn)
  rw [intHilbertSymbol_eq_tauCeti 2 hm0 hn0]
  have hform := TauCeti.hilbertSymbol_padicTwo
    (a := Units.mk0 (m : ℚ_[2]) (Int.cast_ne_zero.mpr hm0))
    (b := Units.mk0 (n : ℚ_[2]) (Int.cast_ne_zero.mpr hn0))
    (α := 0) (β := 0) (u := hum.unit) (v := hun.unit)
    (by simp [IsUnit.unit_spec]) (by simp [IsUnit.unit_spec])
  rw [hform, padicTwo_int_unit_eps hm, padicTwo_int_unit_eps hn]
  simp only [Int.cast_zero, zero_mul, add_zero]
  by_cases hm3 : m % 4 = 3 <;> by_cases hn3 : n % 4 = 3 <;> simp [hm3, hn3]

/-- For odd integers `m, n`, `(m, n)_2 = (-1) ^ (((m - 1) / 2) * ((n - 1) / 2))`. -/
theorem intHilbertSymbol_two_of_odd_eq_negOnePow {m n : ℤ} (hm : Odd m) (hn : Odd n) :
    intHilbertSymbol 2 m n = ((((m - 1) / 2 * ((n - 1) / 2)).negOnePow : ℤˣ) : ℤ) := by
  rw [intHilbertSymbol_two_of_odd_eq_ite hm hn]
  have hm_even : Even (m - 1) := hm.sub_odd odd_one
  have hn_even : Even (n - 1) := hn.sub_odd odd_one
  obtain ⟨k, hk⟩ := hm_even
  obtain ⟨l, hl⟩ := hn_even
  have hmk : (m - 1) / 2 = k := by omega
  have hnl : (n - 1) / 2 = l := by omega
  rw [hmk, hnl]
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hm4 with hm4 | hm4 <;> rcases hn4 with hn4 | hn4
  · have hk_even : Even k := ⟨k / 2, by omega⟩
    rw [Int.negOnePow_even _ (hk_even.mul_right l)]
    simp [hm4, hn4]
  · have hk_even : Even k := ⟨k / 2, by omega⟩
    rw [Int.negOnePow_even _ (hk_even.mul_right l)]
    simp [hm4, hn4]
  · have hl_even : Even l := ⟨l / 2, by omega⟩
    rw [Int.negOnePow_even _ (hl_even.mul_left k)]
    simp [hm4, hn4]
  · have hk_odd : Odd k := ⟨(k - 1) / 2, by omega⟩
    have hl_odd : Odd l := ⟨(l - 1) / 2, by omega⟩
    rw [Int.negOnePow_odd _ (hk_odd.mul hl_odd)]
    simp [hm4, hn4]

end DyadicEvaluations

end Papers.arxiv_1912_11750
