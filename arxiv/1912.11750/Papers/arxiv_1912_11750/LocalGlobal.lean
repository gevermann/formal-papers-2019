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

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_1912_11750.HasseInvariant

import PaperLib.NumberTheory.QuadraticForm.Meyer

/-!
# Hasse–Minkowski Bridge and Local Solvability for Diagonal Ternary Forms

Formalizes the local-to-global Hasse–Minkowski reduction and local solvability analysis of
Section 3 (`\label{Sec:Proof}`) of arXiv:1912.11750v5, together with auxiliary dyadic
local-solvability characterizations (`lemma_odd` and `lemma_even`):

1. **Diagonal ternary quadratic form and integer/rational equivalence**: `ternaryDiagForm a b c`
   on `ℚ³`, equivalence between nonzero integer and nonzero rational solutions, and the
   Hasse–Minkowski principle (`ternary_hasse_minkowski`) over `ℝ` and every `ℚ_p` via
   `PaperLib.QuadraticForm.not_anisotropic_of_isLocallyIsotropic_ternary_rat`.
2. **Real and odd-prime local solvability** (Section 3, lines 277–295): condition `(A)`
   guarantees a nonzero solution in `ℝ³` (`exists_nonzero_real_sol_of_not_all_same_sign`), and under
   condition `(B)` and pairwise coprimality of squarefree coefficients, `hasseInvariant p a b c = 1`
   at every odd prime `p`.
3. **Dyadic local obstructions supporting Section 3**: exact computation of
   `hasseInvariant 2 a b c` in the all-odd case and the `c = 2 c'` even case (`IsEvenExceptional`),
   yielding complete rational solvability characterizations `lemma_odd` and `lemma_even`.

## Main declarations

* `Papers.arxiv_1912_11750.ternaryDiagForm`,
  `Papers.arxiv_1912_11750.ternaryDiagForm_def`,
  `Papers.arxiv_1912_11750.ternaryDiagForm_apply`.
* `Papers.arxiv_1912_11750.exists_nonzero_int_sol_iff_rat`,
  `Papers.arxiv_1912_11750.exists_nonzero_rat_sol_iff_not_anisotropic`,
  `Papers.arxiv_1912_11750.ternary_hasse_minkowski`.
* `Papers.arxiv_1912_11750.exists_nonzero_real_sol_of_not_all_same_sign`,
  `Papers.arxiv_1912_11750.hasseInvariant_odd_prime_eq_one`.
* `Papers.arxiv_1912_11750.hasseInvariant_two_of_odd_iff`,
  `Papers.arxiv_1912_11750.IsEvenExceptional`,
  `Papers.arxiv_1912_11750.isEvenExceptional_def`,
  `Papers.arxiv_1912_11750.isEvenExceptional_iff`,
  `Papers.arxiv_1912_11750.hasseInvariant_two_of_even_eq`,
  `Papers.arxiv_1912_11750.hasseInvariant_two_of_even_iff`.
* `Papers.arxiv_1912_11750.lemma_odd`, `Papers.arxiv_1912_11750.lemma_even`.

## Source correspondence

* `main.tex` (Section 3, `\label{Sec:Proof}`):
  * Hasse–Minkowski reduction, real solvability under `(A)`, and odd primes `p ∣ abc` / `p ∤ abc`
    (lines 262–295): `ternary_hasse_minkowski`, `exists_nonzero_real_sol_of_not_all_same_sign`,
    `hasseInvariant_odd_prime_eq_one`.
  * Auxiliary dyadic characterizations supporting the `p = 2` proof in Section 3 (lines 298–366):
    `hasseInvariant_two_of_odd_iff`, `lemma_odd`, `IsEvenExceptional`,
    `hasseInvariant_two_of_even_eq`, `hasseInvariant_two_of_even_iff`, `lemma_even`.
-/

public section

namespace Papers.arxiv_1912_11750

open IsDedekindDomain NumberField

section GlobalLocalBridge

/-- The rational diagonal ternary quadratic form `a x₀² + b x₁² + c x₂²` on `Fin 3 → ℚ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ternaryDiagForm (a b c : ℤ) : _root_.QuadraticForm ℚ (Fin 3 → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ ![(a : ℚ), (b : ℚ), (c : ℚ)]

/-- Definitional unfolding of `ternaryDiagForm`. -/
theorem ternaryDiagForm_def (a b c : ℤ) :
    ternaryDiagForm a b c = QuadraticMap.weightedSumSquares ℚ ![(a : ℚ), (b : ℚ), (c : ℚ)] :=
  rfl

/-- Coordinate evaluation of `ternaryDiagForm`. -/
@[simp, grind =]
theorem ternaryDiagForm_apply (a b c : ℤ) (x : Fin 3 → ℚ) :
    ternaryDiagForm a b c x = (a : ℚ) * x 0 ^ 2 + (b : ℚ) * x 1 ^ 2 + (c : ℚ) * x 2 ^ 2 := by
  simp only [ternaryDiagForm_def, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul, pow_two]

/-- A diagonal ternary equation `a x² + b y² + c z² = 0` has a nonzero integer solution if and
only if it has a nonzero rational solution. -/
theorem exists_nonzero_int_sol_iff_rat (a b c : ℤ) :
    (∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) ↔
      ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 + (c : ℚ) * z ^ 2 = 0 := by
  constructor
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨x, y, z, ?_, ?_⟩
    · rcases hne with h | h | h
      · exact Or.inl (Int.cast_ne_zero.mpr h)
      · exact Or.inr (Or.inl (Int.cast_ne_zero.mpr h))
      · exact Or.inr (Or.inr (Int.cast_ne_zero.mpr h))
    · exact_mod_cast heq
  · rintro ⟨x, y, z, hne, heq⟩
    let D : ℕ := x.den * y.den * z.den
    have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let xi : ℤ := x.num * ((y.den * z.den : ℕ) : ℤ)
    let yi : ℤ := y.num * ((x.den * z.den : ℕ) : ℤ)
    let zi : ℤ := z.num * ((x.den * y.den : ℕ) : ℤ)
    have hxq : (xi : ℚ) = (D : ℚ) * x := by
      dsimp only [xi, D]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    have hyq : (yi : ℚ) = (D : ℚ) * y := by
      dsimp only [yi, D]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    have hzq : (zi : ℚ) = (D : ℚ) * z := by
      dsimp only [zi, D]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    refine ⟨xi, yi, zi, ?_, ?_⟩
    · rcases hne with h | h | h
      · exact Or.inl (Int.cast_ne_zero.mp (hxq ▸ mul_ne_zero hD_ne h))
      · exact Or.inr (Or.inl (Int.cast_ne_zero.mp (hyq ▸ mul_ne_zero hD_ne h)))
      · exact Or.inr (Or.inr (Int.cast_ne_zero.mp (hzq ▸ mul_ne_zero hD_ne h)))
    · have hq : ((a * xi ^ 2 + b * yi ^ 2 + c * zi ^ 2 : ℤ) : ℚ) = 0 := by
        push_cast
        rw [hxq, hyq, hzq]
        calc (a : ℚ) * ((D : ℚ) * x) ^ 2 + (b : ℚ) * ((D : ℚ) * y) ^ 2 +
              (c : ℚ) * ((D : ℚ) * z) ^ 2
            = (D : ℚ) ^ 2 * ((a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 + (c : ℚ) * z ^ 2) := by ring
          _ = 0 := by rw [heq, mul_zero]
      exact Int.cast_eq_zero.mp hq

/-- Equivalence between nonzero rational solutions of `a x² + b y² + c z² = 0` and isotropy of
`ternaryDiagForm a b c`. -/
theorem exists_nonzero_rat_sol_iff_not_anisotropic (a b c : ℤ) :
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 + (c : ℚ) * z ^ 2 = 0) ↔
      ¬ (ternaryDiagForm a b c).Anisotropic := by
  rw [QuadraticMap.not_anisotropic_iff_exists]
  constructor
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨![x, y, z], fun h0 ↦ ?_, ?_⟩
    · have h0' : x = 0 ∧ y = 0 ∧ z = 0 :=
        ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2⟩
      rcases hne with h | h | h
      · exact h h0'.1
      · exact h h0'.2.1
      · exact h h0'.2.2
    · simpa [ternaryDiagForm_apply] using heq
  · rintro ⟨v, hv0, hveq⟩
    refine ⟨v 0, v 1, v 2, ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      exact hv0 (funext fun i ↦ by fin_cases i <;> simp [hnot])
    · simpa [ternaryDiagForm_apply] using hveq

private lemma not_anisotropic_atFinitePlace_iff_padic_sol (a b c : ℤ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    ¬ ((ternaryDiagForm a b c).atFinitePlace v).Anisotropic ↔
      let p := Rat.HeightOneSpectrum.primesEquiv v
      have : Fact p.1.Prime := ⟨p.2⟩
      ∃ x y z : ℚ_[p.1], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ_[p.1]) * x ^ 2 + (b : ℚ_[p.1]) * y ^ 2 + (c : ℚ_[p.1]) * z ^ 2 = 0 := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact p.1.Prime := ⟨p.2⟩
  let e : v.adicCompletion ℚ ≃+* ℚ_[p.1] :=
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
  have he_form : ((ternaryDiagForm a b c).atFinitePlace v).IsometryEquiv
      (QuadraticMap.weightedSumSquares (v.adicCompletion ℚ) fun i ↦
        algebraMap ℚ (v.adicCompletion ℚ) (![(a : ℚ), (b : ℚ), (c : ℚ)] i)) :=
    QuadraticForm.atFinitePlaceWeightedSumSquares v ![(a : ℚ), (b : ℚ), (c : ℚ)]
  rw [QuadraticMap.Equivalent.anisotropic_iff ⟨he_form⟩, QuadraticMap.not_anisotropic_iff_exists]
  have he_int (z : ℤ) : e (algebraMap ℚ (v.adicCompletion ℚ) (z : ℚ)) = (z : ℚ_[p.1]) := by
    have h1 : algebraMap ℚ (v.adicCompletion ℚ) (z : ℚ) = (z : v.adicCompletion ℚ) := by simp
    rw [h1, map_intCast]
  have he_symm_int (z : ℤ) :
      e.symm (z : ℚ_[p.1]) = algebraMap ℚ (v.adicCompletion ℚ) (z : ℚ) := by
    have h1 : algebraMap ℚ (v.adicCompletion ℚ) (z : ℚ) = (z : v.adicCompletion ℚ) := by simp
    rw [h1, map_intCast]
  constructor
  · rintro ⟨w, hw0, hweq⟩
    refine ⟨e (w 0), e (w 1), e (w 2), ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      exact hw0 (funext fun i ↦ by fin_cases i <;> exact e.injective (by simp [hnot]))
    · have hsum : (a : v.adicCompletion ℚ) * w 0 ^ 2 + (b : v.adicCompletion ℚ) * w 1 ^ 2 +
          (c : v.adicCompletion ℚ) * w 2 ^ 2 = 0 := by
        simpa [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, pow_two, mul_assoc,
          add_assoc] using hweq
      have hmap := congrArg e hsum
      simpa [map_add, map_mul, map_pow, map_intCast, map_zero] using hmap
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨![e.symm x, e.symm y, e.symm z], fun h0 ↦ ?_, ?_⟩
    · have h0' : e.symm x = 0 ∧ e.symm y = 0 ∧ e.symm z = 0 :=
        ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2⟩
      rcases hne with h | h | h
      · exact h (e.symm.injective (by simp [h0'.1]))
      · exact h (e.symm.injective (by simp [h0'.2.1]))
      · exact h (e.symm.injective (by simp [h0'.2.2]))
    · have hmap := congrArg e.symm heq
      have hsum : (a : v.adicCompletion ℚ) * e.symm x ^ 2 +
          (b : v.adicCompletion ℚ) * e.symm y ^ 2 +
          (c : v.adicCompletion ℚ) * e.symm z ^ 2 = 0 := by
        simpa [map_add, map_mul, map_pow, map_intCast, map_zero] using hmap
      simpa [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, pow_two, mul_assoc,
        add_assoc] using hsum

private lemma not_anisotropic_atRealPlace_iff_real_sol (a b c : ℤ)
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    let _ : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.2).toAlgebra
    ¬ ((ternaryDiagForm a b c).atRealPlace w).Anisotropic ↔
      ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℝ) * x ^ 2 + (b : ℝ) * y ^ 2 + (c : ℝ) * z ^ 2 = 0 := by
  intro _
  have he_form : ((ternaryDiagForm a b c).atRealPlace w).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ fun i ↦
        InfinitePlace.embedding_of_isReal w.2 (![(a : ℚ), (b : ℚ), (c : ℚ)] i)) :=
    QuadraticForm.atRealPlaceWeightedSumSquares w ![(a : ℚ), (b : ℚ), (c : ℚ)]
  have hcoeff : (fun i : Fin 3 ↦
      InfinitePlace.embedding_of_isReal w.2 (![(a : ℚ), (b : ℚ), (c : ℚ)] i)) =
      ![(a : ℝ), (b : ℝ), (c : ℝ)] := by
    funext i
    fin_cases i <;> simp
  rw [QuadraticMap.Equivalent.anisotropic_iff ⟨he_form⟩, hcoeff,
    QuadraticMap.not_anisotropic_iff_exists]
  constructor
  · rintro ⟨v, hv0, hveq⟩
    refine ⟨v 0, v 1, v 2, ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      exact hv0 (funext fun i ↦ by fin_cases i <;> simp [hnot])
    · simpa [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, pow_two, mul_assoc,
        add_assoc] using hveq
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

/-- **Hasse–Minkowski principle for diagonal ternary forms over `ℚ`**: `a x² + b y² + c z² = 0`
has a nonzero solution in `ℚ³` if and only if it has a nonzero solution in `ℝ³` and in `ℚ_p³`
for every prime `p`. -/
theorem ternary_hasse_minkowski (a b c : ℤ) :
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 + (c : ℚ) * z ^ 2 = 0) ↔
      (∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℝ) * x ^ 2 + (b : ℝ) * y ^ 2 + (c : ℝ) * z ^ 2 = 0) ∧
      ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * y ^ 2 + (c : ℚ_[p]) * z ^ 2 = 0 := by
  rw [exists_nonzero_rat_sol_iff_not_anisotropic]
  constructor
  · intro hnot
    have hloc := (QuadraticForm.isLocallyIsotropic_iff _).mp
      (QuadraticForm.isLocallyIsotropic_of_not_anisotropic (ternaryDiagForm a b c) hnot)
    refine ⟨?_, fun p hp ↦ ?_⟩
    · let w : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
      let _ : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.2).toAlgebra
      exact (not_anisotropic_atRealPlace_iff_real_sol a b c w).mp (hloc.2 w)
    · let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩
      have hfin := hloc.1 v
      rw [not_anisotropic_atFinitePlace_iff_padic_sol] at hfin
      have hv_eq : (Rat.HeightOneSpectrum.primesEquiv v).1 = p :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hcast : ∀ (q : ℕ) [Fact q.Prime], q = p →
          (∃ x y z : ℚ_[q], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
            (a : ℚ_[q]) * x ^ 2 + (b : ℚ_[q]) * y ^ 2 + (c : ℚ_[q]) * z ^ 2 = 0) →
          ∃ x y z : ℚ_[p], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
            (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * y ^ 2 + (c : ℚ_[p]) * z ^ 2 = 0 := by
        intro q hq hqp hsol
        subst hqp
        convert hsol
      let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
      exact hcast _ hv_eq hfin
  · rintro ⟨hreal, hpadic⟩
    refine QuadraticForm.not_anisotropic_of_isLocallyIsotropic_ternary_rat
      (ternaryDiagForm a b c) (Module.finrank_fin_fun ℚ) ?_
    rw [QuadraticForm.isLocallyIsotropic_iff]
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · rw [not_anisotropic_atFinitePlace_iff_padic_sol]
      let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
      exact hpadic (Rat.HeightOneSpectrum.primesEquiv v).1
    · let _ : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.2).toAlgebra
      exact (not_anisotropic_atRealPlace_iff_real_sol a b c w).mpr hreal

end GlobalLocalBridge

section RealAndOddPrimes

private lemma exists_nonzero_real_sol_of_pos_neg {a b c : ℤ} (ha : 0 < a) (hb : b < 0) :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : ℝ) * x ^ 2 + (b : ℝ) * y ^ 2 + (c : ℝ) * z ^ 2 = 0 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < -b := by exact_mod_cast (by omega : 0 < -b)
  refine ⟨Real.sqrt (-b), Real.sqrt a, 0, Or.inr (Or.inl (Real.sqrt_pos.mpr ha').ne'), ?_⟩
  rw [Real.sq_sqrt hb'.le, Real.sq_sqrt ha'.le]
  ring

/-- Under condition `(A)` (not all of `a, b, c` have the same sign), `a x² + b y² + c z² = 0`
admits a nonzero real solution. -/
theorem exists_nonzero_real_sol_of_not_all_same_sign {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hA : ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0)) :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : ℝ) * x ^ 2 + (b : ℝ) * y ^ 2 + (c : ℝ) * z ^ 2 = 0 := by
  rcases ha.lt_or_gt with ha' | ha' <;> rcases hb.lt_or_gt with hb' | hb' <;>
    rcases hc.lt_or_gt with hc' | hc'
  · exact absurd ⟨ha', hb', hc'⟩ hA.2
  · obtain ⟨x, y, z, hne, heq⟩ := exists_nonzero_real_sol_of_pos_neg (c := b) hc' ha'
    exact ⟨y, z, x, by tauto, by linear_combination heq⟩
  · obtain ⟨x, y, z, hne, heq⟩ := exists_nonzero_real_sol_of_pos_neg (c := c) hb' ha'
    exact ⟨y, x, z, by tauto, by linear_combination heq⟩
  · obtain ⟨x, y, z, hne, heq⟩ := exists_nonzero_real_sol_of_pos_neg (c := c) hb' ha'
    exact ⟨y, x, z, by tauto, by linear_combination heq⟩
  · obtain ⟨x, y, z, hne, heq⟩ := exists_nonzero_real_sol_of_pos_neg (c := c) ha' hb'
    exact ⟨x, y, z, hne, heq⟩
  · obtain ⟨x, y, z, hne, heq⟩ := exists_nonzero_real_sol_of_pos_neg (c := c) ha' hb'
    exact ⟨x, y, z, hne, heq⟩
  · obtain ⟨x, y, z, hne, heq⟩ := exists_nonzero_real_sol_of_pos_neg (c := b) ha' hc'
    exact ⟨x, z, y, by tauto, by linear_combination heq⟩
  · exact absurd ⟨ha', hb', hc'⟩ hA.1

private lemma hasseInvariant_cycle (p : ℕ) [Fact p.Prime] {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hasseInvariant p a b c = hasseInvariant p b c a := by
  rw [hasseInvariant_def, hasseInvariant_def,
    intHilbertSymbol_comm p ha hb,
    intHilbertSymbol_comm p hb hc,
    intHilbertSymbol_comm p hc ha]
  ring

private lemma isCoprime_prime_of_not_dvd {p : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) : IsCoprime x (p : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hx (Int.ofNat_dvd_left.mpr hd)).symm

private lemma not_dvd_of_isCoprime_dvd {p : ℕ} (hp : p.Prime) {a c : ℤ}
    (hca : IsCoprime c a) (hpc : (p : ℤ) ∣ c) : ¬ (p : ℤ) ∣ a := by
  intro hpa
  rcases hca with ⟨u, v, huv⟩
  have hp1 : (p : ℤ) ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hpc u) (dvd_mul_of_dvd_right hpa v)
  exact hp.not_dvd_one (Int.natCast_dvd.mp (by simpa using hp1))

private lemma hasseInvariant_odd_prime_of_dvd_third {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hcsf : Squarefree c)
    (hbc : IsCoprime b c) (hca : IsCoprime c a) (hpc : (p : ℤ) ∣ c)
    (hmod : ∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c]) :
    hasseInvariant p a b c = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hpa : ¬ (p : ℤ) ∣ a := not_dvd_of_isCoprime_dvd hp hca hpc
  have hpb : ¬ (p : ℤ) ∣ b := not_dvd_of_isCoprime_dvd hp hbc.symm hpc
  have hp1 : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
    intro hd
    exact hp.not_dvd_one (Int.natCast_dvd.mp (by simpa using dvd_neg.mp hd))
  have hca_p : IsCoprime a (p : ℤ) := isCoprime_prime_of_not_dvd hp hpa
  have hcb_p : IsCoprime b (p : ℤ) := isCoprime_prime_of_not_dvd hp hpb
  have hcm1_p : IsCoprime (-1 : ℤ) (p : ℤ) := isCoprime_prime_of_not_dvd hp hp1
  have hab_p : IsCoprime (-a * b) (p : ℤ) := by
    rw [show (-a * b : ℤ) = (-1 * a) * b by ring]
    exact (hcm1_p.mul_left hca_p).mul_left hcb_p
  obtain ⟨c', hc'⟩ := hpc
  have hc'_ne : c' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc'
    exact hc hc'
  have hpc' : ¬ (p : ℤ) ∣ c' := by
    intro hd
    have hpp : (p : ℤ) * (p : ℤ) ∣ c := by
      rcases hd with ⟨k, hk⟩
      exact ⟨k, by rw [hc', hk]; ring⟩
    have hunit : IsUnit (p : ℤ) := hcsf (p : ℤ) hpp
    have hp1' : p = 1 := by
      have := Int.isUnit_iff_natAbs_eq.mp hunit
      simpa using this
    exact hp.ne_one hp1'
  have hcc'_p : IsCoprime c' (p : ℤ) := isCoprime_prime_of_not_dvd hp hpc'
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hm1_ne : (-1 : ℤ) ≠ 0 := by norm_num
  have hab_ne : -a * b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hb
  rw [hasseInvariant_def,
    intHilbertSymbol_eq_one_of_odd_prime hp3 hca_p hcm1_p,
    intHilbertSymbol_eq_one_of_odd_prime hp3 hcb_p hcm1_p,
    intHilbertSymbol_eq_one_of_odd_prime hp3 hca_p hcb_p,
    one_mul, one_mul, mul_one,
    intHilbertSymbol_comm p hb hc,
    ← intHilbertSymbol_mul_right p hc hm1_ne hb,
    ← intHilbertSymbol_mul_right p hc (mul_ne_zero hm1_ne hb) ha,
    show -1 * b * a = -a * b by ring,
    intHilbertSymbol_comm p hc hab_ne,
    hc', intHilbertSymbol_mul_right p hab_ne hp0 hc'_ne,
    intHilbertSymbol_eq_one_of_odd_prime hp3 hab_p hcc'_p, mul_one,
    intHilbertSymbol_prime_right_of_odd_prime hp3 hab_p]
  obtain ⟨f, hf⟩ := hmod
  have hf_p : -a * b ≡ f ^ 2 [ZMOD (p : ℤ)] := by
    have hd : c ∣ f ^ 2 - (-a * b) := Int.modEq_iff_dvd.mp hf
    exact Int.modEq_iff_dvd.mpr (dvd_trans ⟨c', hc'⟩ hd)
  have hf_not_dvd : ¬ (p : ℤ) ∣ f := by
    intro hpf
    have hpf2 : (p : ℤ) ∣ f ^ 2 := dvd_pow hpf (by norm_num)
    have hdiv : (p : ℤ) ∣ -a * b := by
      have hdvd : (p : ℤ) ∣ f ^ 2 - (-a * b) := Int.modEq_iff_dvd.mp hf_p
      have hsub := dvd_sub hpf2 hdvd
      simpa using hsub
    exact not_dvd_of_isCoprime_dvd hp hab_p.symm dvd_rfl hdiv
  have hfzmod : (f : ZMod p) ≠ 0 := by
    intro h0
    exact hf_not_dvd (by rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0)
  rw [legendreSym.mod, hf_p, ← legendreSym.mod]
  exact (legendreSym.eq_one_iff p (by simp [pow_ne_zero 2 hfzmod])).mpr
    ⟨(f : ZMod p), by simp [pow_two]⟩

/-- Under standing assumptions (`a, b, c` nonzero, squarefree, pairwise coprime) and condition
`(B)`, `hasseInvariant p a b c = 1` for every odd prime `p ≥ 3`. -/
theorem hasseInvariant_odd_prime_eq_one {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hasf : Squarefree a) (hbsf : Squarefree b) (hcsf : Squarefree c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a)
    (hB : (∃ d : ℤ, -b * c ≡ d ^ 2 [ZMOD a]) ∧
      (∃ e : ℤ, -c * a ≡ e ^ 2 [ZMOD b]) ∧
      (∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c]))
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    hasseInvariant p a b c = 1 := by
  have hp : p.Prime := Fact.out
  by_cases hpa : (p : ℤ) ∣ a
  · rw [hasseInvariant_cycle p ha hb hc]
    exact hasseInvariant_odd_prime_of_dvd_third hp3 hb hc ha hasf hca hab hpa hB.1
  · by_cases hpb : (p : ℤ) ∣ b
    · rw [hasseInvariant_cycle p ha hb hc, hasseInvariant_cycle p hb hc ha]
      exact hasseInvariant_odd_prime_of_dvd_third hp3 hc ha hb hbsf hab hbc hpb hB.2.1
    · by_cases hpc : (p : ℤ) ∣ c
      · exact hasseInvariant_odd_prime_of_dvd_third hp3 ha hb hc hcsf hbc hca hpc hB.2.2
      · have hp1 : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
          intro hd
          exact hp.not_dvd_one (Int.natCast_dvd.mp (by simpa using dvd_neg.mp hd))
        have hpa' := isCoprime_prime_of_not_dvd hp hpa
        have hpb' := isCoprime_prime_of_not_dvd hp hpb
        have hpc' := isCoprime_prime_of_not_dvd hp hpc
        have hp1' := isCoprime_prime_of_not_dvd hp hp1
        rw [hasseInvariant_def,
          intHilbertSymbol_eq_one_of_odd_prime hp3 hpa' hp1',
          intHilbertSymbol_eq_one_of_odd_prime hp3 hpb' hp1',
          intHilbertSymbol_eq_one_of_odd_prime hp3 hpc' hp1',
          intHilbertSymbol_eq_one_of_odd_prime hp3 hpa' hpb',
          intHilbertSymbol_eq_one_of_odd_prime hp3 hpb' hpc',
          intHilbertSymbol_eq_one_of_odd_prime hp3 hpc' hpa']
        norm_num

end RealAndOddPrimes

section DyadicCases

/-- The `16` exceptional dyadic residue classes modulo `4` and `8` when `c = 2 c'` is even. -/
@[expose, nolint defsWithUnderscore]
def IsEvenExceptional (a b c' : ℤ) : Prop :=
  (c' % 4 = 1 ∧
    ((a % 8 = 1 ∧ b % 8 = 1) ∨ (a % 8 = 1 ∧ b % 8 = 3) ∨
     (a % 8 = 3 ∧ b % 8 = 1) ∨ (a % 8 = 3 ∧ b % 8 = 7) ∨
     (a % 8 = 5 ∧ b % 8 = 5) ∨ (a % 8 = 5 ∧ b % 8 = 7) ∨
     (a % 8 = 7 ∧ b % 8 = 3) ∨ (a % 8 = 7 ∧ b % 8 = 5))) ∨
  (c' % 4 = 3 ∧
    ((a % 8 = 1 ∧ b % 8 = 3) ∨ (a % 8 = 1 ∧ b % 8 = 5) ∨
     (a % 8 = 3 ∧ b % 8 = 1) ∨ (a % 8 = 3 ∧ b % 8 = 3) ∨
     (a % 8 = 5 ∧ b % 8 = 1) ∨ (a % 8 = 5 ∧ b % 8 = 7) ∨
     (a % 8 = 7 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 7)))

/-- Definitional unfolding of `IsEvenExceptional`. -/
theorem isEvenExceptional_def (a b c' : ℤ) :
    IsEvenExceptional a b c' =
      ((c' % 4 = 1 ∧
        ((a % 8 = 1 ∧ b % 8 = 1) ∨ (a % 8 = 1 ∧ b % 8 = 3) ∨
         (a % 8 = 3 ∧ b % 8 = 1) ∨ (a % 8 = 3 ∧ b % 8 = 7) ∨
         (a % 8 = 5 ∧ b % 8 = 5) ∨ (a % 8 = 5 ∧ b % 8 = 7) ∨
         (a % 8 = 7 ∧ b % 8 = 3) ∨ (a % 8 = 7 ∧ b % 8 = 5))) ∨
       (c' % 4 = 3 ∧
        ((a % 8 = 1 ∧ b % 8 = 3) ∨ (a % 8 = 1 ∧ b % 8 = 5) ∨
         (a % 8 = 3 ∧ b % 8 = 1) ∨ (a % 8 = 3 ∧ b % 8 = 3) ∨
         (a % 8 = 5 ∧ b % 8 = 1) ∨ (a % 8 = 5 ∧ b % 8 = 7) ∨
         (a % 8 = 7 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 7)))) :=
  rfl

/-- Characterization of `IsEvenExceptional`. -/
@[simp, grind =]
theorem isEvenExceptional_iff (a b c' : ℤ) :
    IsEvenExceptional a b c' ↔
      (c' % 4 = 1 ∧
        ((a % 8 = 1 ∧ b % 8 = 1) ∨ (a % 8 = 1 ∧ b % 8 = 3) ∨
         (a % 8 = 3 ∧ b % 8 = 1) ∨ (a % 8 = 3 ∧ b % 8 = 7) ∨
         (a % 8 = 5 ∧ b % 8 = 5) ∨ (a % 8 = 5 ∧ b % 8 = 7) ∨
         (a % 8 = 7 ∧ b % 8 = 3) ∨ (a % 8 = 7 ∧ b % 8 = 5))) ∨
      (c' % 4 = 3 ∧
        ((a % 8 = 1 ∧ b % 8 = 3) ∨ (a % 8 = 1 ∧ b % 8 = 5) ∨
         (a % 8 = 3 ∧ b % 8 = 1) ∨ (a % 8 = 3 ∧ b % 8 = 3) ∨
         (a % 8 = 5 ∧ b % 8 = 1) ∨ (a % 8 = 5 ∧ b % 8 = 7) ∨
         (a % 8 = 7 ∧ b % 8 = 5) ∨ (a % 8 = 7 ∧ b % 8 = 7))) :=
  Iff.rfl

private def epsZMod (m : ℤ) : ZMod 2 := if m % 4 = 3 then 1 else 0
private def omegaZMod (m : ℤ) : ZMod 2 := if m % 8 = 3 ∨ m % 8 = 5 then 1 else 0

private lemma intHilbertSymbol_two_of_odd_eq_uzpow {m n : ℤ} (hm : Odd m) (hn : Odd n) :
    intHilbertSymbol 2 m n = (((-1 : ℤˣ) ^ (epsZMod m * epsZMod n) : ℤˣ) : ℤ) := by
  rw [intHilbertSymbol_two_of_odd_eq_ite hm hn]
  dsimp only [epsZMod]
  by_cases hm3 : m % 4 = 3 <;> by_cases hn3 : n % 4 = 3 <;> simp [hm3, hn3]

private lemma intHilbertSymbol_two_neg_one_eq_uzpow {m : ℤ} (hm : Odd m) :
    intHilbertSymbol 2 m (-1) = (((-1 : ℤˣ) ^ (epsZMod m) : ℤˣ) : ℤ) := by
  rw [intHilbertSymbol_two_of_odd_eq_uzpow hm ⟨-1, by norm_num⟩]
  have h1 : epsZMod (-1) = 1 := by simp [epsZMod]
  rw [h1, mul_one]

private lemma intHilbertSymbol_two_right_eq_uzpow {m : ℤ} (hm : Odd m) :
    intHilbertSymbol 2 m 2 = (((-1 : ℤˣ) ^ (omegaZMod m) : ℤˣ) : ℤ) := by
  rw [intHilbertSymbol_two_right_eq_ite hm]
  dsimp only [omegaZMod]
  by_cases hm8 : m % 8 = 3 ∨ m % 8 = 5 <;> simp [hm8]

private lemma uzpow_neg_one_eq_neg_one_iff (e : ZMod 2) :
    (((-1 : ℤˣ) ^ e : ℤˣ) : ℤ) = -1 ↔ e = 1 := by
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases e with rfl | rfl <;> decide

/-- For odd integers `a, b, c`, `hasseInvariant 2 a b c = -1` if and only if not all three are
congruent to `1 (mod 4)` and not all three are congruent to `3 (mod 4)`. -/
theorem hasseInvariant_two_of_odd_iff {a b c : ℤ}
    (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    hasseInvariant 2 a b c = -1 ↔
      ¬ ((a % 4 = 1 ∧ b % 4 = 1 ∧ c % 4 = 1) ∨ (a % 4 = 3 ∧ b % 4 = 3 ∧ c % 4 = 3)) := by
  rw [hasseInvariant_def,
    intHilbertSymbol_two_neg_one_eq_uzpow ha,
    intHilbertSymbol_two_neg_one_eq_uzpow hb,
    intHilbertSymbol_two_neg_one_eq_uzpow hc,
    intHilbertSymbol_two_of_odd_eq_uzpow ha hb,
    intHilbertSymbol_two_of_odd_eq_uzpow hb hc,
    intHilbertSymbol_two_of_odd_eq_uzpow hc ha]
  simp only [← Units.val_mul, ← uzpow_add, uzpow_neg_one_eq_neg_one_iff]
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by obtain ⟨k, hk⟩ := ha; omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by obtain ⟨k, hk⟩ := hb; omega
  have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by obtain ⟨k, hk⟩ := hc; omega
  dsimp only [epsZMod]
  rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4 <;> rcases hc4 with hc4 | hc4 <;>
    · rw [ha4, hb4, hc4]
      decide

/-- Explicit factorization of `hasseInvariant 2 a b c` when `a, b, c'` are odd and `c = 2 c'`. -/
theorem hasseInvariant_two_of_even_eq {a b c c' : ℤ}
    (ha : Odd a) (hb : Odd b) (hc' : Odd c') (hc_eq : c = 2 * c') :
    hasseInvariant 2 a b c =
      intHilbertSymbol 2 a (-1) * intHilbertSymbol 2 b (-1) * intHilbertSymbol 2 c' (-1) *
        intHilbertSymbol 2 a b * intHilbertSymbol 2 c' (a * b) *
        intHilbertSymbol 2 (a * b) 2 := by
  have ha0 : a ≠ 0 := by obtain ⟨k, hk⟩ := ha; omega
  have hb0 : b ≠ 0 := by obtain ⟨k, hk⟩ := hb; omega
  have hc'0 : c' ≠ 0 := by obtain ⟨k, hk⟩ := hc'; omega
  have h20 : (2 : ℤ) ≠ 0 := by norm_num
  have hm10 : (-1 : ℤ) ≠ 0 := by norm_num
  have h2m1 : intHilbertSymbol 2 2 (-1) = 1 := by
    rw [intHilbertSymbol_comm 2 h20 hm10, intHilbertSymbol_two_right_eq_ite ⟨-1, by norm_num⟩]
    simp
  rw [hc_eq, hasseInvariant_def,
    intHilbertSymbol_mul_left 2 h20 hc'0 hm10, h2m1, one_mul,
    intHilbertSymbol_mul_right 2 hb0 h20 hc'0,
    intHilbertSymbol_mul_left 2 h20 hc'0 ha0,
    intHilbertSymbol_comm 2 h20 ha0,
    intHilbertSymbol_comm 2 hb0 hc'0,
    intHilbertSymbol_mul_right 2 hc'0 ha0 hb0,
    intHilbertSymbol_mul_left 2 ha0 hb0 h20]
  ring

/-- For odd integers `a, b, c'` and `c = 2 c'`, `hasseInvariant 2 a b c = -1` if and only if
`¬ IsEvenExceptional a b c'`. -/
theorem hasseInvariant_two_of_even_iff {a b c c' : ℤ}
    (ha : Odd a) (hb : Odd b) (hc' : Odd c') (hc_eq : c = 2 * c') :
    hasseInvariant 2 a b c = -1 ↔ ¬ IsEvenExceptional a b c' := by
  have hab : Odd (a * b) := ha.mul hb
  rw [hasseInvariant_two_of_even_eq ha hb hc' hc_eq,
    intHilbertSymbol_two_neg_one_eq_uzpow ha,
    intHilbertSymbol_two_neg_one_eq_uzpow hb,
    intHilbertSymbol_two_neg_one_eq_uzpow hc',
    intHilbertSymbol_two_of_odd_eq_uzpow ha hb,
    intHilbertSymbol_two_of_odd_eq_uzpow hc' hab,
    intHilbertSymbol_two_right_eq_uzpow hab]
  have heps_mul : epsZMod (a * b) = epsZMod a + epsZMod b := by
    have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by obtain ⟨k, hk⟩ := ha; omega
    have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by obtain ⟨k, hk⟩ := hb; omega
    dsimp only [epsZMod]
    rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4 <;>
      have hm : (a * b) % 4 = (a % 4 * (b % 4)) % 4 := by rw [Int.mul_emod]
    all_goals
      rw [ha4, hb4] at hm
      norm_num at hm
      rw [hm, ha4, hb4]
      decide
  have homega_mul : omegaZMod (a * b) = omegaZMod a + omegaZMod b := by
    have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by obtain ⟨k, hk⟩ := ha; omega
    have hb8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by obtain ⟨k, hk⟩ := hb; omega
    dsimp only [omegaZMod]
    rcases ha8 with ha8 | ha8 | ha8 | ha8 <;> rcases hb8 with hb8 | hb8 | hb8 | hb8 <;>
      have hm : (a * b) % 8 = (a % 8 * (b % 8)) % 8 := by rw [Int.mul_emod]
    all_goals
      rw [ha8, hb8] at hm
      norm_num at hm
      rw [hm, ha8, hb8]
      decide
  rw [heps_mul, homega_mul]
  simp only [← Units.val_mul, ← uzpow_add, uzpow_neg_one_eq_neg_one_iff]
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by obtain ⟨k, hk⟩ := ha; omega
  have hb8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by obtain ⟨k, hk⟩ := hb; omega
  have hc'4 : c' % 4 = 1 ∨ c' % 4 = 3 := by obtain ⟨k, hk⟩ := hc'; omega
  have ha4 : a % 4 = (a % 8) % 4 := by omega
  have hb4 : b % 4 = (b % 8) % 4 := by omega
  dsimp only [epsZMod, omegaZMod]
  rw [isEvenExceptional_iff]
  rcases hc'4 with hc'4 | hc'4 <;> rcases ha8 with ha8 | ha8 | ha8 | ha8 <;>
    rcases hb8 with hb8 | hb8 | hb8 | hb8 <;>
    · rw [ha4, hb4, hc'4, ha8, hb8]
      decide

end DyadicCases

section MainLemmas

private lemma odd_of_squarefree_even_third {a b c c' : ℤ} (hcsf : Squarefree c)
    (hbc : IsCoprime b c) (hca : IsCoprime c a) (hc_eq : c = 2 * c') :
    Odd a ∧ Odd b ∧ Odd c' := by
  have hc'_odd : Odd c' := by
    rw [Int.odd_iff]
    by_contra hc'_even
    have h2 : (2 : ℤ) ∣ c' := by omega
    rcases h2 with ⟨k, hk⟩
    have h4 : (2 : ℤ) * 2 ∣ c := ⟨k, by rw [hc_eq, hk]; ring⟩
    have hu : IsUnit (2 : ℤ) := hcsf 2 h4
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have not_two_dvd_of_coprime {x : ℤ} (hx : IsCoprime x c) : ¬ (2 : ℤ) ∣ x := by
    intro h2x
    rcases hx with ⟨u, v, huv⟩
    have h21 : (2 : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right h2x u)
        (dvd_mul_of_dvd_right ⟨c', hc_eq⟩ v)
    omega
  refine ⟨Int.odd_iff.mpr (by have := not_two_dvd_of_coprime hca.symm; omega),
    Int.odd_iff.mpr (by have := not_two_dvd_of_coprime hbc; omega), hc'_odd⟩

/-- Under the standing assumptions (`a, b, c` nonzero, squarefree, pairwise coprime) and
conditions `(A)`–`(B)`, when `a, b, c` are all odd, `a x² + b y² + c z² = 0` has a nonzero
solution in `ℚ³` if and only if neither `a ≡ b ≡ c ≡ 1 (mod 4)` nor
`a ≡ b ≡ c ≡ 3 (mod 4)`. -/
theorem lemma_odd {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hasf : Squarefree a) (hbsf : Squarefree b) (hcsf : Squarefree c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a)
    (hA : ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0))
    (hB : (∃ d : ℤ, -b * c ≡ d ^ 2 [ZMOD a]) ∧
      (∃ e : ℤ, -c * a ≡ e ^ 2 [ZMOD b]) ∧
      (∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c]))
    (ha_odd : Odd a) (hb_odd : Odd b) (hc_odd : Odd c) :
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 + (c : ℚ) * z ^ 2 = 0) ↔
      ¬ ((a % 4 = 1 ∧ b % 4 = 1 ∧ c % 4 = 1) ∨ (a % 4 = 3 ∧ b % 4 = 3 ∧ c % 4 = 3)) := by
  rw [ternary_hasse_minkowski]
  constructor
  · rintro ⟨_, hpadic⟩
    have h2 : ∃ x y z : ℚ_[2], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ_[2]) * x ^ 2 + (b : ℚ_[2]) * y ^ 2 + (c : ℚ_[2]) * z ^ 2 = 0 := hpadic 2
    rw [hasseInvariant_eq_iff_exists_padic_sol 2 ha hb hc,
      intHilbertSymbol_neg_one_neg_one_of_eq_two] at h2
    exact (hasseInvariant_two_of_odd_iff ha_odd hb_odd hc_odd).mp h2
  · intro hnot
    refine ⟨exists_nonzero_real_sol_of_not_all_same_sign ha hb hc hA, fun p hp ↦ ?_⟩
    rw [hasseInvariant_eq_iff_exists_padic_sol p ha hb hc]
    by_cases hp2 : p = 2
    · subst hp2
      rw [intHilbertSymbol_neg_one_neg_one_of_eq_two]
      exact (hasseInvariant_two_of_odd_iff ha_odd hb_odd hc_odd).mpr hnot
    · have hp3 : 3 ≤ p := by
        have := hp.out.two_le
        omega
      rw [intHilbertSymbol_neg_one_neg_one_of_ne_two p hp2]
      exact hasseInvariant_odd_prime_eq_one ha hb hc hasf hbsf hcsf hab hbc hca hB p hp3

/-- Under the standing assumptions (`a, b, c` nonzero, squarefree, pairwise coprime) and
conditions `(A)`–`(B)`, when `c = 2 c'` is even, `a x² + b y² + c z² = 0` has a nonzero solution
in `ℚ³` if and only if `¬ IsEvenExceptional a b c'`. -/
theorem lemma_even {a b c c' : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hasf : Squarefree a) (hbsf : Squarefree b) (hcsf : Squarefree c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a)
    (hA : ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0))
    (hB : (∃ d : ℤ, -b * c ≡ d ^ 2 [ZMOD a]) ∧
      (∃ e : ℤ, -c * a ≡ e ^ 2 [ZMOD b]) ∧
      (∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c]))
    (hc_eq : c = 2 * c') :
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 + (c : ℚ) * z ^ 2 = 0) ↔
      ¬ IsEvenExceptional a b c' := by
  obtain ⟨ha_odd, hb_odd, hc'_odd⟩ := odd_of_squarefree_even_third hcsf hbc hca hc_eq
  rw [ternary_hasse_minkowski]
  constructor
  · rintro ⟨_, hpadic⟩
    have h2 : ∃ x y z : ℚ_[2], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ_[2]) * x ^ 2 + (b : ℚ_[2]) * y ^ 2 + (c : ℚ_[2]) * z ^ 2 = 0 := hpadic 2
    rw [hasseInvariant_eq_iff_exists_padic_sol 2 ha hb hc,
      intHilbertSymbol_neg_one_neg_one_of_eq_two] at h2
    exact (hasseInvariant_two_of_even_iff ha_odd hb_odd hc'_odd hc_eq).mp h2
  · intro hnot
    refine ⟨exists_nonzero_real_sol_of_not_all_same_sign ha hb hc hA, fun p hp ↦ ?_⟩
    rw [hasseInvariant_eq_iff_exists_padic_sol p ha hb hc]
    by_cases hp2 : p = 2
    · subst hp2
      rw [intHilbertSymbol_neg_one_neg_one_of_eq_two]
      exact (hasseInvariant_two_of_even_iff ha_odd hb_odd hc'_odd hc_eq).mpr hnot
    · have hp3 : 3 ≤ p := by
        have := hp.out.two_le
        omega
      rw [intHilbertSymbol_neg_one_neg_one_of_ne_two p hp2]
      exact hasseInvariant_odd_prime_eq_one ha hb hc hasf hbsf hcsf hab hbc hca hB p hp3

end MainLemmas

end Papers.arxiv_1912_11750
