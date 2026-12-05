module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Dular, "Cycles of Sums of Integers",
   arXiv:1905.01765, https://arxiv.org/abs/1905.01765. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_1905_01765.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Characterization of Tuples in a Cycle

This module formalizes Section 6 of Bruno Dular's *Cycles of Sums of Integers*
(`arXiv:1905.01765v2`, May 2020, *The Fibonacci Quarterly*, vol. 58 no. 2, 126–139),
characterizing `inCycleSet m n` (`𝒞_m^n`) across moduli and lengths.

All results are proved unconditionally under standard Lean axioms (`0` `sorry`,
`0` custom axioms).

## Main declarations

- `TMatrix`, `mulVec_TMatrix`, `toLin'_TMatrix`, `toMatrix_T`, `det_TMatrix`: standard-basis
  matrix representation of `T m n` and its determinant (`0` for even `n`, `2` for odd `n`).
- `bijective_T_of_odd`, `prop_cycles_nodd`: for odd `m > 2` and odd `n > 0`, `T m n` is
  bijective and `inCycleSet m n = Set.univ` (Proposition 6.1).
- `sigma`, `sigma_T_of_even`, `preimageEquiv_of_even`, `prop_cycles_neven`: the alternating
  component sum `sigma`, exact `m`-to-`1` preimage parametrization on `{a | sigma m n a = 0}`,
  and the cycle characterization `a ∈ inCycleSet m n ↔ sigma m n a = 0` when `m` is odd,
  `n > 0` is even, and `Nat.Coprime n m` (Proposition 6.2).
- `prop_cycles_2`, `range_T_two`, `ncard_preimage_T_two`: over `ZMod 2`, characterization of
  the image as zero-sum tuples, two preimages per element in the image, and characterization of
  `inCycleSet 2 n` for odd `n` (Proposition 6.3).
- `rEvenIndex`, `IsREvenTwo`, `thm_Lu`: Ludington–Young characterization of `inCycleSet 2 n`
  for `n = 2 ^ r * k` with `k` odd (Theorem 6.4).
- `sigmaJ`, `IsREvenOdd`, `thm_characterization`: odd-prime generalization characterizing
  `inCycleSet p n` for `p > 2` prime and even `n = p ^ r * k` with `r = n.factorization p`
  (Definition 6.5 and Theorem 6.6).
- `cor_card_inCycleSet`: cardinality `p ^ (n - p ^ r)` of `inCycleSet p n` (bonus corollary
  from the earlier May 2019 preprint, following directly from Theorems 6.4 and 6.6).

## Source correspondence

- Section 6 remarks (`main.tex`, lines 526–534): `inCycleSet_pow_two`, `TMatrix`,
  `toLin'_TMatrix`, `toMatrix_T`, `det_TMatrix`.
- Proposition 6.1 (`main.tex`, lines 535–537): `bijective_T_of_odd`, `prop_cycles_nodd`.
- Proposition 6.2 (`main.tex`, lines 544–546): `sigma`, `sigma_T_of_even`,
  `preimageEquiv_of_even`, `ncard_preimage_of_even`, `existsUnique_preimage_sigma_eq_zero`,
  `bijOn_T_sigma_eq_zero`, `prop_cycles_neven`.
- Proposition 6.3 (`main.tex`, lines 574–576): `range_T_two`, `ncard_preimage_T_two`,
  `mem_inCycleSet_two_of_odd`, `prop_cycles_2`.
- Theorem 6.4 (`main.tex`, lines 583–585): `rEvenIndex`, `IsREvenTwo`, `isREvenTwo_zero_iff`,
  `thm_Lu`.
- Definition 6.5 and Theorem 6.6 (`main.tex`, lines 589–595): `sigmaJ`, `IsREvenOdd`,
  `thm_characterization`.
- Bonus corollary (earlier May 2019 preprint, omitted in `arXiv:1905.01765v2`):
  `cor_card_inCycleSet`.
-/

@[expose] public section

namespace Papers.arxiv_1905_01765

open Matrix

/-! ### 1. Power-of-Two Case and Matrix Representation of `T` -/

/-- When both `m` and `n` are powers of `2`, the only tuple in `inCycleSet m n` is `0`. -/
theorem inCycleSet_pow_two (n l : ℕ) : inCycleSet (2 ^ n) (2 ^ l) = {0} :=
  inCycleSet_eq_singleton_zero_of_period_eq_one (pow_pos (by decide) n) (thm_power_two_period n l)

/-- The matrix representing `T m n` in the standard basis of `Fin n → ZMod m`. -/
def TMatrix (m n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) (ZMod m) :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0)

/-- Definitional characterization of `TMatrix`. -/
theorem TMatrix_def (m n : ℕ) [NeZero n] :
    TMatrix m n = Matrix.of fun i j => (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `TMatrix`. -/
@[simp, grind =]
theorem TMatrix_apply (m n : ℕ) [NeZero n] (i j : Fin n) :
    TMatrix m n i j = (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) :=
  rfl

/-- Multiplying `TMatrix m n` on the right by `a` agrees with `T m n a`. -/
@[simp]
theorem mulVec_TMatrix (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) :
    TMatrix m n *ᵥ a = T m n a := by
  ext i
  rw [Matrix.mulVec, dotProduct, T_apply]
  simp_rw [TMatrix_apply, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- The linear map associated to `TMatrix m n` equals `T m n`. -/
@[simp]
theorem toLin'_TMatrix (m n : ℕ) [NeZero n] :
    Matrix.toLin' (TMatrix m n) = T m n :=
  LinearMap.ext fun a => by rw [Matrix.toLin'_apply, mulVec_TMatrix]

/-- `LinearMap.toMatrix' (T m n)` equals `TMatrix m n`. -/
@[simp]
theorem toMatrix'_T (m n : ℕ) [NeZero n] :
    LinearMap.toMatrix' (T m n) = TMatrix m n := by
  rw [← toLin'_TMatrix m n, LinearMap.toMatrix'_toLin']

/-- The matrix of `T m n` in the standard basis `Pi.basisFun (ZMod m) (Fin n)` is `TMatrix m n`. -/
theorem toMatrix_T (m n : ℕ) [NeZero n] :
    LinearMap.toMatrix (Pi.basisFun (ZMod m) (Fin n)) (Pi.basisFun (ZMod m) (Fin n)) (T m n) =
      TMatrix m n := by
  rw [LinearMap.toMatrix_eq_toMatrix', toMatrix'_T]

private theorem fin_succ_ne_add_one_of_two_add {k : ℕ} (u : Fin (k + 1)) :
    (u.succ : Fin (k + 2)) ≠ u.succ + 1 := by
  intro h
  have hv := congr_arg Fin.val h
  rw [Fin.val_succ, Fin.val_add, Fin.val_succ, Fin.val_one'] at hv
  have h1 : 1 % (k + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1] at hv
  rcases lt_or_ge (u.val + 2) (k + 2) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : u.val + 2 = k + 2 := by omega
    rw [this, Nat.mod_self] at hv; omega

private theorem det_TMatrix_minor_zero (m k : ℕ) :
    ((TMatrix m (k + 2)).submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det = 1 := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod m) :=
    (TMatrix m (k + 2)).submatrix Fin.succ (0 : Fin (k + 2)).succAbove
  have hupper : B.IsUpperTriangular := by
    intro u v hvu
    have hvu' : v.val < u.val := hvu
    have hne1 : u.succ ≠ v.succ := fun h => by
      have hv := congr_arg Fin.val h; simp only [Fin.val_succ] at hv; omega
    have hne2 : v.succ ≠ u.succ + 1 := fun h => by
      have hv := congr_arg Fin.val h
      rw [Fin.val_succ, Fin.val_add, Fin.val_succ, Fin.val_one'] at hv
      rw [Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at hv
      rcases lt_or_ge (u.val + 2) (k + 2) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : u.val + 2 = k + 2 := by omega
        rw [this, Nat.mod_self] at hv; omega
    change TMatrix m (k + 2) u.succ ((0 : Fin (k + 2)).succAbove v) = 0
    rw [Fin.succAbove_zero, TMatrix_apply, ite_eq_right hne1, ite_eq_right hne2, zero_add]
  rw [Matrix.det_of_isUpperTriangular hupper]
  refine Finset.prod_eq_one fun u _ => ?_
  change TMatrix m (k + 2) u.succ ((0 : Fin (k + 2)).succAbove u) = 1
  rw [Fin.succAbove_zero, TMatrix_apply, ite_eq_left rfl,
    ite_eq_right (fin_succ_ne_add_one_of_two_add u), add_zero]

private theorem det_TMatrix_minor_one (m k : ℕ) :
    ((TMatrix m (k + 2)).submatrix Fin.succ (1 : Fin (k + 2)).succAbove).det =
      (-1 : ZMod m) ^ k := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod m) :=
    (TMatrix m (k + 2)).submatrix Fin.succ (1 : Fin (k + 2)).succAbove
  have h10 : (1 : Fin (k + 2)).succAbove 0 = 0 := by
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · simp
  rw [← Matrix.det_transpose B, Matrix.det_succ_row_zero Bᵀ]
  have hzero : ∀ u : Fin (k + 1), u ≠ Fin.last k →
      (-1 : ZMod m) ^ (u : ℕ) * Bᵀ 0 u * (Bᵀ.submatrix Fin.succ u.succAbove).det = 0 := by
    intro u hu
    have hu_lt : u.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ u.2) fun h => hu (Fin.ext h)
    have hne2 : (0 : Fin (k + 2)) ≠ u.succ + 1 := fun h => by
      have hv := congr_arg Fin.val h
      rw [Fin.val_zero, Fin.val_add, Fin.val_succ, Fin.val_one'] at hv
      rw [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.mod_eq_of_lt (by omega : u.val + 2 < k + 2)]
        at hv
      omega
    have hB : Bᵀ 0 u = 0 := by
      change TMatrix m (k + 2) u.succ ((1 : Fin (k + 2)).succAbove 0) = 0
      rw [h10, TMatrix_apply, ite_eq_right (Fin.succ_ne_zero u), ite_eq_right hne2, zero_add]
    rw [hB, mul_zero, zero_mul]
  rw [Finset.sum_eq_single (Fin.last k) (fun u _ hu => hzero u hu)
    (fun h => (h (Finset.mem_univ _)).elim)]
  have hBlast : Bᵀ 0 (Fin.last k) = 1 := by
    change TMatrix m (k + 2) (Fin.last k).succ ((1 : Fin (k + 2)).succAbove 0) = 1
    have heq2 : (0 : Fin (k + 2)) = (Fin.last k).succ + 1 := by
      ext
      simp
    rw [h10, TMatrix_apply, ite_eq_right (Fin.succ_ne_zero _), ite_eq_left heq2, zero_add]
  let C : Matrix (Fin k) (Fin k) (ZMod m) := Bᵀ.submatrix Fin.succ (Fin.last k).succAbove
  have hC_entry (p q : Fin k) : C p q = TMatrix m (k + 2) q.castSucc.succ p.succ.succ := by
    change TMatrix m (k + 2) ((Fin.last k).succAbove q).succ ((1 : Fin (k + 2)).succAbove p.succ) =
      _
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last q),
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
  have hC_upper : C.IsUpperTriangular := by
    intro p q hqp
    have hqp' : q.val < p.val := hqp
    rw [hC_entry, TMatrix_apply]
    have hne1 : q.castSucc.succ ≠ p.succ.succ := fun h => by
      have hv := congr_arg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
    have hne2 : p.succ.succ ≠ q.castSucc.succ + 1 := fun h => by
      have hv := congr_arg Fin.val h
      rw [Fin.val_succ, Fin.val_succ, Fin.val_add, Fin.val_succ, Fin.val_castSucc, Fin.val_one',
        Nat.mod_eq_of_lt (by omega : 1 < k + 2),
        Nat.mod_eq_of_lt (by omega : q.val + 2 < k + 2)] at hv
      omega
    rw [ite_eq_right hne1, ite_eq_right hne2, zero_add]
  have hC_det : C.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hC_upper]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [hC_entry, TMatrix_apply]
    have hne1 : p.castSucc.succ ≠ p.succ.succ := fun h => by
      have hv := congr_arg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
    have heq2 : p.succ.succ = p.castSucc.succ + 1 := by
      ext
      rw [Fin.val_succ, Fin.val_succ, Fin.val_add, Fin.val_succ, Fin.val_castSucc, Fin.val_one',
        Nat.mod_eq_of_lt (by omega : 1 < k + 2),
        Nat.mod_eq_of_lt (by omega : p.val + 2 < k + 2)]
    rw [ite_eq_right hne1, ite_eq_left heq2, zero_add]
  change (-1 : ZMod m) ^ (Fin.last k : ℕ) * Bᵀ 0 (Fin.last k) * C.det = (-1 : ZMod m) ^ k
  rw [Fin.val_last, hBlast, hC_det, mul_one, mul_one]

/-- The determinant of `TMatrix m n` is `0` when `n` is even and `2` when `n` is odd. -/
theorem det_TMatrix (m n : ℕ) [NeZero n] :
    (TMatrix m n).det = if Even n then 0 else 2 := by
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hn'
  rcases n' with _ | k
  · rw [Matrix.det_fin_one, TMatrix_apply, ite_eq_right (by decide : ¬ Even (0 + 1)),
      ite_eq_left rfl, ite_eq_left (Subsingleton.elim _ _)]
    norm_num
  · let A := TMatrix m (k + 2)
    change A.det = if Even (k + 2) then 0 else 2
    rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h01 : (0 : Fin (k + 2)) ≠ 1 := fun h => by
      have hv := congr_arg Fin.val h
      rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at hv
      omega
    have htail :
        ∑ j : Fin k, (-1 : ZMod m) ^ (j.succ.succ : ℕ) * A 0 j.succ.succ *
            (A.submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne2 : j.succ.succ ≠ (0 : Fin (k + 2)) + 1 := fun h => by
        have hv := congr_arg Fin.val h
        rw [Fin.val_succ, Fin.val_succ, Fin.val_add, Fin.val_zero, Fin.val_one',
          Nat.mod_eq_of_lt (by omega : 1 < k + 2), zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at hv
        omega
      have hA : A 0 j.succ.succ = 0 := by
        change TMatrix m (k + 2) 0 j.succ.succ = 0
        rw [TMatrix_apply, ite_eq_right (Fin.succ_ne_zero j.succ).symm, ite_eq_right hne2, zero_add]
      rw [hA, mul_zero, zero_mul]
    have hA00 : A 0 0 = 1 := by
      change TMatrix m (k + 2) 0 0 = 1
      rw [TMatrix_apply, zero_add, ite_eq_left rfl, ite_eq_right h01, add_zero]
    have hA01 : A 0 (Fin.succ 0) = 1 := by
      change TMatrix m (k + 2) 0 1 = 1
      rw [TMatrix_apply, zero_add, ite_eq_right h01, ite_eq_left rfl, zero_add]
    have hminor1 : (A.submatrix Fin.succ (Fin.succ (0 : Fin (k + 1))).succAbove).det =
        (-1 : ZMod m) ^ k := det_TMatrix_minor_one m k
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hA00, one_mul,
      det_TMatrix_minor_zero m k, hminor1]
    simp only [Fin.val_succ, Fin.val_zero, zero_add, pow_one, hA01, mul_one]
    have heven : Even (k + 2) ↔ Even k := by
      simp [Nat.even_add]
    by_cases hk : Even k
    · rw [ite_eq_left (heven.mpr hk), hk.neg_one_pow]; ring
    · rw [ite_eq_right (fun h => hk (heven.mp h)), (Nat.not_even_iff_odd.mp hk).neg_one_pow]; ring

/-! ### 2. Odd Lengths and Odd Moduli (Proposition 6.1) -/

private theorem bijective_of_isUnit_matrix {m n : ℕ} [NeZero n]
    (hunit : IsUnit (TMatrix m n)) :
    Function.Bijective (T m n) := by
  let A := TMatrix m n
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hmul' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  refine ⟨fun a b hab => ?_, fun a => ⟨A⁻¹ *ᵥ a, ?_⟩⟩
  · have h1 : A⁻¹ *ᵥ (A *ᵥ a) = A⁻¹ *ᵥ (A *ᵥ b) := by
      rw [mulVec_TMatrix, mulVec_TMatrix, hab]
    simpa [Matrix.mulVec_mulVec, hmul'] using h1
  · rw [← mulVec_TMatrix, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

private theorem mem_periodicPts_of_injOn_finite {α : Type*} [Finite α] {f : α → α} {S : Set α}
    (hmaps : Set.MapsTo f S S) (hinj : Set.InjOn f S) {x : α} (hx : x ∈ S) :
    x ∈ Function.periodicPts f := by
  let g : S → S := fun y => ⟨f y.1, hmaps y.2⟩
  have hginj : Function.Injective g := fun y₁ y₂ h =>
    Subtype.ext (hinj y₁.2 y₂.2 (congr_arg Subtype.val h))
  have hgiter (k : ℕ) (y : S) : (g^[k] y).1 = f^[k] y.1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => g^[k] ⟨x, hx⟩)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hstep : g^[i] ⟨x, hx⟩ = g^[i] (g^[j - i] ⟨x, hx⟩) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
  have hfix : g^[j - i] ⟨x, hx⟩ = ⟨x, hx⟩ := (hginj.iterate i hstep).symm
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
  dsimp [Function.IsPeriodicPt, Function.IsFixedPt]
  rw [← hgiter (j - i) ⟨x, hx⟩, hfix]

/-- When both `m` and `n` are odd, `T m n` is a bijection on `Fin n → ZMod m`. -/
theorem bijective_T_of_odd {m n : ℕ} [NeZero n] (hm : Odd m) (hn : Odd n) :
    Function.Bijective (T m n) := by
  have hdet : (TMatrix m n).det = 2 := by
    rw [det_TMatrix, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have hunit_det : IsUnit (TMatrix m n).det := by
    rw [hdet]
    simpa [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 m).mpr hcop
  exact bijective_of_isUnit_matrix ((Matrix.isUnit_iff_isUnit_det (TMatrix m n)).mpr hunit_det)

/-- When both `m` and `n` are odd, every tuple in `Fin n → ZMod m` belongs to a cycle. -/
theorem inCycleSet_eq_univ_of_odd {m n : ℕ} [NeZero n] (hm : Odd m) (hn : Odd n) :
    inCycleSet m n = Set.univ := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have hbij := bijective_T_of_odd hm hn
  ext a
  simp only [Set.mem_univ, iff_true]
  exact mem_periodicPts_of_injOn_finite (Set.mapsTo_univ _ _) hbij.injective.injOn
    (Set.mem_univ a)

/-- For odd `m > 2` and odd `n > 0`, `inCycleSet m n = Set.univ`. -/
theorem prop_cycles_nodd {m n : ℕ} [NeZero n] (hm2 : 2 < m) (hm : Odd m) (hn : Odd n) :
    inCycleSet m n = Set.univ := by
  have : NeZero m := ⟨by omega⟩
  have hbij := bijective_T_of_odd hm hn
  ext a
  simp only [Set.mem_univ, iff_true]
  exact mem_periodicPts_of_injOn_finite (Set.mapsTo_univ _ _) hbij.injective.injOn
    (Set.mem_univ a)

/-! ### 3. Alternating Sum and Even-Length Coprime Moduli (Proposition 6.2) -/

/-- The alternating sum `sigma m n a = ∑ i, (-1) ^ i.val * a i` in `ZMod m`. -/
def sigma (m n : ℕ) : (Fin n → ZMod m) →ₗ[ZMod m] ZMod m where
  toFun a := ∑ i : Fin n, (-1 : ZMod m) ^ i.val * a i
  map_add' a b := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Definitional characterization of `sigma`. -/
theorem sigma_def (m n : ℕ) (a : Fin n → ZMod m) :
    sigma m n a = ∑ i : Fin n, (-1 : ZMod m) ^ i.val * a i :=
  rfl

/-- Evaluation of `sigma`. -/
@[simp, grind =]
theorem sigma_apply (m n : ℕ) (a : Fin n → ZMod m) :
    sigma m n a = ∑ i : Fin n, (-1 : ZMod m) ^ i.val * a i :=
  rfl

/-- Additivity of `sigma`. -/
theorem sigma_add (m n : ℕ) (a b : Fin n → ZMod m) :
    sigma m n (a + b) = sigma m n a + sigma m n b :=
  map_add (sigma m n) a b

/-- Linearity of `sigma` with respect to scalar multiplication. -/
theorem sigma_smul (m n : ℕ) (c : ZMod m) (a : Fin n → ZMod m) :
    sigma m n (c • a) = c * sigma m n a :=
  map_smul (sigma m n) c a

private theorem odd_sub_one_of_even {n : ℕ} [NeZero n] (hn : Even n) : Odd (n - 1) := by
  rcases hn with ⟨q, rfl⟩
  rcases q with _ | q
  · exfalso; exact NeZero.ne 0 rfl
  · exact ⟨q, by omega⟩

private theorem neg_one_pow_fin_sub_one_of_even {R : Type*} [Ring R] {n : ℕ} [NeZero n]
    (hn : Even n) (j : Fin n) :
    (-1 : R) ^ (j - 1).val = - (-1 : R) ^ j.val := by
  by_cases hj : j = 0
  · subst hj
    have hj_val : ((0 : Fin n) - 1).val = n - 1 := by
      have hn2 : 1 < n := by
        rcases hn with ⟨q, hq⟩
        have := NeZero.pos n
        omega
      rw [zero_sub, Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt hn2,
        Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    rw [hj_val, Fin.val_zero, pow_zero]
    exact (odd_sub_one_of_even hn).neg_one_pow
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
    rw [Fin.val_sub_one_of_ne_zero hj]
    conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_neg_one, neg_neg]

/-- For even `n > 0`, `sigma m n (T m n a) = 0` for every tuple `a`. -/
theorem sigma_T_of_even {m n : ℕ} [NeZero n] (hn : Even n) (a : Fin n → ZMod m) :
    sigma m n (T m n a) = 0 := by
  rw [sigma_apply]
  simp_rw [T_apply, mul_add, Finset.sum_add_distrib]
  have hshift :
      (∑ i : Fin n, (-1 : ZMod m) ^ i.val * a (i + 1)) =
        - ∑ j : Fin n, (-1 : ZMod m) ^ j.val * a j := by
    rw [← Equiv.sum_comp (Equiv.subRight (1 : Fin n))]
    simp_rw [Equiv.subRight_apply, sub_add_cancel, neg_one_pow_fin_sub_one_of_even hn, neg_mul,
      Finset.sum_neg_distrib]
  rw [hshift, add_neg_cancel]

private theorem alternating_sum_T_telescope {m n : ℕ} [NeZero n]
    (x a : Fin n → ZMod m) (hT : T m n x = a) (k : ℕ) :
    ∑ i ∈ Finset.range k, (-1 : ZMod m) ^ i * a (Fin.ofNat n i) =
      x 0 - (-1 : ZMod m) ^ k * x (Fin.ofNat n k) := by
  induction k with
  | zero =>
    open Fin.NatCast in
    simp [Fin.ofNat_eq_cast]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have ha : a (Fin.ofNat n k) = x (Fin.ofNat n k) + x (Fin.ofNat n (k + 1)) := by
      rw [← hT, T_apply]
      congr 2
      open Fin.NatCast in
      simp [Fin.ofNat_eq_cast]
    rw [ha, pow_succ]
    ring

private theorem sum_fin_eq_sum_range_add_last {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (f : Fin n → M) :
    ∑ i : Fin n, f i =
      ∑ i ∈ Finset.range (n - 1), f (Fin.ofNat n i) +
        f ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  rw [← Fin.sum_congr' f hn_eq, Fin.sum_univ_castSucc]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (Fin.ofNat n i)) (n - 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext
  have hi : i.val < n := lt_of_lt_of_le i.2 (Nat.sub_le n 1)
  simp [Nat.mod_eq_of_lt hi]

/-- Candidate preimage of `a` under `T m n` parameterized by its `0`-th coordinate `c`. -/
def preimageCandidate (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) (c : ZMod m) :
    Fin n → ZMod m :=
  fun t => (-1 : ZMod m) ^ t.val *
    (c - ∑ i ∈ Finset.range t.val, (-1 : ZMod m) ^ i * a (Fin.ofNat n i))

/-- Entrywise evaluation of `preimageCandidate`. -/
@[simp, grind =]
theorem preimageCandidate_apply (m n : ℕ) [NeZero n] (a : Fin n → ZMod m) (c : ZMod m)
    (t : Fin n) :
    preimageCandidate m n a c t =
      (-1 : ZMod m) ^ t.val *
        (c - ∑ i ∈ Finset.range t.val, (-1 : ZMod m) ^ i * a (Fin.ofNat n i)) :=
  rfl

private theorem neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  simp

/-- For even `n > 0` and `sigma m n a = 0`, `preimageCandidate m n a c` maps to `a` under `T m n`.
-/
theorem T_preimageCandidate {m n : ℕ} [NeZero n] (hn : Even n)
    {a : Fin n → ZMod m} (ha : sigma m n a = 0) (c : ZMod m) :
    T m n (preimageCandidate m n a c) = a := by
  ext t
  rw [T_apply, preimageCandidate_apply, preimageCandidate_apply]
  by_cases hlast : t.val + 1 < n
  · have ht1 : (t + 1).val = t.val + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
      exact Nat.mod_eq_of_lt hlast
    have hft : Fin.ofNat n t.val = t := by
      open Fin.NatCast in
      simp [Fin.ofNat_eq_cast]
    rw [ht1, Finset.sum_range_succ, pow_succ, hft]
    have hsq : ((-1 : ZMod m) ^ t.val) * (-1 : ZMod m) ^ t.val = 1 := neg_one_pow_sq t.val
    calc
      (-1 : ZMod m) ^ t.val *
          (c - ∑ i ∈ Finset.range t.val, (-1 : ZMod m) ^ i * a (Fin.ofNat n i)) +
        ((-1 : ZMod m) ^ t.val * -1) *
          (c - (∑ i ∈ Finset.range t.val, (-1 : ZMod m) ^ i * a (Fin.ofNat n i) +
            (-1 : ZMod m) ^ t.val * a t))
        = ((-1 : ZMod m) ^ t.val * (-1 : ZMod m) ^ t.val) * a t := by ring
      _ = a t := by rw [hsq, one_mul]
  · have ht_val : t.val = n - 1 := by omega
    have hn2 : 1 < n := by
      rcases hn with ⟨q, hq⟩
      have := NeZero.pos n
      omega
    have ht1 : t + 1 = 0 := by
      ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn2, Fin.val_zero, ht_val,
        Nat.sub_add_cancel (NeZero.pos n), Nat.mod_self]
    rw [ht1, Fin.val_zero, pow_zero, Finset.sum_range_zero, sub_zero, one_mul]
    have hodd : Odd (n - 1) := odd_sub_one_of_even hn
    rw [ht_val, hodd.neg_one_pow]
    have hsig := sum_fin_eq_sum_range_add_last (fun i : Fin n => (-1 : ZMod m) ^ i.val * a i)
    rw [← sigma_apply m n a, ha] at hsig
    have hlast_eq : (⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ : Fin n) = t :=
      Fin.ext ht_val.symm
    rw [hlast_eq] at hsig
    simp only [Fin.val_ofNat, ht_val, hodd.neg_one_pow, neg_one_mul] at hsig
    have hsum_eq :
        ∑ i ∈ Finset.range (n - 1), (-1 : ZMod m) ^ (i % n) * a (Fin.ofNat n i) =
          ∑ i ∈ Finset.range (n - 1), (-1 : ZMod m) ^ i * a (Fin.ofNat n i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hsum_eq] at hsig
    calc
      -1 * (c - ∑ i ∈ Finset.range (n - 1), (-1 : ZMod m) ^ i * a (Fin.ofNat n i)) + c
        = ∑ i ∈ Finset.range (n - 1), (-1 : ZMod m) ^ i * a (Fin.ofNat n i) := by ring
      _ = a t := by
        calc
          ∑ i ∈ Finset.range (n - 1), (-1 : ZMod m) ^ i * a (Fin.ofNat n i)
            = (∑ i ∈ Finset.range (n - 1), (-1 : ZMod m) ^ i * a (Fin.ofNat n i) + -a t) +
                a t := by ring
          _ = 0 + a t := by rw [hsig]
          _ = a t := zero_add _

/-- For even `n > 0` and `sigma m n a = 0`, the preimages of `a` under `T m n` are parametrized
by `x 0 : ZMod m`. -/
def preimageEquiv_of_even {m n : ℕ} [NeZero n] (hn : Even n) {a : Fin n → ZMod m}
    (ha : sigma m n a = 0) :
    ZMod m ≃ {x : Fin n → ZMod m // T m n x = a} where
  toFun c := ⟨preimageCandidate m n a c, T_preimageCandidate hn ha c⟩
  invFun x := x.1 0
  left_inv c := by
    simp [preimageCandidate_apply]
  right_inv x := by
    ext t
    have htel := alternating_sum_T_telescope x.1 a x.2 t.val
    have hft : Fin.ofNat n t.val = t := by
      open Fin.NatCast in
      simp [Fin.ofNat_eq_cast]
    rw [hft] at htel
    calc
      preimageCandidate m n a (x.1 0) t
        = (-1 : ZMod m) ^ t.val * (x.1 0 - (x.1 0 - (-1 : ZMod m) ^ t.val * x.1 t)) := by
          rw [preimageCandidate_apply, htel]
      _ = ((-1 : ZMod m) ^ t.val * (-1 : ZMod m) ^ t.val) * x.1 t := by ring
      _ = x.1 t := by rw [neg_one_pow_sq, one_mul]

/-- For `m > 0`, even `n > 0`, and `sigma m n a = 0`, `a` has exactly `m` preimages under
`T m n`. -/
theorem ncard_preimage_of_even {m n : ℕ} [NeZero n] (hm : 0 < m) (hn : Even n)
    {a : Fin n → ZMod m} (ha : sigma m n a = 0) :
    {x : Fin n → ZMod m | T m n x = a}.ncard = m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hcard : Nat.card ↑{x : Fin n → ZMod m | T m n x = a} = Nat.card (ZMod m) :=
    Nat.card_congr (preimageEquiv_of_even hn ha).symm
  rw [← Nat.card_coe_set_eq, hcard, Nat.card_eq_fintype_card, ZMod.card]

private theorem sigma_preimageCandidate {m n : ℕ} [NeZero n] (a : Fin n → ZMod m) (c : ZMod m) :
    sigma m n (preimageCandidate m n a c) =
      (n : ZMod m) * c -
        ∑ t : Fin n, ∑ i ∈ Finset.range t.val, (-1 : ZMod m) ^ i * a (Fin.ofNat n i) := by
  rw [sigma_apply]
  have hterm (t : Fin n) :
      (-1 : ZMod m) ^ t.val * preimageCandidate m n a c t =
        c - ∑ i ∈ Finset.range t.val, (-1 : ZMod m) ^ i * a (Fin.ofNat n i) := by
    rw [preimageCandidate_apply, ← mul_assoc, neg_one_pow_sq, one_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- For even `n > 0` with `Nat.Coprime n m` and `sigma m n a = 0`, `a` has a unique preimage `x`
under `T m n` satisfying `sigma m n x = 0`. -/
theorem existsUnique_preimage_sigma_eq_zero {m n : ℕ} [NeZero n] (hn : Even n)
    (hcop : Nat.Coprime n m) {a : Fin n → ZMod m} (ha : sigma m n a = 0) :
    ∃! x : Fin n → ZMod m, T m n x = a ∧ sigma m n x = 0 := by
  let S : ZMod m :=
    ∑ t : Fin n, ∑ i ∈ Finset.range t.val, (-1 : ZMod m) ^ i * a (Fin.ofNat n i)
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n m).mpr hcop
  refine ⟨preimageCandidate m n a (↑(u⁻¹ : (ZMod m)ˣ) * S),
    ⟨T_preimageCandidate hn ha _, ?_⟩, ?_⟩
  · rw [sigma_preimageCandidate, ← hu]
    have hmul : (u : ZMod m) * (↑(u⁻¹ : (ZMod m)ˣ) * S) = S := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [hmul, sub_self]
  · rintro x ⟨hxT, hxsig⟩
    have hx_eq : preimageCandidate m n a (x 0) = x :=
      congr_arg Subtype.val ((preimageEquiv_of_even hn ha).right_inv ⟨x, hxT⟩)
    have hc : (n : ZMod m) * (x 0) = S := by
      have h1 := sigma_preimageCandidate a (x 0)
      rw [hx_eq, hxsig] at h1
      exact sub_eq_zero.mp h1.symm
    have hx0 : x 0 = ↑(u⁻¹ : (ZMod m)ˣ) * S := by
      calc
        x 0 = ↑(u⁻¹ : (ZMod m)ˣ) * ((u : ZMod m) * x 0) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑(u⁻¹ : (ZMod m)ˣ) * S := by rw [hu, hc]
    rw [← hx_eq, hx0]

/-- For even `n > 0` with `Nat.Coprime n m`, `T m n` restricts to a bijection on
`{a | sigma m n a = 0}`. -/
theorem bijOn_T_sigma_eq_zero {m n : ℕ} [NeZero n] (hn : Even n) (hcop : Nat.Coprime n m) :
    Set.BijOn (T m n) {a : Fin n → ZMod m | sigma m n a = 0}
      {a : Fin n → ZMod m | sigma m n a = 0} := by
  refine ⟨fun a _ => sigma_T_of_even hn a, ?_, ?_⟩
  · intro x hx y hy hxy
    have hu := existsUnique_preimage_sigma_eq_zero hn hcop (sigma_T_of_even hn x)
    exact hu.unique ⟨rfl, hx⟩ ⟨hxy.symm, hy⟩
  · intro a ha
    obtain ⟨x, ⟨hxT, hxsig⟩, _⟩ := existsUnique_preimage_sigma_eq_zero hn hcop ha
    exact ⟨x, hxsig, hxT⟩

/-- Every tuple in `inCycleSet m n` has `sigma m n a = 0` whenever `n > 0` is even. -/
theorem sigma_eq_zero_of_mem_inCycleSet {m n : ℕ} [NeZero n] (hn : Even n)
    {a : Fin n → ZMod m} (ha : a ∈ inCycleSet m n) :
    sigma m n a = 0 := by
  obtain ⟨P, hP, hPa⟩ := mem_inCycleSet_iff.mp ha
  rw [← hPa, ← Nat.add_sub_cancel' hP, Function.iterate_add_apply, Function.iterate_one]
  exact sigma_T_of_even hn ((T m n)^[P - 1] a)

/-- For even `n > 0` and `Nat.Coprime n m`, `a ∈ inCycleSet m n ↔ sigma m n a = 0`. -/
theorem mem_inCycleSet_iff_sigma_eq_zero_of_coprime {m n : ℕ} [NeZero n]
    (hn : Even n) (hcop : Nat.Coprime n m) (a : Fin n → ZMod m) :
    a ∈ inCycleSet m n ↔ sigma m n a = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Nat.coprime_zero_right] at hcop
    rw [hcop] at hn
    exact absurd hn (by decide)
  have : NeZero m := ⟨hm0⟩
  constructor
  · exact sigma_eq_zero_of_mem_inCycleSet hn
  · intro ha
    have hbij := bijOn_T_sigma_eq_zero (m := m) hn hcop
    exact mem_periodicPts_of_injOn_finite hbij.mapsTo hbij.injOn ha

/-- For odd `m` and even `n > 0` with `Nat.Coprime n m`, a tuple `a` belongs to a cycle
iff `sigma m n a = 0` (holding in particular for all odd `m > 2`). -/
theorem prop_cycles_neven {m n : ℕ} [NeZero n] (hm : Odd m) (hn : Even n)
    (hcop : Nat.Coprime n m) (a : Fin n → ZMod m) :
    a ∈ inCycleSet m n ↔ sigma m n a = 0 := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  constructor
  · exact sigma_eq_zero_of_mem_inCycleSet hn
  · intro ha
    have hbij := bijOn_T_sigma_eq_zero (m := m) hn hcop
    exact mem_periodicPts_of_injOn_finite hbij.mapsTo hbij.injOn ha

/-! ### 4. Modulo 2 Characterization (Proposition 6.3 and Theorem 6.4) -/

private theorem T_preimageCandidate_two {n : ℕ} [NeZero n] {a : Fin n → ZMod 2}
    (ha : sumComponents 2 n a = 0) (c : ZMod 2) :
    T 2 n (preimageCandidate 2 n a c) = a := by
  ext t
  rw [T_apply, preimageCandidate_apply, preimageCandidate_apply]
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  simp_rw [hneg1, one_pow, one_mul]
  by_cases hlast : t.val + 1 < n
  · have ht1 : (t + 1).val = t.val + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
      exact Nat.mod_eq_of_lt hlast
    have hft : Fin.ofNat n t.val = t := by
      open Fin.NatCast in
      simp [Fin.ofNat_eq_cast]
    rw [ht1, Finset.sum_range_succ, hft]
    set S := ∑ i ∈ Finset.range t.val, a (Fin.ofNat n i)
    calc
      (c - S) + (c - (S + a t))
        = (c + c) - (S + S) - a t := by ring
      _ = 0 - 0 - a t := by rw [CharTwo.add_self_eq_zero c, CharTwo.add_self_eq_zero S]
      _ = a t := by rw [sub_self, zero_sub, CharTwo.neg_eq]
  · have ht_val : t.val = n - 1 := by omega
    have ht1 : t + 1 = 0 := by
      rcases eq_or_ne n 1 with rfl | hn1
      · exact Subsingleton.elim _ _
      · ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Fin.val_zero, ht_val,
          Nat.sub_add_cancel (NeZero.pos n), Nat.mod_self]
    rw [ht1, Fin.val_zero, Finset.sum_range_zero, sub_zero, ht_val]
    have hsum := sum_fin_eq_sum_range_add_last a
    rw [← sumComponents_apply 2 n a, ha, show (⟨n - 1, _⟩ : Fin n) = t from Fin.ext ht_val.symm]
      at hsum
    have hS : ∑ i ∈ Finset.range (n - 1), a (Fin.ofNat n i) = a t := by
      calc
        ∑ i ∈ Finset.range (n - 1), a (Fin.ofNat n i)
          = (∑ i ∈ Finset.range (n - 1), a (Fin.ofNat n i) + a t) + a t := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = 0 + a t := by rw [← hsum]
        _ = a t := zero_add _
    calc
      (c - ∑ i ∈ Finset.range (n - 1), a (Fin.ofNat n i)) + c
        = (c + c) - a t := by rw [hS]; ring
      _ = 0 - a t := by rw [CharTwo.add_self_eq_zero]
      _ = a t := by rw [zero_sub, CharTwo.neg_eq]

private def preimageEquiv_two {n : ℕ} [NeZero n] {a : Fin n → ZMod 2}
    (ha : sumComponents 2 n a = 0) :
    ZMod 2 ≃ {x : Fin n → ZMod 2 // T 2 n x = a} where
  toFun c := ⟨preimageCandidate 2 n a c, T_preimageCandidate_two ha c⟩
  invFun x := x.1 0
  left_inv c := by
    simp [preimageCandidate_apply]
  right_inv x := by
    ext t
    have htel := alternating_sum_T_telescope x.1 a x.2 t.val
    have hneg1 : (-1 : ZMod 2) = 1 := by decide
    simp_rw [hneg1, one_pow, one_mul] at htel
    have hft : Fin.ofNat n t.val = t := by
      open Fin.NatCast in
      simp [Fin.ofNat_eq_cast]
    rw [hft] at htel
    dsimp only
    rw [preimageCandidate_apply]
    simp_rw [hneg1, one_pow, one_mul, htel]
    ring

/-- The image of `T 2 n` is `{a : Fin n → ZMod 2 | sumComponents 2 n a = 0}`. -/
theorem range_T_two (n : ℕ) [NeZero n] :
    Set.range (T 2 n) = {a : Fin n → ZMod 2 | sumComponents 2 n a = 0} := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    rw [Set.mem_ofPred_eq, sumComponents_T, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro ha
    exact ⟨preimageCandidate 2 n a 0, T_preimageCandidate_two ha 0⟩

/-- Every tuple in the image of `T 2 n` has exactly two preimages under `T 2 n`. -/
theorem ncard_preimage_T_two {n : ℕ} [NeZero n] {a : Fin n → ZMod 2}
    (ha : a ∈ Set.range (T 2 n)) :
    {x : Fin n → ZMod 2 | T 2 n x = a}.ncard = 2 := by
  rw [range_T_two] at ha
  have hcard : Nat.card ↑{x : Fin n → ZMod 2 | T 2 n x = a} = Nat.card (ZMod 2) :=
    Nat.card_congr (preimageEquiv_two ha).symm
  rw [← Nat.card_coe_set_eq, hcard, Nat.card_eq_fintype_card, ZMod.card]

/-- For odd `n`, a tuple in `Fin n → ZMod 2` belongs to a cycle iff its component sum is `0`. -/
theorem mem_inCycleSet_two_of_odd {n : ℕ} [NeZero n] (hn : Odd n) (a : Fin n → ZMod 2) :
    a ∈ inCycleSet 2 n ↔ sumComponents 2 n a = 0 := by
  constructor
  · intro ha
    obtain ⟨P, hP, hPa⟩ := mem_inCycleSet_iff.mp ha
    have hin : a ∈ Set.range (T 2 n) := by
      refine ⟨(T 2 n)^[P - 1] a, ?_⟩
      calc
        T 2 n ((T 2 n)^[P - 1] a) = (T 2 n)^[1] ((T 2 n)^[P - 1] a) := rfl
        _ = (T 2 n)^[1 + (P - 1)] a := (Function.iterate_add_apply (T 2 n) 1 (P - 1) a).symm
        _ = (T 2 n)^[P] a := by rw [Nat.add_sub_cancel' hP]
        _ = a := hPa
    rwa [range_T_two] at hin
  · intro ha
    let S : Set (Fin n → ZMod 2) := {b | sumComponents 2 n b = 0}
    have hmaps : Set.MapsTo (T 2 n) S S := fun b _ => by
      rw [Set.mem_ofPred_eq, sumComponents_T, show (2 : ZMod 2) = 0 by decide, zero_mul]
    have hinj : Set.InjOn (T 2 n) S := by
      intro x hx y hy hxy
      have hsub : T 2 n (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hsum_sub : sumComponents 2 n (x - y) = 0 := by
        rw [map_sub, show sumComponents 2 n x = 0 from hx, show sumComponents 2 n y = 0 from hy,
          sub_zero]
      have hconst (i : Fin n) : (x - y) i = (x - y) 0 := by
        have htel := alternating_sum_T_telescope (x - y) 0 hsub i.val
        have hneg1 : (-1 : ZMod 2) = 1 := by decide
        simp_rw [Pi.zero_apply, mul_zero, Finset.sum_const_zero, hneg1, one_pow, one_mul] at htel
        have hfi : Fin.ofNat n i.val = i := by
          open Fin.NatCast in
          simp [Fin.ofNat_eq_cast]
        rw [hfi] at htel
        exact (sub_eq_zero.mp htel.symm).symm
      have hsum_eq : sumComponents 2 n (x - y) = (n : ZMod 2) * (x - y) 0 := by
        rw [sumComponents_apply]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_two : (n : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).mpr hn
      rw [hsum_eq, hn_two, one_mul] at hsum_sub
      have hxy0 : x - y = 0 := by
        ext i
        rw [hconst i, hsum_sub, Pi.zero_apply]
      exact sub_eq_zero.mp hxy0
    exact mem_periodicPts_of_injOn_finite hmaps hinj ha

/-- Combined form of Proposition 6.3: image of `T 2 n`, preimage count `2`, and
cycle characterization for odd `n`. -/
theorem prop_cycles_2 (n : ℕ) [NeZero n] :
    Set.range (T 2 n) = {a : Fin n → ZMod 2 | sumComponents 2 n a = 0} ∧
      (∀ a ∈ Set.range (T 2 n), {x : Fin n → ZMod 2 | T 2 n x = a}.ncard = 2) ∧
        (Odd n → ∀ a : Fin n → ZMod 2, a ∈ inCycleSet 2 n ↔ sumComponents 2 n a = 0) :=
  ⟨range_T_two n, fun _ ha => ncard_preimage_T_two ha, fun hn => mem_inCycleSet_two_of_odd hn⟩

/-- Indexing helper `q ^ r * i + j : Fin n` when `n = q ^ r * k`. -/
def rEvenIndex {n : ℕ} (q r k : ℕ) (hn : n = q ^ r * k) (i : Fin k) (j : Fin (q ^ r)) : Fin n :=
  ⟨q ^ r * i.1 + j.1, by
    rw [hn]
    calc
      q ^ r * i.1 + j.1 < q ^ r * i.1 + q ^ r := Nat.add_lt_add_left j.2 _
      _ = q ^ r * (i.1 + 1) := by ring
      _ ≤ q ^ r * k := Nat.mul_le_mul_left _ i.2⟩

/-- Definitional characterization of `rEvenIndex`. -/
theorem rEvenIndex_def {n : ℕ} (q r k : ℕ) (hn : n = q ^ r * k) (i : Fin k) (j : Fin (q ^ r)) :
    (rEvenIndex q r k hn i j).val = q ^ r * i.1 + j.1 :=
  rfl

/-- Value of `rEvenIndex`. -/
@[simp, grind =]
theorem rEvenIndex_val {n : ℕ} (q r k : ℕ) (hn : n = q ^ r * k) (i : Fin k) (j : Fin (q ^ r)) :
    (rEvenIndex q r k hn i j).val = q ^ r * i.1 + j.1 :=
  rfl

/-- A tuple `a : Fin n → ZMod 2` (`n = 2 ^ r * k`) is `r`-even if for every residue `j < 2 ^ r`,
the sum of entries `a (2 ^ r * i + j)` for `0 ≤ i < k` vanishes modulo `2`. -/
def IsREvenTwo {n : ℕ} (r k : ℕ) (hn : n = 2 ^ r * k) (a : Fin n → ZMod 2) : Prop :=
  ∀ j : Fin (2 ^ r), ∑ i : Fin k, a (rEvenIndex 2 r k hn i j) = 0

/-- Definitional characterization of `IsREvenTwo`. -/
theorem isREvenTwo_def {n : ℕ} (r k : ℕ) (hn : n = 2 ^ r * k) (a : Fin n → ZMod 2) :
    IsREvenTwo r k hn a ↔ ∀ j : Fin (2 ^ r), ∑ i : Fin k, a (rEvenIndex 2 r k hn i j) = 0 :=
  Iff.rfl

/-- Characterization of `IsREvenTwo`. -/
@[simp, grind =]
theorem isREvenTwo_iff {n : ℕ} (r k : ℕ) (hn : n = 2 ^ r * k) (a : Fin n → ZMod 2) :
    IsREvenTwo r k hn a ↔ ∀ j : Fin (2 ^ r), ∑ i : Fin k, a (rEvenIndex 2 r k hn i j) = 0 :=
  Iff.rfl

/-- `0`-evenness in `Fin n → ZMod 2` is equivalent to `sumComponents 2 n a = 0`. -/
theorem isREvenTwo_zero_iff {n k : ℕ} (hn : n = 2 ^ 0 * k) (a : Fin n → ZMod 2) :
    IsREvenTwo 0 k hn a ↔ sumComponents 2 n a = 0 := by
  have hnk : n = k := by simpa using hn
  subst hnk
  rw [isREvenTwo_iff, sumComponents_apply]
  constructor
  · intro h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h 0)
    congr 1; ext; simp
  · intro h j
    have hj : j = 0 := Fin.ext (by have hjlt : j.val < 1 := j.2; omega)
    subst hj
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    congr 1; ext; simp

/-! ### 5. General Prime-Power Characterization (Theorems 6.4 and 6.6) -/

/-- Alternating residue-class sum `σ_j(a) = ∑ i, (-1) ^ i * a (p ^ r * i + j)` in `ZMod p`. -/
def sigmaJ {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin (p ^ r) → ZMod p) where
  toFun a j := ∑ i : Fin k, (-1 : ZMod p) ^ i.val * a (rEvenIndex p r k hn i j)
  map_add' a b := by
    ext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Definitional characterization of `sigmaJ`. -/
theorem sigmaJ_def {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k) (a : Fin n → ZMod p)
    (j : Fin (p ^ r)) :
    sigmaJ p r k hn a j = ∑ i : Fin k, (-1 : ZMod p) ^ i.val * a (rEvenIndex p r k hn i j) :=
  rfl

/-- Evaluation of `sigmaJ`. -/
@[simp, grind =]
theorem sigmaJ_apply {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k) (a : Fin n → ZMod p)
    (j : Fin (p ^ r)) :
    sigmaJ p r k hn a j = ∑ i : Fin k, (-1 : ZMod p) ^ i.val * a (rEvenIndex p r k hn i j) :=
  rfl

/-- A tuple `a : Fin n → ZMod p` (`n = p ^ r * k`) is `r`-even if `sigmaJ p r k hn a j = 0` for
all `j : Fin (p ^ r)`. -/
def IsREvenOdd {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k) (a : Fin n → ZMod p) : Prop :=
  ∀ j : Fin (p ^ r), sigmaJ p r k hn a j = 0

/-- Definitional characterization of `IsREvenOdd`. -/
theorem isREvenOdd_def {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k) (a : Fin n → ZMod p) :
    IsREvenOdd p r k hn a ↔ ∀ j : Fin (p ^ r), sigmaJ p r k hn a j = 0 :=
  Iff.rfl

/-- Characterization of `IsREvenOdd`. -/
@[simp, grind =]
theorem isREvenOdd_iff {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k) (a : Fin n → ZMod p) :
    IsREvenOdd p r k hn a ↔ ∀ j : Fin (p ^ r), sigmaJ p r k hn a j = 0 :=
  Iff.rfl

/-- Over `ZMod 2`, `IsREvenOdd` agrees with `IsREvenTwo`. -/
theorem isREvenOdd_two_iff_isREvenTwo {n : ℕ} (r k : ℕ) (hn : n = 2 ^ r * k)
    (a : Fin n → ZMod 2) :
    IsREvenOdd 2 r k hn a ↔ IsREvenTwo r k hn a := by
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  simp [isREvenOdd_iff, isREvenTwo_iff, hneg1]

private theorem isREvenOdd_zero {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k) :
    IsREvenOdd p r k hn 0 := fun _ => by simp

private theorem isREvenOdd_add {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k)
    {a b : Fin n → ZMod p} (ha : IsREvenOdd p r k hn a) (hb : IsREvenOdd p r k hn b) :
    IsREvenOdd p r k hn (a + b) := fun j => by
  rw [map_add, Pi.add_apply, ha j, hb j, add_zero]

private theorem isREvenOdd_sub {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k)
    {a b : Fin n → ZMod p} (ha : IsREvenOdd p r k hn a) (hb : IsREvenOdd p r k hn b) :
    IsREvenOdd p r k hn (a - b) := fun j => by
  rw [map_sub, Pi.sub_apply, ha j, hb j, sub_zero]

private theorem isREvenOdd_smul {n : ℕ} (p r k : ℕ) (hn : n = p ^ r * k) (c : ZMod p)
    {a : Fin n → ZMod p} (ha : IsREvenOdd p r k hn a) :
    IsREvenOdd p r k hn (c • a) := fun j => by
  rw [map_smul, Pi.smul_apply, ha j, smul_zero]

private theorem rEvenIndex_add_one_lt {n : ℕ} [NeZero n] (p r k : ℕ) (hn : n = p ^ r * k)
    (i : Fin k) {j : Fin (p ^ r)} (hj : j.val + 1 < p ^ r) :
    rEvenIndex p r k hn i j + 1 = rEvenIndex p r k hn i ⟨j.val + 1, hj⟩ := by
  ext
  have hn2 : 1 < n := by
    have hi_pos : 0 < k := i.pos
    have hpr2 : 2 ≤ p ^ r := by omega
    rw [hn]; nlinarith
  have hlt : p ^ r * i.1 + j.1 + 1 < n := by
    rw [hn]
    calc
      p ^ r * i.1 + j.1 + 1 < p ^ r * i.1 + p ^ r := by omega
      _ = p ^ r * (i.1 + 1) := by ring
      _ ≤ p ^ r * k := Nat.mul_le_mul_left _ i.2
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn2, rEvenIndex_val, Nat.mod_eq_of_lt hlt,
    rEvenIndex_val]
  ring

private theorem rEvenIndex_last_add_one {n : ℕ} [NeZero n] (p r k : ℕ) (hn : n = p ^ r * k)
    (i : Fin k) {j : Fin (p ^ r)} (hj : j.val + 1 = p ^ r) :
    rEvenIndex p r k hn i j + 1 =
      if hi : i.val + 1 < k then
        rEvenIndex p r k hn ⟨i.val + 1, hi⟩ ⟨0, by omega⟩
      else
        rEvenIndex p r k hn ⟨0, i.pos⟩ ⟨0, by omega⟩ := by
  ext
  rcases eq_or_ne n 1 with rfl | hn1
  · have hk1 : k = 1 := (mul_eq_one.mp hn.symm).2
    have hi0 : i.val = 0 := by omega
    have hnot : ¬ i.val + 1 < k := by omega
    rw [dite_eq_right hnot, Fin.val_add, Fin.val_one', Nat.mod_self, rEvenIndex_val, hi0,
      mul_zero, zero_add, add_zero, Nat.mod_one, rEvenIndex_val, mul_zero]
    rfl
  · have hn2 : 1 < n := by
      have := NeZero.pos n
      omega
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn2, rEvenIndex_val]
    split_ifs with hi
    · rw [rEvenIndex_val]
      have hsum : p ^ r * i.1 + j.1 + 1 = p ^ r * (i.1 + 1) := by nlinarith [hj]
      have hlt : p ^ r * i.1 + j.1 + 1 < n := by
        rw [hsum, hn]; exact Nat.mul_lt_mul_of_pos_left hi (by omega)
      rw [Nat.mod_eq_of_lt hlt, hsum]
      simp
    · rw [rEvenIndex_val]
      have hik : i.1 + 1 = k := by omega
      have heq : p ^ r * i.1 + j.1 + 1 = n := by rw [hn]; nlinarith [hj, hik]
      rw [heq, Nat.mod_self]
      ring

private theorem neg_one_last_eq {p k : ℕ} (hk_pos : 0 < k) (hk_par : p = 2 ∨ Even k) :
    (-1 : ZMod p) ^ (k - 1) = -1 := by
  rcases hk_par with rfl | hke
  · have hneg1 : (-1 : ZMod 2) = 1 := rfl
    rw [hneg1, one_pow]
  · have : NeZero k := ⟨hk_pos.ne'⟩
    exact (odd_sub_one_of_even hke).neg_one_pow

private theorem sigmaJ_leftShift {n : ℕ} [NeZero n] (p r k : ℕ) (hn : n = p ^ r * k)
    (hk_par : p = 2 ∨ Even k) (a : Fin n → ZMod p) (j : Fin (p ^ r)) :
    sigmaJ p r k hn (leftShift p n a) j =
      if hj : j.val + 1 < p ^ r then
        sigmaJ p r k hn a ⟨j.val + 1, hj⟩
      else
        (-1 : ZMod p) * sigmaJ p r k hn a ⟨0, j.pos⟩ := by
  by_cases hj : j.val + 1 < p ^ r
  · rw [dite_eq_left hj, sigmaJ_apply, sigmaJ_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [leftShift_apply, rEvenIndex_add_one_lt p r k hn i hj]
  · rw [dite_eq_right hj, sigmaJ_apply, sigmaJ_apply]
    have hj_eq : j.val + 1 = p ^ r := by omega
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact absurd (by simp [hn]) (NeZero.ne n)
      · exact hk0
    have hterm (i : Fin k) :
        (-1 : ZMod p) ^ i.val * leftShift p n a (rEvenIndex p r k hn i j) =
          if hi : i.val + 1 < k then
            (-1 : ZMod p) * ((-1 : ZMod p) ^ (i.val + 1) *
              a (rEvenIndex p r k hn ⟨i.val + 1, hi⟩ ⟨0, j.pos⟩))
          else
            (-1 : ZMod p) * a (rEvenIndex p r k hn ⟨0, hk_pos⟩ ⟨0, j.pos⟩) := by
      rw [leftShift_apply, rEvenIndex_last_add_one p r k hn i hj_eq]
      split_ifs with hi
      · rw [pow_succ]; ring
      · have hik : i.val = k - 1 := by omega
        rw [hik, neg_one_last_eq hk_pos hk_par]
    simp_rw [hterm]
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
    let f : Fin k → ZMod p := fun i =>
      if hi : i.val + 1 < k then
        (-1 : ZMod p) * ((-1 : ZMod p) ^ (i.val + 1) *
          a (rEvenIndex p r k hn ⟨i.val + 1, hi⟩ ⟨0, j.pos⟩))
      else
        (-1 : ZMod p) * a (rEvenIndex p r k hn ⟨0, hk_pos⟩ ⟨0, j.pos⟩)
    change ∑ i : Fin k, f i =
      (-1 : ZMod p) * ∑ i : Fin k, (-1 : ZMod p) ^ i.val * a (rEvenIndex p r k hn i ⟨0, j.pos⟩)
    rw [← Fin.sum_congr' f hk_eq, Fin.sum_univ_castSucc]
    have hfront :
        ∑ i : Fin (k - 1), f (Fin.cast hk_eq i.castSucc) =
          ∑ i : Fin (k - 1), (-1 : ZMod p) *
            ((-1 : ZMod p) ^ (i.val + 1) *
              a (rEvenIndex p r k hn (Fin.cast hk_eq i.succ) ⟨0, j.pos⟩)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (Fin.cast hk_eq i.castSucc).val + 1 < k := by
        simp [Fin.val_cast, Fin.val_castSucc]; omega
      dsimp only [f]
      rw [dite_eq_left hi]
      congr 2
    have hlast :
        f (Fin.cast hk_eq (Fin.last (k - 1))) =
          (-1 : ZMod p) * a (rEvenIndex p r k hn (Fin.cast hk_eq 0) ⟨0, j.pos⟩) := by
      have hnot : ¬ (Fin.cast hk_eq (Fin.last (k - 1))).val + 1 < k := by
        simp only [Fin.val_cast, Fin.val_last]
        omega
      dsimp only [f]
      rw [dite_eq_right hnot]
      rfl
    rw [hfront, hlast, add_comm, ← Fin.sum_congr'
      (fun i : Fin k => (-1 : ZMod p) ^ i.val * a (rEvenIndex p r k hn i ⟨0, j.pos⟩)) hk_eq,
      Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    simp

private theorem isREvenOdd_leftShift {n : ℕ} [NeZero n] {p r k : ℕ} {hn : n = p ^ r * k}
    (hk_par : p = 2 ∨ Even k) {a : Fin n → ZMod p} (ha : IsREvenOdd p r k hn a) :
    IsREvenOdd p r k hn (leftShift p n a) := by
  intro j
  rw [sigmaJ_leftShift p r k hn hk_par a j]
  split_ifs with hj
  · exact ha ⟨j.val + 1, hj⟩
  · rw [ha ⟨0, j.pos⟩, mul_zero]

private theorem isREvenOdd_T {n : ℕ} [NeZero n] {p r k : ℕ} {hn : n = p ^ r * k}
    (hk_par : p = 2 ∨ Even k) {a : Fin n → ZMod p} (ha : IsREvenOdd p r k hn a) :
    IsREvenOdd p r k hn (T p n a) := by
  have hT : T p n a = a + leftShift p n a := by
    rw [T_eq_id_add_leftShift]; rfl
  rw [hT]
  exact isREvenOdd_add p r k hn ha (isREvenOdd_leftShift hk_par ha)

private theorem isREvenOdd_iterate_T_basicTuple {n : ℕ} [NeZero n] (p r k : ℕ)
    (hp : p.Prime) (hn : n = p ^ r * k) (hk_par : p = 2 ∨ Even k) :
    IsREvenOdd p r k hn ((T p n)^[p ^ r] (basicTuple p n)) := by
  rw [lem_I_add_H_apply p n r hp]
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact absurd (by simp [hn]) (NeZero.ne n)
    · exact hk0
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  intro j
  rw [map_add, Pi.add_apply, sigmaJ_apply, sigmaJ_apply]
  have hval1 (i : Fin k) :
      basicTuple p n (rEvenIndex p r k hn i j) =
        if i.val = 0 ∧ j.val = 0 then 1 else 0 := by
    rw [basicTuple_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      have hv := congr_arg Fin.val h1
      rw [rEvenIndex_val, Fin.val_zero] at hv
      have hj0 : j.val = 0 := by have := j.2; omega
      have hi0 : p ^ r * i.1 = 0 := by omega
      exact ⟨(mul_eq_zero.mp hi0).resolve_left hpr_pos.ne', hj0⟩
    · exfalso; apply h1; ext; simp [h2.1, h2.2]
    · rfl
  have hval2 (i : Fin k) :
      (leftShift p n)^[p ^ r] (basicTuple p n) (rEvenIndex p r k hn i j) =
        if i.val = k - 1 ∧ j.val = 0 then 1 else 0 := by
    rw [leftShift_iterate_apply, basicTuple_apply]
    have hshift :
        rEvenIndex p r k hn i j + Fin.ofNat n (p ^ r) = 0 ↔ i.val = k - 1 ∧ j.val = 0 := by
      constructor
      · intro heq
        have hv := congr_arg Fin.val heq
        rw [Fin.val_add, rEvenIndex_val, Fin.val_ofNat, Fin.val_zero, Nat.add_mod_mod] at hv
        rcases Nat.dvd_of_mod_eq_zero hv with ⟨q, hq⟩
        have hpos : 0 < p ^ r * i.1 + j.1 + p ^ r := by omega
        have hq_pos : 0 < q := by nlinarith
        rcases lt_trichotomy q 1 with hq0 | rfl | hq2
        · omega
        · rw [mul_one, hn] at hq
          have hj0 : j.1 = 0 := by
            have hmod := congr_arg (· % p ^ r) hq
            have h1 : (p ^ r * i.1 + j.1 + p ^ r) % p ^ r = j.1 := by
              rw [show p ^ r * i.1 + j.1 + p ^ r = j.1 + p ^ r * (i.1 + 1) by ring,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
            rw [h1, Nat.mul_mod_right] at hmod
            exact hmod
          rw [hj0, add_zero, show p ^ r * i.1 + p ^ r = p ^ r * (i.1 + 1) by ring] at hq
          have hik : i.1 + 1 = k := mul_left_cancel₀ hpr_pos.ne' hq
          exact ⟨by omega, hj0⟩
        · have h2n : 2 * n ≤ q * n := Nat.mul_le_mul_right n hq2
          have hlt : p ^ r * i.1 + j.1 + p ^ r < 2 * n := by
            rw [hn]
            have hi1 : i.1 + 1 ≤ k := i.2
            nlinarith [j.2]
          nlinarith
      · rintro ⟨hi, hj0⟩
        ext
        rw [Fin.val_add, rEvenIndex_val, Fin.val_ofNat, Fin.val_zero, Nat.add_mod_mod, hi, hj0]
        have heq : p ^ r * (k - 1) + 0 + p ^ r = n := by
          rw [hn]
          calc
            p ^ r * (k - 1) + 0 + p ^ r = p ^ r * ((k - 1) + 1) := by ring
            _ = p ^ r * k := by rw [Nat.sub_add_cancel hk_pos]
        rw [heq, Nat.mod_self]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hshift.mp h1) h2
    · exact absurd (hshift.mpr h2) h1
    · rfl
  simp_rw [hval1, hval2]
  by_cases hj0 : j.val = 0
  · simp_rw [hj0, and_true]
    rw [Finset.sum_eq_single ⟨0, hk_pos⟩, Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp only [pow_zero, ↓reduceIte, mul_one, neg_one_last_eq hk_pos hk_par]
      ring
    · intro i _ hi
      have hne : i.val ≠ k - 1 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp [hj0]

private theorem isREvenOdd_of_mem_inCycleSet {n : ℕ} [NeZero n] (p r k : ℕ) (hp : p.Prime)
    (hn : n = p ^ r * k) (hk_par : p = 2 ∨ Even k) {a : Fin n → ZMod p}
    (ha : a ∈ inCycleSet p n) :
    IsREvenOdd p r k hn a := by
  obtain ⟨P, hP, hPa⟩ := mem_inCycleSet_iff.mp ha
  have hge : p ^ r ≤ p ^ r * P := Nat.le_mul_of_pos_right (p ^ r) hP
  have hfix : (T p n)^[p ^ r * P] a = a := by
    rw [mul_comm, Function.iterate_mul]
    exact Function.IsFixedPt.iterate hPa (p ^ r)
  have hstep := isREvenOdd_iterate_T_basicTuple p r k hp hn hk_par
  have hiter (t : ℕ) {b : Fin n → ZMod p} (hb : IsREvenOdd p r k hn b) :
      IsREvenOdd p r k hn ((T p n)^[t] b) := by
    induction t with
    | zero => exact hb
    | succ t ih => rw [Function.iterate_succ_apply']; exact isREvenOdd_T hk_par ih
  have ha_step : IsREvenOdd p r k hn ((T p n)^[p ^ r] a) := by
    rw [tuple_eq_sum_leftShift_basicTuple p n a]
    have hlin :
        (T p n)^[p ^ r] (∑ i : Fin n, a i • (leftShift p n)^[(-i).val] (basicTuple p n)) =
          ∑ i : Fin n, a i • (leftShift p n)^[(-i).val] ((T p n)^[p ^ r] (basicTuple p n)) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, T_iterate_add, ih, T_iterate_smul,
          leftShift_iterate_comm_T_iterate]
    rw [hlin]
    have hsum :
        ∀ s : Finset (Fin n),
          IsREvenOdd p r k hn
            (∑ i ∈ s, a i • (leftShift p n)^[(-i).val] ((T p n)^[p ^ r] (basicTuple p n))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact isREvenOdd_zero p r k hn
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        refine isREvenOdd_add p r k hn (isREvenOdd_smul p r k hn (a i) ?_) ih
        have hleft (m : ℕ) {b : Fin n → ZMod p} (hb : IsREvenOdd p r k hn b) :
            IsREvenOdd p r k hn ((leftShift p n)^[m] b) := by
          induction m with
          | zero => exact hb
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact isREvenOdd_leftShift hk_par ihm
        exact hleft (-i).val hstep
    exact hsum Finset.univ
  have hsub := hiter (p ^ r * P - p ^ r) ha_step
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hge, hfix] at hsub

private theorem mem_inCycleSet_of_isREvenOdd {n : ℕ} [NeZero n] (p r k : ℕ) (hp : p.Prime)
    (hn : n = p ^ r * k) (hpk : ¬ p ∣ k) (hk_par : p = 2 ∨ Even k) {a : Fin n → ZMod p}
    (ha : IsREvenOdd p r k hn a) :
    a ∈ inCycleSet p n := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let S : Set (Fin n → ZMod p) := {b | IsREvenOdd p r k hn b}
  have hmaps : Set.MapsTo (T p n) S S := fun b hb => isREvenOdd_T hk_par hb
  have hinj : Set.InjOn (T p n) S := by
    intro x hx y hy hxy
    have hdiff : T p n (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hdiff_r : IsREvenOdd p r k hn (x - y) := isREvenOdd_sub p r k hn hx hy
    have hformula (t : Fin n) : (x - y) t = (-1 : ZMod p) ^ t.val * (x - y) 0 := by
      have htel := alternating_sum_T_telescope (x - y) 0 hdiff t.val
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at htel
      have hft : Fin.ofNat n t.val = t := by
        open Fin.NatCast in
        simp [Fin.ofNat_eq_cast]
      rw [hft] at htel
      have hmul := sub_eq_zero.mp htel.symm
      calc
        (x - y) t = ((-1 : ZMod p) ^ t.val * (-1 : ZMod p) ^ t.val) * (x - y) t := by
          rw [neg_one_pow_sq, one_mul]
        _ = (-1 : ZMod p) ^ t.val * ((-1 : ZMod p) ^ t.val * (x - y) t) := mul_assoc _ _ _
        _ = (-1 : ZMod p) ^ t.val * (x - y) 0 := by rw [hmul]
    have hsig0 := hdiff_r 0
    rw [sigmaJ_apply] at hsig0
    have hterm (i : Fin k) :
        (-1 : ZMod p) ^ i.val * (x - y) (rEvenIndex p r k hn i 0) = (x - y) 0 := by
      rw [hformula, rEvenIndex_val, Fin.val_zero, add_zero, ← mul_assoc, ← pow_add]
      rcases eq_or_ne p 2 with rfl | hp2
      · have hneg1 : (-1 : ZMod 2) = 1 := rfl
        simp [hneg1]
      · have heven_exp : Even (i.val + p ^ r * i.val) := by
          rw [show i.val + p ^ r * i.val = (1 + p ^ r) * i.val by ring]
          exact Even.mul_right (Odd.add_odd odd_one (hp.odd_of_ne_two hp2).pow) i.val
        rw [heven_exp.neg_one_pow, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsig0
    have hk_ne : (k : ZMod p) ≠ 0 := fun hkz => hpk ((ZMod.natCast_eq_zero_iff k p).mp hkz)
    have h0 : (x - y) 0 = 0 := (mul_eq_zero.mp hsig0).resolve_left hk_ne
    have hxy0 : x - y = 0 := by ext t; rw [hformula t, h0, mul_zero, Pi.zero_apply]
    exact sub_eq_zero.mp hxy0
  exact mem_periodicPts_of_injOn_finite hmaps hinj ha

/-- Ludington–Young theorem (Theorem 6.4): for `n = 2 ^ r * k` with `k` odd, a tuple in
`Fin n → ZMod 2` belongs to a cycle iff it is `r`-even. -/
theorem thm_Lu {n r k : ℕ} [NeZero n] (hn : n = 2 ^ r * k) (hk : Odd k)
    (a : Fin n → ZMod 2) :
    a ∈ inCycleSet 2 n ↔ IsREvenTwo r k hn a := by
  rw [← isREvenOdd_two_iff_isREvenTwo r k hn a]
  constructor
  · exact isREvenOdd_of_mem_inCycleSet 2 r k Nat.prime_two hn (Or.inl rfl)
  · exact mem_inCycleSet_of_isREvenOdd 2 r k Nat.prime_two hn hk.not_two_dvd_nat (Or.inl rfl)

/-- General prime-power characterization (Theorem 6.6): for an odd prime `p` and
even `n = p ^ r * k` with `¬ p ∣ k`, `a ∈ inCycleSet p n ↔ IsREvenOdd p r k hn a`. -/
theorem mem_inCycleSet_iff_isREvenOdd_of_not_dvd {n : ℕ} [NeZero n] {p r k : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hn : n = p ^ r * k) (heven : Even n) (hpk : ¬ p ∣ k)
    (a : Fin n → ZMod p) :
    a ∈ inCycleSet p n ↔ IsREvenOdd p r k hn a := by
  have hkeven : Even k := by
    have hpr_odd : Odd (p ^ r) := (hp.odd_of_ne_two hp2.ne').pow
    rw [hn] at heven
    rcases Nat.even_mul.mp heven with hpr_even | hk_even
    · exact absurd hpr_even (Nat.not_even_iff_odd.mpr hpr_odd)
    · exact hk_even
  constructor
  · exact isREvenOdd_of_mem_inCycleSet p r k hp hn (Or.inr hkeven)
  · exact mem_inCycleSet_of_isREvenOdd p r k hp hn hpk (Or.inr hkeven)

private theorem not_dvd_of_factorization_eq {n p r k : ℕ} [NeZero n] (hp : p.Prime)
    (hn : n = p ^ r * k) (hr : r = n.factorization p) :
    ¬ p ∣ k := by
  have hk_ne : k ≠ 0 := fun h => NeZero.ne n (by rw [hn, h, mul_zero])
  have hfac : n.factorization p = r + k.factorization p := by
    rw [hn, Nat.factorization_mul (pow_ne_zero r hp.ne_zero) hk_ne, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same]
  have hk_fac : k.factorization p = 0 := by omega
  intro hdvd
  have h1 : 1 ≤ k.factorization p := (hp.dvd_iff_one_le_factorization hk_ne).mp hdvd
  omega

/-- General prime-power characterization (Theorem 6.6): for a prime `p > 2` and even
`n = p ^ r * k` with `r = n.factorization p`, a tuple in `Fin n → ZMod p` belongs to a cycle
iff it is `r`-even. -/
theorem thm_characterization {n : ℕ} [NeZero n] {p r k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : n = p ^ r * k) (hr : r = n.factorization p) (heven : Even n)
    (a : Fin n → ZMod p) :
    a ∈ inCycleSet p n ↔ IsREvenOdd p r k hn a :=
  mem_inCycleSet_iff_isREvenOdd_of_not_dvd hp hp2 hn heven
    (not_dvd_of_factorization_eq hp hn hr) a

private def rEvenEquiv {n : ℕ} (p r k : ℕ) (hp : p.Prime) (hn : n = p ^ r * k) :
    Fin k × Fin (p ^ r) ≃ Fin n where
  toFun ij := rEvenIndex p r k hn ij.1 ij.2
  invFun t :=
    (⟨t.val / p ^ r, Nat.div_lt_of_lt_mul (hn ▸ t.2)⟩,
     ⟨t.val % p ^ r, Nat.mod_lt t.val (pow_pos hp.pos r)⟩)
  left_inv ij := by
    have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
    ext <;> dsimp
    · rw [Nat.mul_add_div hpr_pos, Nat.div_eq_of_lt ij.2.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ij.2.2]
  right_inv t := by ext; dsimp; exact Nat.div_add_mod t.val (p ^ r)

private def isREvenOddEquiv {n : ℕ} [NeZero n] (p r k : ℕ) (hp : p.Prime)
    (hn : n = p ^ r * k) :
    {a : Fin n → ZMod p // IsREvenOdd p r k hn a} ≃ ((Fin (k - 1) × Fin (p ^ r)) → ZMod p) where
  toFun a ij := a.1 (rEvenIndex p r k hn ⟨ij.1.1, by omega⟩ ij.2)
  invFun f :=
    ⟨fun t =>
      let ij := (rEvenEquiv p r k hp hn).symm t
      if hi : ij.1.val < k - 1 then f (⟨ij.1.val, hi⟩, ij.2)
      else - (-1 : ZMod p) ^ (k - 1) *
        ∑ i' : Fin (k - 1), (-1 : ZMod p) ^ i'.val * f (i', ij.2),
    by
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact absurd (by simp [hn]) (NeZero.ne n)
        · exact hk0
      have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
      intro j
      let g : Fin k → ZMod p := fun i => (-1 : ZMod p) ^ i.val *
        (let ij := (rEvenEquiv p r k hp hn).symm (rEvenIndex p r k hn i j)
        if hi : ij.1.val < k - 1 then f (⟨ij.1.val, hi⟩, ij.2)
        else - (-1 : ZMod p) ^ (k - 1) *
          ∑ i' : Fin (k - 1), (-1 : ZMod p) ^ i'.val * f (i', ij.2))
      change ∑ i : Fin k, g i = 0
      rw [← Fin.sum_congr' g hk_eq, Fin.sum_univ_castSucc]
      have hfront :
          ∑ i' : Fin (k - 1), g (Fin.cast hk_eq i'.castSucc) =
            ∑ i' : Fin (k - 1), (-1 : ZMod p) ^ i'.val * f (i', j) := by
        refine Finset.sum_congr rfl fun i' _ => ?_
        have hinv :
            (rEvenEquiv p r k hp hn).symm (rEvenIndex p r k hn (Fin.cast hk_eq i'.castSucc) j) =
              (Fin.cast hk_eq i'.castSucc, j) :=
          (rEvenEquiv p r k hp hn).symm_apply_apply (Fin.cast hk_eq i'.castSucc, j)
        dsimp only [g]
        rw [hinv]
        have hi' : (Fin.cast hk_eq i'.castSucc).val < k - 1 := i'.2
        rw [dite_eq_left hi']
        rfl
      have hlast :
          g (Fin.cast hk_eq (Fin.last (k - 1))) =
            - ∑ i' : Fin (k - 1), (-1 : ZMod p) ^ i'.val * f (i', j) := by
        have hinv :
            (rEvenEquiv p r k hp hn).symm
                (rEvenIndex p r k hn (Fin.cast hk_eq (Fin.last (k - 1))) j) =
              (Fin.cast hk_eq (Fin.last (k - 1)), j) :=
          (rEvenEquiv p r k hp hn).symm_apply_apply (Fin.cast hk_eq (Fin.last (k - 1)), j)
        dsimp only [g]
        rw [hinv]
        have hnot : ¬ (Fin.cast hk_eq (Fin.last (k - 1))).val < k - 1 := by simp
        rw [dite_eq_right hnot, Fin.val_cast, Fin.val_last]
        calc
          (-1 : ZMod p) ^ (k - 1) * (- (-1 : ZMod p) ^ (k - 1) *
              ∑ i' : Fin (k - 1), (-1 : ZMod p) ^ i'.val * f (i', j))
            = - (((-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1)) *
                ∑ i' : Fin (k - 1), (-1 : ZMod p) ^ i'.val * f (i', j)) := by ring
          _ = - ∑ i' : Fin (k - 1), (-1 : ZMod p) ^ i'.val * f (i', j) := by
              rw [neg_one_pow_sq, one_mul]
      rw [hfront, hlast, add_neg_cancel]⟩
  left_inv a := by
    ext t
    dsimp only
    obtain ⟨⟨i, j⟩, hij⟩ := (rEvenEquiv p r k hp hn).surjective t
    have hij' : rEvenIndex p r k hn i j = t := hij
    have hsymm : (rEvenEquiv p r k hp hn).symm t = (i, j) := by
      rw [← hij]; exact (rEvenEquiv p r k hp hn).symm_apply_apply (i, j)
    rw [hsymm]
    split_ifs with hi
    · rw [← hij]; rfl
    · have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact absurd (by simp [hn]) (NeZero.ne n)
        · exact hk0
      have hi_lt : ¬ i.val < k - 1 := hi
      have hi_val : i.val = k - 1 := by omega
      have hsig := a.2 j
      have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
      rw [sigmaJ_apply, ← Fin.sum_congr'
        (fun i' : Fin k => (-1 : ZMod p) ^ i'.val * a.1 (rEvenIndex p r k hn i' j)) hk_eq,
        Fin.sum_univ_castSucc] at hsig
      have hlast_eq : Fin.cast hk_eq (Fin.last (k - 1)) = i := Fin.ext (by simp [hi_val])
      rw [hlast_eq, hij'] at hsig
      have hneg :
          (-1 : ZMod p) ^ i.val * a.1 t =
            - ∑ i' : Fin (k - 1), (-1 : ZMod p) ^ i'.val *
              a.1 (rEvenIndex p r k hn ⟨i'.1, by omega⟩ j) := eq_neg_of_add_eq_zero_right hsig
      calc
        - (-1 : ZMod p) ^ (k - 1) *
            ∑ i' : Fin (k - 1), (-1 : ZMod p) ^ i'.val *
              a.1 (rEvenIndex p r k hn ⟨i'.1, by omega⟩ j)
          = (-1 : ZMod p) ^ (k - 1) * ((-1 : ZMod p) ^ i.val * a.1 t) := by rw [hneg]; ring
        _ = ((-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1)) * a.1 t := by
            rw [hi_val, mul_assoc]
        _ = a.1 t := by rw [neg_one_pow_sq, one_mul]
  right_inv f := by
    ext ⟨i, j⟩
    dsimp only
    have hinv :
        (rEvenEquiv p r k hp hn).symm (rEvenIndex p r k hn ⟨i.1, by omega⟩ j) =
          (⟨i.1, by omega⟩, j) :=
      (rEvenEquiv p r k hp hn).symm_apply_apply (⟨i.1, by omega⟩, j)
    rw [hinv]
    simp

/-- For a prime `p` and even `n = p ^ r * k` with `r = n.factorization p`, `inCycleSet p n`
has cardinality `p ^ (n - p ^ r)` (in particular when `1 < k` for `p = 2` and `Even k` for
`p ≠ 2`, the latter holding automatically from `Even n`). -/
theorem cor_card_inCycleSet {p : ℕ} (hp : p.Prime) (n r k : ℕ) [NeZero n] (hn : n = p ^ r * k)
    (hr : r = n.factorization p) (heven : Even n) :
    (inCycleSet p n).ncard = p ^ (n - p ^ r) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hnot : ¬ p ∣ k := not_dvd_of_factorization_eq hp hn hr
  have hset : inCycleSet p n = {a : Fin n → ZMod p | IsREvenOdd p r k hn a} := by
    ext a
    rcases eq_or_ne p 2 with rfl | hp2
    · have hk_odd : Odd k := Nat.odd_iff.mpr (by
        by_contra h
        exact hnot (Nat.dvd_of_mod_eq_zero (by omega)))
      rw [thm_Lu hn hk_odd a, Set.mem_ofPred_eq, isREvenOdd_two_iff_isREvenTwo r k hn a]
    · have hp2_lt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
      exact thm_characterization hp hp2_lt hn hr heven a
  rw [hset]
  have hcard : Nat.card ↑{a : Fin n → ZMod p | IsREvenOdd p r k hn a} =
      Nat.card ((Fin (k - 1) × Fin (p ^ r)) → ZMod p) :=
    Nat.card_congr (isREvenOddEquiv p r k hp hn)
  rw [← Nat.card_coe_set_eq, hcard, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  congr 1
  calc
    (k - 1) * p ^ r = k * p ^ r - 1 * p ^ r := Nat.sub_mul k 1 (p ^ r)
    _ = n - p ^ r := by rw [one_mul, mul_comm, ← hn]

end Papers.arxiv_1905_01765
