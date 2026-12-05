module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Mittal, "Non trivial idempotents of the matrix rings over polynomial ring Z_{pqr}[x]",
arXiv:1910.06297, https://arxiv.org/abs/1910.06297. Original paper copyright (c) 2019 Gaurav
Mittal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.Basic

import PaperLib.RingTheory.Polynomial.Armendariz

/-!
# Idempotents and Quadratic Congruences Modulo `p * q * r`

This module formalizes the congruence and idempotent classification lemmas from Section 3 of
Gaurav Mittal, *Non trivial idempotents of the matrix rings over polynomial ring `Z_{pqr}[x]`*
(`arXiv:1910.06297`).

## Main declarations (in `namespace Papers.arxiv_1910_06297`)

* `ZMod.crtTripleEquiv`: Chinese remainder ring isomorphism
  `ZMod (p * q * r) ≃+* ZMod p × ZMod q × ZMod r` for pairwise coprime natural numbers `p, q, r`.
* `Polynomial.zmodCrtTripleEquiv`: induced polynomial ring isomorphism
  `(ZMod (p * q * r))[X] ≃+* (ZMod p)[X] × (ZMod q)[X] × (ZMod r)[X]`.
* `ZMod.isIdempotentElem_triple_iff`, `Polynomial.isIdempotentElem_zmod_triple_iff`,
  `ZMod.nodup_idempotents_triple`: classification and pairwise distinctness of the 8 idempotents
  of `ZMod (p * q * r)` and `(ZMod (p * q * r))[X]` for distinct primes `p, q, r`.
* `ZMod.idempotents_105_values`, `ZMod.isIdempotentElem_105_iff`: explicit evaluation of the 8
  idempotents of `ZMod 105` (`p = 3, q = 5, r = 7`).
* `ZMod.sq_eq_add_two_mul_single_pow_iff`: solutions in `ZMod (p * q * r)` to the quadratic
  congruence `x ^ 2 = x + 2 * p ^ ((q - 1) * (r - 1))` for distinct primes `p, q, r`.
* `ZMod.sq_eq_add_two_mul_pair_pow_iff`: solutions in `ZMod (p * q * r)` to the quadratic
  congruence `x ^ 2 = x + 2 * (p * q) ^ (r - 1)` for distinct primes `p, q, r`.

## Source correspondence

* Section 3, Lemma 3.1 (lines 113–144): `ZMod.isIdempotentElem_triple_iff`,
  `Polynomial.isIdempotentElem_zmod_triple_iff`, `ZMod.nodup_idempotents_triple`.
* Section 3, Example 3.1 (lines 145–147): `ZMod.idempotents_105_values`,
  `ZMod.isIdempotentElem_105_iff`.
* Section 3, Lemma 3.2 (lines 151–165): `ZMod.sq_eq_add_two_mul_single_pow_iff`.
* Section 3, Lemma 3.3 (lines 167–173): `ZMod.sq_eq_add_two_mul_pair_pow_iff`.

## Formalization notes

* In the first lemma of Section 3 (`arXiv:1910.06297`, Cases 3 and 4 of the proof, lines 130 and
  132), the exponents are printed as `(pr)^{r-1}` and `(qr)^{r-1}` rather than `(pr)^{q-1}` and
  `(qr)^{p-1}`; the lemma statement itself (line 115) states `(pr)^{q-1}` and `(qr)^{p-1}`
  accurately.
-/

public section

open Polynomial

namespace Papers.arxiv_1910_06297

namespace ZMod

private def prodAssocRingEquiv (R₁ R₂ R₃ : Type*) [Semiring R₁] [Semiring R₂] [Semiring R₃] :
    (R₁ × R₂) × R₃ ≃+* R₁ × R₂ × R₃ where
  toEquiv := Equiv.prodAssoc R₁ R₂ R₃
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Chinese remainder ring isomorphism `ZMod (p * q * r) ≃+* ZMod p × ZMod q × ZMod r` for
pairwise coprime natural numbers `p`, `q`, `r`, constructed from `ZMod.chineseRemainder`. -/
def crtTripleEquiv {p q r : ℕ} (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    ZMod (p * q * r) ≃+* ZMod p × ZMod q × ZMod r :=
  (ZMod.chineseRemainder (hpr.mul_left hqr)).trans
    ((RingEquiv.prodCongr (ZMod.chineseRemainder hpq) (RingEquiv.refl (ZMod r))).trans
      (prodAssocRingEquiv (ZMod p) (ZMod q) (ZMod r)))

@[simp]
theorem crtTripleEquiv_apply {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) (x : ZMod (p * q * r)) :
    crtTripleEquiv hpq hpr hqr x = (ZMod.cast x, ZMod.cast x, ZMod.cast x) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.cast_intCast ((dvd_mul_right p q).trans (dvd_mul_right _ r)),
    ZMod.cast_intCast ((dvd_mul_left q p).trans (dvd_mul_right _ r)),
    ZMod.cast_intCast (dvd_mul_left r (p * q))]
  rfl

/-- Inverse evaluation of `ZMod.crtTripleEquiv` via two-step `ZMod.chineseRemainder.symm`. -/
theorem crtTripleEquiv_symm_apply {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (a : ZMod p) (b : ZMod q) (c : ZMod r) :
    (crtTripleEquiv hpq hpr hqr).symm (a, b, c) =
      (ZMod.chineseRemainder (hpr.mul_left hqr)).symm
        ((ZMod.chineseRemainder hpq).symm (a, b), c) := by
  rfl

@[simp]
theorem cast_crtTripleEquiv_symm_fst {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (t : ZMod p × ZMod q × ZMod r) :
    (ZMod.cast ((crtTripleEquiv hpq hpr hqr).symm t) : ZMod p) = t.1 := by
  have h := (crtTripleEquiv hpq hpr hqr).apply_symm_apply t
  rw [crtTripleEquiv_apply] at h
  exact (Prod.ext_iff.mp h).1

@[simp]
theorem cast_crtTripleEquiv_symm_snd {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (t : ZMod p × ZMod q × ZMod r) :
    (ZMod.cast ((crtTripleEquiv hpq hpr hqr).symm t) : ZMod q) = t.2.1 := by
  have h := (crtTripleEquiv hpq hpr hqr).apply_symm_apply t
  rw [crtTripleEquiv_apply] at h
  exact (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1

@[simp]
theorem cast_crtTripleEquiv_symm_thd {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (t : ZMod p × ZMod q × ZMod r) :
    (ZMod.cast ((crtTripleEquiv hpq hpr hqr).symm t) : ZMod r) = t.2.2 := by
  have h := (crtTripleEquiv hpq hpr hqr).apply_symm_apply t
  rw [crtTripleEquiv_apply] at h
  exact (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2

/-- Two elements of `ZMod (p * q * r)` for pairwise coprime `p, q, r` are equal if and only if
their reductions in `ZMod p`, `ZMod q`, and `ZMod r` all agree. -/
theorem eq_iff_crtTriple {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    {x y : ZMod (p * q * r)} :
    x = y ↔
      (ZMod.cast x : ZMod p) = ZMod.cast y ∧
      (ZMod.cast x : ZMod q) = ZMod.cast y ∧
      (ZMod.cast x : ZMod r) = ZMod.cast y := by
  rw [← (crtTripleEquiv hpq hpr hqr).injective.eq_iff, crtTripleEquiv_apply, crtTripleEquiv_apply,
    Prod.ext_iff, Prod.ext_iff]

/-- Image of a natural cast under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_natCast {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) (n : ℕ) :
    crtTripleEquiv hpq hpr hqr (n : ZMod (p * q * r)) =
      ((n : ZMod p), (n : ZMod q), (n : ZMod r)) :=
  map_natCast (crtTripleEquiv hpq hpr hqr) n

/-- Image of an integer cast under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_intCast {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) (z : ℤ) :
    crtTripleEquiv hpq hpr hqr (z : ZMod (p * q * r)) =
      ((z : ZMod p), (z : ZMod q), (z : ZMod r)) :=
  map_intCast (crtTripleEquiv hpq hpr hqr) z

private lemma natCast_ne_zero_of_coprime_prime {m l : ℕ} (hl : l.Prime) (hml : m.Coprime l) :
    (m : ZMod l) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  have hdvd : l ∣ m.gcd l := Nat.dvd_gcd h0 (dvd_refl l)
  rw [hml.gcd_eq_one] at hdvd
  exact hl.not_dvd_one hdvd

private lemma natCast_pow_sub_one_eq_one {m l : ℕ} (hl : l.Prime) (hml : m.Coprime l) :
    (m : ZMod l) ^ (l - 1) = 1 := by
  have : Fact l.Prime := ⟨hl⟩
  exact ZMod.pow_card_sub_one_eq_one (natCast_ne_zero_of_coprime_prime hl hml)

section PrimeCrtEvals

variable {p q r : ℕ}

/-- Image of `p ^ (q - 1)` in `ZMod (p * q * r)` under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_fst_pow_snd_sub_one (hq : q.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    crtTripleEquiv hpq hpr hqr ((p : ZMod (p * q * r)) ^ (q - 1)) =
      (0, 1, (p : ZMod r) ^ (q - 1)) := by
  rw [map_pow, crtTripleEquiv_natCast, Prod.pow_mk, Prod.pow_mk]
  simp only [CharP.cast_eq_zero, zero_pow (Nat.sub_ne_zero_of_lt hq.one_lt),
    natCast_pow_sub_one_eq_one hq hpq]

/-- Image of `p ^ (r - 1)` in `ZMod (p * q * r)` under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_fst_pow_thd_sub_one (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    crtTripleEquiv hpq hpr hqr ((p : ZMod (p * q * r)) ^ (r - 1)) =
      (0, (p : ZMod q) ^ (r - 1), 1) := by
  rw [map_pow, crtTripleEquiv_natCast, Prod.pow_mk, Prod.pow_mk]
  simp only [CharP.cast_eq_zero, zero_pow (Nat.sub_ne_zero_of_lt hr.one_lt),
    natCast_pow_sub_one_eq_one hr hpr]

/-- Image of `q ^ (p - 1)` in `ZMod (p * q * r)` under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_snd_pow_fst_sub_one (hp : p.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    crtTripleEquiv hpq hpr hqr ((q : ZMod (p * q * r)) ^ (p - 1)) =
      (1, 0, (q : ZMod r) ^ (p - 1)) := by
  rw [map_pow, crtTripleEquiv_natCast, Prod.pow_mk, Prod.pow_mk]
  simp only [CharP.cast_eq_zero, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt),
    natCast_pow_sub_one_eq_one hp hpq.symm]

/-- Image of `(p * q) ^ (r - 1)` in `ZMod (p * q * r)` under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_mul_fst_snd_pow (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    crtTripleEquiv hpq hpr hqr (((p : ZMod (p * q * r)) * q) ^ (r - 1)) = (0, 0, 1) := by
  have hne : r - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hr.one_lt
  rw [map_pow, map_mul, crtTripleEquiv_natCast, crtTripleEquiv_natCast]
  ext
  · simp [zero_pow hne]
  · simp [zero_pow hne]
  · simp [mul_pow, natCast_pow_sub_one_eq_one hr hpr, natCast_pow_sub_one_eq_one hr hqr]

/-- Image of `(p * r) ^ (q - 1)` in `ZMod (p * q * r)` under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_mul_fst_thd_pow (hq : q.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    crtTripleEquiv hpq hpr hqr (((p : ZMod (p * q * r)) * r) ^ (q - 1)) = (0, 1, 0) := by
  have hne : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq.one_lt
  rw [map_pow, map_mul, crtTripleEquiv_natCast, crtTripleEquiv_natCast]
  ext
  · simp [zero_pow hne]
  · simp [mul_pow, natCast_pow_sub_one_eq_one hq hpq, natCast_pow_sub_one_eq_one hq hqr.symm]
  · simp [zero_pow hne]

/-- Image of `(q * r) ^ (p - 1)` in `ZMod (p * q * r)` under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_mul_snd_thd_pow (hp : p.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    crtTripleEquiv hpq hpr hqr (((q : ZMod (p * q * r)) * r) ^ (p - 1)) = (1, 0, 0) := by
  have hne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  rw [map_pow, map_mul, crtTripleEquiv_natCast, crtTripleEquiv_natCast]
  ext
  · simp [mul_pow, natCast_pow_sub_one_eq_one hp hpq.symm, natCast_pow_sub_one_eq_one hp hpr.symm]
  · simp [zero_pow hne]
  · simp [zero_pow hne]

/-- Image of `p ^ ((q - 1) * (r - 1))` in `ZMod (p * q * r)` under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_fst_pow_mul_sub_one (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    crtTripleEquiv hpq hpr hqr ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) = (0, 1, 1) := by
  have hq0 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq.one_lt
  have hr0 : r - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hr.one_lt
  rw [map_pow, crtTripleEquiv_natCast]
  ext
  · simp [zero_pow (mul_ne_zero hq0 hr0)]
  · change (p : ZMod q) ^ ((q - 1) * (r - 1)) = 1
    rw [pow_mul, natCast_pow_sub_one_eq_one hq hpq, one_pow]
  · change (p : ZMod r) ^ ((q - 1) * (r - 1)) = 1
    rw [mul_comm, pow_mul, natCast_pow_sub_one_eq_one hr hpr, one_pow]

/-- Image of `q ^ ((p - 1) * (r - 1))` in `ZMod (p * q * r)` under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_snd_pow_mul_sub_one (hp : p.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    crtTripleEquiv hpq hpr hqr ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1))) = (1, 0, 1) := by
  have hp0 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hr0 : r - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hr.one_lt
  rw [map_pow, crtTripleEquiv_natCast]
  ext
  · change (q : ZMod p) ^ ((p - 1) * (r - 1)) = 1
    rw [pow_mul, natCast_pow_sub_one_eq_one hp hpq.symm, one_pow]
  · simp [zero_pow (mul_ne_zero hp0 hr0)]
  · change (q : ZMod r) ^ ((p - 1) * (r - 1)) = 1
    rw [mul_comm, pow_mul, natCast_pow_sub_one_eq_one hr hqr, one_pow]

/-- Image of `r ^ ((p - 1) * (q - 1))` in `ZMod (p * q * r)` under `ZMod.crtTripleEquiv`. -/
theorem crtTripleEquiv_thd_pow_mul_sub_one (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    crtTripleEquiv hpq hpr hqr ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1))) = (1, 1, 0) := by
  have hp0 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hq0 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq.one_lt
  rw [map_pow, crtTripleEquiv_natCast]
  ext
  · change (r : ZMod p) ^ ((p - 1) * (q - 1)) = 1
    rw [pow_mul, natCast_pow_sub_one_eq_one hp hpr.symm, one_pow]
  · change (r : ZMod q) ^ ((p - 1) * (q - 1)) = 1
    rw [mul_comm, pow_mul, natCast_pow_sub_one_eq_one hq hqr.symm, one_pow]
  · simp [zero_pow (mul_ne_zero hp0 hq0)]

end PrimeCrtEvals

end ZMod

namespace Polynomial

private noncomputable def prodPolyRingEquiv (R₁ R₂ : Type*) [Semiring R₁] [Semiring R₂] :
    (R₁ × R₂)[X] ≃+* R₁[X] × R₂[X] where
  toFun f := (f.map (RingHom.fst R₁ R₂), f.map (RingHom.snd R₁ R₂))
  invFun fg := .ofCoeff <|
    fg.1.coeff.zipWith Prod.mk Prod.mk_zero_zero fg.2.coeff
  left_inv f := by
    ext n <;> simp
  right_inv fg := by
    ext n <;> simp
  map_mul' f g := by ext <;> simp
  map_add' f g := by ext <;> simp

/-- Induced Chinese remainder ring isomorphism
`(ZMod (p * q * r))[X] ≃+* (ZMod p)[X] × (ZMod q)[X] × (ZMod r)[X]` for pairwise coprime
natural numbers `p`, `q`, `r`. -/
noncomputable def zmodCrtTripleEquiv {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    (ZMod (p * q * r))[X] ≃+* (ZMod p)[X] × (ZMod q)[X] × (ZMod r)[X] :=
  (Polynomial.mapEquiv (ZMod.crtTripleEquiv hpq hpr hqr)).trans
    ((prodPolyRingEquiv (ZMod p) (ZMod q × ZMod r)).trans
      (RingEquiv.prodCongr (RingEquiv.refl (ZMod p)[X]) (prodPolyRingEquiv (ZMod q) (ZMod r))))

@[simp]
theorem zmodCrtTripleEquiv_apply {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (f : (ZMod (p * q * r))[X]) :
    zmodCrtTripleEquiv hpq hpr hqr f =
      (f.map (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p)),
       f.map (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q)),
       f.map (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r))) := by
  ext n <;> simp [zmodCrtTripleEquiv, prodPolyRingEquiv]

/-- Image of a constant polynomial `C a` under `Polynomial.zmodCrtTripleEquiv`. -/
theorem zmodCrtTripleEquiv_C {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (a : ZMod (p * q * r)) :
    zmodCrtTripleEquiv hpq hpr hqr (C a) =
      (C (ZMod.cast a), C (ZMod.cast a), C (ZMod.cast a)) := by
  simp [zmodCrtTripleEquiv_apply]

/-- Image of the indeterminate `X` under `Polynomial.zmodCrtTripleEquiv`. -/
theorem zmodCrtTripleEquiv_X {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    zmodCrtTripleEquiv hpq hpr hqr X = (X, X, X) := by
  simp [zmodCrtTripleEquiv_apply]

/-- Two polynomials in `(ZMod (p * q * r))[X]` for pairwise coprime `p, q, r` are equal if and
only if their coefficientwise reductions modulo `p`, `q`, and `r` all agree. -/
theorem eq_iff_zmodCrtTriple {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    {f g : (ZMod (p * q * r))[X]} :
    f = g ↔
      f.map (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p)) =
        g.map (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p)) ∧
      f.map (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q)) =
        g.map (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q)) ∧
      f.map (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r)) =
        g.map (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r)) := by
  rw [← (zmodCrtTripleEquiv hpq hpr hqr).injective.eq_iff, zmodCrtTripleEquiv_apply,
    zmodCrtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff]

@[simp]
theorem map_zmodCrtTripleEquiv_symm_fst {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (t : (ZMod p)[X] × (ZMod q)[X] × (ZMod r)[X]) :
    ((zmodCrtTripleEquiv hpq hpr hqr).symm t).map
      (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p)) = t.1 := by
  have h := (zmodCrtTripleEquiv hpq hpr hqr).apply_symm_apply t
  rw [zmodCrtTripleEquiv_apply] at h
  exact (Prod.ext_iff.mp h).1

@[simp]
theorem map_zmodCrtTripleEquiv_symm_snd {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (t : (ZMod p)[X] × (ZMod q)[X] × (ZMod r)[X]) :
    ((zmodCrtTripleEquiv hpq hpr hqr).symm t).map
      (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q)) = t.2.1 := by
  have h := (zmodCrtTripleEquiv hpq hpr hqr).apply_symm_apply t
  rw [zmodCrtTripleEquiv_apply] at h
  exact (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1

@[simp]
theorem map_zmodCrtTripleEquiv_symm_thd {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (t : (ZMod p)[X] × (ZMod q)[X] × (ZMod r)[X]) :
    ((zmodCrtTripleEquiv hpq hpr hqr).symm t).map
      (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r)) = t.2.2 := by
  have h := (zmodCrtTripleEquiv hpq hpr hqr).apply_symm_apply t
  rw [zmodCrtTripleEquiv_apply] at h
  exact (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2

end Polynomial

/-! ### Lemma 3.1 and Example 3.1: Idempotents of `ZMod (p * q * r)` and `(ZMod (p * q * r))[X]` -/

private lemma isIdempotentElem_ringEquiv_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) {x : R} :
    IsIdempotentElem (e x) ↔ IsIdempotentElem x := by
  rw [IsIdempotentElem, IsIdempotentElem, ← map_mul, e.injective.eq_iff]

private lemma isIdempotentElem_domain_iff {D : Type*} [CommRing D] [IsDomain D] {x : D} :
    IsIdempotentElem x ↔ x = 0 ∨ x = 1 := by
  rw [IsIdempotentElem]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmul : x * (x - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
  · rintro (rfl | rfl) <;> simp

private lemma sq_eq_add_two_domain_iff {D : Type*} [CommRing D] [IsDomain D] {x : D} :
    x ^ 2 = x + 2 ↔ x = 2 ∨ x = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmul : (x - 2) * (x + 1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · rintro (rfl | rfl) <;> ring

private lemma boolTriple_cases {P Q R : Prop}
    {a0 b0 c0 a1 b1 c1 : Prop}
    (ha0 : P ↔ a0 ∨ a1) (hb0 : Q ↔ b0 ∨ b1) (hc0 : R ↔ c0 ∨ c1) :
    (P ∧ Q ∧ R) ↔
      (a0 ∧ b0 ∧ c0) ∨ (a1 ∧ b1 ∧ c1) ∨ (a0 ∧ b0 ∧ c1) ∨ (a0 ∧ b1 ∧ c0) ∨
      (a1 ∧ b0 ∧ c0) ∨ (a0 ∧ b1 ∧ c1) ∨ (a1 ∧ b0 ∧ c1) ∨ (a1 ∧ b1 ∧ c0) := by
  rw [ha0, hb0, hc0]
  tauto

private lemma prime_coprime_triple {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Fact p.Prime ∧ Fact q.Prime ∧ Fact r.Prime ∧
      p.Coprime q ∧ p.Coprime r ∧ q.Coprime r :=
  ⟨⟨hp⟩, ⟨hq⟩, ⟨hr⟩,
    (Nat.coprime_primes hp hq).mpr hpq,
    (Nat.coprime_primes hp hr).mpr hpr,
    (Nat.coprime_primes hq hr).mpr hqr⟩

namespace ZMod

/-- Classification of the 8 idempotents of `ZMod (p * q * r)` for distinct primes `p`, `q`, `r`. -/
theorem isIdempotentElem_triple_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {y : ZMod (p * q * r)} :
    IsIdempotentElem y ↔
      y ∈ ({0, 1, (p * q : ZMod (p * q * r)) ^ (r - 1), (p * r : ZMod (p * q * r)) ^ (q - 1),
        (q * r : ZMod (p * q * r)) ^ (p - 1), (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)),
        (q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1)),
        (r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1))} : Set (ZMod (p * q * r))) := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ := prime_coprime_triple hp hq hr hpq hpr hqr
  let φ := crtTripleEquiv cop_pq cop_pr cop_qr
  have hlhs : IsIdempotentElem y ↔
      ((φ y).1 = 0 ∨ (φ y).1 = 1) ∧
      ((φ y).2.1 = 0 ∨ (φ y).2.1 = 1) ∧
      ((φ y).2.2 = 0 ∨ (φ y).2.2 = 1) := by
    rw [← isIdempotentElem_ringEquiv_iff φ]
    have hprod : IsIdempotentElem (φ y) ↔
        IsIdempotentElem (φ y).1 ∧ IsIdempotentElem (φ y).2.1 ∧ IsIdempotentElem (φ y).2.2 := by
      simp only [IsIdempotentElem, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
    rw [hprod, isIdempotentElem_domain_iff, isIdempotentElem_domain_iff,
      isIdempotentElem_domain_iff]
  rw [hlhs, boolTriple_cases Iff.rfl Iff.rfl Iff.rfl]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← φ.injective.eq_iff, map_zero, map_one, φ,
    crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr,
    crtTripleEquiv_mul_fst_thd_pow hq cop_pq cop_pr cop_qr,
    crtTripleEquiv_mul_snd_thd_pow hp cop_pq cop_pr cop_qr,
    crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr,
    crtTripleEquiv_snd_pow_mul_sub_one hp hr cop_pq cop_pr cop_qr,
    crtTripleEquiv_thd_pow_mul_sub_one hp hq cop_pq cop_pr cop_qr,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]

/-- The 8 idempotents of `ZMod (p * q * r)` for distinct primes `p`, `q`, `r` are pairwise
distinct. -/
theorem nodup_idempotents_triple {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ([0, 1, (p * q : ZMod (p * q * r)) ^ (r - 1), (p * r : ZMod (p * q * r)) ^ (q - 1),
      (q * r : ZMod (p * q * r)) ^ (p - 1), (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)),
      (q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1)),
      (r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1))] : List (ZMod (p * q * r))).Nodup := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ := prime_coprime_triple hp hq hr hpq hpr hqr
  let φ := crtTripleEquiv cop_pq cop_pr cop_qr
  rw [← List.nodup_map_iff φ.injective]
  simp only [List.map_cons, List.map_nil, map_zero, map_one, φ,
    crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr,
    crtTripleEquiv_mul_fst_thd_pow hq cop_pq cop_pr cop_qr,
    crtTripleEquiv_mul_snd_thd_pow hp cop_pq cop_pr cop_qr,
    crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr,
    crtTripleEquiv_snd_pow_mul_sub_one hp hr cop_pq cop_pr cop_qr,
    crtTripleEquiv_thd_pow_mul_sub_one hp hq cop_pq cop_pr cop_qr]
  simp [List.nodup_cons, Prod.ext_iff]

end ZMod

namespace Polynomial

/-- Classification of the 8 idempotents of the polynomial ring `(ZMod (p * q * r))[X]` for
distinct primes `p`, `q`, `r`: every idempotent is a constant polynomial corresponding to one of
the 8 idempotents of `ZMod (p * q * r)`. -/
theorem isIdempotentElem_zmod_triple_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {y : (ZMod (p * q * r))[X]} :
    IsIdempotentElem y ↔
      y ∈ ({0, 1, C ((p * q : ZMod (p * q * r)) ^ (r - 1)),
        C ((p * r : ZMod (p * q * r)) ^ (q - 1)),
        C ((q * r : ZMod (p * q * r)) ^ (p - 1)),
        C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))),
        C ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1))),
        C ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1)))} : Set (ZMod (p * q * r))[X]) := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ := prime_coprime_triple hp hq hr hpq hpr hqr
  have hArm : Ring.IsArmendariz (ZMod (p * q * r)) :=
    (ZMod.crtTripleEquiv cop_pq cop_pr cop_qr).isArmendariz_iff.mpr inferInstance
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hmul : y * (1 - y) = 0 := hy.mul_one_sub_self
    have hdeg : y = C (y.coeff 0) := by
      ext n
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_C_succ]
        have h1 : y.coeff (n + 1) * (1 - y).coeff 0 = 0 :=
          hArm.coeff_mul_eq_zero hmul (n + 1) 0
        have h2 : y.coeff 0 * (1 - y).coeff (n + 1) = 0 :=
          hArm.coeff_mul_eq_zero hmul 0 (n + 1)
        simp only [coeff_sub, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, zero_sub, mul_sub, mul_one, mul_neg] at h1 h2
        have hcomm : y.coeff (n + 1) * y.coeff 0 = y.coeff 0 * y.coeff (n + 1) := mul_comm _ _
        linear_combination h1 - h2 + hcomm
    have hc : IsIdempotentElem (y.coeff 0) := by
      rw [IsIdempotentElem, ← C_inj, C_mul, ← hdeg, hy.eq]
    rcases (ZMod.isIdempotentElem_triple_iff hp hq hr hpq hpr hqr).mp hc with
      h | h | h | h | h | h | h | h <;>
    · rw [hdeg, h]
      simp
  · intro hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    all_goals
      refine IsIdempotentElem.map ?_ C
      rw [ZMod.isIdempotentElem_triple_iff hp hq hr hpq hpr hqr]
      simp

end Polynomial

namespace ZMod

/-- Explicit power evaluations of the 6 nontrivial idempotents of `ZMod 105`
(`p = 3, q = 5, r = 7`). -/
theorem idempotents_105_values :
    (15 : ZMod 105) ^ 6 = 15 ∧
    (21 : ZMod 105) ^ 4 = 21 ∧
    (35 : ZMod 105) ^ 2 = 70 ∧
    (3 : ZMod 105) ^ 24 = 36 ∧
    (5 : ZMod 105) ^ 12 = 85 ∧
    (7 : ZMod 105) ^ 8 = 91 := by
  decide

/-- Classification of the 8 idempotents of `ZMod 105`: `{0, 1, 15, 21, 70, 36, 85, 91}`. -/
theorem isIdempotentElem_105_iff (y : ZMod 105) :
    IsIdempotentElem y ↔ y ∈ ({0, 1, 15, 21, 70, 36, 85, 91} : Set (ZMod 105)) := by
  have h := ZMod.isIdempotentElem_triple_iff (p := 3) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (y := y)
  obtain ⟨h15, h21, h35, h3, h5, h7⟩ := idempotents_105_values
  have heq :
      ({0, 1, ((3 : ℕ) * (5 : ℕ) : ZMod 105) ^ (7 - 1),
        ((3 : ℕ) * (7 : ℕ) : ZMod 105) ^ (5 - 1),
        ((5 : ℕ) * (7 : ℕ) : ZMod 105) ^ (3 - 1),
        ((3 : ℕ) : ZMod 105) ^ ((5 - 1) * (7 - 1)),
        ((5 : ℕ) : ZMod 105) ^ ((3 - 1) * (7 - 1)),
        ((7 : ℕ) : ZMod 105) ^ ((3 - 1) * (5 - 1))} : Set (ZMod 105)) =
      {0, 1, 15, 21, 70, 36, 85, 91} := by
    change ({0, 1, (3 * 5 : ZMod 105) ^ 6, (3 * 7 : ZMod 105) ^ 4, (5 * 7 : ZMod 105) ^ 2,
      (3 : ZMod 105) ^ 24, (5 : ZMod 105) ^ 12, (7 : ZMod 105) ^ 8} : Set (ZMod 105)) = _
    rw [show (3 : ZMod 105) * 5 = 15 by decide, show (3 : ZMod 105) * 7 = 21 by decide,
      show (5 : ZMod 105) * 7 = 35 by decide, h15, h21, h35, h3, h5, h7]
  rwa [heq] at h

/-! ### Lemmas 3.2 and 3.3: Quadratic Congruences Modulo `p * q * r` -/

private lemma triple_eq_iff {A B C : Type*} {x y : A × B × C} :
    x = y ↔ x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2 := by
  rw [Prod.ext_iff, Prod.ext_iff]

private lemma single_pow_cases {a0 a1 b2 bn c2 cn : Prop} :
    ((a0 ∨ a1) ∧ (b2 ∨ bn) ∧ (c2 ∨ cn)) ↔
      (a0 ∧ b2 ∧ c2) ∨ (a1 ∧ b2 ∧ c2) ∨ (a0 ∧ bn ∧ cn) ∨ (a1 ∧ bn ∧ cn) ∨
      (a0 ∧ b2 ∧ cn) ∨ (a1 ∧ b2 ∧ cn) ∨ (a0 ∧ bn ∧ c2) ∨ (a1 ∧ bn ∧ c2) := by
  tauto

private lemma pair_pow_cases {a0 a1 b0 b1 c2 cn : Prop} :
    ((a0 ∨ a1) ∧ (b0 ∨ b1) ∧ (c2 ∨ cn)) ↔
      (a0 ∧ b0 ∧ c2) ∨ (a0 ∧ b0 ∧ cn) ∨ (a1 ∧ b1 ∧ c2) ∨ (a1 ∧ b1 ∧ cn) ∨
      (a0 ∧ b1 ∧ c2) ∨ (a0 ∧ b1 ∧ cn) ∨ (a1 ∧ b0 ∧ c2) ∨ (a1 ∧ b0 ∧ cn) := by
  tauto

/-- Solutions in `ZMod (p * q * r)` to the quadratic congruence
`x ^ 2 = x + 2 * p ^ ((q - 1) * (r - 1))` for distinct primes `p`, `q`, `r`. -/
theorem sq_eq_add_two_mul_single_pow_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {x : ZMod (p * q * r)} :
    x ^ 2 = x + 2 * (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)) ↔
      x ∈ ({2 * (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)),
        (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)) + 1,
        -((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))),
        1 - 2 * (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)),
        (-1 - 2 * (p : ZMod (p * q * r)) ^ (q - 1)) * (p * q : ZMod (p * q * r)) ^ (r - 1) +
          2 * (p : ZMod (p * q * r)) ^ (q - 1),
        (-2 - (p : ZMod (p * q * r)) ^ (q - 1)) * (p * q : ZMod (p * q * r)) ^ (r - 1) +
          (p : ZMod (p * q * r)) ^ (q - 1) + 1,
        (-1 - 2 * (p : ZMod (p * q * r)) ^ (r - 1)) * (p * r : ZMod (p * q * r)) ^ (q - 1) +
          2 * (p : ZMod (p * q * r)) ^ (r - 1),
        (-2 - (p : ZMod (p * q * r)) ^ (r - 1)) * (p * r : ZMod (p * q * r)) ^ (q - 1) +
          (p : ZMod (p * q * r)) ^ (r - 1) + 1} : Set (ZMod (p * q * r))) := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ := prime_coprime_triple hp hq hr hpq hpr hqr
  let φ := crtTripleEquiv cop_pq cop_pr cop_qr
  have hlhs : x ^ 2 = x + 2 * (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)) ↔
      ((φ x).1 = 0 ∨ (φ x).1 = 1) ∧
      ((φ x).2.1 = 2 ∨ (φ x).2.1 = -1) ∧
      ((φ x).2.2 = 2 ∨ (φ x).2.2 = -1) := by
    rw [← φ.injective.eq_iff, map_pow, map_add, map_mul, map_ofNat,
      crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr, sq, triple_eq_iff]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_ofNat, Prod.snd_ofNat, mul_zero, add_zero, mul_one]
    rw [← IsIdempotentElem, isIdempotentElem_domain_iff,
      ← sq, sq_eq_add_two_domain_iff, ← sq, sq_eq_add_two_domain_iff]
  have hs1 : φ (2 * (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) = (0, 2, 2) := by
    rw [map_mul, map_ofNat, crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr]
    ext <;> simp
  have hs2 : φ ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)) + 1) = (1, 2, 2) := by
    rw [map_add, map_one, crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_one, Prod.snd_one] <;> ring
  have hs3 : φ (-((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)))) = (0, -1, -1) := by
    rw [map_neg, crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr]
    ext <;> simp
  have hs4 : φ (1 - 2 * (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) = (1, -1, -1) := by
    rw [map_sub, map_one, map_mul, map_ofNat,
      crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_one, Prod.snd_one, Prod.fst_ofNat, Prod.snd_ofNat] <;> ring
  have hs5 : φ ((-1 - 2 * (p : ZMod (p * q * r)) ^ (q - 1)) *
      (p * q : ZMod (p * q * r)) ^ (r - 1) + 2 * (p : ZMod (p * q * r)) ^ (q - 1)) =
      (0, 2, -1) := by
    rw [map_add, map_mul, map_sub, map_neg, map_one, map_mul, map_ofNat,
      crtTripleEquiv_fst_pow_snd_sub_one hq cop_pq cop_pr cop_qr,
      crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one,
      Prod.fst_ofNat, Prod.snd_ofNat] <;> ring
  have hs6 : φ ((-2 - (p : ZMod (p * q * r)) ^ (q - 1)) *
      (p * q : ZMod (p * q * r)) ^ (r - 1) + (p : ZMod (p * q * r)) ^ (q - 1) + 1) =
      (1, 2, -1) := by
    rw [map_add, map_add, map_one, map_mul, map_sub, map_neg, map_ofNat,
      crtTripleEquiv_fst_pow_snd_sub_one hq cop_pq cop_pr cop_qr,
      crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one,
      Prod.fst_ofNat, Prod.snd_ofNat] <;> ring
  have hs7 : φ ((-1 - 2 * (p : ZMod (p * q * r)) ^ (r - 1)) *
      (p * r : ZMod (p * q * r)) ^ (q - 1) + 2 * (p : ZMod (p * q * r)) ^ (r - 1)) =
      (0, -1, 2) := by
    rw [map_add, map_mul, map_sub, map_neg, map_one, map_mul, map_ofNat,
      crtTripleEquiv_fst_pow_thd_sub_one hr cop_pq cop_pr cop_qr,
      crtTripleEquiv_mul_fst_thd_pow hq cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one,
      Prod.fst_ofNat, Prod.snd_ofNat] <;> ring
  have hs8 : φ ((-2 - (p : ZMod (p * q * r)) ^ (r - 1)) *
      (p * r : ZMod (p * q * r)) ^ (q - 1) + (p : ZMod (p * q * r)) ^ (r - 1) + 1) =
      (1, -1, 2) := by
    rw [map_add, map_add, map_one, map_mul, map_sub, map_neg, map_ofNat,
      crtTripleEquiv_fst_pow_thd_sub_one hr cop_pq cop_pr cop_qr,
      crtTripleEquiv_mul_fst_thd_pow hq cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one,
      Prod.fst_ofNat, Prod.snd_ofNat] <;> ring
  rw [hlhs, single_pow_cases]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← φ.injective.eq_iff,
    hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, triple_eq_iff]

/-- Solutions in `ZMod (p * q * r)` to the quadratic congruence
`x ^ 2 = x + 2 * (p * q) ^ (r - 1)` for distinct primes `p`, `q`, `r`. -/
theorem sq_eq_add_two_mul_pair_pow_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {x : ZMod (p * q * r)} :
    x ^ 2 = x + 2 * (p * q : ZMod (p * q * r)) ^ (r - 1) ↔
      x ∈ ({2 * (p * q : ZMod (p * q * r)) ^ (r - 1),
        -((p * q : ZMod (p * q * r)) ^ (r - 1)),
        (p * q : ZMod (p * q * r)) ^ (r - 1) + 1,
        1 - 2 * (p * q : ZMod (p * q * r)) ^ (r - 1),
        (2 - (p : ZMod (p * q * r)) ^ (q - 1)) * (p * q : ZMod (p * q * r)) ^ (r - 1) +
          (p : ZMod (p * q * r)) ^ (q - 1),
        (-1 - (p : ZMod (p * q * r)) ^ (q - 1)) * (p * q : ZMod (p * q * r)) ^ (r - 1) +
          (p : ZMod (p * q * r)) ^ (q - 1),
        (2 - (q : ZMod (p * q * r)) ^ (p - 1)) * (p * q : ZMod (p * q * r)) ^ (r - 1) +
          (q : ZMod (p * q * r)) ^ (p - 1),
        (-1 - (q : ZMod (p * q * r)) ^ (p - 1)) * (p * q : ZMod (p * q * r)) ^ (r - 1) +
          (q : ZMod (p * q * r)) ^ (p - 1)} : Set (ZMod (p * q * r))) := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ := prime_coprime_triple hp hq hr hpq hpr hqr
  let φ := crtTripleEquiv cop_pq cop_pr cop_qr
  have hlhs : x ^ 2 = x + 2 * (p * q : ZMod (p * q * r)) ^ (r - 1) ↔
      ((φ x).1 = 0 ∨ (φ x).1 = 1) ∧
      ((φ x).2.1 = 0 ∨ (φ x).2.1 = 1) ∧
      ((φ x).2.2 = 2 ∨ (φ x).2.2 = -1) := by
    rw [← φ.injective.eq_iff, map_pow, map_add, map_mul, map_ofNat,
      crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr, sq, triple_eq_iff]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_ofNat, Prod.snd_ofNat, mul_zero, add_zero, mul_one]
    rw [← IsIdempotentElem, isIdempotentElem_domain_iff,
      ← IsIdempotentElem, isIdempotentElem_domain_iff,
      ← sq, sq_eq_add_two_domain_iff]
  have hp1 : φ (2 * (p * q : ZMod (p * q * r)) ^ (r - 1)) = (0, 0, 2) := by
    rw [map_mul, map_ofNat, crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp
  have hp2 : φ (-((p * q : ZMod (p * q * r)) ^ (r - 1))) = (0, 0, -1) := by
    rw [map_neg, crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp
  have hp3 : φ ((p * q : ZMod (p * q * r)) ^ (r - 1) + 1) = (1, 1, 2) := by
    rw [map_add, map_one, crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_one, Prod.snd_one] <;> ring
  have hp4 : φ (1 - 2 * (p * q : ZMod (p * q * r)) ^ (r - 1)) = (1, 1, -1) := by
    rw [map_sub, map_one, map_mul, map_ofNat,
      crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_one, Prod.snd_one, Prod.fst_ofNat, Prod.snd_ofNat] <;> ring
  have hp5 : φ ((2 - (p : ZMod (p * q * r)) ^ (q - 1)) *
      (p * q : ZMod (p * q * r)) ^ (r - 1) + (p : ZMod (p * q * r)) ^ (q - 1)) =
      (0, 1, 2) := by
    rw [map_add, map_mul, map_sub, map_ofNat,
      crtTripleEquiv_fst_pow_snd_sub_one hq cop_pq cop_pr cop_qr,
      crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_ofNat, Prod.snd_ofNat] <;> ring
  have hp6 : φ ((-1 - (p : ZMod (p * q * r)) ^ (q - 1)) *
      (p * q : ZMod (p * q * r)) ^ (r - 1) + (p : ZMod (p * q * r)) ^ (q - 1)) =
      (0, 1, -1) := by
    rw [map_add, map_mul, map_sub, map_neg, map_one,
      crtTripleEquiv_fst_pow_snd_sub_one hq cop_pq cop_pr cop_qr,
      crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] <;> ring
  have hp7 : φ ((2 - (q : ZMod (p * q * r)) ^ (p - 1)) *
      (p * q : ZMod (p * q * r)) ^ (r - 1) + (q : ZMod (p * q * r)) ^ (p - 1)) =
      (1, 0, 2) := by
    rw [map_add, map_mul, map_sub, map_ofNat,
      crtTripleEquiv_snd_pow_fst_sub_one hp cop_pq cop_pr cop_qr,
      crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_ofNat, Prod.snd_ofNat] <;> ring
  have hp8 : φ ((-1 - (q : ZMod (p * q * r)) ^ (p - 1)) *
      (p * q : ZMod (p * q * r)) ^ (r - 1) + (q : ZMod (p * q * r)) ^ (p - 1)) =
      (1, 0, -1) := by
    rw [map_add, map_mul, map_sub, map_neg, map_one,
      crtTripleEquiv_snd_pow_fst_sub_one hp cop_pq cop_pr cop_qr,
      crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] <;> ring
  rw [hlhs, pair_pow_cases]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← φ.injective.eq_iff,
    hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, triple_eq_iff]

end ZMod

end Papers.arxiv_1910_06297
