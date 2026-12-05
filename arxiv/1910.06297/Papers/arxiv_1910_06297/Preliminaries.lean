module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Mittal, "Non trivial idempotents of the matrix rings over polynomial ring Z_{pqr}[x]",
arXiv:1910.06297, https://arxiv.org/abs/1910.06297. Original paper copyright (c) 2019 Gaurav
Mittal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.RingTheory.Polynomial.Armendariz
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.Data.ZMod.LocalStructure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Preliminaries on Reduced Rings, Idempotents, and $2 \times 2$ Matrices

Formalization of Section 2 (Preliminaries) of Gaurav Mittal,
*Non trivial idempotents of the matrix rings over polynomial ring $Z_{pqr}[x]$*
(`arXiv:1910.06297`), together with structural helper lemmas for $2 \times 2$ matrix idempotents
used in the downstream classification.

## Main declarations (in `namespace Papers.arxiv_1910_06297`)

- **Reducedness of `ZMod n`**:
  - `ZMod.isReduced_of_squarefree`, `ZMod.isReduced_iff_squarefree`: `ZMod n` is reduced when `n`
    is squarefree (and for `n ≠ 0`, `IsReduced (ZMod n) ↔ Squarefree n`).
- **Idempotents in polynomial rings over reduced rings**:
  - `Polynomial.isIdempotentElem_iff_of_isReduced`,
    `Polynomial.eq_C_coeff_zero_of_isIdempotentElem`: over any reduced ring `R`, the idempotents
    of `R[X]` coincide with the constant idempotents `Polynomial.C a`.
- **Determinant and trace of $2 \times 2$ idempotent matrices**:
  - `Matrix.trace_sq_eq_trace_add_two_mul_det_of_isIdempotentElem`,
    `Matrix.isIdempotentElem_det_of_isIdempotentElem`: for any $2 \times 2$ idempotent matrix `G`
    over a commutative ring, `G.trace ^ 2 = G.trace + 2 * G.det` and `G.det` is idempotent.
  - `Matrix.det_and_trace_mem_range_C_of_isIdempotentElem`,
    `Matrix.zmod_det_and_trace_mem_range_C_of_isIdempotentElem`: over any reduced commutative
    ring `R` (and in particular `ZMod n` with `Squarefree n`), the determinant and trace of every
    idempotent in `Matrix (Fin 2) (Fin 2) R[X]` lie in the constant subring `R`.
- **Idempotent count in `ZMod n`**:
  - `ZMod.card_isIdempotentElem`: for `0 < n`, `Nat.card {x : ZMod n // IsIdempotentElem x} =
    2 ^ n.primeFactors.card`.
- **Bridge lemmas for $2 \times 2$ matrix idempotents**:
  - `Matrix.isIdempotentElem_fin_two_iff`, `Matrix.eq_one_of_isIdempotentElem_of_det_eq_one`,
    `Matrix.eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero`,
    `Matrix.isIdempotentElem_of_det_eq_zero_of_trace_eq_one`.

## Source correspondence

- `main.tex`, Section 2 (`lines 80–108`):
  - Lemma 2.1 (`lines 82–88`): `ZMod.isReduced_of_squarefree`, `ZMod.isReduced_iff_squarefree`.
  - Theorem 2.1 (`lines 90–95`): `Matrix.det_and_trace_mem_range_C_of_isIdempotentElem`,
    `Matrix.zmod_det_and_trace_mem_range_C_of_isIdempotentElem`.
  - Theorem 2.2 (`lines 97–103`): `Polynomial.isIdempotentElem_iff_of_isReduced`,
    `Polynomial.eq_C_coeff_zero_of_isIdempotentElem`.
  - Lemma 2.2 (`lines 105–107`): `ZMod.card_isIdempotentElem`.
- Entry-equation and determinant/trace bridge identities for Section 3 (`lines 228–244`):
  `Matrix.trace_sq_eq_trace_add_two_mul_det_of_isIdempotentElem`,
  `Matrix.isIdempotentElem_det_of_isIdempotentElem`, `Matrix.isIdempotentElem_fin_two_iff`,
  `Matrix.eq_one_of_isIdempotentElem_of_det_eq_one`,
  `Matrix.eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero`,
  `Matrix.isIdempotentElem_of_det_eq_zero_of_trace_eq_one`.

## Formalization notes

All Section 2 statements hold verbatim as stated.
-/

public section

open Polynomial Matrix

namespace Papers.arxiv_1910_06297

namespace ZMod

/-! ### Reducedness of `ZMod n` -/

/-- If `n` is squarefree, then `ZMod n` is a reduced ring. -/
theorem isReduced_of_squarefree {n : ℕ} (hn : Squarefree n) : IsReduced (ZMod n) :=
  isReduced_zmod.mpr (Or.inl hn)

/-- For nonzero `n : ℕ`, `ZMod n` is reduced if and only if `n` is squarefree. -/
theorem isReduced_iff_squarefree {n : ℕ} (hn : n ≠ 0) : IsReduced (ZMod n) ↔ Squarefree n := by
  simp [isReduced_zmod, hn]

end ZMod

namespace Polynomial

/-! ### Idempotents of `R[X]` over a Reduced Ring -/

/-- Over any reduced ring `R`, a polynomial `f : R[X]` is idempotent if and only if it is a
constant polynomial `Polynomial.C a` for an idempotent element `a : R`. -/
theorem isIdempotentElem_iff_of_isReduced {R : Type*} [Ring R] [IsReduced R] {f : R[X]} :
    IsIdempotentElem f ↔ ∃ a : R, IsIdempotentElem a ∧ f = Polynomial.C a := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hmul : f * (1 - f) = 0 := isIdempotentElem_iff_mul_one_sub_self.mp hf
    have hcoeff := Ring.IsArmendariz.coeff_mul_eq_zero hmul
    refine ⟨f.coeff 0, ?_, ?_⟩
    · have h00 : f.coeff 0 * (1 - f.coeff 0) = 0 := by
        simpa [coeff_sub, coeff_one] using hcoeff 0 0
      exact isIdempotentElem_iff_mul_one_sub_self.mpr h00
    · ext n
      rcases n with _ | n
      · simp
      · have hnn : f.coeff (n + 1) * (-f.coeff (n + 1)) = 0 := by
          simpa [coeff_sub, coeff_one] using hcoeff (n + 1) (n + 1)
        have hsq : f.coeff (n + 1) * f.coeff (n + 1) = 0 := by
          rw [mul_neg, neg_eq_zero] at hnn
          exact hnn
        have hnil : f.coeff (n + 1) = 0 := IsReduced.eq_zero _ ⟨2, by simpa [sq] using hsq⟩
        simp [hnil]
  · rintro ⟨a, ha, rfl⟩
    exact ha.map C

/-- Over a reduced ring `R`, every idempotent `f : R[X]` satisfies `f = Polynomial.C (f.coeff 0)`
with idempotent constant term `f.coeff 0`. -/
theorem eq_C_coeff_zero_of_isIdempotentElem {R : Type*} [Ring R] [IsReduced R] {f : R[X]}
    (hf : IsIdempotentElem f) :
    f = Polynomial.C (f.coeff 0) ∧ IsIdempotentElem (f.coeff 0) := by
  obtain ⟨a, ha, rfl⟩ := isIdempotentElem_iff_of_isReduced.mp hf
  simpa using ha

end Polynomial

namespace Matrix

/-! ### Determinant, Trace, and Entry Equations for $2 \times 2$ Idempotent Matrices -/

/-- For any square idempotent matrix `G` over a commutative ring, `G.det` is idempotent. -/
theorem isIdempotentElem_det_of_isIdempotentElem {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] {G : Matrix n n R} (hG : IsIdempotentElem G) :
    IsIdempotentElem G.det :=
  hG.map (detMonoidHom : Matrix n n R →* R)

/-- Entrywise characterization of idempotence for a $2 \times 2$ matrix over a commutative
semiring `R`. -/
theorem isIdempotentElem_fin_two_iff {R : Type*} [CommSemiring R]
    (G : Matrix (Fin 2) (Fin 2) R) :
    IsIdempotentElem G ↔
      G 0 0 * G 0 0 + G 0 1 * G 1 0 = G 0 0 ∧
      G 0 1 * (G 0 0 + G 1 1) = G 0 1 ∧
      G 1 0 * (G 0 0 + G 1 1) = G 1 0 ∧
      G 0 1 * G 1 0 + G 1 1 * G 1 1 = G 1 1 := by
  have hmul : ∀ i j : Fin 2, (G * G) i j = G i 0 * G 0 j + G i 1 * G 1 j := fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [isIdempotentElem_iff, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, hmul]
  constructor
  · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
    refine ⟨h00, ?_, ?_, ?_⟩
    · calc G 0 1 * (G 0 0 + G 1 1) = G 0 0 * G 0 1 + G 0 1 * G 1 1 := by ring
        _ = G 0 1 := h01
    · calc G 1 0 * (G 0 0 + G 1 1) = G 1 0 * G 0 0 + G 1 1 * G 1 0 := by ring
        _ = G 1 0 := h10
    · rw [mul_comm (G 0 1) (G 1 0)]
      exact h11
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨⟨h00, ?_⟩, ⟨?_, ?_⟩⟩
    · calc G 0 0 * G 0 1 + G 0 1 * G 1 1 = G 0 1 * (G 0 0 + G 1 1) := by ring
        _ = G 0 1 := h01
    · calc G 1 0 * G 0 0 + G 1 1 * G 1 0 = G 1 0 * (G 0 0 + G 1 1) := by ring
        _ = G 1 0 := h10
    · rw [mul_comm (G 1 0) (G 0 1)]
      exact h11

/-- For every idempotent $2 \times 2$ matrix `G` over a commutative ring `R`, its trace and
determinant satisfy `G.trace ^ 2 = G.trace + 2 * G.det`. -/
theorem trace_sq_eq_trace_add_two_mul_det_of_isIdempotentElem {R : Type*} [CommRing R]
    {G : Matrix (Fin 2) (Fin 2) R} (hG : IsIdempotentElem G) :
    G.trace ^ 2 = G.trace + 2 * G.det := by
  obtain ⟨h00, _, _, h11⟩ := (isIdempotentElem_fin_two_iff G).mp hG
  rw [trace_fin_two, det_fin_two]
  calc (G 0 0 + G 1 1) ^ 2
      = (G 0 0 * G 0 0 + G 0 1 * G 1 0) + (G 0 1 * G 1 0 + G 1 1 * G 1 1) +
          2 * (G 0 0 * G 1 1 - G 0 1 * G 1 0) := by ring
    _ = G 0 0 + G 1 1 + 2 * (G 0 0 * G 1 1 - G 0 1 * G 1 0) := by rw [h00, h11]

/-- Over a commutative reduced ring `R` (Kanwar–Khatkar–Sharma), both the determinant and trace of
every idempotent $2 \times 2$ matrix over `R[X]` are constant polynomials in `R`. -/
theorem det_and_trace_mem_range_C_of_isIdempotentElem {R : Type*} [CommRing R] [IsReduced R]
    {G : Matrix (Fin 2) (Fin 2) R[X]} (hG : IsIdempotentElem G) :
    (∃ d : R, G.det = Polynomial.C d) ∧ (∃ t : R, G.trace = Polynomial.C t) := by
  have hdet_idem : IsIdempotentElem G.det := isIdempotentElem_det_of_isIdempotentElem hG
  obtain ⟨d, hd_idem, hd_eq⟩ := Polynomial.isIdempotentElem_iff_of_isReduced.mp hdet_idem
  refine ⟨⟨d, hd_eq⟩, ⟨G.trace.coeff 0, ?_⟩⟩
  have hsq : G.trace ^ 2 = G.trace + 2 * C d := by
    rw [← hd_eq]
    exact trace_sq_eq_trace_add_two_mul_det_of_isIdempotentElem hG
  ext k
  rcases k with _ | k
  · simp
  · rw [coeff_C_succ]
    have hnil : IsNilpotent (G.trace.coeff (k + 1)) := by
      rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
      intro P hP
      have : P.IsPrime := hP
      let q : R →+* R ⧸ P := Ideal.Quotient.mk P
      let qX : R[X] →+* (R ⧸ P)[X] := Polynomial.mapRingHom q
      have htsq : qX G.trace ^ 2 = qX G.trace + 2 * C (q d) := by
        simpa [qX, map_pow, map_add, map_mul, map_ofNat, map_C] using congrArg qX hsq
      have hqd : q d = 0 ∨ q d = 1 :=
        IsIdempotentElem.iff_eq_zero_or_one.mp (hd_idem.map q)
      have ht_const : (qX G.trace).natDegree = 0 := by
        rcases hqd with hq0 | hq1
        · rw [hq0, C_0, mul_zero, add_zero] at htsq
          have hfac : qX G.trace * (qX G.trace - 1) = 0 := by
            rw [mul_sub, mul_one, ← sq, htsq, sub_self]
          rcases mul_eq_zero.mp hfac with ht0 | ht1
          · simp [ht0]
          · have ht_eq : qX G.trace = 1 := sub_eq_zero.mp ht1
            simp [ht_eq]
        · rw [hq1, C_1, mul_one] at htsq
          have hfac : (qX G.trace - 2) * (qX G.trace + 1) = 0 := by
            calc (qX G.trace - 2) * (qX G.trace + 1)
                = qX G.trace ^ 2 - qX G.trace - 2 := by ring
              _ = 0 := by rw [htsq]; ring
          rcases mul_eq_zero.mp hfac with ht2 | htneg1
          · have ht_eq : qX G.trace = C (2 : R ⧸ P) := by
              rw [sub_eq_zero.mp ht2]
              simp only [map_ofNat]
            rw [ht_eq, natDegree_C]
          · have ht_eq : qX G.trace = C (-1 : R ⧸ P) := by
              rw [eq_neg_of_add_eq_zero_left htneg1]
              simp only [map_neg, map_one]
            rw [ht_eq, natDegree_C]
      have hcoeff_q : (qX G.trace).coeff (k + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [ht_const]; exact Nat.succ_pos k)
      change (Polynomial.map q G.trace).coeff (k + 1) = 0 at hcoeff_q
      rw [coeff_map] at hcoeff_q
      exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff_q
    exact IsReduced.eq_zero _ hnil

/-- When `n` is squarefree, both the determinant and trace of every idempotent $2 \times 2$ matrix
over `(ZMod n)[X]` lie in `ZMod n`. -/
theorem zmod_det_and_trace_mem_range_C_of_isIdempotentElem {n : ℕ} (hn : Squarefree n)
    {G : Matrix (Fin 2) (Fin 2) (ZMod n)[X]} (hG : IsIdempotentElem G) :
    (∃ d : ZMod n, G.det = Polynomial.C d) ∧ (∃ t : ZMod n, G.trace = Polynomial.C t) :=
  have : IsReduced (ZMod n) := ZMod.isReduced_of_squarefree hn
  det_and_trace_mem_range_C_of_isIdempotentElem hG

/-- An idempotent matrix over a commutative ring with determinant `1` must equal the identity
matrix `1`. -/
theorem eq_one_of_isIdempotentElem_of_det_eq_one {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] {G : Matrix n n R} (hG : IsIdempotentElem G) (hdet : G.det = 1) :
    G = 1 := by
  have hu : IsUnit G := (isUnit_iff_isUnit_det G).mpr (hdet ▸ isUnit_one)
  exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hG

/-- A $2 \times 2$ idempotent matrix over a commutative ring with `G.det = 0` and `G.trace = 0`
must be `0`. -/
theorem eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero {R : Type*} [CommRing R]
    {G : Matrix (Fin 2) (Fin 2) R} (hG : IsIdempotentElem G) (hdet : G.det = 0)
    (htr : G.trace = 0) : G = 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := (isIdempotentElem_fin_two_iff G).mp hG
  rw [trace_fin_two] at htr
  rw [det_fin_two] at hdet
  have hf : G 0 1 = 0 := by rw [← h01, htr, mul_zero]
  have hg : G 1 0 = 0 := by rw [← h10, htr, mul_zero]
  have h00_sq : G 0 0 * G 0 0 = G 0 0 := by
    calc G 0 0 * G 0 0 = G 0 0 * G 0 0 + G 0 1 * G 1 0 := by rw [hf, zero_mul, add_zero]
      _ = G 0 0 := h00
  have h11_sq : G 1 1 * G 1 1 = G 1 1 := by
    calc G 1 1 * G 1 1 = G 0 1 * G 1 0 + G 1 1 * G 1 1 := by rw [hf, zero_mul, zero_add]
      _ = G 1 1 := h11
  have h00_mul_11 : G 0 0 * G 1 1 = 0 := by
    have h1 : G 0 0 * G 1 1 - 0 = 0 := by simpa [hf] using hdet
    simpa using h1
  have he : G 0 0 = 0 := by
    have hmul_sum : G 0 0 * (G 0 0 + G 1 1) = G 0 0 := by
      rw [mul_add, h00_sq, h00_mul_11, add_zero]
    rw [htr, mul_zero] at hmul_sum
    exact hmul_sum.symm
  have hh : G 1 1 = 0 := by
    rw [he, zero_add] at htr
    exact htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [he, hf, hg, hh]

/-- A $2 \times 2$ matrix over a commutative ring with `G.det = 0` and `G.trace = 1` is
idempotent. -/
theorem isIdempotentElem_of_det_eq_zero_of_trace_eq_one {R : Type*} [CommRing R]
    {G : Matrix (Fin 2) (Fin 2) R} (hdet : G.det = 0) (htr : G.trace = 1) :
    IsIdempotentElem G := by
  rw [trace_fin_two] at htr
  rw [det_fin_two] at hdet
  refine (isIdempotentElem_fin_two_iff G).mpr ⟨?_, ?_, ?_, ?_⟩
  · have hfg : G 0 1 * G 1 0 = G 0 0 * G 1 1 := (sub_eq_zero.mp hdet).symm
    calc G 0 0 * G 0 0 + G 0 1 * G 1 0 = G 0 0 * (G 0 0 + G 1 1) := by rw [hfg]; ring
      _ = G 0 0 := by rw [htr, mul_one]
  · rw [htr, mul_one]
  · rw [htr, mul_one]
  · have hfg : G 0 1 * G 1 0 = G 0 0 * G 1 1 := (sub_eq_zero.mp hdet).symm
    calc G 0 1 * G 1 0 + G 1 1 * G 1 1 = G 1 1 * (G 0 0 + G 1 1) := by rw [hfg]; ring
      _ = G 1 1 := by rw [htr, mul_one]

end Matrix

namespace ZMod

/-! ### Counting Idempotents in `ZMod n` -/

/-- For any positive integer `n`, the total number of idempotent elements in `ZMod n` equals
`2 ^ m`, where `m = n.primeFactors.card` is the number of distinct prime divisors of `n`. -/
theorem card_isIdempotentElem {n : ℕ} (hn : 0 < n) :
    Nat.card {x : ZMod n // IsIdempotentElem x} = 2 ^ n.primeFactors.card := by
  let e : ZMod n ≃+* Π (p : n.primeFactors), ZMod ((p : ℕ) ^ (n.factorization p)) :=
    ZMod.equivPi n hn.ne'
  let eqv :
      {x : ZMod n // IsIdempotentElem x} ≃
        Π (p : n.primeFactors),
          {y : ZMod ((p : ℕ) ^ (n.factorization p)) // IsIdempotentElem y} :=
    { toFun := fun x p ↦ ⟨e x.1 p, by
        simpa [IsIdempotentElem, map_mul] using congrFun (congrArg (fun z ↦ (e z)) x.2) p⟩
      invFun := fun y ↦ ⟨e.symm (fun p ↦ (y p).1), by
        apply e.injective
        ext p
        rw [map_mul, e.apply_symm_apply]
        exact (y p).2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ funext fun p ↦ Subtype.ext (by simp [e.apply_symm_apply]) }
  rw [Nat.card_congr eqv, Nat.card_pi]
  have hfactor :
      ∀ p : n.primeFactors,
        Nat.card {y : ZMod ((p : ℕ) ^ (n.factorization p)) // IsIdempotentElem y} = 2 := fun p ↦ by
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hpow_ge : 1 ≤ n.factorization p :=
      hp.dvd_iff_one_le_factorization hn.ne' |>.mp (Nat.dvd_of_mem_primeFactors p.2)
    have : IsLocalRing (ZMod ((p : ℕ) ^ (n.factorization p))) :=
      ZMod.isLocalRing_prime_pow hp hpow_ge
    let bEquiv :
        Bool ≃ {y : ZMod ((p : ℕ) ^ (n.factorization p)) // IsIdempotentElem y} :=
      { toFun := fun b ↦ if b then ⟨1, IsIdempotentElem.one⟩ else ⟨0, IsIdempotentElem.zero⟩
        invFun := fun y ↦ decide (y.1 = 1)
        left_inv := fun b ↦ by
          cases b
          · simp [zero_ne_one]
          · simp
        right_inv := fun y ↦ by
          have hy_cases : y.1 = 0 ∨ y.1 = 1 :=
            (IsLocalRing.isUnit_or_isUnit_one_sub_self y.1).elim
              (fun ⟨u, hu⟩ ↦ .inr <| sub_eq_zero.mp <| u.mul_right_eq_zero.mp <| by
                rw [mul_sub, mul_one, hu, y.2.eq, sub_self])
              (fun ⟨u, hu⟩ ↦ .inl <| u.mul_right_eq_zero.mp <| by
                rw [hu, y.2.one_sub_mul_self])
          rcases hy_cases with hy0 | hy1
          · apply Subtype.ext
            simp [hy0, zero_ne_one]
          · apply Subtype.ext
            simp [hy1] }
    rw [← Nat.card_congr bEquiv, Nat.card_eq_fintype_card, Fintype.card_bool]
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

end ZMod

end Papers.arxiv_1910_06297
