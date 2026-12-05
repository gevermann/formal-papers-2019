module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Mittal, "Non trivial idempotents of the matrix rings over polynomial ring Z_{pqr}[x]",
arXiv:1910.06297, https://arxiv.org/abs/1910.06297. Original paper copyright (c) 2019 Gaurav
Mittal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1910_06297.Classification

/-!
# Witnessed Proof-Text Discrepancies for `arXiv:1910.06297`

This module provides compiling Lean 4 counterexamples on genuine `ZMod (p * q * r)` and
`Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]` carriers (satisfying all standing hypotheses
of the paper, with distinct primes `p, q, r > 3`) together with the sharp repaired statements for
the proof-text discrepancies recorded in `README.md` (`## Formalization Notes`).

## Main declarations (in `namespace Papers.arxiv_1910_06297`)

- **Lemma 3.1 proof, Cases 3 and 4 (`main.tex`, lines 130 and 132)**:
  - `ZMod.errata_lemma3_1_case3_counterexample`, `ZMod.errata_lemma3_1_case3_repair`.
  - `ZMod.errata_lemma3_1_case4_counterexample`, `ZMod.errata_lemma3_1_case4_repair`.
- **Theorem 3.1 proof, Case 2(4) (`main.tex`, line 255)**:
  - `Matrix.errata_thm3_1_case2_4_necessity_counterexample`: nontrivial idempotent with
    `det G = 0` and `trace G = C (p ^ ((q - 1) * (r - 1)))` failing the `pq k(x)` condition.
  - `Matrix.errata_thm3_1_case2_4_sufficiency_counterexample`: matrix satisfying the `pq k(x)`
    condition that is not idempotent.
  - `Matrix.errata_thm3_1_case2_4_repair`: sharp `qr k(x)` characterization.
- **Theorem 3.1 proof, Case 3(1) (`main.tex`, line 262)**:
  - `ZMod.errata_thm3_1_case3_1_counterexample`, `Matrix.errata_thm3_1_case3_1_repair`.
- **Theorem 3.1 proof, line 287**:
  - `ZMod.errata_thm3_1_line287_counterexample`.

## Source correspondence

- `main.tex`: lines 130, 132, 255, 262, and 287.

## Formalization notes

- All statements above explicitly document and repair the corresponding proof-text discrepancies.
-/

public section

open Polynomial Matrix

namespace Papers.arxiv_1910_06297

private lemma zmodCast_eq {m n : ℕ} (h : m ∣ n) (x : ZMod n) :
    (ZMod.cast x : ZMod m) = ZMod.castHom h (ZMod m) x :=
  (ZMod.castHom_apply (R := ZMod m) (h := h) x).symm

private lemma primes_5_7_11_full :
    Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧
      3 < 5 ∧ 3 < 7 ∧ 3 < 11 ∧ 5 ≠ 7 ∧ 5 ≠ 11 ∧ 7 ≠ 11 := by
  decide

namespace ZMod

/-! ### Lemma 3.1 Proof, Cases 3 and 4 (`main.tex`, lines 130 and 132) -/

/-- Counterexample to Lemma 3.1 proof Case 3 (`main.tex`, line 130): for distinct primes
`p = 5, q = 11, r = 7`, `(p * r) ^ (r - 1)` does not satisfy `≡ 1 (mod q)`. -/
theorem errata_lemma3_1_case3_counterexample :
    (ZMod.cast (((5 : ℕ) * (7 : ℕ) : ZMod (5 * 11 * 7)) ^ (7 - 1)) : ZMod 11) ≠ 1 := by
  have hdvd : 11 ∣ 5 * 11 * 7 := (dvd_mul_left 11 5).trans (dvd_mul_right _ 7)
  rw [← Nat.cast_mul, ← Nat.cast_pow, ZMod.cast_natCast hdvd]
  decide

/-- Sharp repair for Lemma 3.1 proof Case 3: `(p * r) ^ (q - 1)` reduces to `(0, 1, 0)` modulo
`(p, q, r)` for all distinct primes `p, q, r`. -/
theorem errata_lemma3_1_case3_repair {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (ZMod.cast ((p * r : ZMod (p * q * r)) ^ (q - 1)) : ZMod p) = 0 ∧
    (ZMod.cast ((p * r : ZMod (p * q * r)) ^ (q - 1)) : ZMod q) = 1 ∧
    (ZMod.cast ((p * r : ZMod (p * q * r)) ^ (q - 1)) : ZMod r) = 0 := by
  have h := ZMod.crtTripleEquiv_mul_fst_thd_pow hq ((Nat.coprime_primes hp hq).mpr hpq)
    ((Nat.coprime_primes hp hr).mpr hpr) ((Nat.coprime_primes hq hr).mpr hqr)
  rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at h
  exact h

/-- Counterexample to Lemma 3.1 proof Case 4 (`main.tex`, line 132): for distinct primes
`p = 5, q = 7, r = 11`, `(q * r) ^ (r - 1)` does not satisfy `≡ 1 (mod p)`. -/
theorem errata_lemma3_1_case4_counterexample :
    (ZMod.cast (((7 : ℕ) * (11 : ℕ) : ZMod (5 * 7 * 11)) ^ (11 - 1)) : ZMod 5) ≠ 1 := by
  have hdvd : 5 ∣ 5 * 7 * 11 := (dvd_mul_right 5 7).trans (dvd_mul_right _ 11)
  rw [← Nat.cast_mul, ← Nat.cast_pow, ZMod.cast_natCast hdvd]
  decide

/-- Sharp repair for Lemma 3.1 proof Case 4: `(q * r) ^ (p - 1)` reduces to `(1, 0, 0)` modulo
`(p, q, r)` for all distinct primes `p, q, r`. -/
theorem errata_lemma3_1_case4_repair {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (ZMod.cast ((q * r : ZMod (p * q * r)) ^ (p - 1)) : ZMod p) = 1 ∧
    (ZMod.cast ((q * r : ZMod (p * q * r)) ^ (p - 1)) : ZMod q) = 0 ∧
    (ZMod.cast ((q * r : ZMod (p * q * r)) ^ (p - 1)) : ZMod r) = 0 := by
  have h := ZMod.crtTripleEquiv_mul_snd_thd_pow hp ((Nat.coprime_primes hp hq).mpr hpq)
    ((Nat.coprime_primes hp hr).mpr hpr) ((Nat.coprime_primes hq hr).mpr hqr)
  rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at h
  exact h

end ZMod

namespace Matrix

/-! ### Theorem 3.1 Proof, Case 2(4) (`main.tex`, line 255) -/

/-- Counterexample showing necessity failure of the printed `pq k(x)` condition in Theorem 3.1 proof
Case 2(4) (`main.tex`, line 255): for `p = 5, q = 7, r = 11` and `I = 5 ^ ((7 - 1) * (11 - 1))`,
`e = C 2`, `f = C 1`, `g = C 75` produce a nontrivial idempotent with `det G = 0` and
`trace G = C I`, yet `e * (1 - e) - f * g` is not a multiple of `5 * 7` in `(ZMod 385)[X]`. -/
theorem errata_thm3_1_case2_4_necessity_counterexample :
    let I : ZMod (5 * 7 * 11) := (5 : ZMod (5 * 7 * 11)) ^ ((7 - 1) * (11 - 1))
    let e : (ZMod (5 * 7 * 11))[X] := C 2
    let f : (ZMod (5 * 7 * 11))[X] := C 1
    let g : (ZMod (5 * 7 * 11))[X] := C 75
    let G : Matrix (Fin 2) (Fin 2) (ZMod (5 * 7 * 11))[X] :=
      ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))
    IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1 ∧ G.det = 0 ∧ G.trace = C I ∧
      ¬ ∃ k : (ZMod (5 * 7 * 11))[X],
        e * (1 - e) - f * g = C ((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) * k := by
  intro I e f g G
  obtain ⟨hp, hq, hr, hp3, hq3, hr3, hpq, hpr, hqr⟩ := primes_5_7_11_full
  have hscaled : IsDetZeroScaledForm I (7 * 11 : ZMod (5 * 7 * 11)) G := by
    refine ⟨e, f, g, -1, rfl, ?_⟩
    simp only [e, f, g, ← C_sub, ← C_mul, ← C_neg, ← C_1]
    congr 1
  have hmem : (I, (7 * 11 : ZMod (5 * 7 * 11))) ∈ detZeroIdempotentPairs 5 7 11 := by
    simp [detZeroIdempotentPairs_def, I]
  have hcls : IsDetZeroClass 5 7 11 G := Or.inr ⟨_, hmem, hscaled⟩
  obtain ⟨hG, hdet, hne0⟩ :=
    (isDetZeroClass_iff hp hq hr hpq hpr hqr G).mpr hcls
  obtain ⟨_, _, hne1⟩ :=
    (isNontrivialIdempotent_zmod_triple_iff hp hq hr hp3 hq3 hr3 hpq hpr hqr G).mpr
      (Or.inl ⟨hdet, hcls⟩)
  have htr : G.trace = C I := by
    simp only [G, ofFinTwo_trace]
    ring
  refine ⟨hG, hne0, hne1, hdet, htr, ?_⟩
  rintro ⟨k, hk⟩
  have hdvd : 5 ∣ 5 * 7 * 11 := (dvd_mul_right 5 7).trans (dvd_mul_right _ 11)
  let π₅ := ZMod.castHom hdvd (ZMod 5)
  have hk0 := congr_arg (fun p ↦ (p.map π₅).coeff 0) hk
  simp only [e, f, g, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_C,
    coeff_sub, coeff_mul_C, coeff_C_mul, coeff_C_zero, coeff_one, ↓reduceIte] at hk0
  have h35 : π₅ ((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) = 0 := by
    rw [← Nat.cast_mul, ZMod.castHom_apply, ZMod.cast_natCast hdvd, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  rw [h35, zero_mul] at hk0
  have h75 : π₅ 75 = 0 := by
    rw [show (75 : ZMod (5 * 7 * 11)) = (75 : ℕ) by rfl, ZMod.castHom_apply,
      ZMod.cast_natCast hdvd]
    decide
  rw [map_ofNat, map_one, h75] at hk0
  revert hk0
  decide

/-- Counterexample showing sufficiency failure of the printed `pq k(x)` condition in Theorem 3.1
proof Case 2(4) (`main.tex`, line 255): for `p = 5, q = 7, r = 11` and
`I = 5 ^ ((7 - 1) * (11 - 1))`, `e = C 2`, `f = C 1`, `g = C (-37)` satisfy
`e * (1 - e) - f * g = C (5 * 7) * 1`, yet the resulting matrix `G` is not idempotent. -/
theorem errata_thm3_1_case2_4_sufficiency_counterexample :
    let I : ZMod (5 * 7 * 11) := (5 : ZMod (5 * 7 * 11)) ^ ((7 - 1) * (11 - 1))
    let e : (ZMod (5 * 7 * 11))[X] := C 2
    let f : (ZMod (5 * 7 * 11))[X] := C 1
    let g : (ZMod (5 * 7 * 11))[X] := C (-37)
    let G : Matrix (Fin 2) (Fin 2) (ZMod (5 * 7 * 11))[X] :=
      ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))
    e * (1 - e) - f * g = C ((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) * 1 ∧
      ¬ IsIdempotentElem G := by
  intro I e f g G
  refine ⟨?_, fun hG ↦ ?_⟩
  · simp only [e, f, g, ← C_1, ← C_sub, ← C_mul]
    congr 1
  · have hdet_idem := isIdempotentElem_det_of_isIdempotentElem hG
    have hdvd : 11 ∣ 5 * 7 * 11 := dvd_mul_left 11 (5 * 7)
    let π₁₁ := ZMod.castHom hdvd (ZMod 11)
    have hI11 : π₁₁ I = 1 := by
      obtain ⟨hp, hq, hr, _, _, _, hpq, hpr, hqr⟩ := primes_5_7_11_full
      obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
        prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
      have hcrt := ZMod.crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr
      rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hcrt
      dsimp only at hcrt
      simpa [π₁₁, I, ZMod.castHom_apply] using hcrt.2.2
    have hdet_coeff : π₁₁ (G.det.coeff 0) = 2 := by
      have hdet_form : G.det = C (I ^ 2 * (2 * (1 - 2) - 1 * (-37))) := by
        simp only [G, ofFinTwo_det, e, f, g, map_mul, map_sub, map_one, map_pow]
        ring
      rw [hdet_form, coeff_C_zero, map_mul, map_pow, hI11, one_pow, one_mul]
      have h35 : (2 * (1 - 2) - 1 * (-37) : ZMod (5 * 7 * 11)) = (35 : ℕ) := by
        rw [Nat.cast_ofNat]
        norm_num
      rw [h35, ZMod.castHom_apply, ZMod.cast_natCast hdvd]
      decide
    have hidem_coeff : IsIdempotentElem (π₁₁ (G.det.coeff 0)) := by
      have h0 : G.det.coeff 0 * G.det.coeff 0 = G.det.coeff 0 := by
        simpa [IsIdempotentElem] using
          congr_arg (fun p : (ZMod (5 * 7 * 11))[X] ↦ p.coeff 0) hdet_idem.eq
      rw [IsIdempotentElem, ← map_mul, h0]
    rw [hdet_coeff] at hidem_coeff
    have hbad : (2 : ZMod 11) * 2 = 2 := hidem_coeff.eq
    revert hbad
    decide

/-- Sharp repair for Theorem 3.1 proof Case 2(4): for distinct primes `p, q, r` and
`I = p ^ ((q - 1) * (r - 1))`, a matrix `G` with `det G = 0` and `trace G = C I` is idempotent
if and only if `IsDetZeroScaledForm I (q * r) G`. -/
theorem errata_thm3_1_case2_4_repair {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]) :
    (IsIdempotentElem G ∧ G.det = 0 ∧
      G.trace = C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)))) ↔
      IsDetZeroScaledForm ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)))
        (q * r : ZMod (p * q * r)) G := by
  let I : ZMod (p * q * r) := (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))
  let J : ZMod (p * q * r) := (q * r : ZMod (p * q * r))
  constructor
  · rintro ⟨hG, hdet, htr⟩
    have hne : G ≠ 0 := fun h0 ↦ by
      rw [h0, trace_zero] at htr
      have h0I : (0 : ZMod (p * q * r)) = I := C_injective (by rw [C_0]; exact htr)
      obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
        prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
      have hcrt := ZMod.crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr
      rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hcrt
      dsimp only at hcrt
      have : (0 : ZMod q) = 1 := by
        calc (0 : ZMod q) = ZMod.cast (0 : ZMod (p * q * r)) := by simp
          _ = ZMod.cast I := by rw [h0I]
          _ = 1 := hcrt.2.1
      exact zero_ne_one this
    have hcls := (isDetZeroClass_iff hp hq hr hpq hpr hqr G).mp ⟨hG, hdet, hne⟩
    rcases hcls with ⟨e, f, g, hG_eq, _⟩ | ⟨⟨I', J'⟩, hmem, hscaled⟩
    · exfalso
      have htr1 : G.trace = 1 := by rw [hG_eq, ofFinTwo_trace]; ring
      rw [htr1] at htr
      have h1I : (1 : ZMod (p * q * r)) = I := C_injective (by rw [C_1]; exact htr)
      obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
        prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
      have hcrt := ZMod.crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr
      rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hcrt
      dsimp only at hcrt
      have hp_dvd : p ∣ p * q * r := (dvd_mul_right p q).trans (dvd_mul_right _ r)
      have h1p : (ZMod.cast (1 : ZMod (p * q * r)) : ZMod p) = 1 := by
        rw [zmodCast_eq hp_dvd, map_one]
      have : (1 : ZMod p) = 0 := by
        calc (1 : ZMod p) = ZMod.cast (1 : ZMod (p * q * r)) := h1p.symm
          _ = ZMod.cast I := by rw [h1I]
          _ = 0 := hcrt.1
      exact one_ne_zero this
    · have hnodup := ZMod.nodup_idempotents_triple hp hq hr hpq hpr hqr
      obtain ⟨e, f, g, k, hG_eq, hk⟩ := hscaled
      have htr' : G.trace = C I' := by rw [hG_eq, ofFinTwo_trace]; ring
      rw [htr] at htr'
      have hII' : I = I' := C_injective htr'
      have hJJ' : J' = J := by
        rw [detZeroIdempotentPairs_def] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso; exact hnodup.2.2.1.2.2.1 hII'.symm
        · exfalso; exact hnodup.2.2.2.1.2.1 hII'.symm
        · exfalso; exact hnodup.2.2.2.2.1.1 hII'.symm
        · rfl
        · exfalso; exact hnodup.2.2.2.2.2.1.1 hII'
        · exfalso; exact hnodup.2.2.2.2.2.1.2 hII'
      subst hJJ'; subst hII'
      exact ⟨e, f, g, k, hG_eq, hk⟩
  · rintro ⟨e, f, g, k, rfl, hk⟩
    have hmem : (I, J) ∈ detZeroIdempotentPairs p q r := by simp [detZeroIdempotentPairs_def, I, J]
    have hcls : IsDetZeroClass p q r
        (ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))) :=
      Or.inr ⟨(I, J), hmem, e, f, g, k, rfl, hk⟩
    obtain ⟨hG, hdet, _⟩ := (isDetZeroClass_iff hp hq hr hpq hpr hqr _).mpr hcls
    exact ⟨hG, hdet, by rw [ofFinTwo_trace]; ring⟩

end Matrix

namespace ZMod

/-! ### Theorem 3.1 Proof, Case 3(1) (`main.tex`, line 262) and Line 287 -/

/-- Counterexample to Theorem 3.1 proof Case 3(1) (`main.tex`, line 262): for `p = 5, q = 7,
r = 11`, `2 * (p * q) ^ (r - 1)` is neither idempotent nor satisfies
`e + e = 2 * (p * q) ^ (r - 1)`. -/
theorem errata_thm3_1_case3_1_counterexample :
    let e : ZMod (5 * 7 * 11) := 2 * (((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) ^ (11 - 1))
    ¬ IsIdempotentElem e ∧ e + e ≠ e := by
  intro e
  have hdvd : 11 ∣ 5 * 7 * 11 := dvd_mul_left 11 (5 * 7)
  let π₁₁ := ZMod.castHom hdvd (ZMod 11)
  have he11 : π₁₁ e = 2 := by
    obtain ⟨hp, hq, hr, _, _, _, hpq, hpr, hqr⟩ := primes_5_7_11_full
    obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
      Matrix.prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
    have hcrt := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hcrt
    dsimp only at hcrt
    dsimp only [e]
    rw [map_mul, map_ofNat]
    dsimp only [π₁₁]
    rw [ZMod.castHom_apply, hcrt.2.2, mul_one]
  refine ⟨fun hid ↦ ?_, fun hsum ↦ ?_⟩
  · have h := congr_arg π₁₁ hid.eq
    rw [map_mul, he11] at h
    exact absurd h (by decide : (2 : ZMod 11) * 2 ≠ 2)
  · have h := congr_arg π₁₁ hsum
    rw [map_add, he11] at h
    exact absurd h (by decide : (2 : ZMod 11) + 2 ≠ 2)

/-- Counterexample to Theorem 3.1 proof line 287 (`main.tex`, line 287): for `p = 5, q = 7, r = 11`,
`(p * q) ^ (p - 1)` is not an idempotent of `ZMod (p * q * r)`. -/
theorem errata_thm3_1_line287_counterexample :
    ¬ IsIdempotentElem (((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) ^ (5 - 1)) := by
  intro hid
  have hdvd : 11 ∣ 5 * 7 * 11 := dvd_mul_left 11 (5 * 7)
  let π₁₁ := ZMod.castHom hdvd (ZMod 11)
  have h := congr_arg π₁₁ hid.eq
  simp only [map_mul, map_pow, map_natCast] at h
  revert h
  decide

end ZMod

namespace Matrix

/-- Sharp repair for Theorem 3.1 proof Case 3(1) (`main.tex`, line 262): when `p, q, r` are
distinct primes with `3 < r`, `G` is idempotent with `det G = C ((p * q) ^ (r - 1))` and
`trace G = C (2 * (p * q) ^ (r - 1))` iff `G = [[(p * q) ^ (r - 1), 0], [0, (p * q) ^ (r - 1)]]`. -/
theorem errata_thm3_1_case3_1_repair {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hr3 : 3 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]) :
    (IsIdempotentElem G ∧ G.det = C ((p * q : ZMod (p * q * r)) ^ (r - 1)) ∧
      G.trace = C (2 * (p * q : ZMod (p * q * r)) ^ (r - 1))) ↔
      IsPairDetScalarForm (p * q * r) p q r G := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
    prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
  have hp_dvd : p ∣ p * q * r := (dvd_mul_right p q).trans (dvd_mul_right _ r)
  have hq_dvd : q ∣ p * q * r := (dvd_mul_left q p).trans (dvd_mul_right _ r)
  have hr_dvd : r ∣ p * q * r := dvd_mul_left r (p * q)
  have hcrt := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
  rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hcrt
  dsimp only at hcrt
  let π₁ := Polynomial.mapRingHom (ZMod.castHom hp_dvd (ZMod p))
  let π₂ := Polynomial.mapRingHom (ZMod.castHom hq_dvd (ZMod q))
  let π₃ := Polynomial.mapRingHom (ZMod.castHom hr_dvd (ZMod r))
  have hπ₁C : ∀ z : ZMod (p * q * r), π₁ (C z) = C (ZMod.cast z) := fun z ↦ by
    simp [π₁, Polynomial.map_C]
  have hπ₂C : ∀ z : ZMod (p * q * r), π₂ (C z) = C (ZMod.cast z) := fun z ↦ by
    simp [π₂, Polynomial.map_C]
  have hπ₃C : ∀ z : ZMod (p * q * r), π₃ (C z) = C (ZMod.cast z) := fun z ↦ by
    simp [π₃, Polynomial.map_C]
  constructor
  · rintro ⟨hG, hdet, htr⟩
    have hm1 : G.map π₁ = 0 := eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero
      (hG.map π₁.mapMatrix)
      (by rw [← RingHom.mapMatrix_apply, ← π₁.map_det, hdet, hπ₁C, hcrt.1, C_0])
      (by
        rw [← AddMonoidHom.map_trace, htr, hπ₁C, zmodCast_eq hp_dvd, map_mul]
        simp only [← zmodCast_eq hp_dvd, hcrt.1, mul_zero, C_0])
    have hm2 : G.map π₂ = 0 := eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero
      (hG.map π₂.mapMatrix)
      (by rw [← RingHom.mapMatrix_apply, ← π₂.map_det, hdet, hπ₂C, hcrt.2.1, C_0])
      (by
        rw [← AddMonoidHom.map_trace, htr, hπ₂C, zmodCast_eq hq_dvd, map_mul]
        simp only [← zmodCast_eq hq_dvd, hcrt.2.1, mul_zero, C_0])
    have hm3 : G.map π₃ = 1 := eq_one_of_isIdempotentElem_of_det_eq_one
      (hG.map π₃.mapMatrix)
      (by rw [← RingHom.mapMatrix_apply, ← π₃.map_det, hdet, hπ₃C, hcrt.2.2, C_1])
    rw [isPairDetScalarForm_def, eq_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
    refine ⟨?_, ?_, ?_⟩
    · change G.map π₁ = (ofFinTwo _ 0 0 _).map π₁
      rw [hm1, ofFinTwo_map, hπ₁C, hcrt.1, C_0, map_zero, ofFinTwo_zero]
    · change G.map π₂ = (ofFinTwo _ 0 0 _).map π₂
      rw [hm2, ofFinTwo_map, hπ₂C, hcrt.2.1, C_0, map_zero, ofFinTwo_zero]
    · change G.map π₃ = (ofFinTwo _ 0 0 _).map π₃
      rw [hm3, ofFinTwo_map, hπ₃C, hcrt.2.2, C_1, map_zero, ofFinTwo_one]
  · intro hG
    have hcls : IsPairDetClass (p * q * r) p q r G := Or.inl hG
    obtain ⟨hidem, hdet⟩ := (isPairDetClass_iff hp hq hr hr3 hpq hpr hqr G).mpr hcls
    rw [isPairDetScalarForm_def] at hG
    refine ⟨hidem, hdet, ?_⟩
    rw [hG, ofFinTwo_trace, ← C_add, ← two_mul]

end Matrix

end Papers.arxiv_1910_06297
