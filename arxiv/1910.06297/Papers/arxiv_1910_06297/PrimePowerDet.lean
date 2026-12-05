module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Mittal, "Non trivial idempotents of the matrix rings over polynomial ring Z_{pqr}[x]",
arXiv:1910.06297, https://arxiv.org/abs/1910.06297. Original paper copyright (c) 2019 Gaurav
Mittal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1910_06297.MatrixForms

/-!
# Pair-Power and Single-Power Determinant Idempotent Classifications in $M_2(\mathbb{Z}_{pqr}[x])$

This module formalizes Parts 2 and 3 of Theorem 3.1 of Gaurav Mittal, *Non trivial idempotents
of the matrix rings over polynomial ring `Z_{pqr}[x]`* (`arXiv:1910.06297`), classifying all
idempotents in `Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]` whose determinant is a pair-power
idempotent `(a * b) ^ (c - 1)` (Part 2) or a single-power idempotent `a ^ ((b - 1) * (c - 1))`
(Part 3), for distinct primes `p, q, r > 3`.

## Main declarations (in `namespace Papers.arxiv_1910_06297`)

- **Part 2 (Pair-power determinant)**:
  - `Matrix.isPairDetClass_iff`: characterization of idempotents with determinant
    `(p * q) ^ (r - 1)`.
  - `Matrix.isPairDetClass_iff_of_eq`: transport of `Matrix.isPairDetClass_iff` to any modulus
    `N = a * b * c` (covering `(p, q, r)`, `(q, r, p)`, and `(p, r, q)`).
- **Part 3 (Single-power determinant)**:
  - `Matrix.isSingleDetClass_iff`: characterization of idempotents with determinant
    `p ^ ((q - 1) * (r - 1))`.
  - `Matrix.isSingleDetClass_iff_of_eq`: transport of `Matrix.isSingleDetClass_iff` to any modulus
    `N = a * b * c` (covering `(p, q, r)`, `(q, p, r)`, and `(r, p, q)`).

## Source correspondence

- `main.tex`, Section 3, Theorem 3.1:
  - Part 2 (`lines 194–211`, `lines 258–287`): `Matrix.isPairDetClass_iff`,
    `Matrix.isPairDetClass_iff_of_eq`.
  - Part 3 (`lines 212–224`, `lines 289–304`): `Matrix.isSingleDetClass_iff`,
    `Matrix.isSingleDetClass_iff_of_eq`.

## Formalization notes

- In the proof of Case 3(1) (`arXiv:1910.06297`, `line 262`), the scalar value of `e` and `h` is
  printed as `2(pq)^{r-1}` right before writing the matrix with diagonal `(pq)^{r-1}`; and
  `line 287` prints `\det G = (pq)^{p-1}` instead of `(pq)^{r-1}`.
-/

public section

open Polynomial Matrix

namespace Papers.arxiv_1910_06297

namespace Matrix

private lemma zmodCast_eq {m n : ℕ} (h : m ∣ n) (x : ZMod n) :
    (ZMod.cast x : ZMod m) = ZMod.castHom h (ZMod m) x :=
  (ZMod.castHom_apply (R := ZMod m) (h := h) x).symm

private lemma matrix_map_ringEquiv_symm_map {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (G : Matrix (Fin 2) (Fin 2) R) : (G.map e).map e.symm = G := by
  ext i j
  simp

private noncomputable def redPoly₁ (p q r : ℕ) :
    (ZMod (p * q * r))[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p))

private noncomputable def redPoly₂ (p q r : ℕ) :
    (ZMod (p * q * r))[X] →+* (ZMod q)[X] :=
  Polynomial.mapRingHom (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q))

private noncomputable def redPoly₃ (p q r : ℕ) :
    (ZMod (p * q * r))[X] →+* (ZMod r)[X] :=
  Polynomial.mapRingHom (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r))

private lemma redPoly₁_C (p q r : ℕ) (z : ZMod (p * q * r)) :
    redPoly₁ p q r (C z) = C (ZMod.cast z : ZMod p) := by
  simp [redPoly₁, Polynomial.map_C]

private lemma redPoly₂_C (p q r : ℕ) (z : ZMod (p * q * r)) :
    redPoly₂ p q r (C z) = C (ZMod.cast z : ZMod q) := by
  simp [redPoly₂, Polynomial.map_C]

private lemma redPoly₃_C (p q r : ℕ) (z : ZMod (p * q * r)) :
    redPoly₃ p q r (C z) = C (ZMod.cast z : ZMod r) := by
  simp [redPoly₃, Polynomial.map_C]

private lemma prime_triple_setup {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Fact p.Prime ∧ Fact q.Prime ∧ Fact r.Prime ∧
      p.Coprime q ∧ p.Coprime r ∧ q.Coprime r ∧
      p ∣ p * q * r ∧ q ∣ p * q * r ∧ r ∣ p * q * r :=
  let ⟨f1, f2, f3, c12, c13, c23⟩ := prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
  ⟨f1, f2, f3, c12, c13, c23, (dvd_mul_right p q).trans (dvd_mul_right _ r),
    (dvd_mul_left q p).trans (dvd_mul_right _ r), dvd_mul_left r (p * q)⟩

/-! ### Part 2: Pair-Power Determinant Classification -/

private lemma isPairDetMixed_iff_trace_eq {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]} :
    (IsIdempotentElem G ∧
      G.det = C ((p * q : ZMod (p * q * r)) ^ (r - 1)) ∧
      G.trace = C (pairDetMixedTrace (p * q * r) p q r)) ↔
      IsPairDetMixedForm (p * q * r) p q r G := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr, hp_dvd, hq_dvd, hr_dvd⟩ :=
    prime_triple_setup hp hq hr hpq hpr hqr
  have hdet_crt := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
  have hpq_crt := ZMod.crtTripleEquiv_fst_pow_snd_sub_one hq cop_pq cop_pr cop_qr
  have hd_cast :
      (ZMod.cast ((p * q : ZMod (p * q * r)) ^ (r - 1)) : ZMod p) = 0 ∧
      (ZMod.cast ((p * q : ZMod (p * q * r)) ^ (r - 1)) : ZMod q) = 0 ∧
      (ZMod.cast ((p * q : ZMod (p * q * r)) ^ (r - 1)) : ZMod r) = 1 := by
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hdet_crt
    exact hdet_crt
  have ht_cast :
      (ZMod.cast (pairDetMixedTrace (p * q * r) p q r) : ZMod p) = 0 ∧
      (ZMod.cast (pairDetMixedTrace (p * q * r) p q r) : ZMod q) = 1 ∧
      (ZMod.cast (pairDetMixedTrace (p * q * r) p q r) : ZMod r) = 2 := by
    have hp_cast : (ZMod.cast ((p : ZMod (p * q * r)) ^ (q - 1)) : ZMod p) = 0 ∧
        (ZMod.cast ((p : ZMod (p * q * r)) ^ (q - 1)) : ZMod q) = 1 ∧
        (ZMod.cast ((p : ZMod (p * q * r)) ^ (q - 1)) : ZMod r) = (p : ZMod r) ^ (q - 1) := by
      rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hpq_crt
      exact hpq_crt
    rw [pairDetMixedTrace_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [zmodCast_eq hp_dvd, map_add, map_mul, map_sub]
      simp only [← zmodCast_eq hp_dvd, hd_cast.1, hp_cast.1, mul_zero, add_zero]
    · rw [zmodCast_eq hq_dvd, map_add, map_mul, map_sub]
      simp only [← zmodCast_eq hq_dvd, hd_cast.2.1, hp_cast.2.1, mul_zero, zero_add]
    · rw [zmodCast_eq hr_dvd, map_add, map_mul, map_sub, map_ofNat]
      simp only [← zmodCast_eq hr_dvd, hd_cast.2.2, hp_cast.2.2, mul_one, sub_add_cancel]
  have hpr_cast :
      (ZMod.cast (p * r : ZMod (p * q * r)) : ZMod p) = 0 ∧
      (ZMod.cast (p * r : ZMod (p * q * r)) : ZMod q) = p * r ∧
      (ZMod.cast (p * r : ZMod (p * q * r)) : ZMod r) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.cast_mul, ZMod.cast_natCast hp_dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    · rw [← Nat.cast_mul, ZMod.cast_natCast hq_dvd, Nat.cast_mul]
    · rw [← Nat.cast_mul, ZMod.cast_natCast hr_dvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hpr_ne_q : (p * r : ZMod q) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hpq ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one).symm
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hqr ((Nat.dvd_prime hr).mp h |>.resolve_left hq.ne_one)
  constructor
  · rintro ⟨hG, hdet, htr⟩
    have hG1 := hG.map (redPoly₁ p q r).mapMatrix
    have hG3 := hG.map (redPoly₃ p q r).mapMatrix
    have hm1 : G.map (redPoly₁ p q r) = 0 :=
      eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero hG1
        (by
          rw [← RingHom.mapMatrix_apply, ← (redPoly₁ p q r).map_det, hdet, redPoly₁_C, hd_cast.1,
            C_0])
        (by rw [← AddMonoidHom.map_trace, htr, redPoly₁_C, ht_cast.1, C_0])
    have hm3 : G.map (redPoly₃ p q r) = 1 :=
      eq_one_of_isIdempotentElem_of_det_eq_one hG3
        (by
          rw [← RingHom.mapMatrix_apply, ← (redPoly₃ p q r).map_det, hdet, redPoly₃_C,
            hd_cast.2.2, C_1])
    let u : ZMod (p * q * r) := (p * q : ZMod (p * q * r)) ^ (r - 1)
    have hu_p : (ZMod.cast u : ZMod p) = 0 := hd_cast.1
    have hu_r : (ZMod.cast u : ZMod r) = 1 := hd_cast.2.2
    have he_div : ∃ e : (ZMod (p * q * r))[X],
        G 0 0 - C u = C (p * r : ZMod (p * q * r)) * e := by
      rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
      refine ⟨fun _ ↦ ?_, fun hq0 ↦ absurd (hpr_cast.2.1 ▸ hq0) hpr_ne_q, fun _ ↦ ?_⟩
      · have h00 : redPoly₁ p q r (G 0 0) = 0 := by
          simpa [Matrix.map_apply] using congr_fun (congr_fun hm1 0) 0
        change redPoly₁ p q r (G 0 0 - C u) = 0
        rw [map_sub, redPoly₁_C, h00, hu_p, C_0, sub_self]
      · have h00 : redPoly₃ p q r (G 0 0) = 1 := by
          simpa [Matrix.map_apply] using congr_fun (congr_fun hm3 0) 0
        change redPoly₃ p q r (G 0 0 - C u) = 0
        rw [map_sub, redPoly₃_C, h00, hu_r, C_1, sub_self]
    have hf_div : ∃ f : (ZMod (p * q * r))[X], G 0 1 = C (p * r : ZMod (p * q * r)) * f := by
      rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
      refine ⟨fun _ ↦ ?_, fun hq0 ↦ absurd (hpr_cast.2.1 ▸ hq0) hpr_ne_q, fun _ ↦ ?_⟩
      · change redPoly₁ p q r (G 0 1) = 0
        simpa [Matrix.map_apply] using congr_fun (congr_fun hm1 0) 1
      · change redPoly₃ p q r (G 0 1) = 0
        simpa [Matrix.map_apply] using congr_fun (congr_fun hm3 0) 1
    have hg_div : ∃ g : (ZMod (p * q * r))[X], G 1 0 = C (p * r : ZMod (p * q * r)) * g := by
      rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
      refine ⟨fun _ ↦ ?_, fun hq0 ↦ absurd (hpr_cast.2.1 ▸ hq0) hpr_ne_q, fun _ ↦ ?_⟩
      · change redPoly₁ p q r (G 1 0) = 0
        simpa [Matrix.map_apply] using congr_fun (congr_fun hm1 1) 0
      · change redPoly₃ p q r (G 1 0) = 0
        simpa [Matrix.map_apply] using congr_fun (congr_fun hm3 1) 0
    obtain ⟨e, he⟩ := he_div
    obtain ⟨f, hf⟩ := hf_div
    obtain ⟨g, hg⟩ := hg_div
    have h00 : G 0 0 = C u + C (p * r : ZMod (p * q * r)) * e := eq_add_of_sub_eq' he
    have h11 : G 1 1 = C (pairDetMixedTrace (p * q * r) p q r) -
        (C u + C (p * r : ZMod (p * q * r)) * e) := by
      have ht := htr
      rw [trace_fin_two, h00] at ht
      exact eq_sub_of_add_eq' ht
    refine ⟨u, hu_p, hu_r, e, f, g, ?_, ?_⟩
    · conv_lhs => rw [eq_ofFinTwo G, h00, hf, hg, h11]
    · have hd := hdet
      rw [det_fin_two, h00, hf, hg, h11] at hd
      rw [show C ((p * r : ZMod (p * q * r)) ^ 2) = C (p * r : ZMod (p * q * r)) ^ 2 by
        rw [C_pow]]
      linear_combination hd
  · rintro ⟨u, hu_p, hu_r, e, f, g, rfl, hdet_eq⟩
    have hdet : (ofFinTwo (C u + C (p * r : ZMod (p * q * r)) * e)
        (C (p * r : ZMod (p * q * r)) * f)
        (C (p * r : ZMod (p * q * r)) * g)
        (C (pairDetMixedTrace (p * q * r) p q r) -
          (C u + C (p * r : ZMod (p * q * r)) * e))).det =
        C ((p * q : ZMod (p * q * r)) ^ (r - 1)) := by
      rw [ofFinTwo_det]
      rw [show C ((p * r : ZMod (p * q * r)) ^ 2) = C (p * r : ZMod (p * q * r)) ^ 2 by
        rw [C_pow]] at hdet_eq
      linear_combination hdet_eq
    have htr : (ofFinTwo (C u + C (p * r : ZMod (p * q * r)) * e) (C (p * r : ZMod (p * q * r)) * f)
        (C (p * r : ZMod (p * q * r)) * g)
        (C (pairDetMixedTrace (p * q * r) p q r) -
          (C u + C (p * r : ZMod (p * q * r)) * e))).trace =
        C (pairDetMixedTrace (p * q * r) p q r) := by
      rw [ofFinTwo_trace]
      ring
    refine ⟨?_, hdet, htr⟩
    rw [isIdempotentElem_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
    refine ⟨?_, ?_, ?_⟩
    · change IsIdempotentElem ((ofFinTwo _ _ _ _).map (redPoly₁ p q r))
      have hm1 : (ofFinTwo (C u + C (p * r : ZMod (p * q * r)) * e)
          (C (p * r : ZMod (p * q * r)) * f) (C (p * r : ZMod (p * q * r)) * g)
          (C (pairDetMixedTrace (p * q * r) p q r) -
            (C u + C (p * r : ZMod (p * q * r)) * e))).map (redPoly₁ p q r) = 0 := by
        rw [ofFinTwo_map, ← ofFinTwo_zero]
        congr 1
        · rw [map_add, map_mul, redPoly₁_C, redPoly₁_C, hu_p, hpr_cast.1, C_0, zero_mul, add_zero]
        · rw [map_mul, redPoly₁_C, hpr_cast.1, C_0, zero_mul]
        · rw [map_mul, redPoly₁_C, hpr_cast.1, C_0, zero_mul]
        · rw [map_sub, map_add, map_mul, redPoly₁_C, redPoly₁_C, redPoly₁_C, hu_p, hpr_cast.1,
            ht_cast.1, C_0]
          ring
      rw [hm1]
      exact IsIdempotentElem.zero
    · change IsIdempotentElem ((ofFinTwo _ _ _ _).map (redPoly₂ p q r))
      refine isIdempotentElem_of_det_eq_zero_of_trace_eq_one ?_ ?_
      · rw [← RingHom.mapMatrix_apply, ← (redPoly₂ p q r).map_det, hdet, redPoly₂_C, hd_cast.2.1,
          C_0]
      · rw [← AddMonoidHom.map_trace, htr, redPoly₂_C, ht_cast.2.1, C_1]
    · change IsIdempotentElem ((ofFinTwo _ _ _ _).map (redPoly₃ p q r))
      have hm3 : (ofFinTwo (C u + C (p * r : ZMod (p * q * r)) * e)
          (C (p * r : ZMod (p * q * r)) * f) (C (p * r : ZMod (p * q * r)) * g)
          (C (pairDetMixedTrace (p * q * r) p q r) -
            (C u + C (p * r : ZMod (p * q * r)) * e))).map (redPoly₃ p q r) = 1 := by
        rw [ofFinTwo_map, ← ofFinTwo_one]
        congr 1
        · rw [map_add, map_mul, redPoly₃_C, redPoly₃_C, hu_r, hpr_cast.2.2, C_0, C_1, zero_mul,
            add_zero]
        · rw [map_mul, redPoly₃_C, hpr_cast.2.2, C_0, zero_mul]
        · rw [map_mul, redPoly₃_C, hpr_cast.2.2, C_0, zero_mul]
        · rw [map_sub, map_add, map_mul, redPoly₃_C, redPoly₃_C, redPoly₃_C, hu_r, hpr_cast.2.2,
            ht_cast.2.2, C_0, C_1]
          have h2 : (C (2 : ZMod r) : (ZMod r)[X]) = 2 := by rw [← C_ofNat]
          rw [h2]
          ring
      rw [hm3]
      exact IsIdempotentElem.one

private lemma isPairDetMixed_swap_iff_trace_eq {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]} :
    (IsIdempotentElem G ∧
      G.det = C ((p * q : ZMod (p * q * r)) ^ (r - 1)) ∧
      G.trace = C (pairDetMixedTrace (p * q * r) q p r)) ↔
      IsPairDetMixedForm (p * q * r) q p r G := by
  let σ : ZMod (p * q * r) ≃+* ZMod (q * p * r) := ZMod.ringEquivCongr (by ring)
  let σP : (ZMod (p * q * r))[X] ≃+* (ZMod (q * p * r))[X] := Polynomial.mapEquiv σ
  have hσ_nat : ∀ n : ℕ, σ (n : ZMod (p * q * r)) = (n : ZMod (q * p * r)) := map_natCast σ
  have hσ_symm_nat : ∀ n : ℕ, σ.symm (n : ZMod (q * p * r)) = (n : ZMod (p * q * r)) :=
    map_natCast σ.symm
  have hσ_cast_q : ∀ u : ZMod (p * q * r),
      (ZMod.cast (σ u) : ZMod q) = ZMod.cast u := fun u ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective u
    rw [map_intCast, ZMod.cast_intCast ((dvd_mul_right q p).trans (dvd_mul_right _ r)),
      ZMod.cast_intCast ((dvd_mul_left q p).trans (dvd_mul_right _ r))]
  have hσ_cast_r : ∀ u : ZMod (p * q * r),
      (ZMod.cast (σ u) : ZMod r) = ZMod.cast u := fun u ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective u
    rw [map_intCast, ZMod.cast_intCast (dvd_mul_left r (q * p)),
      ZMod.cast_intCast (dvd_mul_left r (p * q))]
  have hσP_C : ∀ z : ZMod (p * q * r), σP (C z) = C (σ z) := fun z ↦ by simp [σP]
  have hσPsymm_C : ∀ z : ZMod (q * p * r), σP.symm (C z) = C (σ.symm z) := fun z ↦ by simp [σP]
  have htrace : σ (pairDetMixedTrace (p * q * r) q p r) =
      pairDetMixedTrace (q * p * r) q p r := by
    simp only [pairDetMixedTrace_def, map_add, map_mul, map_sub, map_ofNat, map_pow, hσ_nat]
  have hdet_eq : σ ((p * q : ZMod (p * q * r)) ^ (r - 1)) =
      (q * p : ZMod (q * p * r)) ^ (r - 1) := by
    simp only [map_pow, map_mul, hσ_nat, mul_comm]
  have hbase := isPairDetMixed_iff_trace_eq hq hp hr hpq.symm hqr hpr (G := G.map σP)
  have h1 : (IsIdempotentElem G ∧
      G.det = C ((p * q : ZMod (p * q * r)) ^ (r - 1)) ∧
      G.trace = C (pairDetMixedTrace (p * q * r) q p r)) ↔
      (IsIdempotentElem (G.map σP) ∧
      (G.map σP).det = C ((q * p : ZMod (q * p * r)) ^ (r - 1)) ∧
      (G.map σP).trace = C (pairDetMixedTrace (q * p * r) q p r)) := by
    constructor
    · rintro ⟨hG, hd, ht⟩
      refine ⟨hG.map σP.toRingHom.mapMatrix, ?_, ?_⟩
      · rw [← RingEquiv.mapMatrix_apply, ← σP.map_det, hd, hσP_C, hdet_eq]
      · rw [← AddMonoidHom.map_trace, ht, hσP_C, htrace]
    · rintro ⟨hG, hd, ht⟩
      refine ⟨?_, ?_, ?_⟩
      · have hG' : IsIdempotentElem ((G.map σP).map σP.symm) :=
          hG.map σP.symm.toRingHom.mapMatrix
        rwa [matrix_map_ringEquiv_symm_map] at hG'
      · have hd' := congr_arg σP.symm hd
        rw [RingEquiv.map_det, RingEquiv.mapMatrix_apply,
          matrix_map_ringEquiv_symm_map, hσPsymm_C, ← hdet_eq, σ.symm_apply_apply] at hd'
        exact hd'
      · have ht' := congr_arg σP.symm ht
        rw [AddMonoidHom.map_trace, matrix_map_ringEquiv_symm_map, hσPsymm_C,
          ← htrace, σ.symm_apply_apply] at ht'
        exact ht'
  have h2 : IsPairDetMixedForm (q * p * r) q p r (G.map σP) ↔
      IsPairDetMixedForm (p * q * r) q p r G := by
    constructor
    · rintro ⟨u, huq, hur, e, f, g, hG, hdet⟩
      refine ⟨σ.symm u, ?_, ?_, σP.symm e, σP.symm f, σP.symm g, ?_, ?_⟩
      · rw [← hσ_cast_q, σ.apply_symm_apply]; exact huq
      · rw [← hσ_cast_r, σ.apply_symm_apply]; exact hur
      · have hG' : G = (G.map σP).map σP.symm := (matrix_map_ringEquiv_symm_map σP G).symm
        rw [hG', hG, ofFinTwo_map]
        congr 1
        · rw [σP.symm.map_add, σP.symm.map_mul, hσPsymm_C, hσPsymm_C, σ.symm.map_mul,
            hσ_symm_nat, hσ_symm_nat]
        · rw [σP.symm.map_mul, hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat]
        · rw [σP.symm.map_mul, hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat]
        · rw [σP.symm.map_sub, σP.symm.map_add, σP.symm.map_mul, hσPsymm_C, hσPsymm_C, hσPsymm_C,
            σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat, ← htrace, σ.symm_apply_apply]
      · have hd' := congr_arg σP.symm hdet
        simp only [σP.symm.map_sub, σP.symm.map_add, σP.symm.map_mul, σP.symm.map_pow, hσPsymm_C,
          σ.symm.map_mul, σ.symm.map_pow, hσ_symm_nat, ← htrace, ← hdet_eq,
          σ.symm_apply_apply] at hd'
        rw [mul_comm (p : ZMod (p * q * r)) q] at hd'
        exact hd'
    · rintro ⟨u, huq, hur, e, f, g, hG, hdet⟩
      refine ⟨σ u, ?_, ?_, σP e, σP f, σP g, ?_, ?_⟩
      · rw [hσ_cast_q]; exact huq
      · rw [hσ_cast_r]; exact hur
      · rw [hG, ofFinTwo_map]
        congr 1
        · rw [σP.map_add, σP.map_mul, hσP_C, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
        · rw [σP.map_mul, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
        · rw [σP.map_mul, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
        · rw [σP.map_sub, σP.map_add, σP.map_mul, hσP_C, hσP_C, hσP_C, σ.map_mul, hσ_nat, hσ_nat,
            htrace]
      · have hd' := congr_arg σP hdet
        simp only [σP.map_sub, σP.map_add, σP.map_mul, σP.map_pow, hσP_C, σ.map_mul, σ.map_pow,
          htrace, hσ_nat] at hd'
        exact hd'
  exact h1.trans (hbase.trans h2)

/-- **Theorem 3.1, Part 2**: For distinct primes `p, q, r` with `3 < r` and any matrix
`G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]`, `G` is idempotent with
`G.det = C ((p * q : ZMod (p * q * r)) ^ (r - 1))` if and only if `G` satisfies
`Matrix.IsPairDetClass (p * q * r) p q r G`. -/
theorem isPairDetClass_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hr3 : 3 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]) :
    (IsIdempotentElem G ∧ G.det = C ((p * q : ZMod (p * q * r)) ^ (r - 1))) ↔
      IsPairDetClass (p * q * r) p q r G := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr, hp_dvd, hq_dvd, hr_dvd⟩ :=
    prime_triple_setup hp hq hr hpq hpr hqr
  have hdet_crt := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
  have hd_cast :
      (ZMod.cast ((p * q : ZMod (p * q * r)) ^ (r - 1)) : ZMod p) = 0 ∧
      (ZMod.cast ((p * q : ZMod (p * q * r)) ^ (r - 1)) : ZMod q) = 0 ∧
      (ZMod.cast ((p * q : ZMod (p * q * r)) ^ (r - 1)) : ZMod r) = 1 := by
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hdet_crt
    exact hdet_crt
  have hr_ne := zmod_ne_of_prime_gt_three hr hr3
  have hr_mod : (ZMod.cast (r : ZMod (p * q * r)) : ZMod p) = r ∧
      (ZMod.cast (r : ZMod (p * q * r)) : ZMod q) = r ∧
      (ZMod.cast (r : ZMod (p * q * r)) : ZMod r) = 0 :=
    ⟨ZMod.cast_natCast hp_dvd r, ZMod.cast_natCast hq_dvd r,
      by rw [ZMod.cast_natCast hr_dvd, ZMod.natCast_self]⟩
  have hr_ne_pq : (r : ZMod p) ≠ 0 ∧ (r : ZMod q) ≠ 0 := by
    constructor
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hpr ((Nat.dvd_prime hr).mp h |>.resolve_left hp.ne_one)
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hqr ((Nat.dvd_prime hr).mp h |>.resolve_left hq.ne_one)
  have hpq_mod : (ZMod.cast (p * q : ZMod (p * q * r)) : ZMod p) = 0 ∧
      (ZMod.cast (p * q : ZMod (p * q * r)) : ZMod q) = 0 ∧
      (ZMod.cast (p * q : ZMod (p * q * r)) : ZMod r) = p * q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.cast_mul, ZMod.cast_natCast hp_dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    · rw [← Nat.cast_mul, ZMod.cast_natCast hq_dvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    · rw [← Nat.cast_mul, ZMod.cast_natCast hr_dvd, Nat.cast_mul]
  have hpq_ne_r : (p * q : ZMod r) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hpr ((Nat.dvd_prime hp).mp h |>.resolve_left hr.ne_one).symm
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hqr ((Nat.dvd_prime hq).mp h |>.resolve_left hr.ne_one).symm
  have hsq : Squarefree (p * q * r) := squarefree_prime_triple hp hq hr hpq hpr hqr
  constructor
  · rintro ⟨hG, hdet⟩
    have hG1 := hG.map (redPoly₁ p q r).mapMatrix
    have hG2 := hG.map (redPoly₂ p q r).mapMatrix
    have hG3 := hG.map (redPoly₃ p q r).mapMatrix
    have hm3 : G.map (redPoly₃ p q r) = 1 := eq_one_of_isIdempotentElem_of_det_eq_one hG3
      (by
        rw [← RingHom.mapMatrix_apply, ← (redPoly₃ p q r).map_det, hdet, redPoly₃_C,
          hd_cast.2.2, C_1])
    obtain ⟨_, ⟨t, ht_eq⟩⟩ := zmod_det_and_trace_mem_range_C_of_isIdempotentElem hsq hG
    have htr_r : (ZMod.cast t : ZMod r) = 2 := by
      have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) (ZMod r)[X] ↦ M.trace) hm3
      rw [← AddMonoidHom.map_trace, ht_eq, redPoly₃_C, trace_one, Fintype.card_fin,
        Nat.cast_ofNat] at h
      have h2 : (2 : (ZMod r)[X]) = C (2 : ZMod r) := by rw [C_ofNat]
      rw [h2] at h
      exact C_injective h
    have htsq : G.trace ^ 2 = G.trace + 2 * G.det :=
      trace_sq_eq_trace_add_two_mul_det_of_isIdempotentElem hG
    rw [ht_eq, hdet, ← C_pow, ← C_ofNat, ← C_mul, ← C_add] at htsq
    have ht_sol := (ZMod.sq_eq_add_two_mul_pair_pow_iff hp hq hr hpq hpr hqr).mp (C_injective htsq)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht_sol
    rcases ht_sol with ht | ht | ht | ht | ht | ht | ht | ht
    · have ht1 : (ZMod.cast t : ZMod p) = 0 := by
        rw [ht, zmodCast_eq hp_dvd, map_mul]
        simp only [← zmodCast_eq hp_dvd, hd_cast.1, mul_zero]
      have ht2 : (ZMod.cast t : ZMod q) = 0 := by
        rw [ht, zmodCast_eq hq_dvd, map_mul]
        simp only [← zmodCast_eq hq_dvd, hd_cast.2.1, mul_zero]
      have hm1 : G.map (redPoly₁ p q r) = 0 :=
        eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero hG1
          (by
            rw [← RingHom.mapMatrix_apply, ← (redPoly₁ p q r).map_det, hdet, redPoly₁_C,
              hd_cast.1, C_0])
          (by rw [← AddMonoidHom.map_trace, ht_eq, redPoly₁_C, ht1, C_0])
      have hm2 : G.map (redPoly₂ p q r) = 0 :=
        eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero hG2
          (by
            rw [← RingHom.mapMatrix_apply, ← (redPoly₂ p q r).map_det, hdet, redPoly₂_C,
              hd_cast.2.1, C_0])
          (by rw [← AddMonoidHom.map_trace, ht_eq, redPoly₂_C, ht2, C_0])
      left
      rw [isPairDetScalarForm_def, eq_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
      refine ⟨?_, ?_, ?_⟩
      · change G.map (redPoly₁ p q r) = (ofFinTwo _ 0 0 _).map (redPoly₁ p q r)
        rw [hm1, ofFinTwo_map, redPoly₁_C, hd_cast.1, C_0, map_zero, ofFinTwo_zero]
      · change G.map (redPoly₂ p q r) = (ofFinTwo _ 0 0 _).map (redPoly₂ p q r)
        rw [hm2, ofFinTwo_map, redPoly₂_C, hd_cast.2.1, C_0, map_zero, ofFinTwo_zero]
      · change G.map (redPoly₃ p q r) = (ofFinTwo _ 0 0 _).map (redPoly₃ p q r)
        rw [hm3, ofFinTwo_map, redPoly₃_C, hd_cast.2.2, C_1, map_zero, ofFinTwo_one]
    · exfalso
      have hc := congr_arg (ZMod.castHom hr_dvd (ZMod r)) ht
      simp only [map_neg] at hc
      simp only [← zmodCast_eq hr_dvd, htr_r, hd_cast.2.2] at hc
      exact hr_ne.2.2.2.1 hc
    · right; left
      have he_div : ∃ e : (ZMod (p * q * r))[X], G 0 0 - 1 = C (r : ZMod (p * q * r)) * e := by
        rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
        refine ⟨fun hp0 ↦ absurd (hr_mod.1 ▸ hp0) hr_ne_pq.1,
          fun hq0 ↦ absurd (hr_mod.2.1 ▸ hq0) hr_ne_pq.2, fun _ ↦ ?_⟩
        have h00 : redPoly₃ p q r (G 0 0) = 1 := by
          simpa [Matrix.map_apply] using congr_fun (congr_fun hm3 0) 0
        change redPoly₃ p q r (G 0 0 - 1) = 0
        rw [map_sub, map_one, h00, sub_self]
      have hf_div : ∃ f : (ZMod (p * q * r))[X], G 0 1 = C (r : ZMod (p * q * r)) * f := by
        rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
        refine ⟨fun hp0 ↦ absurd (hr_mod.1 ▸ hp0) hr_ne_pq.1,
          fun hq0 ↦ absurd (hr_mod.2.1 ▸ hq0) hr_ne_pq.2, fun _ ↦ ?_⟩
        change redPoly₃ p q r (G 0 1) = 0
        simpa [Matrix.map_apply] using congr_fun (congr_fun hm3 0) 1
      have hg_div : ∃ g : (ZMod (p * q * r))[X], G 1 0 = C (r : ZMod (p * q * r)) * g := by
        rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
        refine ⟨fun hp0 ↦ absurd (hr_mod.1 ▸ hp0) hr_ne_pq.1,
          fun hq0 ↦ absurd (hr_mod.2.1 ▸ hq0) hr_ne_pq.2, fun _ ↦ ?_⟩
        change redPoly₃ p q r (G 1 0) = 0
        simpa [Matrix.map_apply] using congr_fun (congr_fun hm3 1) 0
      obtain ⟨e, he⟩ := he_div
      obtain ⟨f, hf⟩ := hf_div
      obtain ⟨g, hg⟩ := hg_div
      have h00 : G 0 0 = 1 + C (r : ZMod (p * q * r)) * e := eq_add_of_sub_eq' he
      have h11 : G 1 1 = C ((p * q : ZMod (p * q * r)) ^ (r - 1)) -
          C (r : ZMod (p * q * r)) * e := by
        have htr := ht_eq
        rw [trace_fin_two, ht, h00, C_add, C_1] at htr
        linear_combination htr
      have hk_div : ∃ k : (ZMod (p * q * r))[X],
          e * (1 + C (r : ZMod (p * q * r)) * e) + C (r : ZMod (p * q * r)) * g * f =
            C (p * q : ZMod (p * q * r)) * k := by
        rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
        have hd_entry : G 0 0 * G 1 1 - G 0 1 * G 1 0 =
            C ((p * q : ZMod (p * q * r)) ^ (r - 1)) := by
          rw [← det_fin_two, hdet]
        rw [h00, hf, hg, h11] at hd_entry
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun hr0 ↦ absurd (hpq_mod.2.2 ▸ hr0) hpq_ne_r⟩
        · have hd1 := congr_arg (redPoly₁ p q r) hd_entry
          simp only [(redPoly₁ p q r).map_sub, (redPoly₁ p q r).map_mul, (redPoly₁ p q r).map_add,
            (redPoly₁ p q r).map_one, redPoly₁_C, hd_cast.1, hr_mod.1, C_0, zero_sub] at hd1
          have hmul0 : C (r : ZMod p) * (redPoly₁ p q r e * (1 + C (r : ZMod p) * redPoly₁ p q r e)
              + C (r : ZMod p) * redPoly₁ p q r g * redPoly₁ p q r f) = 0 := by
            linear_combination -hd1
          have hC_reg : IsSMulRegular (ZMod p)[X] (C (r : ZMod p)) :=
            (IsUnit.map C (Ne.isUnit hr_ne_pq.1)).isRegular.left
          change redPoly₁ p q r (e * (1 + C (r : ZMod (p * q * r)) * e) +
            C (r : ZMod (p * q * r)) * g * f) = 0
          simp only [(redPoly₁ p q r).map_add, (redPoly₁ p q r).map_mul, (redPoly₁ p q r).map_one,
            redPoly₁_C, hr_mod.1]
          exact hC_reg (by simpa [mul_zero] using hmul0)
        · have hd2 := congr_arg (redPoly₂ p q r) hd_entry
          simp only [(redPoly₂ p q r).map_sub, (redPoly₂ p q r).map_mul, (redPoly₂ p q r).map_add,
            (redPoly₂ p q r).map_one, redPoly₂_C, hd_cast.2.1, hr_mod.2.1, C_0, zero_sub] at hd2
          have hmul0 : C (r : ZMod q) * (redPoly₂ p q r e * (1 + C (r : ZMod q) * redPoly₂ p q r e)
              + C (r : ZMod q) * redPoly₂ p q r g * redPoly₂ p q r f) = 0 := by
            linear_combination -hd2
          have hC_reg : IsSMulRegular (ZMod q)[X] (C (r : ZMod q)) :=
            (IsUnit.map C (Ne.isUnit hr_ne_pq.2)).isRegular.left
          change redPoly₂ p q r (e * (1 + C (r : ZMod (p * q * r)) * e) +
            C (r : ZMod (p * q * r)) * g * f) = 0
          simp only [(redPoly₂ p q r).map_add, (redPoly₂ p q r).map_mul, (redPoly₂ p q r).map_one,
            redPoly₂_C, hr_mod.2.1]
          exact hC_reg (by simpa [mul_zero] using hmul0)
      obtain ⟨k, hk⟩ := hk_div
      refine ⟨e, f, g, k, ?_, hk⟩
      conv_lhs => rw [eq_ofFinTwo G, h00, hf, hg, h11]
    · exfalso
      have hc := congr_arg (ZMod.castHom hr_dvd (ZMod r)) ht
      simp only [map_sub, map_one, map_mul, map_ofNat] at hc
      simp only [← zmodCast_eq hr_dvd, htr_r, hd_cast.2.2, mul_one] at hc
      exact hr_ne.2.2.2.1 (by linear_combination hc)
    · right; right; left
      exact (isPairDetMixed_iff_trace_eq hp hq hr hpq hpr hqr).mp
        ⟨hG, hdet, by rw [ht_eq, ht, pairDetMixedTrace_def]⟩
    · exfalso
      have hc := congr_arg (ZMod.castHom hr_dvd (ZMod r)) ht
      simp only [map_add, map_mul, map_sub, map_neg, map_one] at hc
      simp only [← zmodCast_eq hr_dvd, htr_r, hd_cast.2.2, mul_one] at hc
      exact hr_ne.2.2.2.1 (by linear_combination hc)
    · right; right; right
      exact (isPairDetMixed_swap_iff_trace_eq hp hq hr hpq hpr hqr).mp
        ⟨hG, hdet, by rw [ht_eq, ht, pairDetMixedTrace_def]; congr 1; ring⟩
    · exfalso
      have hc := congr_arg (ZMod.castHom hr_dvd (ZMod r)) ht
      simp only [map_add, map_mul, map_sub, map_neg, map_one] at hc
      simp only [← zmodCast_eq hr_dvd, htr_r, hd_cast.2.2, mul_one] at hc
      exact hr_ne.2.2.2.1 (by linear_combination hc)
  · rintro (h2a | h2b | h2c | h2d)
    · rw [isPairDetScalarForm_def] at h2a
      subst h2a
      have hd : (ofFinTwo (C ((p * q : ZMod (p * q * r)) ^ (r - 1))) 0 0
          (C ((p * q : ZMod (p * q * r)) ^ (r - 1)))).det =
          C ((p * q : ZMod (p * q * r)) ^ (r - 1)) := by
        rw [ofFinTwo_det, mul_zero, sub_zero, ← C_mul]
        congr 1
        have hid : IsIdempotentElem ((p * q : ZMod (p * q * r)) ^ (r - 1)) :=
          (ZMod.isIdempotentElem_triple_iff hp hq hr hpq hpr hqr).mpr (by simp)
        exact hid.eq
      refine ⟨?_, hd⟩
      rw [isIdempotentElem_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
      refine ⟨?_, ?_, ?_⟩
      · change IsIdempotentElem ((ofFinTwo _ 0 0 _).map (redPoly₁ p q r))
        rw [ofFinTwo_map, redPoly₁_C, hd_cast.1, C_0, map_zero, ofFinTwo_zero]
        exact IsIdempotentElem.zero
      · change IsIdempotentElem ((ofFinTwo _ 0 0 _).map (redPoly₂ p q r))
        rw [ofFinTwo_map, redPoly₂_C, hd_cast.2.1, C_0, map_zero, ofFinTwo_zero]
        exact IsIdempotentElem.zero
      · change IsIdempotentElem ((ofFinTwo _ 0 0 _).map (redPoly₃ p q r))
        rw [ofFinTwo_map, redPoly₃_C, hd_cast.2.2, C_1, map_zero, ofFinTwo_one]
        exact IsIdempotentElem.one
    · obtain ⟨e, f, g, k, rfl, hk⟩ := h2b
      have hd : (ofFinTwo (1 + C (r : ZMod (p * q * r)) * e) (C (r : ZMod (p * q * r)) * f)
          (C (r : ZMod (p * q * r)) * g)
          (C ((p * q : ZMod (p * q * r)) ^ (r - 1)) - C (r : ZMod (p * q * r)) * e)).det =
          C ((p * q : ZMod (p * q * r)) ^ (r - 1)) := by
        rw [ofFinTwo_det, Polynomial.eq_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
        refine ⟨?_, ?_, ?_⟩
        · have hk1 := congr_arg (redPoly₁ p q r) hk
          simp only [(redPoly₁ p q r).map_add, (redPoly₁ p q r).map_mul, (redPoly₁ p q r).map_one,
            redPoly₁_C, hr_mod.1, hpq_mod.1, C_0, zero_mul] at hk1
          change redPoly₁ p q r _ = redPoly₁ p q r _
          simp only [(redPoly₁ p q r).map_sub, (redPoly₁ p q r).map_mul, (redPoly₁ p q r).map_add,
            (redPoly₁ p q r).map_one, redPoly₁_C, hd_cast.1, hr_mod.1, C_0]
          linear_combination -C (r : ZMod p) * hk1
        · have hk2 := congr_arg (redPoly₂ p q r) hk
          simp only [(redPoly₂ p q r).map_add, (redPoly₂ p q r).map_mul, (redPoly₂ p q r).map_one,
            redPoly₂_C, hr_mod.2.1, hpq_mod.2.1, C_0, zero_mul] at hk2
          change redPoly₂ p q r _ = redPoly₂ p q r _
          simp only [(redPoly₂ p q r).map_sub, (redPoly₂ p q r).map_mul, (redPoly₂ p q r).map_add,
            (redPoly₂ p q r).map_one, redPoly₂_C, hd_cast.2.1, hr_mod.2.1, C_0]
          linear_combination -C (r : ZMod q) * hk2
        · change redPoly₃ p q r _ = redPoly₃ p q r _
          simp only [(redPoly₃ p q r).map_sub, (redPoly₃ p q r).map_mul, (redPoly₃ p q r).map_add,
            (redPoly₃ p q r).map_one, redPoly₃_C, hr_mod.2.2, hd_cast.2.2, C_0, C_1]
          ring
      refine ⟨?_, hd⟩
      rw [isIdempotentElem_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
      refine ⟨?_, ?_, ?_⟩
      · change IsIdempotentElem ((ofFinTwo _ _ _ _).map (redPoly₁ p q r))
        refine isIdempotentElem_of_det_eq_zero_of_trace_eq_one ?_ ?_
        · rw [← RingHom.mapMatrix_apply, ← (redPoly₁ p q r).map_det, hd, redPoly₁_C, hd_cast.1,
            C_0]
        · rw [← AddMonoidHom.map_trace, ofFinTwo_trace]
          simp only [(redPoly₁ p q r).map_add, (redPoly₁ p q r).map_one, (redPoly₁ p q r).map_sub,
            (redPoly₁ p q r).map_mul, redPoly₁_C, hd_cast.1, C_0]
          ring
      · change IsIdempotentElem ((ofFinTwo _ _ _ _).map (redPoly₂ p q r))
        refine isIdempotentElem_of_det_eq_zero_of_trace_eq_one ?_ ?_
        · rw [← RingHom.mapMatrix_apply, ← (redPoly₂ p q r).map_det, hd, redPoly₂_C, hd_cast.2.1,
            C_0]
        · rw [← AddMonoidHom.map_trace, ofFinTwo_trace]
          simp only [(redPoly₂ p q r).map_add, (redPoly₂ p q r).map_one, (redPoly₂ p q r).map_sub,
            (redPoly₂ p q r).map_mul, redPoly₂_C, hd_cast.2.1, C_0]
          ring
      · change IsIdempotentElem ((ofFinTwo _ _ _ _).map (redPoly₃ p q r))
        have hm3 : (ofFinTwo (1 + C (r : ZMod (p * q * r)) * e) (C (r : ZMod (p * q * r)) * f)
            (C (r : ZMod (p * q * r)) * g)
            (C ((p * q : ZMod (p * q * r)) ^ (r - 1)) -
              C (r : ZMod (p * q * r)) * e)).map (redPoly₃ p q r) = 1 := by
          rw [ofFinTwo_map, ← ofFinTwo_one]
          congr 1
          · rw [map_add, map_one, map_mul, redPoly₃_C, hr_mod.2.2, C_0, zero_mul, add_zero]
          · rw [map_mul, redPoly₃_C, hr_mod.2.2, C_0, zero_mul]
          · rw [map_mul, redPoly₃_C, hr_mod.2.2, C_0, zero_mul]
          · rw [map_sub, map_mul, redPoly₃_C, redPoly₃_C, hr_mod.2.2, hd_cast.2.2, C_0, C_1,
              zero_mul, sub_zero]
        rw [hm3]
        exact IsIdempotentElem.one
    · exact ((isPairDetMixed_iff_trace_eq hp hq hr hpq hpr hqr).mpr h2c).imp id And.left
    · exact ((isPairDetMixed_swap_iff_trace_eq hp hq hr hpq hpr hqr).mpr h2d).imp id And.left

/-- Transport `Matrix.isPairDetClass_iff` to any modulus `N = a * b * c` (for the three pair-power
determinant cases `(p, q, r)`, `(q, r, p)`, and `(p, r, q)`). -/
theorem isPairDetClass_iff_of_eq {N a b c : ℕ}
    (hN : N = a * b * c)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hc3 : 3 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    (IsIdempotentElem G ∧ G.det = C ((a * b : ZMod N) ^ (c - 1))) ↔
      IsPairDetClass N a b c G := by
  let σ : ZMod N ≃+* ZMod (a * b * c) := ZMod.ringEquivCongr hN
  let σP : (ZMod N)[X] ≃+* (ZMod (a * b * c))[X] := Polynomial.mapEquiv σ
  have hσ_nat : ∀ n : ℕ, σ (n : ZMod N) = (n : ZMod (a * b * c)) := map_natCast σ
  have hσ_symm_nat : ∀ n : ℕ, σ.symm (n : ZMod (a * b * c)) = (n : ZMod N) := map_natCast σ.symm
  have ha_dvd : a ∣ N := hN ▸ (dvd_mul_right a b).trans (dvd_mul_right _ c)
  have hb_dvd : b ∣ N := hN ▸ (dvd_mul_left b a).trans (dvd_mul_right _ c)
  have hc_dvd : c ∣ N := hN ▸ dvd_mul_left c (a * b)
  have hσ_cast_a : ∀ u : ZMod N, (ZMod.cast (σ u) : ZMod a) = ZMod.cast u := fun u ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective u
    rw [map_intCast, ZMod.cast_intCast ((dvd_mul_right a b).trans (dvd_mul_right _ c)),
      ZMod.cast_intCast ha_dvd]
  have hσ_cast_b : ∀ u : ZMod N, (ZMod.cast (σ u) : ZMod b) = ZMod.cast u := fun u ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective u
    rw [map_intCast, ZMod.cast_intCast ((dvd_mul_left b a).trans (dvd_mul_right _ c)),
      ZMod.cast_intCast hb_dvd]
  have hσ_cast_c : ∀ u : ZMod N, (ZMod.cast (σ u) : ZMod c) = ZMod.cast u := fun u ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective u
    rw [map_intCast, ZMod.cast_intCast (dvd_mul_left c (a * b)), ZMod.cast_intCast hc_dvd]
  have hσP_C : ∀ z : ZMod N, σP (C z) = C (σ z) := fun z ↦ by simp [σP]
  have hσPsymm_C : ∀ z : ZMod (a * b * c), σP.symm (C z) = C (σ.symm z) := fun z ↦ by simp [σP]
  have hdet_eq : σ ((a * b : ZMod N) ^ (c - 1)) = (a * b : ZMod (a * b * c)) ^ (c - 1) := by
    simp only [map_pow, map_mul, hσ_nat]
  have htrace_ab : σ (pairDetMixedTrace N a b c) = pairDetMixedTrace (a * b * c) a b c := by
    simp only [pairDetMixedTrace_def, map_add, map_mul, map_sub, map_ofNat, map_pow, hσ_nat]
  have htrace_ba : σ (pairDetMixedTrace N b a c) = pairDetMixedTrace (a * b * c) b a c := by
    simp only [pairDetMixedTrace_def, map_add, map_mul, map_sub, map_ofNat, map_pow, hσ_nat]
  have hbase := isPairDetClass_iff ha hb hc hc3 hab hac hbc (G.map σP)
  have h1 : (IsIdempotentElem G ∧ G.det = C ((a * b : ZMod N) ^ (c - 1))) ↔
      (IsIdempotentElem (G.map σP) ∧
        (G.map σP).det = C ((a * b : ZMod (a * b * c)) ^ (c - 1))) := by
    constructor
    · rintro ⟨hG, hd⟩
      refine ⟨hG.map σP.toRingHom.mapMatrix, ?_⟩
      rw [← RingEquiv.mapMatrix_apply, ← σP.map_det, hd, hσP_C, hdet_eq]
    · rintro ⟨hG, hd⟩
      refine ⟨?_, ?_⟩
      · have hG' : IsIdempotentElem ((G.map σP).map σP.symm) :=
          hG.map σP.symm.toRingHom.mapMatrix
        rwa [matrix_map_ringEquiv_symm_map] at hG'
      · have hd' := congr_arg σP.symm hd
        rw [RingEquiv.map_det, RingEquiv.mapMatrix_apply,
          matrix_map_ringEquiv_symm_map, hσPsymm_C, ← hdet_eq, σ.symm_apply_apply] at hd'
        exact hd'
  have h2 : IsPairDetClass (a * b * c) a b c (G.map σP) ↔ IsPairDetClass N a b c G := by
    constructor
    · intro h
      have hG_back : G = (G.map σP).map σP.symm := (matrix_map_ringEquiv_symm_map σP G).symm
      rcases h with h2a | h2b | h2c | h2d
      · rw [isPairDetScalarForm_def] at h2a
        left
        rw [isPairDetScalarForm_def, hG_back, h2a, ofFinTwo_map, map_zero, hσPsymm_C,
          ← hdet_eq, σ.symm_apply_apply]
      · obtain ⟨e, f, g, k, hG, hk⟩ := h2b
        right; left
        refine ⟨σP.symm e, σP.symm f, σP.symm g, σP.symm k, ?_, ?_⟩
        · rw [hG_back, hG, ofFinTwo_map]
          congr 1
          · rw [σP.symm.map_add, σP.symm.map_one, σP.symm.map_mul, hσPsymm_C, hσ_symm_nat]
          · rw [σP.symm.map_mul, hσPsymm_C, hσ_symm_nat]
          · rw [σP.symm.map_mul, hσPsymm_C, hσ_symm_nat]
          · rw [σP.symm.map_sub, σP.symm.map_mul, hσPsymm_C, hσPsymm_C, ← hdet_eq,
              σ.symm_apply_apply, hσ_symm_nat]
        · have hk' := congr_arg σP.symm hk
          simpa only [σP.symm.map_add, σP.symm.map_mul, σP.symm.map_one, hσPsymm_C,
            σ.symm.map_mul, hσ_symm_nat] using hk'
      · obtain ⟨u, hua, huc, e, f, g, hG, hdet⟩ := h2c
        right; right; left
        refine ⟨σ.symm u, by rw [← hσ_cast_a, σ.apply_symm_apply]; exact hua,
          by rw [← hσ_cast_c, σ.apply_symm_apply]; exact huc,
          σP.symm e, σP.symm f, σP.symm g, ?_, ?_⟩
        · rw [hG_back, hG, ofFinTwo_map]
          congr 1
          · rw [σP.symm.map_add, σP.symm.map_mul, hσPsymm_C, hσPsymm_C, σ.symm.map_mul,
              hσ_symm_nat, hσ_symm_nat]
          · rw [σP.symm.map_mul, hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat]
          · rw [σP.symm.map_mul, hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat]
          · rw [σP.symm.map_sub, σP.symm.map_add, σP.symm.map_mul, hσPsymm_C, hσPsymm_C,
              hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat, ← htrace_ab,
              σ.symm_apply_apply]
        · have hd' := congr_arg σP.symm hdet
          simpa only [σP.symm.map_sub, σP.symm.map_add, σP.symm.map_mul, σP.symm.map_pow,
            hσPsymm_C, σ.symm.map_mul, σ.symm.map_pow, hσ_symm_nat, ← htrace_ab, ← hdet_eq,
            σ.symm_apply_apply] using hd'
      · obtain ⟨u, hub, huc, e, f, g, hG, hdet⟩ := h2d
        right; right; right
        refine ⟨σ.symm u, by rw [← hσ_cast_b, σ.apply_symm_apply]; exact hub,
          by rw [← hσ_cast_c, σ.apply_symm_apply]; exact huc,
          σP.symm e, σP.symm f, σP.symm g, ?_, ?_⟩
        · rw [hG_back, hG, ofFinTwo_map]
          congr 1
          · rw [σP.symm.map_add, σP.symm.map_mul, hσPsymm_C, hσPsymm_C, σ.symm.map_mul,
              hσ_symm_nat, hσ_symm_nat]
          · rw [σP.symm.map_mul, hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat]
          · rw [σP.symm.map_mul, hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat]
          · rw [σP.symm.map_sub, σP.symm.map_add, σP.symm.map_mul, hσPsymm_C, hσPsymm_C,
              hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat, ← htrace_ba,
              σ.symm_apply_apply]
        · have hd' := congr_arg σP.symm hdet
          simp only [σP.symm.map_sub, σP.symm.map_add, σP.symm.map_mul, σP.symm.map_pow,
            hσPsymm_C, σ.symm.map_mul, σ.symm.map_pow, hσ_symm_nat, ← htrace_ba,
            σ.symm_apply_apply] at hd'
          exact hd'
    · intro h
      rcases h with h2a | h2b | h2c | h2d
      · rw [isPairDetScalarForm_def] at h2a
        left
        rw [isPairDetScalarForm_def, h2a, ofFinTwo_map, map_zero, hσP_C, hdet_eq]
      · obtain ⟨e, f, g, k, hG, hk⟩ := h2b
        right; left
        refine ⟨σP e, σP f, σP g, σP k, ?_, ?_⟩
        · rw [hG, ofFinTwo_map]
          congr 1
          · rw [σP.map_add, σP.map_one, σP.map_mul, hσP_C, hσ_nat]
          · rw [σP.map_mul, hσP_C, hσ_nat]
          · rw [σP.map_mul, hσP_C, hσ_nat]
          · rw [σP.map_sub, σP.map_mul, hσP_C, hσP_C, hdet_eq, hσ_nat]
        · have hk' := congr_arg σP hk
          simpa only [σP.map_add, σP.map_mul, σP.map_one, hσP_C, σ.map_mul, hσ_nat] using hk'
      · obtain ⟨u, hua, huc, e, f, g, hG, hdet⟩ := h2c
        right; right; left
        refine ⟨σ u, by rw [hσ_cast_a]; exact hua, by rw [hσ_cast_c]; exact huc,
          σP e, σP f, σP g, ?_, ?_⟩
        · rw [hG, ofFinTwo_map]
          congr 1
          · rw [σP.map_add, σP.map_mul, hσP_C, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
          · rw [σP.map_mul, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
          · rw [σP.map_mul, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
          · rw [σP.map_sub, σP.map_add, σP.map_mul, hσP_C, hσP_C, hσP_C, σ.map_mul, hσ_nat,
              hσ_nat, htrace_ab]
        · have hd' := congr_arg σP hdet
          simpa only [σP.map_sub, σP.map_add, σP.map_mul, σP.map_pow, hσP_C, σ.map_mul, σ.map_pow,
            htrace_ab, hdet_eq, hσ_nat] using hd'
      · obtain ⟨u, hub, huc, e, f, g, hG, hdet⟩ := h2d
        right; right; right
        refine ⟨σ u, by rw [hσ_cast_b]; exact hub, by rw [hσ_cast_c]; exact huc,
          σP e, σP f, σP g, ?_, ?_⟩
        · rw [hG, ofFinTwo_map]
          congr 1
          · rw [σP.map_add, σP.map_mul, hσP_C, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
          · rw [σP.map_mul, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
          · rw [σP.map_mul, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
          · rw [σP.map_sub, σP.map_add, σP.map_mul, hσP_C, hσP_C, hσP_C, σ.map_mul, hσ_nat,
              hσ_nat, htrace_ba]
        · have hd' := congr_arg σP hdet
          simp only [σP.map_sub, σP.map_add, σP.map_mul, σP.map_pow, hσP_C, σ.map_mul, σ.map_pow,
            htrace_ba, hσ_nat] at hd'
          exact hd'
  exact h1.trans (hbase.trans h2)

/-! ### Part 3: Single-Power Determinant Classification -/

/-- **Theorem 3.1, Part 3**: For distinct primes `p, q, r` with `3 < q` and `3 < r`, and any matrix
`G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]`, `G` is idempotent with
`G.det = C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)))` if and only if `G` satisfies
`Matrix.IsSingleDetClass (p * q * r) p q r G`. -/
theorem isSingleDetClass_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hq3 : 3 < q) (hr3 : 3 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]) :
    (IsIdempotentElem G ∧ G.det = C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)))) ↔
      IsSingleDetClass (p * q * r) p q r G := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr, hp_dvd, hq_dvd, hr_dvd⟩ :=
    prime_triple_setup hp hq hr hpq hpr hqr
  have hdet_crt := ZMod.crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr
  have hd_cast :
      (ZMod.cast ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) : ZMod p) = 0 ∧
      (ZMod.cast ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) : ZMod q) = 1 ∧
      (ZMod.cast ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) : ZMod r) = 1 := by
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hdet_crt
    exact hdet_crt
  have hq_ne := zmod_ne_of_prime_gt_three hq hq3
  have hr_ne := zmod_ne_of_prime_gt_three hr hr3
  have hqr_mod : (ZMod.cast (q * r : ZMod (p * q * r)) : ZMod p) = q * r ∧
      (ZMod.cast (q * r : ZMod (p * q * r)) : ZMod q) = 0 ∧
      (ZMod.cast (q * r : ZMod (p * q * r)) : ZMod r) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.cast_mul, ZMod.cast_natCast hp_dvd, Nat.cast_mul]
    · rw [← Nat.cast_mul, ZMod.cast_natCast hq_dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    · rw [← Nat.cast_mul, ZMod.cast_natCast hr_dvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hqr_ne_p : (q * r : ZMod p) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hpq ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one)
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hpr ((Nat.dvd_prime hr).mp h |>.resolve_left hp.ne_one)
  have hp_mod : (ZMod.cast (p : ZMod (p * q * r)) : ZMod p) = 0 ∧
      (ZMod.cast (p : ZMod (p * q * r)) : ZMod q) = p ∧
      (ZMod.cast (p : ZMod (p * q * r)) : ZMod r) = p :=
    ⟨by rw [ZMod.cast_natCast hp_dvd, ZMod.natCast_self], ZMod.cast_natCast hq_dvd p,
      ZMod.cast_natCast hr_dvd p⟩
  have hp_ne_qr : (p : ZMod q) ≠ 0 ∧ (p : ZMod r) ≠ 0 := by
    constructor
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hpq ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one).symm
    · intro h; rw [ZMod.natCast_eq_zero_iff] at h
      exact hpr ((Nat.dvd_prime hp).mp h |>.resolve_left hr.ne_one).symm
  have hsq : Squarefree (p * q * r) := squarefree_prime_triple hp hq hr hpq hpr hqr
  constructor
  · rintro ⟨hG, hdet⟩
    have hG1 := hG.map (redPoly₁ p q r).mapMatrix
    have hG2 := hG.map (redPoly₂ p q r).mapMatrix
    have hG3 := hG.map (redPoly₃ p q r).mapMatrix
    have hm2 : G.map (redPoly₂ p q r) = 1 := eq_one_of_isIdempotentElem_of_det_eq_one hG2
      (by
        rw [← RingHom.mapMatrix_apply, ← (redPoly₂ p q r).map_det, hdet, redPoly₂_C,
          hd_cast.2.1, C_1])
    have hm3 : G.map (redPoly₃ p q r) = 1 := eq_one_of_isIdempotentElem_of_det_eq_one hG3
      (by
        rw [← RingHom.mapMatrix_apply, ← (redPoly₃ p q r).map_det, hdet, redPoly₃_C,
          hd_cast.2.2, C_1])
    obtain ⟨_, ⟨t, ht_eq⟩⟩ := zmod_det_and_trace_mem_range_C_of_isIdempotentElem hsq hG
    have htr_q : (ZMod.cast t : ZMod q) = 2 := by
      have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q)[X] ↦ M.trace) hm2
      rw [← AddMonoidHom.map_trace, ht_eq, redPoly₂_C, trace_one, Fintype.card_fin,
        Nat.cast_ofNat] at h
      have h2 : (2 : (ZMod q)[X]) = C (2 : ZMod q) := by rw [C_ofNat]
      rw [h2] at h
      exact C_injective h
    have htr_r : (ZMod.cast t : ZMod r) = 2 := by
      have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) (ZMod r)[X] ↦ M.trace) hm3
      rw [← AddMonoidHom.map_trace, ht_eq, redPoly₃_C, trace_one, Fintype.card_fin,
        Nat.cast_ofNat] at h
      have h2 : (2 : (ZMod r)[X]) = C (2 : ZMod r) := by rw [C_ofNat]
      rw [h2] at h
      exact C_injective h
    have htsq : G.trace ^ 2 = G.trace + 2 * G.det :=
      trace_sq_eq_trace_add_two_mul_det_of_isIdempotentElem hG
    rw [ht_eq, hdet, ← C_pow, ← C_ofNat, ← C_mul, ← C_add] at htsq
    have ht_sol := (ZMod.sq_eq_add_two_mul_single_pow_iff hp hq hr hpq hpr hqr).mp
      (C_injective htsq)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht_sol
    rcases ht_sol with ht | ht | ht | ht | ht | ht | ht | ht
    · have ht1 : (ZMod.cast t : ZMod p) = 0 := by
        rw [ht, zmodCast_eq hp_dvd, map_mul]
        simp only [← zmodCast_eq hp_dvd, hd_cast.1, mul_zero]
      have hm1 : G.map (redPoly₁ p q r) = 0 :=
        eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero hG1
          (by
            rw [← RingHom.mapMatrix_apply, ← (redPoly₁ p q r).map_det, hdet, redPoly₁_C,
              hd_cast.1, C_0])
          (by rw [← AddMonoidHom.map_trace, ht_eq, redPoly₁_C, ht1, C_0])
      left
      rw [isSingleDetScalarForm_def, eq_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
      refine ⟨?_, ?_, ?_⟩
      · change G.map (redPoly₁ p q r) = (ofFinTwo _ 0 0 _).map (redPoly₁ p q r)
        rw [hm1, ofFinTwo_map, redPoly₁_C, hd_cast.1, C_0, map_zero, ofFinTwo_zero]
      · change G.map (redPoly₂ p q r) = (ofFinTwo _ 0 0 _).map (redPoly₂ p q r)
        rw [hm2, ofFinTwo_map, redPoly₂_C, hd_cast.2.1, C_1, map_zero, ofFinTwo_one]
      · change G.map (redPoly₃ p q r) = (ofFinTwo _ 0 0 _).map (redPoly₃ p q r)
        rw [hm3, ofFinTwo_map, redPoly₃_C, hd_cast.2.2, C_1, map_zero, ofFinTwo_one]
    · right
      have he_div : ∃ e : (ZMod (p * q * r))[X],
          G 0 0 - 1 = C (q * r : ZMod (p * q * r)) * e := by
        rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
        refine ⟨fun hp0 ↦ absurd (hqr_mod.1 ▸ hp0) hqr_ne_p, fun _ ↦ ?_, fun _ ↦ ?_⟩
        · have h00 : redPoly₂ p q r (G 0 0) = 1 := by
            simpa [Matrix.map_apply] using congr_fun (congr_fun hm2 0) 0
          change redPoly₂ p q r (G 0 0 - 1) = 0
          rw [map_sub, map_one, h00, sub_self]
        · have h00 : redPoly₃ p q r (G 0 0) = 1 := by
            simpa [Matrix.map_apply] using congr_fun (congr_fun hm3 0) 0
          change redPoly₃ p q r (G 0 0 - 1) = 0
          rw [map_sub, map_one, h00, sub_self]
      have hf_div : ∃ f : (ZMod (p * q * r))[X],
          G 0 1 = C (q * r : ZMod (p * q * r)) * f := by
        rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
        refine ⟨fun hp0 ↦ absurd (hqr_mod.1 ▸ hp0) hqr_ne_p, fun _ ↦ ?_, fun _ ↦ ?_⟩
        · change redPoly₂ p q r (G 0 1) = 0
          simpa [Matrix.map_apply] using congr_fun (congr_fun hm2 0) 1
        · change redPoly₃ p q r (G 0 1) = 0
          simpa [Matrix.map_apply] using congr_fun (congr_fun hm3 0) 1
      have hg_div : ∃ g : (ZMod (p * q * r))[X],
          G 1 0 = C (q * r : ZMod (p * q * r)) * g := by
        rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
        refine ⟨fun hp0 ↦ absurd (hqr_mod.1 ▸ hp0) hqr_ne_p, fun _ ↦ ?_, fun _ ↦ ?_⟩
        · change redPoly₂ p q r (G 1 0) = 0
          simpa [Matrix.map_apply] using congr_fun (congr_fun hm2 1) 0
        · change redPoly₃ p q r (G 1 0) = 0
          simpa [Matrix.map_apply] using congr_fun (congr_fun hm3 1) 0
      obtain ⟨e, he⟩ := he_div
      obtain ⟨f, hf⟩ := hf_div
      obtain ⟨g, hg⟩ := hg_div
      have h00 : G 0 0 = 1 + C (q * r : ZMod (p * q * r)) * e := eq_add_of_sub_eq' he
      have h11 : G 1 1 = C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) -
          C (q * r : ZMod (p * q * r)) * e := by
        have htr := ht_eq
        rw [trace_fin_two, ht, h00, C_add, C_1] at htr
        linear_combination htr
      have hk_div : ∃ k : (ZMod (p * q * r))[X],
          e * (1 + C (q * r : ZMod (p * q * r)) * e) + C (q * r : ZMod (p * q * r)) * f * g =
            C (p : ZMod (p * q * r)) * k := by
        rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
        have hd_entry : G 0 0 * G 1 1 - G 0 1 * G 1 0 =
            C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) := by
          rw [← det_fin_two, hdet]
        rw [h00, hf, hg, h11] at hd_entry
        refine ⟨fun _ ↦ ?_, fun hq0 ↦ absurd (hp_mod.2.1 ▸ hq0) hp_ne_qr.1,
          fun hr0 ↦ absurd (hp_mod.2.2 ▸ hr0) hp_ne_qr.2⟩
        have hd1 := congr_arg (redPoly₁ p q r) hd_entry
        simp only [(redPoly₁ p q r).map_sub, (redPoly₁ p q r).map_mul, (redPoly₁ p q r).map_add,
          (redPoly₁ p q r).map_one, redPoly₁_C, hd_cast.1, hqr_mod.1, C_0, zero_sub] at hd1
        have hmul0 : C (q * r : ZMod p) *
            (redPoly₁ p q r e * (1 + C (q * r : ZMod p) * redPoly₁ p q r e) +
              C (q * r : ZMod p) * redPoly₁ p q r f * redPoly₁ p q r g) = 0 := by
          linear_combination -hd1
        have hC_reg : IsSMulRegular (ZMod p)[X] (C (q * r : ZMod p)) :=
          (IsUnit.map C (Ne.isUnit hqr_ne_p)).isRegular.left
        change redPoly₁ p q r (e * (1 + C (q * r : ZMod (p * q * r)) * e) +
          C (q * r : ZMod (p * q * r)) * f * g) = 0
        simp only [(redPoly₁ p q r).map_add, (redPoly₁ p q r).map_mul, (redPoly₁ p q r).map_one,
          redPoly₁_C, hqr_mod.1]
        exact hC_reg (by simpa [mul_zero] using hmul0)
      obtain ⟨k, hk⟩ := hk_div
      refine ⟨e, f, g, k, ?_, hk⟩
      conv_lhs => rw [eq_ofFinTwo G, h00, hf, hg, h11]
    · exfalso
      have hc := congr_arg (ZMod.castHom hq_dvd (ZMod q)) ht
      simp only [map_neg] at hc
      simp only [← zmodCast_eq hq_dvd, htr_q, hd_cast.2.1] at hc
      exact hq_ne.2.2.2.1 hc
    · exfalso
      have hc := congr_arg (ZMod.castHom hq_dvd (ZMod q)) ht
      simp only [map_sub, map_one, map_mul, map_ofNat] at hc
      simp only [← zmodCast_eq hq_dvd, htr_q, hd_cast.2.1, mul_one] at hc
      exact hq_ne.2.2.2.1 (by linear_combination hc)
    · exfalso
      have hm_crt := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
      rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hm_crt
      dsimp only at hm_crt
      have hc := congr_arg (ZMod.castHom hr_dvd (ZMod r)) ht
      simp only [map_add, map_mul, map_sub, map_neg, map_one, map_ofNat] at hc
      simp only [← zmodCast_eq hr_dvd, htr_r, hm_crt.2.2, mul_one] at hc
      exact hr_ne.2.2.2.1 (by linear_combination hc)
    · exfalso
      have hm_crt := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
      rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hm_crt
      dsimp only at hm_crt
      have hc := congr_arg (ZMod.castHom hr_dvd (ZMod r)) ht
      simp only [map_add, map_mul, map_sub, map_neg, map_one, map_ofNat] at hc
      simp only [← zmodCast_eq hr_dvd, htr_r, hm_crt.2.2, mul_one] at hc
      exact hr_ne.2.2.2.1 (by linear_combination hc)
    · exfalso
      have hm_crt := ZMod.crtTripleEquiv_mul_fst_thd_pow hq cop_pq cop_pr cop_qr
      rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hm_crt
      dsimp only at hm_crt
      have hc := congr_arg (ZMod.castHom hq_dvd (ZMod q)) ht
      simp only [map_add, map_mul, map_sub, map_neg, map_one, map_ofNat] at hc
      simp only [← zmodCast_eq hq_dvd, htr_q, hm_crt.2.1, mul_one] at hc
      exact hq_ne.2.2.2.1 (by linear_combination hc)
    · exfalso
      have hm_crt := ZMod.crtTripleEquiv_mul_fst_thd_pow hq cop_pq cop_pr cop_qr
      rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hm_crt
      dsimp only at hm_crt
      have hc := congr_arg (ZMod.castHom hq_dvd (ZMod q)) ht
      simp only [map_add, map_mul, map_sub, map_neg, map_one, map_ofNat] at hc
      simp only [← zmodCast_eq hq_dvd, htr_q, hm_crt.2.1, mul_one] at hc
      exact hq_ne.2.2.2.1 (by linear_combination hc)
  · rintro (h3a | h3b)
    · rw [isSingleDetScalarForm_def] at h3a
      subst h3a
      have hd : (ofFinTwo (C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)))) 0 0
          (C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))))).det =
          C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) := by
        rw [ofFinTwo_det, mul_zero, sub_zero, ← C_mul]
        congr 1
        have hid : IsIdempotentElem ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) :=
          (ZMod.isIdempotentElem_triple_iff hp hq hr hpq hpr hqr).mpr (by simp)
        exact hid.eq
      refine ⟨?_, hd⟩
      rw [isIdempotentElem_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
      refine ⟨?_, ?_, ?_⟩
      · change IsIdempotentElem ((ofFinTwo _ 0 0 _).map (redPoly₁ p q r))
        rw [ofFinTwo_map, redPoly₁_C, hd_cast.1, C_0, map_zero, ofFinTwo_zero]
        exact IsIdempotentElem.zero
      · change IsIdempotentElem ((ofFinTwo _ 0 0 _).map (redPoly₂ p q r))
        rw [ofFinTwo_map, redPoly₂_C, hd_cast.2.1, C_1, map_zero, ofFinTwo_one]
        exact IsIdempotentElem.one
      · change IsIdempotentElem ((ofFinTwo _ 0 0 _).map (redPoly₃ p q r))
        rw [ofFinTwo_map, redPoly₃_C, hd_cast.2.2, C_1, map_zero, ofFinTwo_one]
        exact IsIdempotentElem.one
    · obtain ⟨e, f, g, k, rfl, hk⟩ := h3b
      have hd : (ofFinTwo (1 + C (q * r : ZMod (p * q * r)) * e) (C (q * r : ZMod (p * q * r)) * f)
          (C (q * r : ZMod (p * q * r)) * g)
          (C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) -
            C (q * r : ZMod (p * q * r)) * e)).det =
          C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) := by
        rw [ofFinTwo_det, Polynomial.eq_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
        refine ⟨?_, ?_, ?_⟩
        · have hk1 := congr_arg (redPoly₁ p q r) hk
          simp only [(redPoly₁ p q r).map_add, (redPoly₁ p q r).map_mul, (redPoly₁ p q r).map_one,
            redPoly₁_C, hqr_mod.1, hp_mod.1, C_0, zero_mul] at hk1
          change redPoly₁ p q r _ = redPoly₁ p q r _
          simp only [(redPoly₁ p q r).map_sub, (redPoly₁ p q r).map_mul, (redPoly₁ p q r).map_add,
            (redPoly₁ p q r).map_one, redPoly₁_C, hd_cast.1, hqr_mod.1, C_0]
          linear_combination -C (q * r : ZMod p) * hk1
        · change redPoly₂ p q r _ = redPoly₂ p q r _
          simp only [(redPoly₂ p q r).map_sub, (redPoly₂ p q r).map_mul, (redPoly₂ p q r).map_add,
            (redPoly₂ p q r).map_one, redPoly₂_C, hqr_mod.2.1, hd_cast.2.1, C_0, C_1]
          ring
        · change redPoly₃ p q r _ = redPoly₃ p q r _
          simp only [(redPoly₃ p q r).map_sub, (redPoly₃ p q r).map_mul, (redPoly₃ p q r).map_add,
            (redPoly₃ p q r).map_one, redPoly₃_C, hqr_mod.2.2, hd_cast.2.2, C_0, C_1]
          ring
      refine ⟨?_, hd⟩
      rw [isIdempotentElem_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
      refine ⟨?_, ?_, ?_⟩
      · change IsIdempotentElem ((ofFinTwo _ _ _ _).map (redPoly₁ p q r))
        refine isIdempotentElem_of_det_eq_zero_of_trace_eq_one ?_ ?_
        · rw [← RingHom.mapMatrix_apply, ← (redPoly₁ p q r).map_det, hd, redPoly₁_C, hd_cast.1,
            C_0]
        · rw [← AddMonoidHom.map_trace, ofFinTwo_trace]
          simp only [(redPoly₁ p q r).map_add, (redPoly₁ p q r).map_one, (redPoly₁ p q r).map_sub,
            (redPoly₁ p q r).map_mul, redPoly₁_C, hd_cast.1, C_0]
          ring
      · change IsIdempotentElem ((ofFinTwo _ _ _ _).map (redPoly₂ p q r))
        have hm2 : (ofFinTwo (1 + C (q * r : ZMod (p * q * r)) * e)
            (C (q * r : ZMod (p * q * r)) * f) (C (q * r : ZMod (p * q * r)) * g)
            (C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) -
              C (q * r : ZMod (p * q * r)) * e)).map (redPoly₂ p q r) = 1 := by
          rw [ofFinTwo_map, ← ofFinTwo_one]
          congr 1
          · rw [map_add, map_one, map_mul, redPoly₂_C, hqr_mod.2.1, C_0, zero_mul, add_zero]
          · rw [map_mul, redPoly₂_C, hqr_mod.2.1, C_0, zero_mul]
          · rw [map_mul, redPoly₂_C, hqr_mod.2.1, C_0, zero_mul]
          · rw [map_sub, map_mul, redPoly₂_C, redPoly₂_C, hqr_mod.2.1, hd_cast.2.1, C_0, C_1,
              zero_mul, sub_zero]
        rw [hm2]
        exact IsIdempotentElem.one
      · change IsIdempotentElem ((ofFinTwo _ _ _ _).map (redPoly₃ p q r))
        have hm3 : (ofFinTwo (1 + C (q * r : ZMod (p * q * r)) * e)
            (C (q * r : ZMod (p * q * r)) * f) (C (q * r : ZMod (p * q * r)) * g)
            (C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) -
              C (q * r : ZMod (p * q * r)) * e)).map (redPoly₃ p q r) = 1 := by
          rw [ofFinTwo_map, ← ofFinTwo_one]
          congr 1
          · rw [map_add, map_one, map_mul, redPoly₃_C, hqr_mod.2.2, C_0, zero_mul, add_zero]
          · rw [map_mul, redPoly₃_C, hqr_mod.2.2, C_0, zero_mul]
          · rw [map_mul, redPoly₃_C, hqr_mod.2.2, C_0, zero_mul]
          · rw [map_sub, map_mul, redPoly₃_C, redPoly₃_C, hqr_mod.2.2, hd_cast.2.2, C_0, C_1,
              zero_mul, sub_zero]
        rw [hm3]
        exact IsIdempotentElem.one

/-- Transport `Matrix.isSingleDetClass_iff` to any modulus `N = a * b * c` (for the three
single-power determinant cases `(p, q, r)`, `(q, p, r)`, and `(r, p, q)`). -/
theorem isSingleDetClass_iff_of_eq {N a b c : ℕ}
    (hN : N = a * b * c)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hb3 : 3 < b) (hc3 : 3 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    (IsIdempotentElem G ∧ G.det = C ((a : ZMod N) ^ ((b - 1) * (c - 1)))) ↔
      IsSingleDetClass N a b c G := by
  let σ : ZMod N ≃+* ZMod (a * b * c) := ZMod.ringEquivCongr hN
  let σP : (ZMod N)[X] ≃+* (ZMod (a * b * c))[X] := Polynomial.mapEquiv σ
  have hσ_nat : ∀ n : ℕ, σ (n : ZMod N) = (n : ZMod (a * b * c)) := map_natCast σ
  have hσ_symm_nat : ∀ n : ℕ, σ.symm (n : ZMod (a * b * c)) = (n : ZMod N) := map_natCast σ.symm
  have hσP_C : ∀ z : ZMod N, σP (C z) = C (σ z) := fun z ↦ by simp [σP]
  have hσPsymm_C : ∀ z : ZMod (a * b * c), σP.symm (C z) = C (σ.symm z) := fun z ↦ by simp [σP]
  have hdet_eq : σ ((a : ZMod N) ^ ((b - 1) * (c - 1))) =
      (a : ZMod (a * b * c)) ^ ((b - 1) * (c - 1)) := by
    simp only [map_pow, hσ_nat]
  have hbase := isSingleDetClass_iff ha hb hc hb3 hc3 hab hac hbc (G.map σP)
  have h1 : (IsIdempotentElem G ∧ G.det = C ((a : ZMod N) ^ ((b - 1) * (c - 1)))) ↔
      (IsIdempotentElem (G.map σP) ∧
        (G.map σP).det = C ((a : ZMod (a * b * c)) ^ ((b - 1) * (c - 1)))) := by
    constructor
    · rintro ⟨hG, hd⟩
      refine ⟨hG.map σP.toRingHom.mapMatrix, ?_⟩
      rw [← RingEquiv.mapMatrix_apply, ← σP.map_det, hd, hσP_C, hdet_eq]
    · rintro ⟨hG, hd⟩
      refine ⟨?_, ?_⟩
      · have hG' : IsIdempotentElem ((G.map σP).map σP.symm) :=
          hG.map σP.symm.toRingHom.mapMatrix
        rwa [matrix_map_ringEquiv_symm_map] at hG'
      · have hd' := congr_arg σP.symm hd
        rw [RingEquiv.map_det, RingEquiv.mapMatrix_apply,
          matrix_map_ringEquiv_symm_map, hσPsymm_C, ← hdet_eq, σ.symm_apply_apply] at hd'
        exact hd'
  have h2 : IsSingleDetClass (a * b * c) a b c (G.map σP) ↔ IsSingleDetClass N a b c G := by
    constructor
    · intro h
      have hG_back : G = (G.map σP).map σP.symm := (matrix_map_ringEquiv_symm_map σP G).symm
      rcases h with h3a | h3b
      · rw [isSingleDetScalarForm_def] at h3a
        left
        rw [isSingleDetScalarForm_def, hG_back, h3a, ofFinTwo_map, map_zero, hσPsymm_C,
          ← hdet_eq, σ.symm_apply_apply]
      · obtain ⟨e, f, g, k, hG, hk⟩ := h3b
        right
        refine ⟨σP.symm e, σP.symm f, σP.symm g, σP.symm k, ?_, ?_⟩
        · rw [hG_back, hG, ofFinTwo_map]
          congr 1
          · rw [σP.symm.map_add, σP.symm.map_one, σP.symm.map_mul, hσPsymm_C, σ.symm.map_mul,
              hσ_symm_nat, hσ_symm_nat]
          · rw [σP.symm.map_mul, hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat]
          · rw [σP.symm.map_mul, hσPsymm_C, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat]
          · rw [σP.symm.map_sub, σP.symm.map_mul, hσPsymm_C, hσPsymm_C, ← hdet_eq,
              σ.symm_apply_apply, σ.symm.map_mul, hσ_symm_nat, hσ_symm_nat]
        · have hk' := congr_arg σP.symm hk
          simpa only [σP.symm.map_add, σP.symm.map_mul, σP.symm.map_one, hσPsymm_C,
            σ.symm.map_mul, hσ_symm_nat] using hk'
    · intro h
      rcases h with h3a | h3b
      · rw [isSingleDetScalarForm_def] at h3a
        left
        rw [isSingleDetScalarForm_def, h3a, ofFinTwo_map, map_zero, hσP_C, hdet_eq]
      · obtain ⟨e, f, g, k, hG, hk⟩ := h3b
        right
        refine ⟨σP e, σP f, σP g, σP k, ?_, ?_⟩
        · rw [hG, ofFinTwo_map]
          congr 1
          · rw [σP.map_add, σP.map_one, σP.map_mul, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
          · rw [σP.map_mul, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
          · rw [σP.map_mul, hσP_C, σ.map_mul, hσ_nat, hσ_nat]
          · rw [σP.map_sub, σP.map_mul, hσP_C, hσP_C, hdet_eq, σ.map_mul, hσ_nat, hσ_nat]
        · have hk' := congr_arg σP hk
          simpa only [σP.map_add, σP.map_mul, σP.map_one, hσP_C, σ.map_mul, hσ_nat] using hk'
  exact h1.trans (hbase.trans h2)

end Matrix

end Papers.arxiv_1910_06297
