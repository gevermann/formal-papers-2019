module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Mittal, "Non trivial idempotents of the matrix rings over polynomial ring Z_{pqr}[x]",
arXiv:1910.06297, https://arxiv.org/abs/1910.06297. Original paper copyright (c) 2019 Gaurav
Mittal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1910_06297.PrimePowerDet

/-!
# Complete Classification of Nontrivial Idempotents in $M_2(\mathbb{Z}_{pqr}[x])$

This module combines Parts 1, 2, and 3 from `MatrixForms` and `PrimePowerDet` into the full
if-and-only-if and implication forms of Theorem 3.1 of Gaurav Mittal, *Non trivial idempotents
of the matrix rings over polynomial ring `Z_{pqr}[x]`* (`arXiv:1910.06297`), together with
non-constant polynomial matrix benchmarks over `ZMod (5 * 7 * 11)[X]`.

## Main declarations (in `namespace Papers.arxiv_1910_06297`)

- `Matrix.isNontrivialIdempotent_zmod_triple_iff`: complete `↔` characterization of nontrivial
  idempotents (`IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1`) in
  `Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]` for distinct primes `p, q, r > 3`.
- `Matrix.classification_of_isNontrivialIdempotent_zmod_triple`: implication-form restatement
  matching the determinant-conditioned clauses (1), (2), and (3) of Theorem 3.1.
- Private non-constant polynomial matrix sanity-check witnesses over `ZMod (5 * 7 * 11)[X]`
  covering Parts 1(a), 1(b), 2(b), 2(c), 2(d), and 3(b).

## Source correspondence

- `main.tex`, Section 3, Theorem 3.1 (`lines 177–226`, `line 305`):
  - `Matrix.isNontrivialIdempotent_zmod_triple_iff`
  - `Matrix.classification_of_isNontrivialIdempotent_zmod_triple`

## Formalization notes

- See `README.md` (`## Formalization Notes`) and `Papers.arxiv_1910_06297.Errata` for
  proof-text discrepancies in Lemma 3.1 (Cases 3–4) and Theorem 3.1 (Case 2(4), Case 3(1), and
  line 287).
-/

public section

open Polynomial Matrix

namespace Papers.arxiv_1910_06297

namespace Matrix

/-- **Theorem 3.1 (Complete Classification, If-and-Only-If Form)**: Let `p, q, r > 3` be distinct
primes. A matrix `G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]` is a nontrivial idempotent
(`IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1`) if and only if `G` lies in one of the classified
determinant families: zero determinant (Part 1), pair-power determinant `(pq)^(r-1)`, `(qr)^(p-1)`,
`(pr)^(q-1)` (Part 2), or single-power determinant `p^((q-1)(r-1))`, `q^((p-1)(r-1))`,
`r^((p-1)(q-1))` (Part 3). -/
theorem isNontrivialIdempotent_zmod_triple_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hr3 : 3 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]) :
    (IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1) ↔
      (G.det = 0 ∧ IsDetZeroClass p q r G) ∨
      (G.det = C ((p * q : ZMod (p * q * r)) ^ (r - 1)) ∧
        IsPairDetClass (p * q * r) p q r G) ∨
      (G.det = C ((q * r : ZMod (p * q * r)) ^ (p - 1)) ∧
        IsPairDetClass (p * q * r) q r p G) ∨
      (G.det = C ((p * r : ZMod (p * q * r)) ^ (q - 1)) ∧
        IsPairDetClass (p * q * r) p r q G) ∨
      (G.det = C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) ∧
        IsSingleDetClass (p * q * r) p q r G) ∨
      (G.det = C ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1))) ∧
        IsSingleDetClass (p * q * r) q p r G) ∨
      (G.det = C ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1))) ∧
        IsSingleDetClass (p * q * r) r p q G) := by
  have hp_dvd : p ∣ p * q * r := (dvd_mul_right p q).trans (dvd_mul_right _ r)
  have hnodup := ZMod.nodup_idempotents_triple hp hq hr hpq hpr hqr
  have hdet0_ne1 : (0 : ZMod (p * q * r)) ≠ 1 := by
    have : Fact p.Prime := ⟨hp⟩
    intro h
    have hc : ZMod.castHom hp_dvd (ZMod p) 0 = ZMod.castHom hp_dvd (ZMod p) 1 := congrArg _ h
    rw [map_zero, map_one] at hc
    exact zero_ne_one hc
  have hne_0_1 : ∀ d ∈
      [(p * q : ZMod (p * q * r)) ^ (r - 1),
       (p * r : ZMod (p * q * r)) ^ (q - 1),
       (q * r : ZMod (p * q * r)) ^ (p - 1),
       (p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)),
       (q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1)),
       (r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1))], d ≠ 0 ∧ d ≠ 1 := by
    intro d hd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
    rcases hnodup with ⟨h0_ne, h1_ne, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨?_, ?_⟩ <;> intro heq <;> subst heq
    · apply h0_ne
      simp [hd]
    · apply h1_ne
      simp [hd]
  have hsq : Squarefree (p * q * r) := squarefree_prime_triple hp hq hr hpq hpr hqr
  constructor
  · rintro ⟨hG, hne0, hne1⟩
    obtain ⟨⟨d, hd_eq⟩, _⟩ := zmod_det_and_trace_mem_range_C_of_isIdempotentElem hsq hG
    have hd_idem : IsIdempotentElem d := by
      rw [IsIdempotentElem, ← C_inj, C_mul, ← hd_eq, ← isIdempotentElem_iff]
      exact isIdempotentElem_det_of_isIdempotentElem hG
    rcases (ZMod.isIdempotentElem_triple_iff hp hq hr hpq hpr hqr).mp hd_idem with
      rfl | rfl | hd | hd | hd | hd | hd | hd
    · left
      rw [C_0] at hd_eq
      exact ⟨hd_eq, (isDetZeroClass_iff hp hq hr hpq hpr hqr G).mp ⟨hG, hd_eq, hne0⟩⟩
    · exfalso
      rw [C_1] at hd_eq
      exact hne1 (eq_one_of_isIdempotentElem_of_det_eq_one hG hd_eq)
    · right; left
      rw [hd] at hd_eq
      exact ⟨hd_eq, (isPairDetClass_iff hp hq hr hr3 hpq hpr hqr G).mp ⟨hG, hd_eq⟩⟩
    · right; right; right; left
      rw [hd] at hd_eq
      exact ⟨hd_eq, (isPairDetClass_iff_of_eq (by ring) hp hr hq hq3 hpr hpq
        hqr.symm G).mp ⟨hG, hd_eq⟩⟩
    · right; right; left
      rw [hd] at hd_eq
      exact ⟨hd_eq, (isPairDetClass_iff_of_eq (by ring) hq hr hp hp3 hqr hpq.symm
        hpr.symm G).mp ⟨hG, hd_eq⟩⟩
    · right; right; right; right; left
      rw [hd] at hd_eq
      exact ⟨hd_eq, (isSingleDetClass_iff hp hq hr hq3 hr3 hpq hpr hqr G).mp ⟨hG, hd_eq⟩⟩
    · right; right; right; right; right; left
      rw [hd] at hd_eq
      exact ⟨hd_eq, (isSingleDetClass_iff_of_eq (by ring) hq hp hr hp3 hr3 hpq.symm hqr
        hpr G).mp ⟨hG, hd_eq⟩⟩
    · right; right; right; right; right; right
      rw [hd] at hd_eq
      exact ⟨hd_eq, (isSingleDetClass_iff_of_eq (by ring) hr hp hq hp3 hq3 hpr.symm
        hqr.symm hpq G).mp ⟨hG, hd_eq⟩⟩
  · rintro (⟨hd, hc⟩ | ⟨hd, hc⟩ | ⟨hd, hc⟩ | ⟨hd, hc⟩ | ⟨hd, hc⟩ | ⟨hd, hc⟩ | ⟨hd, hc⟩)
    · obtain ⟨hG, _, hne0⟩ :=
        (isDetZeroClass_iff hp hq hr hpq hpr hqr G).mpr hc
      refine ⟨hG, hne0, fun h1 ↦ hdet0_ne1 (C_injective ?_)⟩
      have h01 : (0 : (ZMod (p * q * r))[X]) = 1 := by rw [← hd, h1, det_one]
      simpa using h01
    · obtain ⟨hG, _⟩ := (isPairDetClass_iff hp hq hr hr3 hpq hpr hqr G).mpr hc
      obtain ⟨hd0, hd1⟩ := hne_0_1 ((p * q : ZMod (p * q * r)) ^ (r - 1)) (by simp)
      refine ⟨hG, fun h0 ↦ hd0 (C_injective ?_), fun h1 ↦ hd1 (C_injective ?_)⟩
      · rw [← hd, h0, det_zero, C_0]
      · rw [← hd, h1, det_one, C_1]
    · obtain ⟨hG, _⟩ := (isPairDetClass_iff_of_eq (by ring) hq hr hp hp3 hqr hpq.symm
        hpr.symm G).mpr hc
      obtain ⟨hd0, hd1⟩ := hne_0_1 ((q * r : ZMod (p * q * r)) ^ (p - 1)) (by simp)
      refine ⟨hG, fun h0 ↦ hd0 (C_injective ?_), fun h1 ↦ hd1 (C_injective ?_)⟩
      · rw [← hd, h0, det_zero, C_0]
      · rw [← hd, h1, det_one, C_1]
    · obtain ⟨hG, _⟩ := (isPairDetClass_iff_of_eq (by ring) hp hr hq hq3 hpr hpq
        hqr.symm G).mpr hc
      obtain ⟨hd0, hd1⟩ := hne_0_1 ((p * r : ZMod (p * q * r)) ^ (q - 1)) (by simp)
      refine ⟨hG, fun h0 ↦ hd0 (C_injective ?_), fun h1 ↦ hd1 (C_injective ?_)⟩
      · rw [← hd, h0, det_zero, C_0]
      · rw [← hd, h1, det_one, C_1]
    · obtain ⟨hG, _⟩ := (isSingleDetClass_iff hp hq hr hq3 hr3 hpq hpr hqr G).mpr hc
      obtain ⟨hd0, hd1⟩ := hne_0_1 ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) (by simp)
      refine ⟨hG, fun h0 ↦ hd0 (C_injective ?_), fun h1 ↦ hd1 (C_injective ?_)⟩
      · rw [← hd, h0, det_zero, C_0]
      · rw [← hd, h1, det_one, C_1]
    · obtain ⟨hG, _⟩ := (isSingleDetClass_iff_of_eq (by ring) hq hp hr hp3 hr3 hpq.symm hqr
        hpr G).mpr hc
      obtain ⟨hd0, hd1⟩ := hne_0_1 ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1))) (by simp)
      refine ⟨hG, fun h0 ↦ hd0 (C_injective ?_), fun h1 ↦ hd1 (C_injective ?_)⟩
      · rw [← hd, h0, det_zero, C_0]
      · rw [← hd, h1, det_one, C_1]
    · obtain ⟨hG, _⟩ := (isSingleDetClass_iff_of_eq (by ring) hr hp hq hp3 hq3 hpr.symm
        hqr.symm hpq G).mpr hc
      obtain ⟨hd0, hd1⟩ := hne_0_1 ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1))) (by simp)
      refine ⟨hG, fun h0 ↦ hd0 (C_injective ?_), fun h1 ↦ hd1 (C_injective ?_)⟩
      · rw [← hd, h0, det_zero, C_0]
      · rw [← hd, h1, det_one, C_1]

/-- **Theorem 3.1 (Implication Form)**: Any nontrivial idempotent `G` of
`Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]` for distinct primes `p, q, r > 3` satisfies the
exact determinant-conditioned branches of Theorem 3.1. -/
theorem classification_of_isNontrivialIdempotent_zmod_triple {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hr3 : 3 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]}
    (hG : IsIdempotentElem G) (hne0 : G ≠ 0) (hne1 : G ≠ 1) :
    (G.det = 0 → IsDetZeroClass p q r G) ∧
    (G.det = C ((p * q : ZMod (p * q * r)) ^ (r - 1)) →
      IsPairDetClass (p * q * r) p q r G) ∧
    (G.det = C ((q * r : ZMod (p * q * r)) ^ (p - 1)) →
      IsPairDetClass (p * q * r) q r p G) ∧
    (G.det = C ((p * r : ZMod (p * q * r)) ^ (q - 1)) →
      IsPairDetClass (p * q * r) p r q G) ∧
    (G.det = C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) →
      IsSingleDetClass (p * q * r) p q r G) ∧
    (G.det = C ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1))) →
      IsSingleDetClass (p * q * r) q p r G) ∧
    (G.det = C ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1))) →
      IsSingleDetClass (p * q * r) r p q G) ∧
    (G.det = 0 ∨
      G.det = C ((p * q : ZMod (p * q * r)) ^ (r - 1)) ∨
      G.det = C ((q * r : ZMod (p * q * r)) ^ (p - 1)) ∨
      G.det = C ((p * r : ZMod (p * q * r)) ^ (q - 1)) ∨
      G.det = C ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) ∨
      G.det = C ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1))) ∨
      G.det = C ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1)))) := by
  have hcls := (isNontrivialIdempotent_zmod_triple_iff hp hq hr hp3 hq3 hr3 hpq hpr hqr G).mp
    ⟨hG, hne0, hne1⟩
  refine ⟨fun h ↦ (isDetZeroClass_iff hp hq hr hpq hpr hqr G).mp ⟨hG, h, hne0⟩,
    fun h ↦ (isPairDetClass_iff hp hq hr hr3 hpq hpr hqr G).mp ⟨hG, h⟩,
    fun h ↦ (isPairDetClass_iff_of_eq (by ring) hq hr hp hp3 hqr hpq.symm
      hpr.symm G).mp ⟨hG, h⟩,
    fun h ↦ (isPairDetClass_iff_of_eq (by ring) hp hr hq hq3 hpr hpq
      hqr.symm G).mp ⟨hG, h⟩,
    fun h ↦ (isSingleDetClass_iff hp hq hr hq3 hr3 hpq hpr hqr G).mp ⟨hG, h⟩,
    fun h ↦ (isSingleDetClass_iff_of_eq (by ring) hq hp hr hp3 hr3 hpq.symm hqr
      hpr G).mp ⟨hG, h⟩,
    fun h ↦ (isSingleDetClass_iff_of_eq (by ring) hr hp hq hp3 hq3 hpr.symm
      hqr.symm hpq G).mp ⟨hG, h⟩,
    ?_⟩
  rcases hcls with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩
  · exact Or.inl hd
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr (Or.inl hd))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hd)))))

/-! ### Non-Degenerate Polynomial Matrix Benchmarks over `ZMod (5 * 7 * 11)[X]` -/

private lemma zmodCast_eq {m n : ℕ} (h : m ∣ n) (x : ZMod n) :
    (ZMod.cast x : ZMod m) = ZMod.castHom h (ZMod m) x :=
  (ZMod.castHom_apply (R := ZMod m) (h := h) x).symm

private lemma primes_5_7_11 :
    Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧
      3 < 5 ∧ 3 < 7 ∧ 3 < 11 ∧ 5 ≠ 7 ∧ 5 ≠ 11 ∧ 7 ≠ 11 := by
  decide

private lemma witness_pairDet_of_class {G : Matrix (Fin 2) (Fin 2) (ZMod (5 * 7 * 11))[X]}
    (hcls : IsPairDetClass (5 * 7 * 11) 5 7 11 G) :
    IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1 ∧
      G.det = C (((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) ^ (11 - 1)) := by
  obtain ⟨hp, hq, hr, hp3, hq3, hr3, hpq, hpr, hqr⟩ := primes_5_7_11
  obtain ⟨hG, hdet⟩ := (isPairDetClass_iff hp hq hr hr3 hpq hpr hqr G).mpr hcls
  obtain ⟨_, hne0, hne1⟩ :=
    (isNontrivialIdempotent_zmod_triple_iff hp hq hr hp3 hq3 hr3 hpq hpr hqr G).mpr
      (Or.inr (Or.inl ⟨hdet, hcls⟩))
  exact ⟨hG, hne0, hne1, hdet⟩

/-- Non-constant polynomial matrix benchmark for Part 1(a) over `ZMod (5 * 7 * 11)[X]`:
`G = [[X, X], [1 - X, 1 - X]]` is a nontrivial idempotent with `G.det = 0`. -/
private theorem witness_detZeroUnitTrace_385 :
    let G : Matrix (Fin 2) (Fin 2) (ZMod (5 * 7 * 11))[X] := ofFinTwo X X (1 - X) (1 - X)
    IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1 ∧ G.det = 0 ∧ IsDetZeroUnitTraceForm G := by
  intro G
  have hform : IsDetZeroUnitTraceForm G := ⟨X, X, 1 - X, rfl, by ring⟩
  have hcls : IsDetZeroClass 5 7 11 G := Or.inl hform
  obtain ⟨hp, hq, hr, hp3, hq3, hr3, hpq, hpr, hqr⟩ := primes_5_7_11
  obtain ⟨hG, hne0, hne1⟩ :=
    (isNontrivialIdempotent_zmod_triple_iff hp hq hr hp3 hq3 hr3 hpq hpr hqr G).mpr
      (Or.inl ⟨by rw [ofFinTwo_det]; ring, hcls⟩)
  exact ⟨hG, hne0, hne1, by rw [ofFinTwo_det]; ring, hform⟩

/-- Non-constant polynomial matrix benchmark for Part 1(b) over `ZMod (5 * 7 * 11)[X]`:
taking `I = (5 * 7) ^ 10` and `J = 11`, `e = X`, `f = X + 11`, `g = 1 - X` gives
`e * (1 - e) - g * f = -11 * (1 - X)`, yielding a non-constant nontrivial idempotent. -/
private theorem witness_detZeroScaled_385 :
    let I : ZMod (5 * 7 * 11) := ((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) ^ (11 - 1)
    let J : ZMod (5 * 7 * 11) := (11 : ZMod (5 * 7 * 11))
    let G : Matrix (Fin 2) (Fin 2) (ZMod (5 * 7 * 11))[X] :=
      ofFinTwo (C I * X) (C I * (X + 11)) (C I * (1 - X)) (C I * (1 - X))
    IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1 ∧ G.det = 0 ∧ IsDetZeroScaledForm I J G := by
  intro I J G
  have hform : IsDetZeroScaledForm I J G :=
    ⟨X, X + 11, 1 - X, -(1 - X), rfl, by
      dsimp [J]
      simp only [← C_ofNat]
      ring⟩
  have hmem : (I, J) ∈ detZeroIdempotentPairs 5 7 11 := by
    rw [detZeroIdempotentPairs_def]
    simp [I, J]
  have hcls : IsDetZeroClass 5 7 11 G := Or.inr ⟨(I, J), hmem, hform⟩
  obtain ⟨hp, hq, hr, hp3, hq3, hr3, hpq, hpr, hqr⟩ := primes_5_7_11
  obtain ⟨hG, hdet, hne0⟩ :=
    (isDetZeroClass_iff hp hq hr hpq hpr hqr G).mpr hcls
  obtain ⟨_, _, hne1⟩ :=
    (isNontrivialIdempotent_zmod_triple_iff hp hq hr hp3 hq3 hr3 hpq hpr hqr G).mpr
      (Or.inl ⟨hdet, hcls⟩)
  exact ⟨hG, hne0, hne1, hdet, hform⟩

/-- Non-constant polynomial matrix benchmark for Part 2(b) over `ZMod (5 * 7 * 11)[X]`:
taking `e = 35 * X`, `f = 0`, `g = X` satisfies
`e * (1 + 11 * e) + 11 * g * f = (5 * 7) * (X * (1 + 11 * 35 * X))`. -/
private theorem witness_pairDetSplit_385 :
    let d : ZMod (5 * 7 * 11) := ((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) ^ (11 - 1)
    let e : (ZMod (5 * 7 * 11))[X] := C (35 : ZMod (5 * 7 * 11)) * X
    let G : Matrix (Fin 2) (Fin 2) (ZMod (5 * 7 * 11))[X] :=
      ofFinTwo (1 + C (11 : ZMod (5 * 7 * 11)) * e) 0
        (C (11 : ZMod (5 * 7 * 11)) * X) (C d - C (11 : ZMod (5 * 7 * 11)) * e)
    IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1 ∧ G.det = C d ∧
      IsPairDetSplitForm (5 * 7 * 11) 5 7 11 G := by
  intro d e G
  have hform : IsPairDetSplitForm (5 * 7 * 11) 5 7 11 G := by
    refine ⟨e, 0, X, X * (1 + C (11 : ZMod (5 * 7 * 11)) * e), ?_, ?_⟩
    · dsimp [G, d]
      simp only [mul_zero]
    · have h35 : (35 : ZMod (5 * 7 * 11)) = ((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) := by norm_num
      simp only [e, mul_zero, add_zero, h35, Nat.cast_ofNat]
      ring
  obtain ⟨hG, hne0, hne1, hdet⟩ := witness_pairDet_of_class (Or.inr (Or.inl hform))
  exact ⟨hG, hne0, hne1, hdet, hform⟩

/-- Non-constant polynomial matrix benchmark for Part 2(c) over `ZMod (5 * 7 * 11)[X]`:
taking `u = (5 * 7) ^ 10`, `e = 0`, `f = X`, `g = 0` yields a non-constant nontrivial
idempotent in `IsPairDetMixedForm (5 * 7 * 11) 5 7 11`. -/
private theorem witness_pairDetMixed_385 :
    let u : ZMod (5 * 7 * 11) := ((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) ^ (11 - 1)
    let t : ZMod (5 * 7 * 11) := pairDetMixedTrace (5 * 7 * 11) 5 7 11
    let G : Matrix (Fin 2) (Fin 2) (ZMod (5 * 7 * 11))[X] :=
      ofFinTwo (C u) (C (5 * 11 : ZMod (5 * 7 * 11)) * X) 0 (C t - C u)
    IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1 ∧ G.det = C u ∧
      IsPairDetMixedForm (5 * 7 * 11) 5 7 11 G := by
  intro u t G
  obtain ⟨hp, hq, hr, hp3, hq3, hr3, hpq, hpr, hqr⟩ := primes_5_7_11
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
    prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
  have hu_crt := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
  rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hu_crt
  have hu_p : (ZMod.cast u : ZMod 5) = 0 := hu_crt.1
  have hu_q : (ZMod.cast u : ZMod 7) = 0 := hu_crt.2.1
  have hu_r : (ZMod.cast u : ZMod 11) = 1 := hu_crt.2.2
  have hu_sq : u * t - u ^ 2 = u := by
    rw [ZMod.eq_iff_crtTriple cop_pq cop_pr cop_qr]
    refine ⟨?_, ?_, ?_⟩
    · simp [hu_p]
    · simp [hu_q]
    · have hr_dvd : 11 ∣ 5 * 7 * 11 := dvd_mul_left 11 (5 * 7)
      have ht_r : (ZMod.cast t : ZMod 11) = 2 := by
        rw [zmodCast_eq hr_dvd]
        dsimp only [t]
        rw [pairDetMixedTrace_def, map_add, map_mul, map_sub, map_ofNat]
        rw [← zmodCast_eq hr_dvd, ← zmodCast_eq hr_dvd]
        change (2 - (ZMod.cast ((5 : ZMod (5 * 7 * 11)) ^ (7 - 1)) : ZMod 11)) *
            (ZMod.cast u : ZMod 11) +
          (ZMod.cast ((5 : ZMod (5 * 7 * 11)) ^ (7 - 1)) : ZMod 11) = 2
        rw [hu_r]
        ring
      rw [zmodCast_eq hr_dvd, (ZMod.castHom hr_dvd (ZMod 11)).map_sub,
        (ZMod.castHom hr_dvd (ZMod 11)).map_mul, (ZMod.castHom hr_dvd (ZMod 11)).map_pow u 2,
        ← zmodCast_eq hr_dvd, ← zmodCast_eq hr_dvd, hu_r, ht_r]
      ring
  have hdet_eq : (C u + C (5 * 11 : ZMod (5 * 7 * 11)) * 0) * C t -
      (C u + C (5 * 11 : ZMod (5 * 7 * 11)) * 0) ^ 2 -
      C ((5 * 11 : ZMod (5 * 7 * 11)) ^ 2) * X * 0 = C u := by
    simp only [mul_zero, add_zero, sub_zero, ← C_mul, ← C_pow, ← C_sub, hu_sq]
  have hform : IsPairDetMixedForm (5 * 7 * 11) 5 7 11 G := by
    refine ⟨u, hu_p, hu_r, 0, X, 0, ?_, hdet_eq⟩
    dsimp [G, t]
    simp only [mul_zero, add_zero]
  obtain ⟨hG, hne0, hne1, hdet⟩ := witness_pairDet_of_class (Or.inr (Or.inr (Or.inl hform)))
  exact ⟨hG, hne0, hne1, hdet, hform⟩

/-- Non-constant polynomial matrix benchmark for Part 2(d) over `ZMod (5 * 7 * 11)[X]`:
taking `u = (5 * 7) ^ 10`, `e = 0`, `f = X`, `g = 0` yields a non-constant nontrivial
idempotent in `IsPairDetMixedForm (5 * 7 * 11) 7 5 11`. -/
private theorem witness_pairDetMixed_swap_385 :
    let u : ZMod (5 * 7 * 11) := ((5 : ℕ) * (7 : ℕ) : ZMod (5 * 7 * 11)) ^ (11 - 1)
    let t : ZMod (5 * 7 * 11) := pairDetMixedTrace (5 * 7 * 11) 7 5 11
    let G : Matrix (Fin 2) (Fin 2) (ZMod (5 * 7 * 11))[X] :=
      ofFinTwo (C u) (C (7 * 11 : ZMod (5 * 7 * 11)) * X) 0 (C t - C u)
    IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1 ∧ G.det = C u ∧
      IsPairDetMixedForm (5 * 7 * 11) 7 5 11 G := by
  intro u t G
  obtain ⟨hp, hq, hr, hp3, hq3, hr3, hpq, hpr, hqr⟩ := primes_5_7_11
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
    prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
  have hu_crt := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
  rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at hu_crt
  have hu_p : (ZMod.cast u : ZMod 5) = 0 := hu_crt.1
  have hu_q : (ZMod.cast u : ZMod 7) = 0 := hu_crt.2.1
  have hu_r : (ZMod.cast u : ZMod 11) = 1 := hu_crt.2.2
  have hu_sq : u * t - u ^ 2 = u := by
    rw [ZMod.eq_iff_crtTriple cop_pq cop_pr cop_qr]
    refine ⟨?_, ?_, ?_⟩
    · simp [hu_p]
    · simp [hu_q]
    · have hr_dvd : 11 ∣ 5 * 7 * 11 := dvd_mul_left 11 (5 * 7)
      have ht_r : (ZMod.cast t : ZMod 11) = 2 := by
        rw [zmodCast_eq hr_dvd]
        dsimp only [t]
        rw [pairDetMixedTrace_def, map_add, map_mul, map_sub, map_ofNat]
        rw [← zmodCast_eq hr_dvd, ← zmodCast_eq hr_dvd]
        rw [show ((7 : ℕ) : ZMod (5 * 7 * 11)) * (5 : ℕ) = (5 : ℕ) * (7 : ℕ) by ring]
        change (2 - (ZMod.cast ((7 : ZMod (5 * 7 * 11)) ^ (5 - 1)) : ZMod 11)) *
            (ZMod.cast u : ZMod 11) +
          (ZMod.cast ((7 : ZMod (5 * 7 * 11)) ^ (5 - 1)) : ZMod 11) = 2
        rw [hu_r]
        ring
      rw [zmodCast_eq hr_dvd, (ZMod.castHom hr_dvd (ZMod 11)).map_sub,
        (ZMod.castHom hr_dvd (ZMod 11)).map_mul, (ZMod.castHom hr_dvd (ZMod 11)).map_pow u 2,
        ← zmodCast_eq hr_dvd, ← zmodCast_eq hr_dvd, hu_r, ht_r]
      ring
  have hdet_eq : (C u + C (7 * 11 : ZMod (5 * 7 * 11)) * 0) * C t -
      (C u + C (7 * 11 : ZMod (5 * 7 * 11)) * 0) ^ 2 -
      C ((7 * 11 : ZMod (5 * 7 * 11)) ^ 2) * X * 0 = C u := by
    simp only [mul_zero, add_zero, sub_zero, ← C_mul, ← C_pow, ← C_sub, hu_sq]
  have hform : IsPairDetMixedForm (5 * 7 * 11) 7 5 11 G := by
    refine ⟨u, hu_q, hu_r, 0, X, 0, ?_, hdet_eq⟩
    dsimp [G, t]
    simp only [mul_zero, add_zero]
  obtain ⟨hG, hne0, hne1, hdet⟩ := witness_pairDet_of_class (Or.inr (Or.inr (Or.inr hform)))
  exact ⟨hG, hne0, hne1, hdet, hform⟩

/-- Non-constant polynomial matrix benchmark for Part 3(b) over `ZMod (5 * 7 * 11)[X]`:
taking `e = 5 * X`, `f = 0`, `g = X` yields a non-constant nontrivial idempotent in
`IsSingleDetSplitForm (5 * 7 * 11) 5 7 11`. -/
private theorem witness_singleDetSplit_385 :
    let d : ZMod (5 * 7 * 11) := (5 : ZMod (5 * 7 * 11)) ^ ((7 - 1) * (11 - 1))
    let e : (ZMod (5 * 7 * 11))[X] := C (5 : ZMod (5 * 7 * 11)) * X
    let G : Matrix (Fin 2) (Fin 2) (ZMod (5 * 7 * 11))[X] :=
      ofFinTwo (1 + C (7 * 11 : ZMod (5 * 7 * 11)) * e) 0
        (C (7 * 11 : ZMod (5 * 7 * 11)) * X) (C d - C (7 * 11 : ZMod (5 * 7 * 11)) * e)
    IsIdempotentElem G ∧ G ≠ 0 ∧ G ≠ 1 ∧ G.det = C d ∧
      IsSingleDetSplitForm (5 * 7 * 11) 5 7 11 G := by
  intro d e G
  have hform : IsSingleDetSplitForm (5 * 7 * 11) 5 7 11 G := by
    refine ⟨e, 0, X, X * (1 + C (7 * 11 : ZMod (5 * 7 * 11)) * e), ?_, ?_⟩
    · dsimp [G, d]
      simp only [mul_zero]
    · simp only [e, mul_zero, Nat.cast_ofNat]
      ring
  obtain ⟨hp, hq, hr, hp3, hq3, hr3, hpq, hpr, hqr⟩ := primes_5_7_11
  have hcls : IsSingleDetClass (5 * 7 * 11) 5 7 11 G := Or.inr hform
  obtain ⟨hG, hdet⟩ :=
    (isSingleDetClass_iff hp hq hr hq3 hr3 hpq hpr hqr G).mpr hcls
  obtain ⟨_, hne0, hne1⟩ :=
    (isNontrivialIdempotent_zmod_triple_iff hp hq hr hp3 hq3 hr3 hpq hpr hqr G).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdet, hcls⟩)))))
  exact ⟨hG, hne0, hne1, hdet, hform⟩

end Matrix

end Papers.arxiv_1910_06297
