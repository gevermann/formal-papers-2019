module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, "Forging
   quantum data: classically defeating an IQP-based quantum test", arXiv:1912.05547,
   https://arxiv.org/abs/1912.05547, DOI: https://doi.org/10.22331/q-2023-09-11-1107. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.Binary.TypeII
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.ParityExtension
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Binary.Generators
import TauCeti.InformationTheory.Coding.Binary.ParityExtension

/-!
# Binary quadratic residue codes for primes `q ≡ 7 (mod 8)`

This module constructs the binary quadratic residue code `binaryQRCode q` of prime length
`q ≡ 7 (mod 8)` as the span over `ZMod 2` of the cyclic shifts of the nonzero quadratic-residue
indicator vector on `ZMod q`, and establishes the coding-theoretic properties used throughout
Kahanamoku-Meyer (`arXiv:1912.05547`, Sections 2–3, following Shepherd–Bremner 2009):

* Its parity extension `TauCeti.parityExtension (binaryQRCode q)` is doubly even and Euclidean
  self-dual (`TauCeti.BinaryCode.IsTypeII`).
* Its dimension over `ZMod 2` is `(q + 1) / 2` and it contains the all-ones codeword `1`.
* Every codeword `c ∈ binaryQRCode q` has Hamming weight `0` or `3` modulo `4`
  (Algorithm 1 Step 5(b), `main.tex:341-342`).
* Two codewords `c₁, c₂ ∈ binaryQRCode q` are orthogonal over `ZMod 2` if and only if at least
  one of them has even Hamming weight (Fact 2.2 proof, `main.tex:271-277`, and Theorem 3.1 Eq.
  `eq:mbarparity`, `main.tex:412`).
* Exactly half of the codewords (and half of all inputs `d` under any generator matrix `G`
  encoding `d ↦ G *ᵥ d`) have even Hamming weight.
-/

public section

namespace Papers.arxiv_1912_05547

open Matrix TauCeti

/-! ### Private `ZMod 2` and Hamming-weight helpers -/

private lemma natCast_zmod2_of_odd {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨m, rfl⟩ := hn
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [Nat.cast_add, Nat.cast_mul, h2]

private lemma zmod2_add_one_eq_zero_iff (a : ZMod 2) : a + 1 = 0 ↔ a ≠ 0 := by
  rw [CharTwo.add_eq_zero]
  constructor
  · intro h
    simp [h]
  · intro h
    fin_cases a
    · exact absurd rfl h
    · rfl

private lemma hammingNorm_comp_equiv {σ τ : Type*} [Fintype σ] [Fintype τ]
    (e : σ ≃ τ) (c : τ → ZMod 2) : hammingNorm (c ∘ e) = hammingNorm c := by
  simp only [hammingNorm]
  exact Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ by simpa using hx)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩)

/-! ### Quadratic-residue indicator shifts and the binary QR code -/

/-- The `k`-th cyclic shift of the nonzero quadratic-residue indicator vector on `ZMod q`. -/
noncomputable def qrVec (q : ℕ) (k : ZMod q) : ZMod q → ZMod 2 :=
  fun i ↦ by
    classical
    exact if i - k ≠ 0 ∧ IsSquare (i - k) then 1 else 0

/-- The binary quadratic residue code of length `q`, spanned over `ZMod 2` by the cyclic shifts
of the nonzero quadratic-residue indicator vector. -/
noncomputable def binaryQRCode (q : ℕ) : LinearCode (ZMod 2) (ZMod q) :=
  Submodule.span (ZMod 2) (Set.range (qrVec q))

/-- Coordinate characterization of `qrVec`: an entry is `1` iff `i - k` is a nonzero square. -/
theorem qrVec_apply_eq_one_iff (q : ℕ) (k i : ZMod q) :
    qrVec q k i = 1 ↔ i - k ≠ 0 ∧ IsSquare (i - k) := by
  classical
  simp only [qrVec]
  split_ifs with h <;> simp [h]

/-- Coordinate characterization of `qrVec`: an entry is `0` iff `i - k` is not a nonzero square. -/
theorem qrVec_apply_eq_zero_iff (q : ℕ) (k i : ZMod q) :
    qrVec q k i = 0 ↔ ¬ (i - k ≠ 0 ∧ IsSquare (i - k)) := by
  classical
  simp only [qrVec]
  split_ifs with h <;> simp [h]

/-- A shift of `qrVec` belongs to `binaryQRCode`. -/
theorem qrVec_mem_binaryQRCode (q : ℕ) (k : ZMod q) : qrVec q k ∈ binaryQRCode q :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Cyclic shift invariance of `binaryQRCode`. -/
theorem reindex_add_binaryQRCode (q : ℕ) (a : ZMod q) :
    TauCeti.reindex (binaryQRCode q) (Equiv.addRight a) = binaryQRCode q := by
  have hshift (b k : ZMod q) :
      (fun i ↦ qrVec q k (i + b)) = qrVec q (k - b) := by
    ext i
    classical
    simp only [qrVec]
    have hsub : i + b - k = i - (k - b) := by ring
    rw [hsub]
  ext x
  rw [TauCeti.mem_reindex]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hx : x = LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.addRight a) y :=
      (funext hyx).symm
    rw [hx]
    refine Submodule.span_induction (p := fun z _ ↦
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.addRight a) z ∈ binaryQRCode q)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      change (fun i ↦ qrVec q k (i + a)) ∈ binaryQRCode q
      rw [hshift a k]
      exact qrVec_mem_binaryQRCode q (k - a)
    · simp
    · intro u v _ _ hu hv
      simpa using Submodule.add_mem _ hu hv
    · intro c u _ hu
      simpa using Submodule.smul_mem _ c hu
  · intro hx
    refine ⟨fun i ↦ x (i - a), ?_, fun i ↦ by simp⟩
    have hinv : (fun i ↦ x (i - a)) = LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        (Equiv.addRight (-a)) x := by
      ext i
      simp [sub_eq_add_neg]
    rw [hinv]
    refine Submodule.span_induction (p := fun z _ ↦
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.addRight (-a)) z ∈ binaryQRCode q)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      change (fun i ↦ qrVec q k (i + (-a))) ∈ binaryQRCode q
      rw [hshift (-a) k]
      exact qrVec_mem_binaryQRCode q (k - (-a))
    · simp
    · intro u v _ _ hu hv
      simpa using Submodule.add_mem _ hu hv
    · intro c u _ hu
      simpa using Submodule.smul_mem _ c hu

/-! ### Quadratic-residue counting and Jacobsthal intersection identities -/

section PrimeMod8

variable {q : ℕ} [Fact q.Prime]

private lemma ringChar_zmod_ne_two (hq : q % 8 = 7) : ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

private lemma quadraticChar_neg_one_zmod (hq : q % 8 = 7) :
    quadraticChar (ZMod q) (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]
  omega

private lemma not_isSquare_neg_iff (hq : q % 8 = 7) {x : ZMod q} (hx : x ≠ 0) :
    IsSquare (-x) ↔ ¬ IsSquare x := by
  have hneg : quadraticChar (ZMod q) (-1) = -1 := quadraticChar_neg_one_zmod hq
  have hmul : quadraticChar (ZMod q) (-x) = -quadraticChar (ZMod q) x := by
    rw [show -x = (-1 : ZMod q) * x by ring, map_mul, hneg, neg_one_mul]
  rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx),
    ← quadraticChar_neg_one_iff_not_isSquare, hmul]
  omega

/-- The number of nonzero squares in `ZMod q` is `(q - 1) / 2` for a prime `q ≡ 7 (mod 8)`. -/
private lemma card_nonzero_squares_zmod (hq : q % 8 = 7) :
    (Finset.univ.filter fun x : ZMod q ↦ x ≠ 0 ∧ IsSquare x).card = (q - 1) / 2 := by
  classical
  have hchar : ringChar (ZMod q) ≠ 2 := ringChar_zmod_ne_two hq
  have hsum : ∑ x : ZMod q, quadraticChar (ZMod q) x = 0 := quadraticChar_sum_zero hchar
  have hcard_sum :
      ∑ x : ZMod q, (if x = 0 then (0 : ℤ) else 1 + quadraticChar (ZMod q) x) =
        2 * ((Finset.univ.filter fun x : ZMod q ↦ x ≠ 0 ∧ IsSquare x).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      rcases quadraticChar_dichotomy hx with h1 | hneg
      · have hsq : IsSquare x := (quadraticChar_one_iff_isSquare hx).mp h1
        simp [h1, hsq]
      · have hnsq : ¬ IsSquare x := quadraticChar_neg_one_iff_not_isSquare.mp hneg
        simp [hneg, hnsq]
  have heval :
      ∑ x : ZMod q, (if x = 0 then (0 : ℤ) else 1 + quadraticChar (ZMod q) x) = (q : ℤ) - 1 := by
    have hsplit :
        ∑ x : ZMod q, (if x = 0 then (0 : ℤ) else 1 + quadraticChar (ZMod q) x) =
          (∑ x : ZMod q, (if x = 0 then (0 : ℤ) else 1)) +
            ∑ x : ZMod q, quadraticChar (ZMod q) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x = 0 <;> simp [hx]
    rw [hsplit, hsum, add_zero]
    have hones :
        ∑ x : ZMod q, (if x = 0 then (0 : ℤ) else 1) =
          ((Finset.univ.filter (fun x : ZMod q ↦ x ≠ 0)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]
    have hfilt : Finset.univ.filter (fun x : ZMod q ↦ x ≠ 0) =
        Finset.univ.erase (0 : ZMod q) := by
      ext x
      simp
    rw [hones, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hpos : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
    omega
  omega

/-- Jacobsthal correlation sum: `∑ x, χ(x) χ(x - a) = -1` for any nonzero `a : ZMod q`. -/
private lemma sum_quadraticChar_mul_sub (hq : q % 8 = 7) {a : ZMod q} (ha : a ≠ 0) :
    ∑ x : ZMod q, quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x - a) = -1 := by
  have hchar : ringChar (ZMod q) ≠ 2 := ringChar_zmod_ne_two hq
  have hzero :
      ∑ x : ZMod q, quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x - a) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod q),
          quadraticChar (ZMod q) (1 - a * x⁻¹) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), quadraticChar_zero,
      zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    have hfac : x * (x - a) = x ^ 2 * (1 - a * x⁻¹) := by
      field_simp [hx0]
    rw [← map_mul, hfac, map_mul, quadraticChar_sq_one' hx0, one_mul]
  rw [hzero]
  have hbij :
      ∑ x ∈ Finset.univ.erase (0 : ZMod q), quadraticChar (ZMod q) (1 - a * x⁻¹) =
        ∑ u ∈ Finset.univ.erase (1 : ZMod q), quadraticChar (ZMod q) u := by
    refine Finset.sum_nbij (fun x ↦ 1 - a * x⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h1
      have hmul0 : a * x⁻¹ = 0 := sub_eq_self.mp h1
      exact mul_ne_zero ha (inv_ne_zero hx0) hmul0
    · intro x₁ _ x₂ _ h
      have h1 : a * x₁⁻¹ = a * x₂⁻¹ := by
        have := congrArg (fun z ↦ 1 - z) h
        simpa using this
      exact inv_injective (mul_left_cancel₀ ha h1)
    · intro u hu
      have hu1 : u ≠ 1 := Finset.ne_of_mem_erase hu
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
      refine ⟨a * (1 - u)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero ha (inv_ne_zero h1u),
        Finset.mem_univ _⟩, ?_⟩
      field_simp [ha, h1u]
      ring
  rw [hbij]
  have htot := quadraticChar_sum_zero hchar
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod q)), map_one] at htot
  linarith

/-- For prime `q ≡ 7 (mod 8)` and `a ≠ 0`, exactly `(q - 3) / 4` elements `x : ZMod q` have both
`x` and `x - a` nonzero quadratic residues. -/
private lemma card_qr_inter_sub (hq : q % 8 = 7) {a : ZMod q} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod q ↦
        (x ≠ 0 ∧ IsSquare x) ∧ (x - a ≠ 0 ∧ IsSquare (x - a))).card = (q - 3) / 4 := by
  classical
  have hchar : ringChar (ZMod q) ≠ 2 := ringChar_zmod_ne_two hq
  have hneg : quadraticChar (ZMod q) (-1) = -1 := quadraticChar_neg_one_zmod hq
  have hsum1 : ∑ x : ZMod q, quadraticChar (ZMod q) x = 0 := quadraticChar_sum_zero hchar
  have hsum2 : ∑ x : ZMod q, quadraticChar (ZMod q) (x - a) = 0 := by
    have heq : ∑ x : ZMod q, quadraticChar (ZMod q) (x - a) =
        ∑ y : ZMod q, quadraticChar (ZMod q) y :=
      Equiv.sum_comp (Equiv.subRight a) (quadraticChar (ZMod q))
    rw [heq, hsum1]
  have hsum3 :
      ∑ x : ZMod q, quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x - a) = -1 :=
    sum_quadraticChar_mul_sub hq ha
  have hexpand :
      ∑ x : ZMod q, (1 + quadraticChar (ZMod q) x) * (1 + quadraticChar (ZMod q) (x - a)) =
        (q : ℤ) - 1 := by
    have hmul :
        ∀ x : ZMod q,
          (1 + quadraticChar (ZMod q) x) * (1 + quadraticChar (ZMod q) (x - a)) =
            1 + quadraticChar (ZMod q) x + quadraticChar (ZMod q) (x - a) +
              quadraticChar (ZMod q) x * quadraticChar (ZMod q) (x - a) := fun _ ↦ by ring
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, hsum1, hsum2, hsum3]
    ring
  have hcount :
      ∑ x : ZMod q, (1 + quadraticChar (ZMod q) x) * (1 + quadraticChar (ZMod q) (x - a)) =
        2 + 4 * ((Finset.univ.filter fun x : ZMod q ↦
          (x ≠ 0 ∧ IsSquare x) ∧ (x - a ≠ 0 ∧ IsSquare (x - a))).card : ℤ) := by
    have h0a : (0 : ZMod q) ≠ a := ha.symm
    have htwo :
        ∑ x ∈ ({0, a} : Finset (ZMod q)),
          (1 + quadraticChar (ZMod q) x) * (1 + quadraticChar (ZMod q) (x - a)) = 2 := by
      rw [Finset.sum_pair h0a, quadraticChar_zero, sub_self, quadraticChar_zero, zero_sub,
        show -a = (-1 : ZMod q) * a by ring, map_mul, hneg, neg_one_mul]
      ring
    have hsplit :
        ∑ x : ZMod q, (1 + quadraticChar (ZMod q) x) * (1 + quadraticChar (ZMod q) (x - a)) =
          (∑ x ∈ ({0, a} : Finset (ZMod q)),
            (1 + quadraticChar (ZMod q) x) * (1 + quadraticChar (ZMod q) (x - a))) +
          ∑ x ∈ Finset.univ \ ({0, a} : Finset (ZMod q)),
            (1 + quadraticChar (ZMod q) x) * (1 + quadraticChar (ZMod q) (x - a)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ _)]
    rw [hsplit, htwo]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hzero_on_pair :
        ∑ x ∈ ({0, a} : Finset (ZMod q)),
          (4 : ℤ) * (if (x ≠ 0 ∧ IsSquare x) ∧ (x - a ≠ 0 ∧ IsSquare (x - a)) then 1 else 0) =
            0 := by
      rw [Finset.sum_pair h0a]
      simp
    have hfull :
        ∑ x : ZMod q,
          (4 : ℤ) * (if (x ≠ 0 ∧ IsSquare x) ∧ (x - a ≠ 0 ∧ IsSquare (x - a)) then 1 else 0) =
        ∑ x ∈ Finset.univ \ ({0, a} : Finset (ZMod q)),
          (4 : ℤ) * (if (x ≠ 0 ∧ IsSquare x) ∧ (x - a ≠ 0 ∧ IsSquare (x - a)) then 1 else 0) := by
      have h := Finset.sum_union (f := fun x : ZMod q ↦
        (4 : ℤ) * (if (x ≠ 0 ∧ IsSquare x) ∧ (x - a ≠ 0 ∧ IsSquare (x - a)) then 1 else 0))
        (s₁ := ({0, a} : Finset (ZMod q))) (s₂ := Finset.univ \ {0, a}) disjoint_sdiff_self_right
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), hzero_on_pair, zero_add] at h
      exact h
    rw [hfull]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxpair : x ∉ ({0, a} : Finset (ZMod q)) := (Finset.mem_sdiff.mp hx).2
    have hx0 : x ≠ 0 := fun h ↦ hxpair (by simp [h])
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxpair (by simp [h]))
    rcases quadraticChar_dichotomy hx0 with h1 | h1 <;>
      rcases quadraticChar_dichotomy hxa with h2 | h2
    · have hs1 := (quadraticChar_one_iff_isSquare hx0).mp h1
      have hs2 := (quadraticChar_one_iff_isSquare hxa).mp h2
      simp [hx0, hxa, h1, h2, hs1, hs2]
    · have hs2 : ¬ IsSquare (x - a) := quadraticChar_neg_one_iff_not_isSquare.mp h2
      simp [h1, h2, hs2]
    · have hs1 : ¬ IsSquare x := quadraticChar_neg_one_iff_not_isSquare.mp h1
      simp [h1, h2, hs1]
    · have hs1 : ¬ IsSquare x := quadraticChar_neg_one_iff_not_isSquare.mp h1
      simp [h1, h2, hs1]
  omega

/-- Each generating shift `qrVec q k` has Hamming weight `(q - 1) / 2`. -/
theorem hammingNorm_qrVec (hq : q % 8 = 7) (k : ZMod q) :
    hammingNorm (qrVec q k) = (q - 1) / 2 := by
  classical
  have heq :
      (Finset.univ.filter fun i : ZMod q ↦ qrVec q k i ≠ 0) =
        (Finset.univ.filter fun x : ZMod q ↦ x ≠ 0 ∧ IsSquare x).map
          (Equiv.addRight k).toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Equiv.coe_addRight, ne_eq, qrVec_apply_eq_zero_iff, not_not]
    constructor
    · intro hcond
      exact ⟨i - k, hcond, sub_add_cancel i k⟩
    · rintro ⟨x, hx, rfl⟩
      have hsub : x + k - k = x := add_sub_cancel_right x k
      rwa [hsub]
  simp only [hammingNorm, heq, Finset.card_map]
  exact card_nonzero_squares_zmod hq

/-- Distinct shifts `qrVec q k` and `qrVec q ℓ` have dot product `1` over `ZMod 2` when
`q ≡ 7 (mod 8)`. -/
theorem dotProduct_qrVec_of_ne (hq : q % 8 = 7) {k ℓ : ZMod q} (hkl : k ≠ ℓ) :
    qrVec q k ⬝ᵥ qrVec q ℓ = 1 := by
  classical
  rw [TauCeti.dotProduct_eq_card_support_inter]
  have ha : ℓ - k ≠ 0 := sub_ne_zero.mpr hkl.symm
  have heq :
      (Finset.univ.filter fun i : ZMod q ↦ qrVec q k i ≠ 0 ∧ qrVec q ℓ i ≠ 0) =
        (Finset.univ.filter fun x : ZMod q ↦
          (x ≠ 0 ∧ IsSquare x) ∧ (x - (ℓ - k) ≠ 0 ∧ IsSquare (x - (ℓ - k)))).map
          (Equiv.addRight k).toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Equiv.coe_addRight, ne_eq, qrVec_apply_eq_zero_iff, not_not]
    constructor
    · rintro ⟨hc1, hc2⟩
      refine ⟨i - k, ⟨hc1, ?_⟩, sub_add_cancel i k⟩
      have hsub : i - k - (ℓ - k) = i - ℓ := by ring
      rwa [hsub]
    · rintro ⟨x, ⟨hc1, hc2⟩, rfl⟩
      have hs1 : x + k - k = x := add_sub_cancel_right x k
      have hs2 : x + k - ℓ = x - (ℓ - k) := by ring
      rw [hs1, hs2]
      exact ⟨hc1, hc2⟩
  rw [heq, Finset.card_map, card_qr_inter_sub hq ha]
  exact natCast_zmod2_of_odd ⟨(q - 7) / 8, by omega⟩

/-- The all-ones vector is the sum of all shifts `qrVec q k` and thus belongs to `binaryQRCode q`.
-/
theorem one_mem_binaryQRCode (hq : q % 8 = 7) :
    (1 : ZMod q → ZMod 2) ∈ binaryQRCode q := by
  classical
  have hsum : ∑ k : ZMod q, qrVec q k = 1 := by
    ext i
    simp only [Finset.sum_apply, Pi.one_apply]
    have hcard :
        ∑ k : ZMod q, qrVec q k i =
          ((Finset.univ.filter fun x : ZMod q ↦ x ≠ 0 ∧ IsSquare x).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_nbij (fun k ↦ i - k) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ sub_right_injective h)
        (fun x _ ↦ ⟨i - x, Finset.mem_univ _, sub_sub_cancel i x⟩) (fun k _ ↦ ?_)
      simp only [qrVec]
      split_ifs <;> simp
    rw [hcard, card_nonzero_squares_zmod hq]
    exact natCast_zmod2_of_odd ⟨(q - 3) / 4, by omega⟩
  rw [← hsum]
  exact Submodule.sum_mem _ fun k _ ↦ qrVec_mem_binaryQRCode q k

/-- The parity extension of `binaryQRCode q` is doubly even for every prime `q ≡ 7 (mod 8)`. -/
theorem isDoublyEven_parityExtension_binaryQRCode (hq : q % 8 = 7) :
    BinaryCode.IsDoublyEven (parityExtension (binaryQRCode q)) := by
  classical
  have hspan :
      parityExtension (binaryQRCode q) =
        Submodule.span (ZMod 2) (Set.range fun k : ZMod q ↦ parityExtend (qrVec q k)) := by
    rw [parityExtension_def, binaryQRCode, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hspan, BinaryCode.isDoublyEven_span_iff]
  have hparity_none (k : ZMod q) : parityExtend (qrVec q k) none = 1 := by
    rw [parityExtend_none]
    have hsum : ∑ i : ZMod q, qrVec q k i = (hammingNorm (qrVec q k) : ZMod 2) := by
      simpa [dotProduct] using TauCeti.dotProduct_one_eq_hammingNorm (qrVec q k)
    rw [hsum, hammingNorm_qrVec hq k, CharTwo.neg_eq]
    exact natCast_zmod2_of_odd ⟨(q - 3) / 4, by omega⟩
  constructor
  · rintro _ ⟨k, rfl⟩
    have hwt : hammingNorm (parityExtend (qrVec q k)) = (q + 1) / 2 := by
      have hcard :
          hammingNorm (parityExtend (qrVec q k)) =
            (if parityExtend (qrVec q k) none ≠ 0 then 1 else 0) +
              hammingNorm (qrVec q k) := by
        simp only [hammingNorm, Finset.card_filter, Fintype.sum_option, parityExtend_some]
      rw [hcard, hparity_none k, hammingNorm_qrVec hq k]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      omega
    rw [hwt]
    omega
  · rintro _ ⟨k, rfl⟩ _ ⟨ℓ, rfl⟩
    dsimp only
    rw [dotProduct, Fintype.sum_option, hparity_none k, hparity_none ℓ]
    simp only [parityExtend_some, mul_one]
    change 1 + qrVec q k ⬝ᵥ qrVec q ℓ = 0
    by_cases hkl : k = ℓ
    · subst hkl
      rw [TauCeti.dotProduct_self_eq_hammingNorm, hammingNorm_qrVec hq k,
        natCast_zmod2_of_odd ⟨(q - 3) / 4, by omega⟩]
      exact CharTwo.add_self_eq_zero 1
    · rw [dotProduct_qrVec_of_ne hq hkl]
      exact CharTwo.add_self_eq_zero 1

/-- The parity extension of `binaryQRCode q` is Euclidean self-dual for every prime
`q ≡ 7 (mod 8)`. -/
theorem isSelfDual_parityExtension_binaryQRCode (hq : q % 8 = 7) :
    (parityExtension (binaryQRCode q)).IsSelfDual := by
  classical
  have hde : BinaryCode.IsDoublyEven (parityExtension (binaryQRCode q)) :=
    isDoublyEven_parityExtension_binaryQRCode hq
  have hso : (parityExtension (binaryQRCode q)).IsSelfOrthogonal := hde.isSelfOrthogonal
  -- Compare `binaryQRCode q` with its negation-reindexed companion `C'` to lower-bound dimension.
  let C := binaryQRCode q
  let C' := TauCeti.reindex C (Equiv.neg (ZMod q))
  have hfin_eq : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C := by
    simp [C']
  have hsup_top : C ⊔ C' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hbasis : ∀ k : ZMod q, Pi.single k (1 : ZMod 2) ∈ C ⊔ C' := by
      intro k
      have h1 : qrVec q k ∈ C := qrVec_mem_binaryQRCode q k
      have h2 : (fun i ↦ qrVec q (-k) (-i)) ∈ C' := by
        change (fun i ↦ qrVec q (-k) (-i)) ∈ TauCeti.reindex C (Equiv.neg (ZMod q))
        rw [TauCeti.mem_reindex]
        exact ⟨qrVec q (-k), qrVec_mem_binaryQRCode q (-k), fun _ ↦ rfl⟩
      have h3 : (1 : ZMod q → ZMod 2) ∈ C := one_mem_binaryQRCode hq
      have hsum : qrVec q k + (fun i ↦ qrVec q (-k) (-i)) + 1 = Pi.single k (1 : ZMod 2) := by
        ext i
        have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
        simp only [Pi.add_apply, Pi.one_apply, qrVec, Pi.single_apply]
        by_cases hik : i = k
        · subst hik
          simp
        · have hsub : i - k ≠ 0 := sub_ne_zero.mpr hik
          have hki : k - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hik)
          have hneg_eq : -i - -k = -(i - k) := by ring
          rw [hneg_eq, not_isSquare_neg_iff hq hsub]
          by_cases hsq : IsSquare (i - k)
          · simp [hsub, hsq, hik, h11]
          · simp [hsub, hki, hsq, hik, h11]
      rw [← hsum]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left h1)
        (Submodule.mem_sup_right h2)) (Submodule.mem_sup_left h3)
    have hdecomp : x = ∑ k : ZMod q, x k • Pi.single k (1 : ZMod 2) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (x k) (hbasis k)
  have hone_inf : (1 : ZMod q → ZMod 2) ∈ C ⊓ C' := by
    refine ⟨one_mem_binaryQRCode hq, ?_⟩
    change (1 : ZMod q → ZMod 2) ∈ TauCeti.reindex C (Equiv.neg (ZMod q))
    rw [TauCeti.mem_reindex]
    exact ⟨1, one_mem_binaryQRCode hq, fun _ ↦ rfl⟩
  have hinf_pos : 1 ≤ Module.finrank (ZMod 2) (C ⊓ C' : Submodule (ZMod 2) (ZMod q → ZMod 2)) := by
    have hne : (⟨(1 : ZMod q → ZMod 2), hone_inf⟩ : ↥(C ⊓ C')) ≠ 0 := by
      intro h0
      have hval := congrFun (congrArg Subtype.val h0) (0 : ZMod q)
      simp at hval
    have : Nontrivial ↥(C ⊓ C') := ⟨⟨⟨1, hone_inf⟩, 0, hne⟩⟩
    exact Module.finrank_pos
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq C C'
  rw [hsup_top, finrank_top, Module.finrank_fintype_fun_eq_card, ZMod.card, hfin_eq] at hdim_sum
  have hcard_opt : Fintype.card (Option (ZMod q)) = q + 1 := by
    simp [Fintype.card_option, ZMod.card]
  have hle : Fintype.card (Option (ZMod q)) ≤ 2 * Module.finrank (ZMod 2) (parityExtension C) := by
    rw [hcard_opt, finrank_parityExtension]
    omega
  exact hso.isSelfDual_of_card_le_two_mul_finrank hle

/-- The parity extension of `binaryQRCode q` is Type II (doubly even and self-dual) for every
prime `q ≡ 7 (mod 8)`. -/
theorem isTypeII_parityExtension_binaryQRCode (hq : q % 8 = 7) :
    BinaryCode.IsTypeII (parityExtension (binaryQRCode q)) :=
  (isDoublyEven_parityExtension_binaryQRCode hq).isTypeII
    (isSelfDual_parityExtension_binaryQRCode hq)

/-- The binary quadratic residue code `binaryQRCode q` has dimension `(q + 1) / 2` over `ZMod 2`.
-/
theorem finrank_binaryQRCode (hq : q % 8 = 7) :
    Module.finrank (ZMod 2) (binaryQRCode q) = (q + 1) / 2 := by
  have hsd := (isSelfDual_parityExtension_binaryQRCode hq).two_mul_finrank_eq_card
  rw [finrank_parityExtension, Fintype.card_option, ZMod.card] at hsd
  omega

/-- Every codeword of `binaryQRCode q` has Hamming weight `0` or `3` modulo `4`
(Algorithm 1 Step 5(b), `main.tex:341-342`). -/
theorem hammingNorm_mod_four_of_mem_binaryQRCode (hq : q % 8 = 7)
    {c : ZMod q → ZMod 2} (hc : c ∈ binaryQRCode q) :
    hammingNorm c % 4 = 0 ∨ hammingNorm c % 4 = 3 := by
  have hmem : parityExtend c ∈ parityExtension (binaryQRCode q) :=
    TauCeti.parityExtension_def (binaryQRCode q) ▸ Submodule.mem_map_of_mem hc
  have hde : 4 ∣ hammingNorm (parityExtend c) :=
    BinaryCode.isDoublyEven_iff.mp (isDoublyEven_parityExtension_binaryQRCode hq)
      (parityExtend c) hmem
  have hwt : hammingNorm (parityExtend c) =
      (if parityExtend c none ≠ 0 then 1 else 0) + hammingNorm c := by
    simp only [hammingNorm, Finset.card_filter, Fintype.sum_option, parityExtend_some]
  rw [hwt] at hde
  split_ifs at hde <;> omega

/-- Two codewords of `binaryQRCode q` are orthogonal over `ZMod 2` iff at least one has even
Hamming weight (Fact 2.2 proof, `main.tex:271-277`, and Eq. `eq:mbarparity`, `main.tex:412`). -/
theorem dotProduct_eq_zero_iff_of_mem_binaryQRCode (hq : q % 8 = 7)
    {c₁ c₂ : ZMod q → ZMod 2} (hc₁ : c₁ ∈ binaryQRCode q) (hc₂ : c₂ ∈ binaryQRCode q) :
    c₁ ⬝ᵥ c₂ = 0 ↔ Even (hammingNorm c₁) ∨ Even (hammingNorm c₂) := by
  have hso := (isSelfDual_parityExtension_binaryQRCode hq).isSelfOrthogonal
  have hm₁ : parityExtend c₁ ∈ parityExtension (binaryQRCode q) :=
    TauCeti.parityExtension_def (binaryQRCode q) ▸ Submodule.mem_map_of_mem hc₁
  have hm₂ : parityExtend c₂ ∈ parityExtension (binaryQRCode q) :=
    TauCeti.parityExtension_def (binaryQRCode q) ▸ Submodule.mem_map_of_mem hc₂
  have hdot : parityExtend c₁ ⬝ᵥ parityExtend c₂ = 0 :=
    Submodule.isSelfOrthogonal_iff.mp hso _ hm₁ _ hm₂
  have hsum (c : ZMod q → ZMod 2) : -∑ i : ZMod q, c i = (hammingNorm c : ZMod 2) := by
    have h1 : ∑ i : ZMod q, c i = (hammingNorm c : ZMod 2) := by
      simpa [dotProduct] using TauCeti.dotProduct_one_eq_hammingNorm c
    rw [h1, CharTwo.neg_eq]
  rw [dotProduct, Fintype.sum_option, parityExtend_none, parityExtend_none, hsum c₁,
    hsum c₂] at hdot
  simp only [parityExtend_some] at hdot
  have hrel : c₁ ⬝ᵥ c₂ = (hammingNorm c₁ : ZMod 2) * (hammingNorm c₂ : ZMod 2) := by
    have h0 : (hammingNorm c₁ : ZMod 2) * (hammingNorm c₂ : ZMod 2) + c₁ ⬝ᵥ c₂ = 0 := hdot
    exact (CharTwo.add_eq_zero.mp h0).symm
  rw [hrel, mul_eq_zero, ZMod.natCast_eq_zero_iff_even, ZMod.natCast_eq_zero_iff_even]

/-- Exactly half of the codewords in `binaryQRCode q` have even Hamming weight. -/
theorem two_mul_natCard_even_binaryQRCode (hq : q % 8 = 7) :
    2 * Nat.card {c : binaryQRCode q // Even (hammingNorm c.1)} = Nat.card (binaryQRCode q) := by
  classical
  let oneC : binaryQRCode q := ⟨1, one_mem_binaryQRCode hq⟩
  have hflip (c : binaryQRCode q) :
      Even (hammingNorm (c + oneC).1) ↔ ¬ Even (hammingNorm c.1) := by
    have hsum : (hammingNorm (c + oneC).1 : ZMod 2) = (hammingNorm c.1 : ZMod 2) + 1 := by
      rw [← TauCeti.dotProduct_one_eq_hammingNorm, ← TauCeti.dotProduct_one_eq_hammingNorm]
      change (c.1 + 1) ⬝ᵥ 1 = c.1 ⬝ᵥ 1 + 1
      rw [add_dotProduct]
      congr 1
      rw [TauCeti.dotProduct_one_eq_hammingNorm]
      have hwt1 : hammingNorm (1 : ZMod q → ZMod 2) = q := by
        simp [hammingNorm, ZMod.card]
      rw [hwt1, natCast_zmod2_of_odd ⟨q / 2, by omega⟩]
    rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, hsum]
    exact zmod2_add_one_eq_zero_iff (hammingNorm c.1 : ZMod 2)
  let e : {c : binaryQRCode q // Even (hammingNorm c.1)} ≃
      {c : binaryQRCode q // ¬ Even (hammingNorm c.1)} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c + oneC, fun h ↦ ((hflip c).mp h) hc⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c + oneC, (hflip c).mpr hc⟩
      left_inv := fun ⟨c, _⟩ ↦ by
        ext i
        change c.1 i + 1 + 1 = c.1 i
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      right_inv := fun ⟨c, _⟩ ↦ by
        ext i
        change c.1 i + 1 + 1 = c.1 i
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] }
  let _ : Fintype (binaryQRCode q) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hodd_eq : Fintype.card {c : binaryQRCode q // ¬ Even (hammingNorm c.1)} =
      Fintype.card {c : binaryQRCode q // Even (hammingNorm c.1)} :=
    (Fintype.card_congr e).symm
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (binaryQRCode q))) (p := fun c ↦ Even (hammingNorm c.1))
  simp only [← Fintype.card_subtype, Finset.card_univ] at hpart
  omega

end PrimeMod8

/-! ### General self-orthogonal parity-extension property (Section 4) -/

/-- General orthogonality-parity characterization (Section 4, `main.tex:542-546`): for any binary
linear code whose parity extension is self-orthogonal, two codewords are orthogonal iff at least
one has even Hamming weight. -/
theorem dotProduct_eq_zero_iff_of_isSelfOrthogonal_parityExtension {σ : Type*} [Fintype σ]
    {C : LinearCode (ZMod 2) σ} (hC : (parityExtension C).IsSelfOrthogonal)
    {c₁ c₂ : σ → ZMod 2} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    c₁ ⬝ᵥ c₂ = 0 ↔ Even (hammingNorm c₁) ∨ Even (hammingNorm c₂) := by
  have hm₁ : parityExtend c₁ ∈ parityExtension C :=
    TauCeti.parityExtension_def C ▸ Submodule.mem_map_of_mem hc₁
  have hm₂ : parityExtend c₂ ∈ parityExtension C :=
    TauCeti.parityExtension_def C ▸ Submodule.mem_map_of_mem hc₂
  have hdot : parityExtend c₁ ⬝ᵥ parityExtend c₂ = 0 :=
    Submodule.isSelfOrthogonal_iff.mp hC _ hm₁ _ hm₂
  have hsum (c : σ → ZMod 2) : -∑ i : σ, c i = (hammingNorm c : ZMod 2) := by
    have h1 : ∑ i : σ, c i = (hammingNorm c : ZMod 2) := by
      simpa [dotProduct] using TauCeti.dotProduct_one_eq_hammingNorm c
    rw [h1, CharTwo.neg_eq]
  rw [dotProduct, Fintype.sum_option, parityExtend_none, parityExtend_none, hsum c₁,
    hsum c₂] at hdot
  simp only [parityExtend_some] at hdot
  have hrel : c₁ ⬝ᵥ c₂ = (hammingNorm c₁ : ZMod 2) * (hammingNorm c₂ : ZMod 2) :=
    (CharTwo.add_eq_zero.mp hdot).symm
  rw [hrel, mul_eq_zero, ZMod.natCast_eq_zero_iff_even, ZMod.natCast_eq_zero_iff_even]

/-! ### Generator matrices for binary QR codes up to row permutation -/

/-- A binary matrix `G : Matrix σ ι (ZMod 2)` is a generator matrix for a binary quadratic residue
code (encoding `d ↦ G *ᵥ d`, as in `c_d = P_s d` in `main.tex:259-264`) up to row permutation if
its column space `Gᵀ.generatedBy` is a coordinate reindexing of `binaryQRCode q` for some prime
`q ≡ 7 (mod 8)`. -/
def IsQRCodeMatrix {σ ι : Type*} [Fintype ι] (G : Matrix σ ι (ZMod 2)) : Prop :=
  ∃ (q : ℕ) (_ : q.Prime) (_ : q % 8 = 7) (e : σ ≃ ZMod q),
    (TauCeti.reindex (binaryQRCode q) e).IsGeneratorMatrix Gᵀ

/-- Semantic characterization of `IsQRCodeMatrix`. -/
theorem isQRCodeMatrix_iff {σ ι : Type*} [Fintype ι] (G : Matrix σ ι (ZMod 2)) :
    IsQRCodeMatrix G ↔
      ∃ (q : ℕ) (_ : q.Prime) (_ : q % 8 = 7) (e : σ ≃ ZMod q),
        (TauCeti.reindex (binaryQRCode q) e).IsGeneratorMatrix Gᵀ :=
  Iff.rfl

section QRCodeMatrix

variable {σ ι : Type*} [Fintype σ] [Fintype ι] {G : Matrix σ ι (ZMod 2)}

/-- The number of rows of a QR code generator matrix is congruent to `7 (mod 8)`. -/
theorem card_mod_eight_of_isQRCodeMatrix (hG : IsQRCodeMatrix G) :
    Fintype.card σ % 8 = 7 := by
  obtain ⟨q, hq_prime, hq8, e, _⟩ := hG
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  rw [Fintype.card_congr e, ZMod.card]
  exact hq8

/-- A QR code generator matrix has an odd number of rows. -/
theorem odd_card_of_isQRCodeMatrix (hG : IsQRCodeMatrix G) :
    Odd (Fintype.card σ) := by
  have h8 := card_mod_eight_of_isQRCodeMatrix hG
  exact ⟨Fintype.card σ / 2, by omega⟩

/-- A QR code generator matrix has at least `7` rows. -/
theorem seven_le_card_of_isQRCodeMatrix (hG : IsQRCodeMatrix G) :
    7 ≤ Fintype.card σ := by
  have h8 := card_mod_eight_of_isQRCodeMatrix hG
  omega

/-- Every encoded vector `G *ᵥ d` of a QR code generator matrix has Hamming weight `0` or `3`
modulo `4` (Algorithm 1 Step 5(b), `main.tex:341-342`). -/
theorem hammingNorm_mulVec_mod_four (hG : IsQRCodeMatrix G) (d : ι → ZMod 2) :
    hammingNorm (G *ᵥ d) % 4 = 0 ∨ hammingNorm (G *ᵥ d) % 4 = 3 := by
  obtain ⟨q, hq_prime, hq8, e, hgen⟩ := hG
  have : Fact q.Prime := ⟨hq_prime⟩
  have hmem : G *ᵥ d ∈ TauCeti.reindex (binaryQRCode q) e := by
    rw [← (LinearCode.isGeneratorMatrix_def _ _).mp hgen, Matrix.mem_generatedBy_iff]
    exact ⟨d, by rw [vecMul_transpose]⟩
  obtain ⟨c, hc, hce⟩ := TauCeti.mem_reindex.mp hmem
  have hfun : G *ᵥ d = c ∘ e := (funext hce).symm
  rw [hfun, hammingNorm_comp_equiv]
  exact hammingNorm_mod_four_of_mem_binaryQRCode hq8 hc

/-- For any QR code generator matrix `G`, two encodings `G *ᵥ d` and `G *ᵥ e` are orthogonal iff
at least one has even Hamming weight (Fact 2.2, `main.tex:271-277`, and Eq. `eq:mbarparity`,
`main.tex:412`). -/
theorem mulVec_dotProduct_mulVec_eq_zero_iff (hG : IsQRCodeMatrix G) (d e : ι → ZMod 2) :
    (G *ᵥ d) ⬝ᵥ (G *ᵥ e) = 0 ↔
      Even (hammingNorm (G *ᵥ d)) ∨ Even (hammingNorm (G *ᵥ e)) := by
  obtain ⟨q, hq_prime, hq8, eqv, hgen⟩ := hG
  have : Fact q.Prime := ⟨hq_prime⟩
  have hmem (x : ι → ZMod 2) : G *ᵥ x ∈ TauCeti.reindex (binaryQRCode q) eqv := by
    rw [← (LinearCode.isGeneratorMatrix_def _ _).mp hgen, Matrix.mem_generatedBy_iff]
    exact ⟨x, by rw [vecMul_transpose]⟩
  obtain ⟨cd, hcd, hdeq⟩ := TauCeti.mem_reindex.mp (hmem d)
  obtain ⟨ce, hce, heeq⟩ := TauCeti.mem_reindex.mp (hmem e)
  have hfd : G *ᵥ d = cd ∘ eqv := (funext hdeq).symm
  have hfe : G *ᵥ e = ce ∘ eqv := (funext heeq).symm
  have hdot : (G *ᵥ d) ⬝ᵥ (G *ᵥ e) = cd ⬝ᵥ ce := by
    rw [hfd, hfe, dotProduct, dotProduct]
    exact Equiv.sum_comp eqv (fun i ↦ cd i * ce i)
  rw [hdot, hfd, hfe, hammingNorm_comp_equiv, hammingNorm_comp_equiv]
  exact dotProduct_eq_zero_iff_of_mem_binaryQRCode hq8 hcd hce

omit [Fintype σ] in
/-- Every QR code generator matrix encodes some input vector `v₀` to the all-ones codeword `1`. -/
theorem exists_mulVec_eq_one (hG : IsQRCodeMatrix G) :
    ∃ v₀ : ι → ZMod 2, G *ᵥ v₀ = 1 := by
  obtain ⟨q, hq_prime, hq8, eqv, hgen⟩ := hG
  have : Fact q.Prime := ⟨hq_prime⟩
  have hone : (1 : σ → ZMod 2) ∈ TauCeti.reindex (binaryQRCode q) eqv := by
    rw [TauCeti.mem_reindex]
    exact ⟨1, one_mem_binaryQRCode hq8, fun _ ↦ rfl⟩
  rw [← (LinearCode.isGeneratorMatrix_def _ _).mp hgen, Matrix.mem_generatedBy_iff] at hone
  obtain ⟨v₀, hv₀⟩ := hone
  exact ⟨v₀, by simpa [vecMul_transpose] using hv₀⟩

/-- Exactly half of all binary vectors `d : ι → ZMod 2` encode under `G` to an even-weight
codeword. -/
theorem two_mul_card_even_mulVec [DecidableEq ι] (hG : IsQRCodeMatrix G) :
    2 * (Finset.univ.filter fun d : ι → ZMod 2 ↦ Even (hammingNorm (G *ᵥ d))).card =
      2 ^ Fintype.card ι := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_mulVec_eq_one hG
  have hodd : Odd (Fintype.card σ) := odd_card_of_isQRCodeMatrix hG
  have hflip (d : ι → ZMod 2) :
      Even (hammingNorm (G *ᵥ (d + v₀))) ↔ ¬ Even (hammingNorm (G *ᵥ d)) := by
    have hsum : (hammingNorm (G *ᵥ (d + v₀)) : ZMod 2) = (hammingNorm (G *ᵥ d) : ZMod 2) + 1 := by
      rw [← TauCeti.dotProduct_one_eq_hammingNorm, ← TauCeti.dotProduct_one_eq_hammingNorm,
        mulVec_add, hv₀, add_dotProduct, TauCeti.dotProduct_one_eq_hammingNorm,
        TauCeti.dotProduct_one_eq_hammingNorm]
      have hwt1 : hammingNorm (1 : σ → ZMod 2) = Fintype.card σ := by simp [hammingNorm]
      rw [hwt1, natCast_zmod2_of_odd hodd]
    rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, hsum]
    exact zmod2_add_one_eq_zero_iff (hammingNorm (G *ᵥ d) : ZMod 2)
  have hodd_eq :
      (Finset.univ.filter fun d : ι → ZMod 2 ↦ ¬ Even (hammingNorm (G *ᵥ d))).card =
        (Finset.univ.filter fun d : ι → ZMod 2 ↦ Even (hammingNorm (G *ᵥ d))).card := by
    refine Finset.card_bij (fun d _ ↦ d + v₀) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact (hflip d).mpr hd
    · intro d₁ _ d₂ _ h
      exact add_right_cancel h
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨d + v₀, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h ↦ ((hflip d).mp h) hd
      · ext i
        simp [add_assoc, CharTwo.add_self_eq_zero]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ι → ZMod 2))) (p := fun d ↦ Even (hammingNorm (G *ᵥ d)))
  rw [hodd_eq, Finset.card_univ, Fintype.card_fun, ZMod.card] at hpart
  omega

end QRCodeMatrix

end Papers.arxiv_1912_05547
