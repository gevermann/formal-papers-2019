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
public import Papers.arxiv_1912_11750.LocalGlobal

import Papers.arxiv_1912_11750.JacobiSymbol

/-!
# Legendre's Theorem on Ternary Diagonal Equations via Hasse Invariant and Jacobi Symbol

Formalizes Section 1 (`\label{Sec:Int}`), Section 3 (`\label{Sec:Proof}`), and Section 4
(`\label{Sec:Exm}`) of arXiv:1912.11750v5, culminating in Theorem 1.1 (`\label{LegendreTheorem}`):

1. **Preliminary coefficient reductions** (Section 1, lines 136–142): square-factor and
   common-factor reductions showing that solvability of `a x² + b y² + c z² = 0` (`(1.3)`,
   `\label{E3}`) reduces to squarefree, pairwise coprime integer coefficients
   (`exists_nonzero_int_sol_sq_factor`, `exists_nonzero_int_sol_common_factor`).
2. **Necessity of `(A)` and `(B)`** (Section 3, lines 267–274): sign obstruction (`(A)`),
   extraction of a pairwise coprime nonzero integer solution (`exists_pairwise_coprime_int_sol`),
   and modular quadratic-residue necessity (`quad_residue_of_exists_nonzero_int_sol`).
3. **Sufficiency via Jacobi symbol elimination** (Section 3, lines 277–367): sign-general `ZMod 2`
   Jacobi-symbol identities ruling out both the all-odd and even dyadic obstructions of
   `lemma_odd` and `lemma_even` under `(A)` and `(B)`.
4. **Legendre's theorem** (Theorem 1.1, `\label{LegendreTheorem}`) over `ℤ` and `ℚ`, together with
   **Section 4 conic examples** (`example_4_1_rat_conic` and `example_4_2_rat_conic`,
   corresponding to Examples 4.1 `\label{E4}` and 4.2 `\label{E5}`).

## Main declarations

* `Papers.arxiv_1912_11750.exists_nonzero_int_sol_sq_factor`,
  `Papers.arxiv_1912_11750.exists_nonzero_int_sol_common_factor`.
* `Papers.arxiv_1912_11750.not_all_same_sign_of_exists_nonzero_int_sol`,
  `Papers.arxiv_1912_11750.exists_pairwise_coprime_int_sol`,
  `Papers.arxiv_1912_11750.quad_residue_of_exists_nonzero_int_sol`.
* `Papers.arxiv_1912_11750.legendre_theorem`,
  `Papers.arxiv_1912_11750.legendre_theorem_rat`.
* `Papers.arxiv_1912_11750.example_4_1_rat_conic`,
  `Papers.arxiv_1912_11750.example_4_2_rat_conic`.

## Source correspondence

* `main.tex`:
  * Section 1 coefficient reductions (lines 136–142): `exists_nonzero_int_sol_sq_factor`,
    `exists_nonzero_int_sol_common_factor`.
  * Theorem 1.1 (`\label{LegendreTheorem}`) and equation `(1.3)` (`\label{E3}`, lines 147–154):
    `legendre_theorem`, `legendre_theorem_rat`.
  * Section 3 proof of necessity (lines 267–274): `not_all_same_sign_of_exists_nonzero_int_sol`,
    `exists_pairwise_coprime_int_sol`, `quad_residue_of_exists_nonzero_int_sol`.
  * Section 3 proof of sufficiency (lines 277–367): `legendre_theorem`, `legendre_theorem_rat`.
  * Section 4 Example 4.1 (`\label{E4}`, lines 376–400): `example_4_1_rat_conic`.
  * Section 4 Example 4.2 (`\label{E5}`, lines 403–427): `example_4_2_rat_conic`.
-/

public section

namespace Papers.arxiv_1912_11750

open scoped NumberTheorySymbols

section PreliminaryReductions

/-- Square-factor reduction for diagonal ternary equations: for `p ≠ 0`,
`(p² a) x² + b y² + c z² = 0` has a nonzero integer solution if and only if
`a x² + b y² + c z² = 0` has one. -/
theorem exists_nonzero_int_sol_sq_factor {a b c p : ℤ} (hp : p ≠ 0) :
    (∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (p ^ 2 * a) * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) ↔
      ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
  constructor
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨p * x, y, z, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · exact Or.inl (mul_ne_zero hp hx)
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hz)
    · linear_combination heq
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨x, p * y, p * z, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · exact Or.inl hx
      · exact Or.inr (Or.inl (mul_ne_zero hp hy))
      · exact Or.inr (Or.inr (mul_ne_zero hp hz))
    · calc (p ^ 2 * a) * x ^ 2 + b * (p * y) ^ 2 + c * (p * z) ^ 2
          = p ^ 2 * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) := by ring
        _ = 0 := by rw [heq, mul_zero]

/-- Common-factor reduction for diagonal ternary equations: if `p ≠ 0` divides both `a` and `b`,
then `a x² + b y² + c z² = 0` has a nonzero integer solution if and only if
`(a / p) x² + (b / p) y² + c p z² = 0` has one. -/
theorem exists_nonzero_int_sol_common_factor {a b c p : ℤ}
    (hp : p ≠ 0) (hpa : p ∣ a) (hpb : p ∣ b) :
    (∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) ↔
      ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a / p) * x ^ 2 + (b / p) * y ^ 2 + (c * p) * z ^ 2 = 0 := by
  have ha_div : p * (a / p) = a := Int.mul_ediv_cancel' hpa
  have hb_div : p * (b / p) = b := Int.mul_ediv_cancel' hpb
  constructor
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨p * x, p * y, z, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · exact Or.inl (mul_ne_zero hp hx)
      · exact Or.inr (Or.inl (mul_ne_zero hp hy))
      · exact Or.inr (Or.inr hz)
    · calc (a / p) * (p * x) ^ 2 + (b / p) * (p * y) ^ 2 + (c * p) * z ^ 2
          = p * ((p * (a / p)) * x ^ 2 + (p * (b / p)) * y ^ 2 + c * z ^ 2) := by ring
        _ = 0 := by rw [ha_div, hb_div, heq, mul_zero]
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨x, y, p * z, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · exact Or.inl hx
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (mul_ne_zero hp hz))
    · calc a * x ^ 2 + b * y ^ 2 + c * (p * z) ^ 2
          = (p * (a / p)) * x ^ 2 + (p * (b / p)) * y ^ 2 + c * (p * z) ^ 2 := by
              rw [ha_div, hb_div]
        _ = p * ((a / p) * x ^ 2 + (b / p) * y ^ 2 + (c * p) * z ^ 2) := by ring
        _ = 0 := by rw [heq, mul_zero]

end PreliminaryReductions

section Necessity

/-- Necessity of condition `(A)`: if `a x² + b y² + c z² = 0` has a nonzero integer solution,
then not all of `a, b, c` are strictly positive and not all of `a, b, c` are strictly negative. -/
theorem not_all_same_sign_of_exists_nonzero_int_sol {a b c : ℤ}
    (hsol : ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) :
    ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0) := by
  rcases hsol with ⟨x, y, z, hne, heq⟩
  constructor
  · rintro ⟨ha0, hb0, hc0⟩
    have hx0 : 0 ≤ a * x ^ 2 := mul_nonneg ha0.le (sq_nonneg x)
    have hy0 : 0 ≤ b * y ^ 2 := mul_nonneg hb0.le (sq_nonneg y)
    have hz0 : 0 ≤ c * z ^ 2 := mul_nonneg hc0.le (sq_nonneg z)
    rcases hne with h | h | h <;>
      [have := mul_pos ha0 (sq_pos_of_ne_zero h);
       have := mul_pos hb0 (sq_pos_of_ne_zero h);
       have := mul_pos hc0 (sq_pos_of_ne_zero h)] <;> linarith
  · rintro ⟨ha0, hb0, hc0⟩
    have hx0 : a * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0.le (sq_nonneg x)
    have hy0 : b * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0.le (sq_nonneg y)
    have hz0 : c * z ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0.le (sq_nonneg z)
    rcases hne with h | h | h <;>
      [have := mul_neg_of_neg_of_pos ha0 (sq_pos_of_ne_zero h);
       have := mul_neg_of_neg_of_pos hb0 (sq_pos_of_ne_zero h);
       have := mul_neg_of_neg_of_pos hc0 (sq_pos_of_ne_zero h)] <;> linarith

private lemma exists_prime_dvd_of_not_isCoprime {u v : ℤ} (h : ¬ IsCoprime u v) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  have hgcd : Nat.gcd u.natAbs v.natAbs ≠ 1 := by
    intro hg1
    exact h (Int.isCoprime_iff_gcd_eq_one.mpr hg1)
  refine ⟨(Nat.gcd u.natAbs v.natAbs).minFac, Nat.minFac_prime hgcd, ?_, ?_⟩
  · exact Int.natCast_dvd.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
  · exact Int.natCast_dvd.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))

private lemma coprime_first_two_of_primitive {a b c x y z : ℤ}
    (hcsf : Squarefree c) (heq : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y → (p : ℤ) ∣ z → False) :
    IsCoprime x y := by
  by_contra hnot
  obtain ⟨p, hp, hpx, hpy⟩ := exists_prime_dvd_of_not_isCoprime hnot
  have hpz : ¬ (p : ℤ) ∣ z := fun hdz ↦ hprim p hp hpx hpy hdz
  have hcz : (p : ℤ) ^ 2 ∣ c * z ^ 2 := by
    have hcz_eq : c * z ^ 2 = -(a * x ^ 2 + b * y ^ 2) := by linear_combination heq
    rw [hcz_eq]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpx 2) a)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) b))
  have hcz_nat : p ^ 2 ∣ c.natAbs * z.natAbs ^ 2 := by
    have h1 := Int.natCast_dvd.mp hcz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop : Nat.Coprime p z.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun hdz ↦ hpz (Int.natCast_dvd.mpr hdz)
  have hc_nat : p ^ 2 ∣ c.natAbs := (hcop.pow 2 2).dvd_of_dvd_mul_right hcz_nat
  have hpp : (p : ℤ) * (p : ℤ) ∣ c := by
    rw [← pow_two]
    exact Int.natCast_dvd.mpr hc_nat
  have hunit : IsUnit (p : ℤ) := hcsf (p : ℤ) hpp
  have hp1 : p = 1 := by
    simpa using Int.isUnit_iff_natAbs_eq.mp hunit
  exact hp.ne_one hp1

/-- When `a, b, c` are squarefree, any nonzero integer solution of `a x² + b y² + c z² = 0` can
be scaled to a nonzero integer solution `(x₀, y₀, z₀)` whose coordinates are pairwise coprime. -/
theorem exists_pairwise_coprime_int_sol {a b c : ℤ}
    (hasf : Squarefree a) (hbsf : Squarefree b) (hcsf : Squarefree c)
    (hsol : ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) :
    ∃ x₀ y₀ z₀ : ℤ, (x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0) ∧
      a * x₀ ^ 2 + b * y₀ ^ 2 + c * z₀ ^ 2 = 0 ∧
      IsCoprime x₀ y₀ ∧ IsCoprime y₀ z₀ ∧ IsCoprime z₀ x₀ := by
  rcases hsol with ⟨x, y, z, hne, heq⟩
  let g : ℕ := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun hg0 ↦ ?_
    have hxy := Nat.gcd_eq_zero_iff.mp hg0
    have hyz := Nat.gcd_eq_zero_iff.mp hxy.2
    rcases hne with hx | hy | hz
    · exact hx (Int.natAbs_eq_zero.mp hxy.1)
    · exact hy (Int.natAbs_eq_zero.mp hyz.1)
    · exact hz (Int.natAbs_eq_zero.mp hyz.2)
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  have hgx : (g : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgy : (g : ℤ) ∣ y :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hgz : (g : ℤ) ∣ z :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  let x₀ : ℤ := x / (g : ℤ)
  let y₀ : ℤ := y / (g : ℤ)
  let z₀ : ℤ := z / (g : ℤ)
  have hx_mul : (g : ℤ) * x₀ = x := Int.mul_ediv_cancel' hgx
  have hy_mul : (g : ℤ) * y₀ = y := Int.mul_ediv_cancel' hgy
  have hz_mul : (g : ℤ) * z₀ = z := Int.mul_ediv_cancel' hgz
  have hne₀ : x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0 := by
    rcases hne with hx | hy | hz
    · exact Or.inl fun h0 ↦ hx (by rw [← hx_mul, h0, mul_zero])
    · exact Or.inr (Or.inl fun h0 ↦ hy (by rw [← hy_mul, h0, mul_zero]))
    · exact Or.inr (Or.inr fun h0 ↦ hz (by rw [← hz_mul, h0, mul_zero]))
  have heq₀ : a * x₀ ^ 2 + b * y₀ ^ 2 + c * z₀ ^ 2 = 0 := by
    have hmul : (g : ℤ) ^ 2 * (a * x₀ ^ 2 + b * y₀ ^ 2 + c * z₀ ^ 2) = 0 := by
      calc (g : ℤ) ^ 2 * (a * x₀ ^ 2 + b * y₀ ^ 2 + c * z₀ ^ 2)
          = a * ((g : ℤ) * x₀) ^ 2 + b * ((g : ℤ) * y₀) ^ 2 + c * ((g : ℤ) * z₀) ^ 2 := by ring
        _ = 0 := by rw [hx_mul, hy_mul, hz_mul, heq]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hg_ne)
  have hgcd₀ : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1 := by
    have hxabs : x.natAbs = g * x₀.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hx_mul.symm
    have hyabs : y.natAbs = g * y₀.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hy_mul.symm
    have hzabs : z.natAbs = g * z₀.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hz_mul.symm
    have hmul_eq : g * 1 = g * Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) := by
      calc g * 1 = g := mul_one g
        _ = Nat.gcd (g * x₀.natAbs) (Nat.gcd (g * y₀.natAbs) (g * z₀.natAbs)) := by
              rw [← hxabs, ← hyabs, ← hzabs]
        _ = g * Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) := by
              rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
    exact (Nat.mul_left_cancel hg_pos hmul_eq).symm
  have hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x₀ → (p : ℤ) ∣ y₀ → (p : ℤ) ∣ z₀ → False := by
    intro p hp hpx hpy hpz
    have hp1 : p ∣ Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hpx)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hpy) (Int.natCast_dvd.mp hpz))
    rw [hgcd₀] at hp1
    exact hp.not_dvd_one hp1
  have heq₁ : b * y₀ ^ 2 + c * z₀ ^ 2 + a * x₀ ^ 2 = 0 := by linear_combination heq₀
  have heq₂ : c * z₀ ^ 2 + a * x₀ ^ 2 + b * y₀ ^ 2 = 0 := by linear_combination heq₀
  refine ⟨x₀, y₀, z₀, hne₀, heq₀, ?_, ?_, ?_⟩
  · exact coprime_first_two_of_primitive hcsf heq₀ hprim
  · exact coprime_first_two_of_primitive hasf heq₁
      fun p hp hpy hpz hpx ↦ hprim p hp hpx hpy hpz
  · exact coprime_first_two_of_primitive hbsf heq₂
      fun p hp hpz hpx hpy ↦ hprim p hp hpx hpy hpz

private lemma quad_residue_third_of_primitive {a b c x y z : ℤ}
    (hbc : IsCoprime b c) (hxy : IsCoprime x y)
    (heq : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) :
    ∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c] := by
  have hxc : IsCoprime x c := by
    by_contra hnot
    obtain ⟨p, hp, hpx, hpc⟩ := exists_prime_dvd_of_not_isCoprime hnot
    have hpby2 : (p : ℤ) ∣ b * y ^ 2 := by
      have hby_eq : b * y ^ 2 = -(a * x ^ 2 + c * z ^ 2) := by linear_combination heq
      rw [hby_eq]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right (dvd_pow hpx (by norm_num)) a)
        (dvd_mul_of_dvd_left hpc (z ^ 2)))
    have hnat : p ∣ b.natAbs * y.natAbs ^ 2 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp hpby2
    rcases hp.dvd_mul.mp hnat with hpb | hpy2
    · obtain ⟨u, v, huv⟩ := hbc
      have hp1 : (p : ℤ) ∣ 1 := by
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpb) u)
          (dvd_mul_of_dvd_right hpc v)
      exact hp.not_dvd_one (Int.natCast_dvd.mp hp1)
    · have hpy : (p : ℤ) ∣ y := Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hpy2)
      obtain ⟨u, v, huv⟩ := hxy
      have hp1 : (p : ℤ) ∣ 1 := by
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right hpx u) (dvd_mul_of_dvd_right hpy v)
      exact hp.not_dvd_one (Int.natCast_dvd.mp hp1)
  obtain ⟨u, v, huv⟩ := hxc
  refine ⟨b * y * u, ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨a * b * v * (1 + u * x) - b * u ^ 2 * z ^ 2, ?_⟩
  linear_combination b * u ^ 2 * heq - a * b * (1 + u * x) * huv

/-- Necessity of condition `(B)`: if `a, b, c` are squarefree and pairwise coprime and
`a x² + b y² + c z² = 0` has a nonzero integer solution, then `-b c`, `-c a`, and `-a b` are
quadratic residues modulo `a`, `b`, and `c`, respectively. -/
theorem quad_residue_of_exists_nonzero_int_sol {a b c : ℤ}
    (hasf : Squarefree a) (hbsf : Squarefree b) (hcsf : Squarefree c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a)
    (hsol : ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) :
    (∃ d : ℤ, -b * c ≡ d ^ 2 [ZMOD a]) ∧
      (∃ e : ℤ, -c * a ≡ e ^ 2 [ZMOD b]) ∧
      (∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c]) := by
  obtain ⟨x, y, z, _, heq, hxy, hyz, hzx⟩ :=
    exists_pairwise_coprime_int_sol hasf hbsf hcsf hsol
  have heq₁ : b * y ^ 2 + c * z ^ 2 + a * x ^ 2 = 0 := by linear_combination heq
  have heq₂ : c * z ^ 2 + a * x ^ 2 + b * y ^ 2 = 0 := by linear_combination heq
  refine ⟨?_, ?_, ?_⟩
  · exact quad_residue_third_of_primitive hca hyz heq₁
  · exact quad_residue_third_of_primitive hab hzx heq₂
  · exact quad_residue_third_of_primitive hbc hxy heq

end Necessity

section Sufficiency

private def sgnZMod (m : ℤ) : ZMod 2 := if m < 0 then 1 else 0
private def epsZMod (m : ℤ) : ZMod 2 := if m % 4 = 3 then 1 else 0
private def omegaZMod (m : ℤ) : ZMod 2 := if m % 8 = 3 ∨ m % 8 = 5 then 1 else 0

private lemma int_eq_sgnZMod_mul_natAbs (m : ℤ) :
    m = (((-1 : ℤˣ) ^ sgnZMod m : ℤˣ) : ℤ) * (m.natAbs : ℤ) := by
  dsimp only [sgnZMod]
  by_cases hm : m < 0
  · simp [hm, Int.ofNat_natAbs_of_nonpos hm.le]
  · simp [hm, Int.natAbs_of_nonneg (not_lt.mp hm)]

private lemma neg_one_pow_eq_uzpow (k : ℕ) :
    (-1 : ℤ) ^ k = (((-1 : ℤˣ) ^ (k : ZMod 2) : ℤˣ) : ℤ) := by
  rw [uzpow_natCast]
  simp

private lemma odd_natAbs_of_odd {m : ℤ} (hm : Odd m) : Odd m.natAbs := by
  rw [Nat.odd_iff]
  have hm2 : m % 2 = 1 := Int.odd_iff.mp hm
  omega

private lemma natCast_sub_one_div_two_eq_eps {n : ℕ} (hn : Odd n) :
    (((n - 1) / 2 : ℕ) : ZMod 2) = epsZMod (n : ℤ) := by
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨k, rfl⟩ := hn; omega
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  dsimp only [epsZMod]
  rcases hn4 with hn4 | hn4
  · obtain ⟨q, hq⟩ : ∃ q, (n - 1) / 2 = 2 * q := ⟨n / 4, by omega⟩
    have hmod : (n : ℤ) % 4 = 1 := by omega
    rw [hq, hmod, Nat.cast_mul, h2, zero_mul]
    decide
  · obtain ⟨q, hq⟩ : ∃ q, (n - 1) / 2 = 2 * q + 1 := ⟨n / 4, by omega⟩
    have hmod : (n : ℤ) % 4 = 3 := by omega
    rw [hq, hmod, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
    decide

private lemma natAbs_sub_one_div_two_eq {m : ℤ} (hm : Odd m) :
    (((m.natAbs - 1) / 2 : ℕ) : ZMod 2) = epsZMod m + sgnZMod m := by
  rw [natCast_sub_one_div_two_eq_eps (odd_natAbs_of_odd hm)]
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by obtain ⟨k, hk⟩ := hm; omega
  dsimp only [epsZMod, sgnZMod]
  by_cases hneg : m < 0
  · have hnat : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hneg.le
    rw [hnat, ite_eq_left hneg]
    rcases hm4 with hm4 | hm4
    · have hneg4 : (-m) % 4 = 3 := by omega
      rw [hm4, hneg4]; decide
    · have hneg4 : (-m) % 4 = 1 := by omega
      rw [hm4, hneg4]; decide
  · have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (not_lt.mp hneg)
    rw [hnat, ite_eq_right hneg, add_zero]

private lemma natCast_sq_sub_one_div_eight_eq_omega {n : ℕ} (hn : Odd n) :
    (((n ^ 2 - 1) / 8 : ℕ) : ZMod 2) = omegaZMod (n : ℤ) := by
  let q : ℕ := n / 8
  let r : ℕ := n % 8
  have hnr : n = 8 * q + r := by omega
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by obtain ⟨k, rfl⟩ := hn; omega
  have hmod8 : (n : ℤ) % 8 = (r : ℤ) := by omega
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  dsimp only [omegaZMod]
  rw [hmod8]
  rcases hr with hr | hr | hr | hr
  · have hsub : n ^ 2 - 1 = 8 * (2 * (4 * q ^ 2 + q)) := by
      rw [hnr, hr]; exact Nat.sub_eq_of_eq_add (by ring)
    have hdiv : (n ^ 2 - 1) / 8 = 2 * (4 * q ^ 2 + q) := by
      rw [hsub, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv, hr, Nat.cast_mul, h2, zero_mul]; decide
  · have hsub : n ^ 2 - 1 = 8 * (2 * (4 * q ^ 2 + 3 * q) + 1) := by
      rw [hnr, hr]; exact Nat.sub_eq_of_eq_add (by ring)
    have hdiv : (n ^ 2 - 1) / 8 = 2 * (4 * q ^ 2 + 3 * q) + 1 := by
      rw [hsub, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv, hr, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]; decide
  · have hsub : n ^ 2 - 1 = 8 * (2 * (4 * q ^ 2 + 5 * q + 1) + 1) := by
      rw [hnr, hr]; exact Nat.sub_eq_of_eq_add (by ring)
    have hdiv : (n ^ 2 - 1) / 8 = 2 * (4 * q ^ 2 + 5 * q + 1) + 1 := by
      rw [hsub, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv, hr, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]; decide
  · have hsub : n ^ 2 - 1 = 8 * (2 * (4 * q ^ 2 + 7 * q + 3)) := by
      rw [hnr, hr]; exact Nat.sub_eq_of_eq_add (by ring)
    have hdiv : (n ^ 2 - 1) / 8 = 2 * (4 * q ^ 2 + 7 * q + 3) := by
      rw [hsub, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv, hr, Nat.cast_mul, h2, zero_mul]; decide

private lemma natAbs_sq_sub_one_div_eight_eq {m : ℤ} (hm : Odd m) :
    (((m.natAbs ^ 2 - 1) / 8 : ℕ) : ZMod 2) = omegaZMod m := by
  rw [natCast_sq_sub_one_div_eight_eq_omega (odd_natAbs_of_odd hm)]
  have hm8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
    obtain ⟨k, hk⟩ := hm; omega
  dsimp only [omegaZMod]
  by_cases hneg : m < 0
  · have hnat : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hneg.le
    have hneg8 : (-m) % 8 = 8 - m % 8 := by omega
    rw [hnat, hneg8]
    rcases hm8 with h | h | h | h <;> · rw [h]; decide
  · have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (not_lt.mp hneg)
    rw [hnat]

private lemma jacobiSym_uzpow_neg_one (s : ZMod 2) {n : ℕ} (hn : Odd n) :
    J(((((-1 : ℤˣ) ^ s : ℤˣ) : ℤ)) | n) =
      (((-1 : ℤˣ) ^ (s * epsZMod (n : ℤ)) : ℤˣ) : ℤ) := by
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases s with rfl | rfl
  · simp
  · rw [uzpow_one, Units.val_neg, Units.val_one, one_mul, jacobiSym_neg_one_eq hn,
      neg_one_pow_eq_uzpow, natCast_sub_one_div_two_eq_eps hn]

private lemma modEq_natAbs_of_modEq {x y z : ℤ} (h : x ≡ y [ZMOD z]) :
    x ≡ y [ZMOD (z.natAbs : ℕ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  exact Int.natAbs_dvd.mpr h

private lemma isCoprime_natAbs_of_isCoprime {x z : ℤ} (h : IsCoprime x z) :
    IsCoprime x (z.natAbs : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs] at h
  exact h

private lemma isCoprime_two_of_odd {a : ℤ} (ha : Odd a) : IsCoprime (2 : ℤ) a := by
  obtain ⟨k, hk⟩ := ha
  exact ⟨-k, 1, by omega⟩

private lemma uzpow_neg_one_eq_one_iff (e : ZMod 2) :
    (((-1 : ℤˣ) ^ e : ℤˣ) : ℤ) = 1 ↔ e = 0 := by
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases e with rfl | rfl <;> decide

private lemma sgn_comb_eq_one_of_not_all_same_sign {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hA : ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0)) :
    sgnZMod a + sgnZMod b + sgnZMod c +
      sgnZMod a * sgnZMod b + sgnZMod b * sgnZMod c + sgnZMod c * sgnZMod a = 1 := by
  dsimp only [sgnZMod]
  rcases ha.lt_or_gt with ha' | ha' <;> rcases hb.lt_or_gt with hb' | hb' <;>
    rcases hc.lt_or_gt with hc' | hc'
  · exact absurd ⟨ha', hb', hc'⟩ hA.2
  · rw [ite_eq_left ha', ite_eq_left hb', ite_eq_right (not_lt.mpr hc'.le)]; decide
  · rw [ite_eq_left ha', ite_eq_right (not_lt.mpr hb'.le), ite_eq_left hc']; decide
  · rw [ite_eq_left ha', ite_eq_right (not_lt.mpr hb'.le), ite_eq_right (not_lt.mpr hc'.le)]
    decide
  · rw [ite_eq_right (not_lt.mpr ha'.le), ite_eq_left hb', ite_eq_left hc']; decide
  · rw [ite_eq_right (not_lt.mpr ha'.le), ite_eq_left hb', ite_eq_right (not_lt.mpr hc'.le)]
    decide
  · rw [ite_eq_right (not_lt.mpr ha'.le), ite_eq_right (not_lt.mpr hb'.le), ite_eq_left hc']
    decide
  · exact absurd ⟨ha', hb', hc'⟩ hA.1

private lemma jacobi_neg_prod_eq {x y : ℤ} {n : ℕ} (hn : Odd n) :
    J(-x * y | n) =
      (((-1 : ℤˣ) ^ ((1 + sgnZMod x + sgnZMod y) * epsZMod (n : ℤ)) : ℤˣ) : ℤ) *
        J((x.natAbs : ℤ) | n) * J((y.natAbs : ℤ) | n) := by
  have hx := int_eq_sgnZMod_mul_natAbs x
  have hy := int_eq_sgnZMod_mul_natAbs y
  have hfac : -x * y =
      (((-1 : ℤˣ) ^ (1 + sgnZMod x + sgnZMod y) : ℤˣ) : ℤ) *
        ((x.natAbs : ℤ) * (y.natAbs : ℤ)) := by
    conv_lhs => rw [hx, hy]
    rw [uzpow_add, uzpow_add, uzpow_one]
    push_cast
    ring
  rw [hfac, jacobiSym_mul_left, jacobiSym_mul_left, jacobiSym_uzpow_neg_one _ hn]
  ring

private lemma jacobi_neg_two_prod_eq {x y : ℤ} {n : ℕ} (hn : Odd n) :
    J(-2 * x * y | n) =
      (((-1 : ℤˣ) ^ ((1 + sgnZMod x + sgnZMod y) * epsZMod (n : ℤ) +
        omegaZMod (n : ℤ)) : ℤˣ) : ℤ) *
        J((x.natAbs : ℤ) | n) * J((y.natAbs : ℤ) | n) := by
  have hx := int_eq_sgnZMod_mul_natAbs x
  have hy := int_eq_sgnZMod_mul_natAbs y
  have hfac : -2 * x * y =
      (((-1 : ℤˣ) ^ (1 + sgnZMod x + sgnZMod y) : ℤˣ) : ℤ) *
        ((2 : ℤ) * ((x.natAbs : ℤ) * (y.natAbs : ℤ))) := by
    conv_lhs => rw [hx, hy]
    rw [uzpow_add, uzpow_add, uzpow_one]
    push_cast
    ring
  rw [hfac, jacobiSym_mul_left, jacobiSym_mul_left, jacobiSym_mul_left,
    jacobiSym_uzpow_neg_one _ hn, jacobiSym_two_eq hn, neg_one_pow_eq_uzpow,
    natCast_sq_sub_one_div_eight_eq_omega hn]
  have hmul : (((-1 : ℤˣ) ^ ((1 + sgnZMod x + sgnZMod y) * epsZMod (n : ℤ)) : ℤˣ) : ℤ) *
      (((-1 : ℤˣ) ^ omegaZMod (n : ℤ) : ℤˣ) : ℤ) =
      (((-1 : ℤˣ) ^ ((1 + sgnZMod x + sgnZMod y) * epsZMod (n : ℤ) +
        omegaZMod (n : ℤ)) : ℤˣ) : ℤ) := by
    rw [← Units.val_mul, ← uzpow_add]
  linear_combination J((x.natAbs : ℤ) | n) * J((y.natAbs : ℤ) | n) * hmul

private lemma zmod2_rec_sum_aux (ea eb ec sa sb sc : ZMod 2)
    (hs : sa + sb + sc + sa * sb + sb * sc + sc * sa = 1) :
    (1 + sb + sc) * (ea + sa) + (1 + sc + sa) * (eb + sb) + (1 + sa + sb) * (ec + sc) +
      (ea + sa) * (eb + sb) + (eb + sb) * (ec + sc) + (ec + sc) * (ea + sa) =
      ea + eb + ec + ea * eb + eb * ec + ec * ea + 1 := by
  have hchar : (2 : ZMod 2) = 0 := by decide
  have hsum : (1 + sb + sc) * (ea + sa) + (1 + sc + sa) * (eb + sb) +
      (1 + sa + sb) * (ec + sc) + (ea + sa) * (eb + sb) + (eb + sb) * (ec + sc) +
      (ec + sc) * (ea + sa) =
      (ea + eb + ec + ea * eb + eb * ec + ec * ea) +
      (sa + sb + sc + sa * sb + sb * sc + sc * sa) +
      2 * (sb * ea + sc * ea + sc * eb + sa * eb + sa * ec + sb * ec +
        sa * sb + sb * sc + sc * sa) := by ring
  rw [hchar, zero_mul, add_zero, hs] at hsum
  exact hsum

private lemma jacobi_natAbs_comm_eq {x y : ℤ} (hx : Odd x) (hy : Odd y) (hcop : IsCoprime x y) :
    J((x.natAbs : ℤ) | y.natAbs) * J((y.natAbs : ℤ) | x.natAbs) =
      (((-1 : ℤˣ) ^ ((epsZMod x + sgnZMod x) * (epsZMod y + sgnZMod y)) : ℤˣ) : ℤ) := by
  rw [jacobiSym_mul_comm_odd (odd_natAbs_of_odd hx) (odd_natAbs_of_odd hy)
      (Int.isCoprime_iff_nat_coprime.mp hcop),
    neg_one_pow_eq_uzpow, Nat.cast_mul, natAbs_sub_one_div_two_eq hx,
    natAbs_sub_one_div_two_eq hy]

private lemma epsZMod_natAbs_eq {x : ℤ} (hx : Odd x) :
    epsZMod (x.natAbs : ℤ) = epsZMod x + sgnZMod x := by
  rw [← natCast_sub_one_div_two_eq_eps (odd_natAbs_of_odd hx), natAbs_sub_one_div_two_eq hx]

private lemma omegaZMod_natAbs_eq {x : ℤ} (hx : Odd x) :
    omegaZMod (x.natAbs : ℤ) = omegaZMod x := by
  rw [← natCast_sq_sub_one_div_eight_eq_omega (odd_natAbs_of_odd hx),
    natAbs_sq_sub_one_div_eight_eq hx]

private lemma jacobi_contradicts_odd_case {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a)
    (hA : ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0))
    (hB : (∃ d : ℤ, -b * c ≡ d ^ 2 [ZMOD a]) ∧
      (∃ e : ℤ, -c * a ≡ e ^ 2 [ZMOD b]) ∧
      (∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c]))
    (ha_odd : Odd a) (hb_odd : Odd b) (hc_odd : Odd c) :
    ¬ ((a % 4 = 1 ∧ b % 4 = 1 ∧ c % 4 = 1) ∨ (a % 4 = 3 ∧ b % 4 = 3 ∧ c % 4 = 3)) := by
  have haA : Odd a.natAbs := odd_natAbs_of_odd ha_odd
  have hbB : Odd b.natAbs := odd_natAbs_of_odd hb_odd
  have hcC : Odd c.natAbs := odd_natAbs_of_odd hc_odd
  have hm1_a : IsCoprime (-1 : ℤ) (a.natAbs : ℤ) := ⟨-1, 0, by ring⟩
  have hm1_b : IsCoprime (-1 : ℤ) (b.natAbs : ℤ) := ⟨-1, 0, by ring⟩
  have hm1_c : IsCoprime (-1 : ℤ) (c.natAbs : ℤ) := ⟨-1, 0, by ring⟩
  have hbc_a : IsCoprime (-b * c) (a.natAbs : ℤ) := by
    rw [show -b * c = (-1 * b) * c by ring]
    exact (hm1_a.mul_left (isCoprime_natAbs_of_isCoprime hab.symm)).mul_left
      (isCoprime_natAbs_of_isCoprime hca)
  have hca_b : IsCoprime (-c * a) (b.natAbs : ℤ) := by
    rw [show -c * a = (-1 * c) * a by ring]
    exact (hm1_b.mul_left (isCoprime_natAbs_of_isCoprime hbc.symm)).mul_left
      (isCoprime_natAbs_of_isCoprime hab)
  have hab_c : IsCoprime (-a * b) (c.natAbs : ℤ) := by
    rw [show -a * b = (-1 * a) * b by ring]
    exact (hm1_c.mul_left (isCoprime_natAbs_of_isCoprime hca.symm)).mul_left
      (isCoprime_natAbs_of_isCoprime hbc)
  obtain ⟨d, hd⟩ := hB.1
  obtain ⟨e, he⟩ := hB.2.1
  obtain ⟨f, hf⟩ := hB.2.2
  have hj1 : J(-b * c | a.natAbs) = 1 :=
    jacobiSym_eq_one_of_modEq_sq hbc_a (modEq_natAbs_of_modEq hd)
  have hj2 : J(-c * a | b.natAbs) = 1 :=
    jacobiSym_eq_one_of_modEq_sq hca_b (modEq_natAbs_of_modEq he)
  have hj3 : J(-a * b | c.natAbs) = 1 :=
    jacobiSym_eq_one_of_modEq_sq hab_c (modEq_natAbs_of_modEq hf)
  have hprod : J(-b * c | a.natAbs) * J(-c * a | b.natAbs) * J(-a * b | c.natAbs) = 1 := by
    rw [hj1, hj2, hj3]; norm_num
  rw [jacobi_neg_prod_eq haA, jacobi_neg_prod_eq hbB, jacobi_neg_prod_eq hcC] at hprod
  have hgroup :
      ((((-1 : ℤˣ) ^ ((1 + sgnZMod b + sgnZMod c) * epsZMod (a.natAbs : ℤ)) : ℤˣ) : ℤ) *
          J((b.natAbs : ℤ) | a.natAbs) * J((c.natAbs : ℤ) | a.natAbs)) *
        ((((-1 : ℤˣ) ^ ((1 + sgnZMod c + sgnZMod a) * epsZMod (b.natAbs : ℤ)) : ℤˣ) : ℤ) *
          J((c.natAbs : ℤ) | b.natAbs) * J((a.natAbs : ℤ) | b.natAbs)) *
        ((((-1 : ℤˣ) ^ ((1 + sgnZMod a + sgnZMod b) * epsZMod (c.natAbs : ℤ)) : ℤˣ) : ℤ) *
          J((a.natAbs : ℤ) | c.natAbs) * J((b.natAbs : ℤ) | c.natAbs)) =
      (((-1 : ℤˣ) ^ ((1 + sgnZMod b + sgnZMod c) * epsZMod (a.natAbs : ℤ)) : ℤˣ) : ℤ) *
        (((-1 : ℤˣ) ^ ((1 + sgnZMod c + sgnZMod a) * epsZMod (b.natAbs : ℤ)) : ℤˣ) : ℤ) *
        (((-1 : ℤˣ) ^ ((1 + sgnZMod a + sgnZMod b) * epsZMod (c.natAbs : ℤ)) : ℤˣ) : ℤ) *
        (J((a.natAbs : ℤ) | b.natAbs) * J((b.natAbs : ℤ) | a.natAbs)) *
        (J((b.natAbs : ℤ) | c.natAbs) * J((c.natAbs : ℤ) | b.natAbs)) *
        (J((c.natAbs : ℤ) | a.natAbs) * J((a.natAbs : ℤ) | c.natAbs)) := by ring
  rw [hgroup, jacobi_natAbs_comm_eq ha_odd hb_odd hab, jacobi_natAbs_comm_eq hb_odd hc_odd hbc,
    jacobi_natAbs_comm_eq hc_odd ha_odd hca, epsZMod_natAbs_eq ha_odd, epsZMod_natAbs_eq hb_odd,
    epsZMod_natAbs_eq hc_odd] at hprod
  simp only [← Units.val_mul, ← uzpow_add, uzpow_neg_one_eq_one_iff] at hprod
  have hsgn := sgn_comb_eq_one_of_not_all_same_sign ha hb hc hA
  have hexp :
      epsZMod a + epsZMod b + epsZMod c +
        epsZMod a * epsZMod b + epsZMod b * epsZMod c + epsZMod c * epsZMod a = 1 := by
    rw [zmod2_rec_sum_aux (epsZMod a) (epsZMod b) (epsZMod c)
      (sgnZMod a) (sgnZMod b) (sgnZMod c) hsgn] at hprod
    exact (add_eq_zero_iff_eq_neg.mp hprod).trans (by decide)
  rintro (⟨ha4, hb4, hc4⟩ | ⟨ha4, hb4, hc4⟩) <;>
    · dsimp only [epsZMod] at hexp
      rw [ha4, hb4, hc4] at hexp
      exact absurd hexp (by decide)

private lemma jacobi_contradicts_even_case {a b c c' : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc' : c' ≠ 0)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a)
    (hA : ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0))
    (hB : (∃ d : ℤ, -b * c ≡ d ^ 2 [ZMOD a]) ∧
      (∃ e : ℤ, -c * a ≡ e ^ 2 [ZMOD b]) ∧
      (∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c]))
    (hc_eq : c = 2 * c') (ha_odd : Odd a) (hb_odd : Odd b) (hc'_odd : Odd c') :
    ¬ IsEvenExceptional a b c' := by
  have haA : Odd a.natAbs := odd_natAbs_of_odd ha_odd
  have hbB : Odd b.natAbs := odd_natAbs_of_odd hb_odd
  have hcC : Odd c'.natAbs := odd_natAbs_of_odd hc'_odd
  have hbc' : IsCoprime b c' := by
    rw [hc_eq] at hbc
    exact hbc.of_mul_right_right
  have hc'a : IsCoprime c' a := by
    rw [hc_eq] at hca
    exact hca.of_mul_left_right
  have hm1_a : IsCoprime (-1 : ℤ) (a.natAbs : ℤ) := ⟨-1, 0, by ring⟩
  have hm1_b : IsCoprime (-1 : ℤ) (b.natAbs : ℤ) := ⟨-1, 0, by ring⟩
  have hm1_c : IsCoprime (-1 : ℤ) (c'.natAbs : ℤ) := ⟨-1, 0, by ring⟩
  have h2_a : IsCoprime (2 : ℤ) (a.natAbs : ℤ) :=
    isCoprime_natAbs_of_isCoprime (isCoprime_two_of_odd ha_odd)
  have h2_b : IsCoprime (2 : ℤ) (b.natAbs : ℤ) :=
    isCoprime_natAbs_of_isCoprime (isCoprime_two_of_odd hb_odd)
  have h2bc'_a : IsCoprime (-2 * b * c') (a.natAbs : ℤ) := by
    rw [show -2 * b * c' = ((-1 * 2) * b) * c' by ring]
    exact ((hm1_a.mul_left h2_a).mul_left (isCoprime_natAbs_of_isCoprime hab.symm)).mul_left
      (isCoprime_natAbs_of_isCoprime hc'a)
  have h2ca_b : IsCoprime (-2 * c' * a) (b.natAbs : ℤ) := by
    rw [show -2 * c' * a = ((-1 * 2) * c') * a by ring]
    exact ((hm1_b.mul_left h2_b).mul_left (isCoprime_natAbs_of_isCoprime hbc'.symm)).mul_left
      (isCoprime_natAbs_of_isCoprime hab)
  have hab_c' : IsCoprime (-a * b) (c'.natAbs : ℤ) := by
    rw [show -a * b = (-1 * a) * b by ring]
    exact (hm1_c.mul_left (isCoprime_natAbs_of_isCoprime hc'a.symm)).mul_left
      (isCoprime_natAbs_of_isCoprime hbc')
  obtain ⟨d, hd⟩ := hB.1
  obtain ⟨e, he⟩ := hB.2.1
  obtain ⟨f, hf⟩ := hB.2.2
  have hd' : -2 * b * c' ≡ d ^ 2 [ZMOD (a.natAbs : ℕ)] := by
    rw [hc_eq, show -b * (2 * c') = -2 * b * c' by ring] at hd
    exact modEq_natAbs_of_modEq hd
  have he' : -2 * c' * a ≡ e ^ 2 [ZMOD (b.natAbs : ℕ)] := by
    rw [hc_eq, show -(2 * c') * a = -2 * c' * a by ring] at he
    exact modEq_natAbs_of_modEq he
  have hf' : -a * b ≡ f ^ 2 [ZMOD (c'.natAbs : ℕ)] := by
    rw [Int.modEq_iff_dvd] at hf ⊢
    exact dvd_trans (Int.natAbs_dvd.mpr ⟨2, by rw [hc_eq]; ring⟩) hf
  have hj1 : J(-2 * b * c' | a.natAbs) = 1 := jacobiSym_eq_one_of_modEq_sq h2bc'_a hd'
  have hj2 : J(-2 * c' * a | b.natAbs) = 1 := jacobiSym_eq_one_of_modEq_sq h2ca_b he'
  have hj3 : J(-a * b | c'.natAbs) = 1 := jacobiSym_eq_one_of_modEq_sq hab_c' hf'
  have hprod : J(-2 * b * c' | a.natAbs) * J(-2 * c' * a | b.natAbs) * J(-a * b | c'.natAbs) = 1 :=
    by rw [hj1, hj2, hj3]; norm_num
  rw [jacobi_neg_two_prod_eq haA, jacobi_neg_two_prod_eq hbB, jacobi_neg_prod_eq hcC] at hprod
  have hgroup :
      ((((-1 : ℤˣ) ^ ((1 + sgnZMod b + sgnZMod c') * epsZMod (a.natAbs : ℤ) +
          omegaZMod (a.natAbs : ℤ)) : ℤˣ) : ℤ) *
          J((b.natAbs : ℤ) | a.natAbs) * J((c'.natAbs : ℤ) | a.natAbs)) *
        ((((-1 : ℤˣ) ^ ((1 + sgnZMod c' + sgnZMod a) * epsZMod (b.natAbs : ℤ) +
          omegaZMod (b.natAbs : ℤ)) : ℤˣ) : ℤ) *
          J((c'.natAbs : ℤ) | b.natAbs) * J((a.natAbs : ℤ) | b.natAbs)) *
        ((((-1 : ℤˣ) ^ ((1 + sgnZMod a + sgnZMod b) * epsZMod (c'.natAbs : ℤ)) : ℤˣ) : ℤ) *
          J((a.natAbs : ℤ) | c'.natAbs) * J((b.natAbs : ℤ) | c'.natAbs)) =
      (((-1 : ℤˣ) ^ ((1 + sgnZMod b + sgnZMod c') * epsZMod (a.natAbs : ℤ) +
        omegaZMod (a.natAbs : ℤ)) : ℤˣ) : ℤ) *
        (((-1 : ℤˣ) ^ ((1 + sgnZMod c' + sgnZMod a) * epsZMod (b.natAbs : ℤ) +
          omegaZMod (b.natAbs : ℤ)) : ℤˣ) : ℤ) *
        (((-1 : ℤˣ) ^ ((1 + sgnZMod a + sgnZMod b) * epsZMod (c'.natAbs : ℤ)) : ℤˣ) : ℤ) *
        (J((a.natAbs : ℤ) | b.natAbs) * J((b.natAbs : ℤ) | a.natAbs)) *
        (J((b.natAbs : ℤ) | c'.natAbs) * J((c'.natAbs : ℤ) | b.natAbs)) *
        (J((c'.natAbs : ℤ) | a.natAbs) * J((a.natAbs : ℤ) | c'.natAbs)) := by ring
  rw [hgroup, jacobi_natAbs_comm_eq ha_odd hb_odd hab, jacobi_natAbs_comm_eq hb_odd hc'_odd hbc',
    jacobi_natAbs_comm_eq hc'_odd ha_odd hc'a, epsZMod_natAbs_eq ha_odd, epsZMod_natAbs_eq hb_odd,
    epsZMod_natAbs_eq hc'_odd, omegaZMod_natAbs_eq ha_odd, omegaZMod_natAbs_eq hb_odd] at hprod
  simp only [← Units.val_mul, ← uzpow_add, uzpow_neg_one_eq_one_iff] at hprod
  have hAc' : ¬ (0 < a ∧ 0 < b ∧ 0 < c') ∧ ¬ (a < 0 ∧ b < 0 ∧ c' < 0) := by
    constructor
    · rintro ⟨ha0, hb0, hc'0⟩
      exact hA.1 ⟨ha0, hb0, by omega⟩
    · rintro ⟨ha0, hb0, hc'0⟩
      exact hA.2 ⟨ha0, hb0, by omega⟩
  have hsgn := sgn_comb_eq_one_of_not_all_same_sign ha hb hc' hAc'
  have hexp :
      epsZMod a + epsZMod b + epsZMod c' +
        epsZMod a * epsZMod b + epsZMod b * epsZMod c' + epsZMod c' * epsZMod a +
        omegaZMod a + omegaZMod b = 1 := by
    have hrearr :
        ((1 + sgnZMod b + sgnZMod c') * (epsZMod a + sgnZMod a) + omegaZMod a) +
          ((1 + sgnZMod c' + sgnZMod a) * (epsZMod b + sgnZMod b) + omegaZMod b) +
          (1 + sgnZMod a + sgnZMod b) * (epsZMod c' + sgnZMod c') +
          (epsZMod a + sgnZMod a) * (epsZMod b + sgnZMod b) +
          (epsZMod b + sgnZMod b) * (epsZMod c' + sgnZMod c') +
          (epsZMod c' + sgnZMod c') * (epsZMod a + sgnZMod a) =
        ((1 + sgnZMod b + sgnZMod c') * (epsZMod a + sgnZMod a) +
          (1 + sgnZMod c' + sgnZMod a) * (epsZMod b + sgnZMod b) +
          (1 + sgnZMod a + sgnZMod b) * (epsZMod c' + sgnZMod c') +
          (epsZMod a + sgnZMod a) * (epsZMod b + sgnZMod b) +
          (epsZMod b + sgnZMod b) * (epsZMod c' + sgnZMod c') +
          (epsZMod c' + sgnZMod c') * (epsZMod a + sgnZMod a)) +
          (omegaZMod a + omegaZMod b) := by ring
    rw [hrearr, zmod2_rec_sum_aux (epsZMod a) (epsZMod b) (epsZMod c')
      (sgnZMod a) (sgnZMod b) (sgnZMod c') hsgn] at hprod
    have hprod' :
        (epsZMod a + epsZMod b + epsZMod c' + epsZMod a * epsZMod b + epsZMod b * epsZMod c' +
          epsZMod c' * epsZMod a + omegaZMod a + omegaZMod b) + 1 = 0 := by
      linear_combination hprod
    exact (add_eq_zero_iff_eq_neg.mp hprod').trans (by decide)
  intro hexc
  rw [isEvenExceptional_iff] at hexc
  have ha4 : a % 4 = (a % 8) % 4 := by omega
  have hb4 : b % 4 = (b % 8) % 4 := by omega
  dsimp only [epsZMod, omegaZMod] at hexp
  rw [ha4, hb4] at hexp
  rcases hexc with ⟨hc'4, hab8⟩ | ⟨hc'4, hab8⟩ <;>
    · rcases hab8 with ⟨ha8, hb8⟩ | ⟨ha8, hb8⟩ | ⟨ha8, hb8⟩ | ⟨ha8, hb8⟩ |
          ⟨ha8, hb8⟩ | ⟨ha8, hb8⟩ | ⟨ha8, hb8⟩ | ⟨ha8, hb8⟩ <;>
        · rw [hc'4, ha8, hb8] at hexp
          exact absurd hexp (by decide)

private lemma not_two_dvd_of_coprime_even {x c : ℤ} (hxc : IsCoprime x c)
    (h2c : (2 : ℤ) ∣ c) : ¬ (2 : ℤ) ∣ x := by
  intro h2x
  obtain ⟨u, v, huv⟩ := hxc
  have h21 : (2 : ℤ) ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right h2x u) (dvd_mul_of_dvd_right h2c v)
  omega

private lemma legendre_sufficiency_of_even_third {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hasf : Squarefree a) (hbsf : Squarefree b) (hcsf : Squarefree c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a)
    (hA : ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0))
    (hB : (∃ d : ℤ, -b * c ≡ d ^ 2 [ZMOD a]) ∧
      (∃ e : ℤ, -c * a ≡ e ^ 2 [ZMOD b]) ∧
      (∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c]))
    (hc_even : Even c) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
  obtain ⟨c', hc_eq⟩ : ∃ c', c = 2 * c' := by
    obtain ⟨k, hk⟩ := hc_even
    exact ⟨k, by omega⟩
  have hc'0 : c' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc_eq
    exact hc hc_eq
  have h2c : (2 : ℤ) ∣ c := ⟨c', hc_eq⟩
  have ha_odd : Odd a := Int.odd_iff.mpr (by
    have := not_two_dvd_of_coprime_even hca.symm h2c; omega)
  have hb_odd : Odd b := Int.odd_iff.mpr (by
    have := not_two_dvd_of_coprime_even hbc h2c; omega)
  have hc'_odd : Odd c' := Int.odd_iff.mpr (by
    by_contra hnot
    have h2c' : (2 : ℤ) ∣ c' := by omega
    obtain ⟨k, hk⟩ := h2c'
    have hu : IsUnit (2 : ℤ) := hcsf 2 ⟨k, by rw [hc_eq, hk]; ring⟩
    rcases Int.isUnit_iff.mp hu with h | h <;> omega)
  have hnot_exc : ¬ IsEvenExceptional a b c' :=
    jacobi_contradicts_even_case ha hb hc'0 hab hbc hca hA hB hc_eq ha_odd hb_odd hc'_odd
  rw [exists_nonzero_int_sol_iff_rat]
  exact (lemma_even ha hb hc hasf hbsf hcsf hab hbc hca hA hB hc_eq).mpr hnot_exc

end Sufficiency

section MainTheorem

/-- **Legendre's theorem**: let `a, b, c` be nonzero, squarefree, pairwise coprime integers.
Then the Diophantine equation `a x² + b y² + c z² = 0` has a nonzero integer solution if and only
if:
`(A)` not all of `a, b, c` have the same sign, and
`(B)` `-b c`, `-c a`, and `-a b` are quadratic residues modulo `a`, `b`, and `c`, respectively. -/
theorem legendre_theorem {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hasf : Squarefree a) (hbsf : Squarefree b) (hcsf : Squarefree c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a) :
    (∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) ↔
      (¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0)) ∧
        ((∃ d : ℤ, -b * c ≡ d ^ 2 [ZMOD a]) ∧
         (∃ e : ℤ, -c * a ≡ e ^ 2 [ZMOD b]) ∧
         (∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c])) := by
  constructor
  · intro hsol
    exact ⟨not_all_same_sign_of_exists_nonzero_int_sol hsol,
      quad_residue_of_exists_nonzero_int_sol hasf hbsf hcsf hab hbc hca hsol⟩
  · rintro ⟨hA, hB⟩
    rcases Int.even_or_odd a with ha_even | ha_odd
    · have hA_cyc : ¬ (0 < b ∧ 0 < c ∧ 0 < a) ∧ ¬ (b < 0 ∧ c < 0 ∧ a < 0) :=
        ⟨fun ⟨h1, h2, h3⟩ ↦ hA.1 ⟨h3, h1, h2⟩, fun ⟨h1, h2, h3⟩ ↦ hA.2 ⟨h3, h1, h2⟩⟩
      have hB_cyc : (∃ d : ℤ, -c * a ≡ d ^ 2 [ZMOD b]) ∧
          (∃ e : ℤ, -a * b ≡ e ^ 2 [ZMOD c]) ∧
          (∃ f : ℤ, -b * c ≡ f ^ 2 [ZMOD a]) :=
        ⟨hB.2.1, hB.2.2, hB.1⟩
      obtain ⟨y, z, x, hne, heq⟩ :=
        legendre_sufficiency_of_even_third hb hc ha hbsf hcsf hasf hbc hca hab hA_cyc hB_cyc ha_even
      exact ⟨x, y, z, by tauto, by linear_combination heq⟩
    · rcases Int.even_or_odd b with hb_even | hb_odd
      · have hA_cyc : ¬ (0 < c ∧ 0 < a ∧ 0 < b) ∧ ¬ (c < 0 ∧ a < 0 ∧ b < 0) :=
          ⟨fun ⟨h1, h2, h3⟩ ↦ hA.1 ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ ↦ hA.2 ⟨h2, h3, h1⟩⟩
        have hB_cyc : (∃ d : ℤ, -a * b ≡ d ^ 2 [ZMOD c]) ∧
            (∃ e : ℤ, -b * c ≡ e ^ 2 [ZMOD a]) ∧
            (∃ f : ℤ, -c * a ≡ f ^ 2 [ZMOD b]) :=
          ⟨hB.2.2, hB.1, hB.2.1⟩
        obtain ⟨z, x, y, hne, heq⟩ :=
          legendre_sufficiency_of_even_third hc ha hb hcsf hasf hbsf hca hab hbc hA_cyc hB_cyc
            hb_even
        exact ⟨x, y, z, by tauto, by linear_combination heq⟩
      · rcases Int.even_or_odd c with hc_even | hc_odd
        · exact legendre_sufficiency_of_even_third ha hb hc hasf hbsf hcsf hab hbc hca hA hB
            hc_even
        · have hnot : ¬ ((a % 4 = 1 ∧ b % 4 = 1 ∧ c % 4 = 1) ∨
              (a % 4 = 3 ∧ b % 4 = 3 ∧ c % 4 = 3)) :=
            jacobi_contradicts_odd_case ha hb hc hab hbc hca hA hB ha_odd hb_odd hc_odd
          rw [exists_nonzero_int_sol_iff_rat]
          exact (lemma_odd ha hb hc hasf hbsf hcsf hab hbc hca hA hB ha_odd hb_odd hc_odd).mpr hnot

/-- Rational form of **Legendre's theorem**: under the same assumptions as `legendre_theorem`,
`a x² + b y² + c z² = 0` has a nonzero solution in `ℚ³` if and only if conditions `(A)` and `(B)`
hold. -/
theorem legendre_theorem_rat {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hasf : Squarefree a) (hbsf : Squarefree b) (hcsf : Squarefree c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hca : IsCoprime c a) :
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 + (c : ℚ) * z ^ 2 = 0) ↔
      (¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0)) ∧
        ((∃ d : ℤ, -b * c ≡ d ^ 2 [ZMOD a]) ∧
         (∃ e : ℤ, -c * a ≡ e ^ 2 [ZMOD b]) ∧
         (∃ f : ℤ, -a * b ≡ f ^ 2 [ZMOD c])) := by
  rw [← exists_nonzero_int_sol_iff_rat]
  exact legendre_theorem ha hb hc hasf hbsf hcsf hab hbc hca

end MainTheorem

section Witnesses

private lemma squarefree_of_nat_prime {p : ℕ} (hp : p.Prime) : Squarefree (p : ℤ) := by
  intro d hd
  have hd_nat : d.natAbs * d.natAbs ∣ p := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
  have hd1 : d.natAbs = 1 := by
    have h0 : d.natAbs ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hd_nat; exact hp.ne_zero (zero_dvd_iff.mp hd_nat)
    have hlt : d.natAbs < p := by
      have hle : d.natAbs * d.natAbs ≤ p := Nat.le_of_dvd hp.pos hd_nat
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    rcases (Nat.dvd_prime hp).mp (dvd_trans (Nat.dvd_mul_left _ _) hd_nat) with h1 | hpeq
    · exact h1
    · omega
  exact Int.isUnit_iff_natAbs_eq.mpr hd1

private lemma squarefree_neg_of_nat_prime {p : ℕ} (hp : p.Prime) : Squarefree (-(p : ℤ)) :=
  fun d hd ↦ squarefree_of_nat_prime hp d (dvd_neg.mp hd)

/-- Non-vacuity witness for the all-odd case of `legendre_theorem`: `(a, b, c) = (5, 7, -3)`
satisfies every standing hypothesis plus `(A)` and `(B)`, with solution `(2, 1, 3)`. -/
private theorem witness_odd_solvable :
    (5 : ℤ) ≠ 0 ∧ (7 : ℤ) ≠ 0 ∧ (-3 : ℤ) ≠ 0 ∧
      Squarefree (5 : ℤ) ∧ Squarefree (7 : ℤ) ∧ Squarefree (-3 : ℤ) ∧
      IsCoprime (5 : ℤ) 7 ∧ IsCoprime (7 : ℤ) (-3) ∧ IsCoprime (-3 : ℤ) 5 ∧
      (¬ (0 < (5 : ℤ) ∧ 0 < (7 : ℤ) ∧ 0 < (-3 : ℤ)) ∧
        ¬ ((5 : ℤ) < 0 ∧ (7 : ℤ) < 0 ∧ (-3 : ℤ) < 0)) ∧
      ((∃ d : ℤ, -(7 : ℤ) * (-3) ≡ d ^ 2 [ZMOD 5]) ∧
       (∃ e : ℤ, -(-3 : ℤ) * 5 ≡ e ^ 2 [ZMOD 7]) ∧
       (∃ f : ℤ, -(5 : ℤ) * 7 ≡ f ^ 2 [ZMOD -3])) ∧
      ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (5 : ℤ) * x ^ 2 + 7 * y ^ 2 + (-3) * z ^ 2 = 0 := by
  refine ⟨by decide, by decide, by decide,
    squarefree_of_nat_prime (by decide), squarefree_of_nat_prime (by decide),
    squarefree_neg_of_nat_prime (by decide),
    ⟨3, -2, by ring⟩, ⟨1, 2, by ring⟩, ⟨-2, -1, by ring⟩,
    ⟨by omega, by omega⟩,
    ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨2, 1, 3, Or.inl (by decide), by decide⟩⟩

/-- Non-vacuity witness for the even case of `legendre_theorem`: `(a, b, c) = (2, 3, -5)`
satisfies every standing hypothesis plus `(A)` and `(B)`, with solution `(1, 1, 1)`. -/
private theorem witness_even_solvable :
    (2 : ℤ) ≠ 0 ∧ (3 : ℤ) ≠ 0 ∧ (-5 : ℤ) ≠ 0 ∧
      Squarefree (2 : ℤ) ∧ Squarefree (3 : ℤ) ∧ Squarefree (-5 : ℤ) ∧
      IsCoprime (2 : ℤ) 3 ∧ IsCoprime (3 : ℤ) (-5) ∧ IsCoprime (-5 : ℤ) 2 ∧
      (¬ (0 < (2 : ℤ) ∧ 0 < (3 : ℤ) ∧ 0 < (-5 : ℤ)) ∧
        ¬ ((2 : ℤ) < 0 ∧ (3 : ℤ) < 0 ∧ (-5 : ℤ) < 0)) ∧
      ((∃ d : ℤ, -(3 : ℤ) * (-5) ≡ d ^ 2 [ZMOD 2]) ∧
       (∃ e : ℤ, -(-5 : ℤ) * 2 ≡ e ^ 2 [ZMOD 3]) ∧
       (∃ f : ℤ, -(2 : ℤ) * 3 ≡ f ^ 2 [ZMOD -5])) ∧
      ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (2 : ℤ) * x ^ 2 + 3 * y ^ 2 + (-5) * z ^ 2 = 0 := by
  refine ⟨by decide, by decide, by decide,
    squarefree_of_nat_prime (by decide), squarefree_of_nat_prime (by decide),
    squarefree_neg_of_nat_prime (by decide),
    ⟨-1, 1, by ring⟩, ⟨-3, -2, by ring⟩, ⟨1, 3, by ring⟩,
    ⟨by omega, by omega⟩,
    ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩,
    ⟨1, 1, 1, Or.inl (by decide), by decide⟩⟩

/-- Sharpness witness for condition `(A)`: `(3, 11, 19)` satisfies all standing hypotheses and
condition `(B)`, yet `3 x² + 11 y² + 19 z² = 0` has no nonzero integer solution because `(A)` fails.
-/
private theorem witness_sharpness_condA :
    (3 : ℤ) ≠ 0 ∧ (11 : ℤ) ≠ 0 ∧ (19 : ℤ) ≠ 0 ∧
      Squarefree (3 : ℤ) ∧ Squarefree (11 : ℤ) ∧ Squarefree (19 : ℤ) ∧
      IsCoprime (3 : ℤ) 11 ∧ IsCoprime (11 : ℤ) 19 ∧ IsCoprime (19 : ℤ) 3 ∧
      ((∃ d : ℤ, -(11 : ℤ) * 19 ≡ d ^ 2 [ZMOD 3]) ∧
       (∃ e : ℤ, -(19 : ℤ) * 3 ≡ e ^ 2 [ZMOD 11]) ∧
       (∃ f : ℤ, -(3 : ℤ) * 11 ≡ f ^ 2 [ZMOD 19])) ∧
      ¬ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (3 : ℤ) * x ^ 2 + 11 * y ^ 2 + 19 * z ^ 2 = 0 := by
  refine ⟨by decide, by decide, by decide,
    squarefree_of_nat_prime (by decide), squarefree_of_nat_prime (by decide),
    squarefree_of_nat_prime (by decide),
    ⟨4, -1, by ring⟩, ⟨7, -4, by ring⟩, ⟨1, -6, by ring⟩,
    ⟨⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩⟩, ?_⟩
  intro hsol
  have hA := not_all_same_sign_of_exists_nonzero_int_sol hsol
  exact hA.1 ⟨by decide, by decide, by decide⟩

/-- Sharpness witness for condition `(B)` in the all-odd case: `(5, 13, -3)` satisfies all
standing hypotheses and `(A)`, falls into the `≡ 1 (mod 4)` exceptional class of `lemma_odd`,
and has no nonzero integer solution. -/
private theorem witness_sharpness_condB_odd :
    (5 : ℤ) ≠ 0 ∧ (13 : ℤ) ≠ 0 ∧ (-3 : ℤ) ≠ 0 ∧
      Squarefree (5 : ℤ) ∧ Squarefree (13 : ℤ) ∧ Squarefree (-3 : ℤ) ∧
      IsCoprime (5 : ℤ) 13 ∧ IsCoprime (13 : ℤ) (-3) ∧ IsCoprime (-3 : ℤ) 5 ∧
      (¬ (0 < (5 : ℤ) ∧ 0 < (13 : ℤ) ∧ 0 < (-3 : ℤ)) ∧
        ¬ ((5 : ℤ) < 0 ∧ (13 : ℤ) < 0 ∧ (-3 : ℤ) < 0)) ∧
      ((5 : ℤ) % 4 = 1 ∧ (13 : ℤ) % 4 = 1 ∧ (-3 : ℤ) % 4 = 1) ∧
      ¬ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (5 : ℤ) * x ^ 2 + 13 * y ^ 2 + (-3) * z ^ 2 = 0 := by
  have hasf : Squarefree (5 : ℤ) := squarefree_of_nat_prime (by decide)
  have hbsf : Squarefree (13 : ℤ) := squarefree_of_nat_prime (by decide)
  have hcsf : Squarefree (-3 : ℤ) := squarefree_neg_of_nat_prime (by decide)
  have hab : IsCoprime (5 : ℤ) 13 := ⟨-5, 2, by ring⟩
  have hbc : IsCoprime (13 : ℤ) (-3) := ⟨1, 4, by ring⟩
  have hca : IsCoprime (-3 : ℤ) 5 := ⟨-2, -1, by ring⟩
  refine ⟨by decide, by decide, by decide, hasf, hbsf, hcsf, hab, hbc, hca,
    ⟨by omega, by omega⟩, ⟨by decide, by decide, by decide⟩, ?_⟩
  intro hsol
  have hB := quad_residue_of_exists_nonzero_int_sol hasf hbsf hcsf hab hbc hca hsol
  rw [exists_nonzero_int_sol_iff_rat] at hsol
  have hnot := (lemma_odd (by decide) (by decide) (by decide) hasf hbsf hcsf hab hbc hca
    ⟨by omega, by omega⟩ hB ⟨2, by ring⟩ ⟨6, by ring⟩ ⟨-2, by ring⟩).mp hsol
  exact hnot (Or.inl ⟨by decide, by decide, by decide⟩)

/-- Sharpness witness for condition `(B)` in the even case: `(5, 7, -6)` satisfies all standing
hypotheses and `(A)`, satisfies `IsEvenExceptional 5 7 (-3)`, and has no nonzero integer solution.
-/
private theorem witness_sharpness_condB_even :
    (5 : ℤ) ≠ 0 ∧ (7 : ℤ) ≠ 0 ∧ (-6 : ℤ) ≠ 0 ∧
      Squarefree (5 : ℤ) ∧ Squarefree (7 : ℤ) ∧ Squarefree (-6 : ℤ) ∧
      IsCoprime (5 : ℤ) 7 ∧ IsCoprime (7 : ℤ) (-6) ∧ IsCoprime (-6 : ℤ) 5 ∧
      (¬ (0 < (5 : ℤ) ∧ 0 < (7 : ℤ) ∧ 0 < (-6 : ℤ)) ∧
        ¬ ((5 : ℤ) < 0 ∧ (7 : ℤ) < 0 ∧ (-6 : ℤ) < 0)) ∧
      IsEvenExceptional 5 7 (-3) ∧
      ¬ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (5 : ℤ) * x ^ 2 + 7 * y ^ 2 + (-6) * z ^ 2 = 0 := by
  have hasf : Squarefree (5 : ℤ) := squarefree_of_nat_prime (by decide)
  have hbsf : Squarefree (7 : ℤ) := squarefree_of_nat_prime (by decide)
  have hcsf : Squarefree (-6 : ℤ) := by
    intro d hd
    have hd_nat : d.natAbs * d.natAbs ∣ 6 := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
    have hle : d.natAbs * d.natAbs ≤ 6 := Nat.le_of_dvd (by decide) hd_nat
    have hd1 : d.natAbs = 1 := by
      have h0 : d.natAbs ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hd_nat; exact absurd hd_nat (by decide)
      have h2 : d.natAbs ≠ 2 := fun h2 ↦ by
        rw [h2] at hd_nat; exact absurd hd_nat (by decide)
      have hlt : d.natAbs < 3 := by nlinarith
      omega
    exact Int.isUnit_iff_natAbs_eq.mpr hd1
  have hab : IsCoprime (5 : ℤ) 7 := ⟨3, -2, by ring⟩
  have hbc : IsCoprime (7 : ℤ) (-6) := ⟨1, 1, by ring⟩
  have hca : IsCoprime (-6 : ℤ) 5 := ⟨-1, -1, by ring⟩
  have hexc : IsEvenExceptional 5 7 (-3) := by
    rw [isEvenExceptional_iff]
    exact Or.inl
      ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))))⟩
  refine ⟨by decide, by decide, by decide, hasf, hbsf, hcsf, hab, hbc, hca,
    ⟨by omega, by omega⟩, hexc, ?_⟩
  intro hsol
  have hB := quad_residue_of_exists_nonzero_int_sol hasf hbsf hcsf hab hbc hca hsol
  rw [exists_nonzero_int_sol_iff_rat] at hsol
  have hnot := (lemma_even (by decide) (by decide) (by decide) hasf hbsf hcsf hab hbc hca
    ⟨by omega, by omega⟩ hB (c' := -3) (by ring)).mp hsol
  exact hnot hexc

end Witnesses

section Examples

/-- **Example 4.1** (`\label{E4}` in Section 4 of `arXiv:1912.11750v5`): the rational conic
`3 X² - 12 X Y + 17 Y² + 18 X - 56 Y + 45 = 0` admits a rational point `(X, Y) ∈ ℚ²`.
Proved by completing squares (`3 (X - 2 Y + 3)² + 5 (Y - 2)² - 2 = 0`) and applying
`legendre_theorem_rat` to `3 x² + 5 y² - 2 z² = 0`. -/
theorem example_4_1_rat_conic :
    ∃ X Y : ℚ, 3 * X ^ 2 - 12 * X * Y + 17 * Y ^ 2 + 18 * X - 56 * Y + 45 = 0 := by
  have hasf : Squarefree (3 : ℤ) := squarefree_of_nat_prime (by decide)
  have hbsf : Squarefree (5 : ℤ) := squarefree_of_nat_prime (by decide)
  have hcsf : Squarefree (-2 : ℤ) := squarefree_neg_of_nat_prime (by decide)
  have hab : IsCoprime (3 : ℤ) 5 := ⟨2, -1, by ring⟩
  have hbc : IsCoprime (5 : ℤ) (-2) := ⟨1, 2, by ring⟩
  have hca : IsCoprime (-2 : ℤ) 3 := ⟨1, 1, by ring⟩
  have hsol : ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      ((3 : ℤ) : ℚ) * x ^ 2 + ((5 : ℤ) : ℚ) * y ^ 2 + ((-2 : ℤ) : ℚ) * z ^ 2 = 0 := by
    rw [legendre_theorem_rat (by decide) (by decide) (by decide) hasf hbsf hcsf hab hbc hca]
    refine ⟨⟨by omega, by omega⟩, ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩⟩
  obtain ⟨x, y, z, hne, heq⟩ := hsol
  have hz : z ≠ 0 := by
    intro hz0
    subst hz0
    have hx2 : 0 ≤ (3 : ℚ) * x ^ 2 := by positivity
    have hy2 : 0 ≤ (5 : ℚ) * y ^ 2 := by positivity
    have heq' : (3 : ℚ) * x ^ 2 + 5 * y ^ 2 = 0 := by norm_num at heq; linarith
    have hx0 : x = 0 := by
      by_contra hx
      have : 0 < (3 : ℚ) * x ^ 2 := by positivity
      linarith
    have hy0 : y = 0 := by
      by_contra hy
      have : 0 < (5 : ℚ) * y ^ 2 := by positivity
      linarith
    rcases hne with h | h | h
    · exact h hx0
    · exact h hy0
    · exact h rfl
  let Y : ℚ := y / z + 2
  let X : ℚ := x / z + 2 * Y - 3
  refine ⟨X, Y, ?_⟩
  have hdiag : (3 : ℚ) * (x / z) ^ 2 + 5 * (y / z) ^ 2 - 2 = 0 := by
    norm_num at heq
    field_simp [hz]
    linear_combination heq
  have hsq : 3 * X ^ 2 - 12 * X * Y + 17 * Y ^ 2 + 18 * X - 56 * Y + 45 =
      3 * (x / z) ^ 2 + 5 * (y / z) ^ 2 - 2 := by
    dsimp only [X, Y]
    ring
  rw [hsq, hdiag]

/-- **Example 4.2** (`\label{E5}` in Section 4 of `arXiv:1912.11750v5`): the rational conic
`3 X² + 6 X Y - 2 Y² - 18 X - 48 Y - 17 = 0` has no rational point `(X, Y) ∈ ℚ²`.
Proved by completing squares (`3 (X + Y - 3)² - 5 (Y + 3)² + 1 = 0`) and applying
`legendre_theorem_rat` to `3 x² - 5 y² + z² = 0`, where `-3` is not a square modulo `5`. -/
theorem example_4_2_rat_conic :
    ¬ ∃ X Y : ℚ, 3 * X ^ 2 + 6 * X * Y - 2 * Y ^ 2 - 18 * X - 48 * Y - 17 = 0 := by
  rintro ⟨X, Y, hXY⟩
  have hasf : Squarefree (3 : ℤ) := squarefree_of_nat_prime (by decide)
  have hbsf : Squarefree (-5 : ℤ) := squarefree_neg_of_nat_prime (by decide)
  have hcsf : Squarefree (1 : ℤ) := by simp
  have hab : IsCoprime (3 : ℤ) (-5) := ⟨2, 1, by ring⟩
  have hbc : IsCoprime (-5 : ℤ) 1 := ⟨0, 1, by ring⟩
  have hca : IsCoprime (1 : ℤ) 3 := ⟨1, 0, by ring⟩
  have hsol : ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      ((3 : ℤ) : ℚ) * x ^ 2 + ((-5 : ℤ) : ℚ) * y ^ 2 + ((1 : ℤ) : ℚ) * z ^ 2 = 0 := by
    refine ⟨X + Y - 3, Y + 3, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
    norm_num
    linear_combination hXY
  have hcond := (legendre_theorem_rat (by decide) (by decide) (by decide)
    hasf hbsf hcsf hab hbc hca).mp hsol
  obtain ⟨e, he⟩ := hcond.2.2.1
  have hmod5 : (-3 : ZMod 5) = (e : ZMod 5) ^ 2 := by
    have hdvd : ((5 : ℕ) : ℤ) ∣ e ^ 2 - (-1 * 3) :=
      dvd_trans ⟨-1, by norm_num⟩ (Int.modEq_iff_dvd.mp he)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 - (-1 * 3)) 5).mpr hdvd
    push_cast at hz
    linear_combination -hz
  have hnot : ¬ ∃ r : ZMod 5, (-3 : ZMod 5) = r ^ 2 := by decide
  exact hnot ⟨(e : ZMod 5), hmod5⟩

end Examples

end Papers.arxiv_1912_11750
