module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinfa Cheng, "On the Definitions of
   Fractional Sum and Difference on Non-uniform Lattices", arXiv:1910.05130 (v1),
   https://arxiv.org/abs/1910.05130. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_1910_05130.Lattices
public import Papers.arxiv_1910_05130.ModQGamma

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Powers on Non-uniform Lattices

Foundational generalized-power calculus for Jinfa Cheng,
*On the Definitions of Fractional Sum and Difference on Non-uniform Lattices*
(`arXiv:1910.05130`, Section 2).

## Main declarations

* `latticeAsym`, `latticeScale`, `latticeGamma`, `latticePochhammer`, `latticeFactorial`,
  `latticeNonPole`: Unified asymmetry exponent, scaling prefactor, Gamma function, Pochhammer
  symbol, factorial, and non-pole predicate across quadratic and `q`-quadratic lattices.
* `latticeDiff_factor`, `bwdDiff_shift_eq_latticeScale_mul`, `fwdDiff_shift_eq_latticeScale_mul`,
  `centDiff_eval_eq_latticeScale_mul`: Exact factorization of shifted lattice differences into
  `latticeScale` and symmetric lattice numbers.
* `linGenPower`, `qExpGenPower`, `genPower`: Generalized powers on uniform, quadratic, and
  `q`-quadratic lattices (`\ref{power}`), with specializations to all canonical lattice cases and
  exact Gamma-ratio equivalence `genPower_eq_gammaRatio`.
* `genPower_mul_left`, `genPower_mul_right`, `genPower_shift_mul_left`,
  `genPower_shift_mul_right`, `deltaDiff_genPower`, `nablaDiff_genPower`,
  `nablaDiff_inv_genPower`, `deltaDiff_inv_genPower` (and `ℕ`-exponent forms): All four
  algebraic and difference identities of Proposition `\ref{properties}`.

## Source correspondence

* `main.tex` (`arXiv:1910.05130v1`):
  - Section 1 (`\label{muq}`): `latticeNum_qQuadratic`.
  - Section 2 Definition (`\label{power}`): `linGenPower`, `qExpGenPower`, `genPower`,
    `genPower_standardQuadratic`, `genPower_standardQQuadratic_eq_qGamma`,
    `genPower_quadratic_eq`, `genPower_qQuadratic_eq_qGamma`.
  - Section 2 Proposition (`\label{properties}`): `genPower_natCast_mul_left`,
    `genPower_natCast_mul_right`, `genPower_mul_left`, `genPower_mul_right`,
    `genPower_shift_mul_left`, `genPower_shift_mul_right`, `deltaDiff_genPower`,
    `nablaDiff_genPower`, `nablaDiff_inv_genPower`, `deltaDiff_inv_genPower`.

## Formalization notes

* Definition 10 (`\label{power}`, Eq. (24), L528–532): for `x(s) = c₁ q^s + c₂ q⁻ˢ + c₃`,
  `main.tex` uses `[c₁ (1 - q)²]^α` and `c = log(c₂/c₁)/log q`, swapping `c₁` and `c₂` when
  `c₁ ≠ c₂` (also writing `(q - 1)^{2α}` for `0 < q < 1` in Eq. (22), L504/L508). Here `genPower`
  uses `[c₂ (1 - q)²]^α` and `c' = log(c₁/c₂)/log q = -c` so Proposition 11 (`\ref{properties}`)
  holds universally for arbitrary `c₁, c₂ ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_1910_05130

open Filter Finset

/-! ## Unified lattice constants, Gamma function, Pochhammer symbol, and factorizations -/

section LatticeBridge

/-- Lattice asymmetry parameter `c'`: equals `c₂ / c₁` on a quadratic lattice
`c₁ s² + c₂ s + c₃` and `log(c₁ / c₂) / log q` on a `q`-quadratic lattice
`c₁ q^s + c₂ q⁻ˢ + c₃` (so `c₁ = c₂ q^{c'}`). -/
noncomputable def latticeAsym (L : NonuniformLattice) : ℂ :=
  match L with
  | .quadratic c₁ c₂ _ _ => c₂ / c₁
  | .qQuadratic q _ _ c₁ c₂ _ _ _ => Complex.log (c₁ / c₂) / (Real.log q : ℂ)

/-- Nonzero lattice scaling factor governing `x_ν(s) - x_ν(z) = latticeScale L * [s - z]_L *
[s + z + ν + c']_L`: equals `c₁` on quadratic lattices and `c₂ q^{c'/2} (q^{1/2} - q^{-1/2})²`
on `q`-quadratic lattices. -/
noncomputable def latticeScale (L : NonuniformLattice) : ℂ :=
  match L with
  | .quadratic c₁ _ _ _ => c₁
  | .qQuadratic q _ _ c₁ c₂ _ _ _ =>
      c₂ * (q : ℂ) ^ (Complex.log (c₁ / c₂) / (Real.log q : ℂ) / 2) *
        ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) ^ 2

/-- Unified Gamma function `[Γ(s)]_L` on a non-uniform lattice: `Complex.Gamma s` for quadratic
lattices and `modQGamma q s` for `q`-quadratic lattices. -/
noncomputable def latticeGamma (L : NonuniformLattice) (s : ℂ) : ℂ :=
  match L with
  | .quadratic _ _ _ _ => Complex.Gamma s
  | .qQuadratic q _ _ _ _ _ _ _ => modQGamma q s

/-- Unified symmetric Pochhammer symbol `([μ]_L)_k = ∏_{j=0}^{k-1} [μ + j]_L`. -/
noncomputable def latticePochhammer (L : NonuniformLattice) (μ : ℂ) (k : ℕ) : ℂ :=
  match L with
  | .quadratic _ _ _ _ => (ascPochhammer ℂ k).eval μ
  | .qQuadratic q _ _ _ _ _ _ _ => symQPochhammer q μ k

/-- Unified lattice factorial `[k]_L! = ([1]_L)_k`. -/
noncomputable def latticeFactorial (L : NonuniformLattice) (k : ℕ) : ℂ :=
  latticePochhammer L 1 k

/-- Predicate asserting that `s + m` avoids all zeros of `[·]_L` for `m ∈ ℕ`, equivalently that
`s` avoids the pole lattice of `latticeGamma L`. -/
def latticeNonPole (L : NonuniformLattice) (s : ℂ) : Prop :=
  ∀ m : ℕ, latticeNum L (s + m) ≠ 0

theorem latticeAsym_quadratic (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) :
    latticeAsym (.quadratic c₁ c₂ c₃ hc₁) = c₂ / c₁ := rfl

theorem latticeAsym_qQuadratic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    latticeAsym (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) =
      Complex.log (c₁ / c₂) / (Real.log q : ℂ) := rfl

theorem latticeScale_quadratic (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) :
    latticeScale (.quadratic c₁ c₂ c₃ hc₁) = c₁ := rfl

theorem latticeGamma_quadratic (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (s : ℂ) :
    latticeGamma (.quadratic c₁ c₂ c₃ hc₁) s = Complex.Gamma s := rfl

theorem latticeGamma_qQuadratic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s : ℂ) :
    latticeGamma (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) s = modQGamma q s := rfl

theorem latticePochhammer_quadratic (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (μ : ℂ) (k : ℕ) :
    latticePochhammer (.quadratic c₁ c₂ c₃ hc₁) μ k = (ascPochhammer ℂ k).eval μ := rfl

theorem latticePochhammer_qQuadratic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (μ : ℂ) (k : ℕ) :
    latticePochhammer (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) μ k = symQPochhammer q μ k := rfl

theorem latticeFactorial_def (L : NonuniformLattice) (k : ℕ) :
    latticeFactorial L k = latticePochhammer L 1 k := rfl

theorem latticeNonPole_def (L : NonuniformLattice) (s : ℂ) :
    latticeNonPole L s ↔ ∀ m : ℕ, latticeNum L (s + m) ≠ 0 := Iff.rfl

theorem latticeScale_ne_zero (L : NonuniformLattice) : latticeScale L ≠ 0 := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ => exact hc₁
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      simp only [latticeScale]
      have hpow : (q : ℂ) ^ (Complex.log (c₁ / c₂) / (Real.log q : ℂ) / 2) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne'))
      have hd : (q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 :=
        symQNum_denom_ne_zero hq0 hq1.ne
      exact mul_ne_zero (mul_ne_zero hc₂ hpow) (pow_ne_zero 2 hd)

theorem latticeScale_cpow_ne_zero (L : NonuniformLattice) (α : ℂ) :
    (latticeScale L) ^ α ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (latticeScale_ne_zero L))

@[simp]
theorem latticeNum_qQuadratic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (c₁ c₂ c₃ : ℂ)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (μ : ℂ) :
    latticeNum (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) μ = symQNum q μ := by
  rw [latticeNum_qQuadratic_def, symQNum_def]

theorem latticeNum_ofReal_ne_zero (L : NonuniformLattice) {x : ℝ} (hx : x ≠ 0) :
    latticeNum L (x : ℂ) ≠ 0 := by
  cases L with
  | quadratic => simpa [latticeNum_quadratic] using hx
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      rw [latticeNum_qQuadratic]
      exact symQNum_ofReal_ne_zero hq0 hq1.ne hx

theorem latticeNum_natCast_succ_ne_zero (L : NonuniformLattice) (n : ℕ) :
    latticeNum L ((n + 1 : ℕ) : ℂ) ≠ 0 := by
  simpa using latticeNum_ofReal_ne_zero L
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℝ) ≠ 0)

theorem latticeNum_re_pos_ne_zero (L : NonuniformLattice) {s : ℂ} (hs : 0 < s.re) :
    latticeNum L s ≠ 0 := by
  cases L with
  | quadratic =>
      intro h
      rw [latticeNum_quadratic] at h
      simp [h] at hs
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      rw [latticeNum_qQuadratic]
      exact (symQNum_ne_zero_iff_cpow_ne_one hq0 hq1.ne s).mpr
        (q_cpow_ne_one_of_re_ne_zero hq0 hq1 hs.ne')

theorem latticeGamma_eq_zero_of_latticeNum_eq_zero {L : NonuniformLattice} {s : ℂ}
    (hs : latticeNum L s = 0) : latticeGamma L s = 0 := by
  cases L with
  | quadratic =>
      rw [latticeNum_quadratic] at hs
      simp [latticeGamma, hs]
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      rw [latticeNum_qQuadratic, symQNum_eq_zero_iff_cpow_eq_one hq0 hq1.ne] at hs
      simp only [latticeGamma, modQGamma_def, QCalculus.qGamma_def]
      have hq_norm : ‖(q : ℂ)‖ < 1 := by
        rw [Complex.norm_of_nonneg hq0.le]
        exact hq1
      have hpoch0 : TauCeti.qPochhammerInf ((q : ℂ) ^ s) (q : ℂ) = 0 :=
        (qPochhammerInf_eq_zero_iff hq_norm).mpr ⟨0, by simp [hs]⟩
      simp [hpoch0]

theorem latticeNonPole_of_re_pos (L : NonuniformLattice) {s : ℂ} (hs : 0 < s.re) :
    latticeNonPole L s := fun m ↦ by
  refine latticeNum_re_pos_ne_zero L ?_
  rw [Complex.add_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem latticeNonPole_natCast_succ (L : NonuniformLattice) (n : ℕ) :
    latticeNonPole L ((n + 1 : ℕ) : ℂ) :=
  latticeNonPole_of_re_pos L (by
    simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity)

theorem latticeNonPole.shift_nat {L : NonuniformLattice} {s : ℂ} (hs : latticeNonPole L s)
    (k : ℕ) : latticeNonPole L (s + k) := fun m ↦ by
  simpa only [add_assoc, ← Nat.cast_add] using hs (k + m)

theorem latticeNonPole_iff_cpow (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (c₁ c₂ c₃ : ℂ)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s : ℂ) :
    latticeNonPole (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) s ↔
      ∀ m : ℕ, (q : ℂ) ^ (s + m) ≠ 1 := by
  refine forall_congr' fun m ↦ ?_
  rw [latticeNum_qQuadratic, symQNum_ne_zero_iff_cpow_ne_one hq0 hq1.ne]

@[simp]
theorem latticePochhammer_zero (L : NonuniformLattice) (μ : ℂ) :
    latticePochhammer L μ 0 = 1 := by
  cases L <;> simp [latticePochhammer]

@[simp]
theorem latticePochhammer_one (L : NonuniformLattice) (μ : ℂ) :
    latticePochhammer L μ 1 = latticeNum L μ := by
  cases L with
  | quadratic => simp [latticePochhammer, latticeNum_quadratic]
  | qQuadratic => simp [latticePochhammer, latticeNum_qQuadratic]

theorem latticePochhammer_eq_prod (L : NonuniformLattice) (μ : ℂ) (k : ℕ) :
    latticePochhammer L μ k = ∏ j ∈ Finset.range k, latticeNum L (μ + j) := by
  cases L with
  | quadratic =>
      simp only [latticePochhammer, latticeNum_quadratic, ascPochhammer_eval_eq_prod]
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      simp only [latticePochhammer, latticeNum_qQuadratic, symQPochhammer_def]

theorem latticePochhammer_succ (L : NonuniformLattice) (μ : ℂ) (k : ℕ) :
    latticePochhammer L μ (k + 1) = latticePochhammer L μ k * latticeNum L (μ + k) := by
  cases L with
  | quadratic => simp [latticePochhammer, latticeNum_quadratic, ascPochhammer_succ_eval]
  | qQuadratic => simp [latticePochhammer, symQPochhammer_succ]

theorem latticePochhammer_succ_left (L : NonuniformLattice) (μ : ℂ) (k : ℕ) :
    latticePochhammer L μ (k + 1) = latticeNum L μ * latticePochhammer L (μ + 1) k := by
  rw [latticePochhammer_eq_prod, latticePochhammer_eq_prod, Finset.prod_range_succ',
    Nat.cast_zero, add_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring_nf

theorem latticePochhammer_add (L : NonuniformLattice) (μ : ℂ) (m n : ℕ) :
    latticePochhammer L μ (m + n) =
      latticePochhammer L μ m * latticePochhammer L (μ + m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← add_assoc, latticePochhammer_succ, ih, latticePochhammer_succ, mul_assoc,
        Nat.cast_add, add_assoc]

theorem latticePochhammer_add_one_sub (L : NonuniformLattice) (α : ℂ) (k : ℕ) :
    latticePochhammer L (α + 1 - k) k = (-1 : ℂ) ^ k * latticePochhammer L (-α) k := by
  cases L with
  | quadratic => exact ascPochhammer_eval_add_one_sub α k
  | qQuadratic => exact symQPochhammer_add_one_sub _ α k

theorem latticePochhammer_neg_nat_of_lt (L : NonuniformLattice) {n k : ℕ} (hnk : n < k) :
    latticePochhammer L (-(n : ℂ)) k = 0 := by
  cases L with
  | quadratic => exact ascPochhammer_eval_neg_nat_of_lt hnk
  | qQuadratic => exact symQPochhammer_neg_nat_of_lt _ hnk

theorem latticePochhammer_ne_zero {L : NonuniformLattice} {μ : ℂ} {k : ℕ}
    (h : ∀ j < k, latticeNum L (μ + j) ≠ 0) : latticePochhammer L μ k ≠ 0 := by
  rw [latticePochhammer_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ h j (Finset.mem_range.mp hj)

@[simp]
theorem latticeFactorial_zero (L : NonuniformLattice) : latticeFactorial L 0 = 1 :=
  latticePochhammer_zero L 1

theorem latticeFactorial_one (L : NonuniformLattice) : latticeFactorial L 1 = 1 := by
  simp [latticeFactorial]

theorem latticeFactorial_succ (L : NonuniformLattice) (k : ℕ) :
    latticeFactorial L (k + 1) = latticeFactorial L k * latticeNum L ((k + 1 : ℕ) : ℂ) := by
  rw [latticeFactorial, latticePochhammer_succ, ← latticeFactorial]
  congr 2
  push_cast
  ring

theorem latticeFactorial_ne_zero (L : NonuniformLattice) (k : ℕ) :
    latticeFactorial L k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [latticeFactorial_succ]
      exact mul_ne_zero ih (latticeNum_natCast_succ_ne_zero L k)

theorem latticeGamma_one (L : NonuniformLattice) : latticeGamma L 1 = 1 := by
  cases L with
  | quadratic => simp [latticeGamma]
  | qQuadratic q hq0 hq1 => exact modQGamma_one hq0 hq1

theorem latticeGamma_two (L : NonuniformLattice) : latticeGamma L 2 = 1 := by
  cases L with
  | quadratic => simp [latticeGamma]
  | qQuadratic q hq0 hq1 => exact modQGamma_two hq0 hq1

theorem latticeGamma_add_one {L : NonuniformLattice} {s : ℂ} (hs : latticeNum L s ≠ 0) :
    latticeGamma L (s + 1) = latticeNum L s * latticeGamma L s := by
  cases L with
  | quadratic =>
      rw [latticeNum_quadratic] at hs
      exact Complex.Gamma_add_one s hs
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      rw [latticeNum_qQuadratic, symQNum_ne_zero_iff_cpow_ne_one hq0 hq1.ne] at hs
      exact modQGamma_add_one hq0 hq1 hs

theorem latticeGamma_add_one_of_re_pos (L : NonuniformLattice) {s : ℂ} (hs : 0 < s.re) :
    latticeGamma L (s + 1) = latticeNum L s * latticeGamma L s :=
  latticeGamma_add_one (latticeNum_re_pos_ne_zero L hs)

theorem latticeGamma_add_nat {L : NonuniformLattice} {s : ℂ} (n : ℕ)
    (hs : ∀ j < n, latticeNum L (s + j) ≠ 0) :
    latticeGamma L (s + n) = latticePochhammer L s n * latticeGamma L s := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
        latticeGamma_add_one (hs n (Nat.lt_succ_self n)),
        ih fun j hj ↦ hs j (Nat.lt_succ_of_lt hj), latticePochhammer_succ]
      ring

theorem latticeGamma_natCast_add_one (L : NonuniformLattice) (n : ℕ) :
    latticeGamma L (n + 1 : ℕ) = latticeFactorial L n := by
  have h := latticeGamma_add_nat (L := L) (s := 1) n fun j _ ↦ by
    simpa [Nat.cast_add, Nat.cast_one, add_comm] using latticeNum_natCast_succ_ne_zero L j
  rw [add_comm (1 : ℂ) (n : ℂ), latticeGamma_one, mul_one] at h
  simpa [Nat.cast_add, Nat.cast_one, latticeFactorial] using h

theorem latticeGamma_ne_zero {L : NonuniformLattice} {s : ℂ} (hs : latticeNonPole L s) :
    latticeGamma L s ≠ 0 := by
  cases L with
  | quadratic =>
      refine Complex.Gamma_ne_zero fun m ↦ ?_
      have hm := hs m
      rw [latticeNum_quadratic] at hm
      exact fun h ↦ hm (by rw [h, neg_add_cancel])
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      rw [latticeNonPole_iff_cpow] at hs
      exact modQGamma_ne_zero hq0 hq1 hs

theorem latticeGamma_ne_zero_of_re_pos (L : NonuniformLattice) {s : ℂ} (hs : 0 < s.re) :
    latticeGamma L s ≠ 0 :=
  latticeGamma_ne_zero (latticeNonPole_of_re_pos L hs)

@[simp]
theorem latticeGamma_neg_nat_eq_zero (L : NonuniformLattice) (k : ℕ) :
    latticeGamma L (-k : ℂ) = 0 := by
  cases L with
  | quadratic => exact Complex.Gamma_neg_nat_eq_zero k
  | qQuadratic q hq0 hq1 => exact modQGamma_neg_nat_eq_zero hq0 hq1 k

theorem latticeGamma_add_nat_div_latticeGamma {L : NonuniformLattice} {s : ℂ} (n : ℕ)
    (hs : latticeNonPole L s) :
    latticeGamma L (s + n) / latticeGamma L s = latticePochhammer L s n := by
  rw [latticeGamma_add_nat n fun j _ ↦ hs j, mul_div_cancel_right₀ _ (latticeGamma_ne_zero hs)]

theorem latticeGamma_add_one_div_latticeGamma_sub_nat {L : NonuniformLattice} {α : ℂ} {k : ℕ}
    (h : latticeNonPole L (α + 1 - k) ∨ (∃ n : ℕ, n < k ∧ α = n)) :
    (latticeGamma L (α + 1) / latticeGamma L (α + 1 - k)) * (-1 : ℂ) ^ k =
      latticePochhammer L (-α) k := by
  rcases h with hno | ⟨n, hnk, rfl⟩
  · have heq : α + 1 = (α + 1 - k) + k := by ring
    conv_lhs => arg 1; arg 1; rw [heq]
    rw [latticeGamma_add_nat_div_latticeGamma k hno, latticePochhammer_add_one_sub,
      mul_comm ((-1 : ℂ) ^ k), mul_assoc, ← mul_pow,
      show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, mul_one]
  · have hcast : (n : ℂ) + 1 - (k : ℂ) = -((k - 1 - n : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hcast, latticeGamma_neg_nat_eq_zero, div_zero, zero_mul,
      latticePochhammer_neg_nat_of_lt L hnk]

/-- Fundamental lattice difference factorization:
`x_ν(s) - x_ν(z) = latticeScale L * [s - z]_L * [s + z + ν + c']_L`. -/
theorem latticeDiff_factor (L : NonuniformLattice) (ν s z : ℂ) :
    L.shift ν s - L.shift ν z =
      latticeScale L * latticeNum L (s - z) * latticeNum L (s + z + ν + latticeAsym L) := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ =>
      simp only [NonuniformLattice.shift_def, NonuniformLattice.eval_quadratic, latticeScale,
        latticeNum_quadratic, latticeAsym]
      field_simp [hc₁]
      ring
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      simp only [NonuniformLattice.shift_def, NonuniformLattice.eval_qQuadratic, latticeScale,
        latticeAsym, latticeNum_qQuadratic, symQNum_def]
      set cp : ℂ := Complex.log (c₁ / c₂) / (Real.log q : ℂ)
      have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
      have hlog : (Real.log q : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne)
      have hq_cp : (q : ℂ) ^ cp = c₁ / c₂ := by
        rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_log hq0.le]
        have hm : (Real.log q : ℂ) * cp = Complex.log (c₁ / c₂) := by
          dsimp [cp]
          field_simp [hlog]
        rw [hm, Complex.exp_log (div_ne_zero hc₁ hc₂)]
      have hc₁_eq : c₁ = c₂ * ((q : ℂ) ^ (cp / 2)) * ((q : ℂ) ^ (cp / 2)) := by
        have hsq : (q : ℂ) ^ (cp / 2) * (q : ℂ) ^ (cp / 2) = (q : ℂ) ^ cp := by
          rw [← Complex.cpow_add _ _ hq_ne, add_halves]
        rw [mul_assoc, hsq, hq_cp]
        field_simp [hc₂]
      have hd : (q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 :=
        symQNum_denom_ne_zero hq0 hq1.ne
      have ha1 : (q : ℂ) ^ (s + ν / 2) =
          (q : ℂ) ^ ((s - z) / 2) * (q : ℂ) ^ ((s + z + ν) / 2) := by
        rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
      have ha2 : (q : ℂ) ^ (z + ν / 2) =
          (q : ℂ) ^ (-((s - z) / 2)) * (q : ℂ) ^ ((s + z + ν) / 2) := by
        rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
      have ha3 : (q : ℂ) ^ (-(s + ν / 2)) =
          (q : ℂ) ^ (-((s - z) / 2)) * (q : ℂ) ^ (-((s + z + ν) / 2)) := by
        rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
      have ha4 : (q : ℂ) ^ (-(z + ν / 2)) =
          (q : ℂ) ^ ((s - z) / 2) * (q : ℂ) ^ (-((s + z + ν) / 2)) := by
        rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
      have hb1 : (q : ℂ) ^ ((s + z + ν + cp) / 2) =
          (q : ℂ) ^ (cp / 2) * (q : ℂ) ^ ((s + z + ν) / 2) := by
        rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
      have hb2 : (q : ℂ) ^ (-(s + z + ν + cp) / 2) =
          ((q : ℂ) ^ (cp / 2))⁻¹ * (q : ℂ) ^ (-((s + z + ν) / 2)) := by
        rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hq_ne]; congr 1; ring
      have hcp2_ne : (q : ℂ) ^ (cp / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
      rw [show -(s - z) / 2 = -((s - z) / 2) by ring, ha1, ha2, ha3, ha4, hb1, hb2, hc₁_eq]
      field_simp [hd, hcp2_ne]
      ring

/-- Exact backward step factorization `∇ x_γ(s) = latticeScale L * [2 s + γ - 1 + c']_L`. -/
theorem bwdDiff_shift_eq_latticeScale_mul (L : NonuniformLattice) (γ s : ℂ) :
    bwdDiff (L.shift γ) s = latticeScale L * latticeNum L (2 * s + γ - 1 + latticeAsym L) := by
  rw [bwdDiff_def, latticeDiff_factor, sub_sub_cancel, latticeNum_one, mul_one]
  congr 2
  ring

/-- Exact forward step factorization `Δ x_ν(s) = latticeScale L * [2 s + ν + 1 + c']_L`. -/
theorem fwdDiff_shift_eq_latticeScale_mul (L : NonuniformLattice) (ν s : ℂ) :
    fwdDiff (L.shift ν) s = latticeScale L * latticeNum L (2 * s + ν + 1 + latticeAsym L) := by
  rw [fwdDiff_shift_eq_bwdDiff_shift, bwdDiff_shift_eq_latticeScale_mul]
  congr 2
  ring

/-- Exact central step factorization `δ x(s) = latticeScale L * [2 s + c']_L`. -/
theorem centDiff_eval_eq_latticeScale_mul (L : NonuniformLattice) (s : ℂ) :
    centDiff L.eval s = latticeScale L * latticeNum L (2 * s + latticeAsym L) := by
  rw [centDiff_eval_eq_bwdDiff_shift_one, bwdDiff_shift_eq_latticeScale_mul]
  congr 2
  ring

theorem bwdDiff_shift_ne_zero_iff_latticeNum (L : NonuniformLattice) (γ s : ℂ) :
    bwdDiff (L.shift γ) s ≠ 0 ↔ latticeNum L (2 * s + γ - 1 + latticeAsym L) ≠ 0 := by
  rw [bwdDiff_shift_eq_latticeScale_mul, mul_ne_zero_iff, and_iff_right (latticeScale_ne_zero L)]

theorem fwdDiff_shift_ne_zero_iff_latticeNum (L : NonuniformLattice) (ν s : ℂ) :
    fwdDiff (L.shift ν) s ≠ 0 ↔ latticeNum L (2 * s + ν + 1 + latticeAsym L) ≠ 0 := by
  rw [fwdDiff_shift_eq_latticeScale_mul, mul_ne_zero_iff, and_iff_right (latticeScale_ne_zero L)]

theorem centDiff_eval_ne_zero_iff_latticeNum (L : NonuniformLattice) (s : ℂ) :
    centDiff L.eval s ≠ 0 ↔ latticeNum L (2 * s + latticeAsym L) ≠ 0 := by
  rw [centDiff_eval_eq_latticeScale_mul, mul_ne_zero_iff, and_iff_right (latticeScale_ne_zero L)]

end LatticeBridge

/-! ## Generalized powers on uniform and non-uniform lattices -/

section GenPowerDefs

/-- Generalized power on the linear uniform lattice `x(s) = s`:
`(s - z)^{(α)} = Γ(s - z + α) / Γ(s - z)`. -/
noncomputable def linGenPower (s z α : ℂ) : ℂ :=
  Complex.Gamma (s - z + α) / Complex.Gamma (s - z)

/-- Generalized power on the exponential uniform lattice `x(s) = q^s` (`0 < q < 1`):
`(1 - q)^α (-1)^α q^{α (ν - α + 1) / 2} Γ_q(s - z + α) / Γ_q(s - z)`
(matching the standard `q`-power up to branch of `(q - 1)^α` for `0 < q < 1`). -/
noncomputable def qExpGenPower (q : ℝ) (ν s z α : ℂ) : ℂ :=
  ((1 - (q : ℂ)) ^ α * (-1 : ℂ) ^ α) * (q : ℂ) ^ (α * (ν - α + 1) / 2) *
    (QCalculus.qGamma q (s - z + α) / QCalculus.qGamma q (s - z))

/-- Generalized power `[x_ν(s) - x_ν(z)]^{(α)}` on a non-uniform lattice `L`:
* for `α = n ∈ ℕ`, the finite falling lattice product `∏_{k=0}^{n-1} (x_ν(s) - x_ν(z - k))`;
* for `α = -n` (`n ∈ ℕ⁺`), the reciprocal rising product
  `(∏_{k=0}^{n-1} (x_ν(s) - x_ν(z + k + 1)))⁻¹`;
* for `α ∉ ℤ`, the unified lattice-Gamma analytic continuation
  `(latticeScale L)^α * [Γ(s-z+α)]_L [Γ(s+z+ν+c'+1)]_L / ([Γ(s-z)]_L [Γ(s+z+ν-α+c'+1)]_L)`. -/
noncomputable def genPower (L : NonuniformLattice) (ν s z α : ℂ) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, α = n then
    ∏ k ∈ Finset.range h.choose, (L.shift ν s - L.shift ν (z - k))
  else if hneg : ∃ n : ℕ, α = -(n : ℂ) then
    (∏ k ∈ Finset.range hneg.choose, (L.shift ν s - L.shift ν (z + (k + 1 : ℕ))))⁻¹
  else
    (latticeScale L) ^ α *
      (latticeGamma L (s - z + α) * latticeGamma L (s + z + ν + latticeAsym L + 1)) /
      (latticeGamma L (s - z) * latticeGamma L (s + z + ν - α + latticeAsym L + 1))

theorem genPower_natCast (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ) :
    genPower L ν s z (n : ℂ) =
      ∏ k ∈ Finset.range n, (L.shift ν s - L.shift ν (z - k)) := by
  classical
  have h : ∃ m : ℕ, (n : ℂ) = m := ⟨n, rfl⟩
  simp only [genPower, h, ↓reduceDIte]
  have hm : h.choose = n := Nat.cast_injective h.choose_spec.symm
  rw [hm]

@[simp]
theorem genPower_zero (L : NonuniformLattice) (ν s z : ℂ) : genPower L ν s z 0 = 1 := by
  simpa using genPower_natCast L ν s z 0

@[simp]
theorem genPower_one (L : NonuniformLattice) (ν s z : ℂ) :
    genPower L ν s z 1 = L.shift ν s - L.shift ν z := by
  simpa using genPower_natCast L ν s z 1

theorem genPower_neg_natCast (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ) :
    genPower L ν s z (-(n : ℂ)) =
      (∏ k ∈ Finset.range n, (L.shift ν s - L.shift ν (z + (k + 1 : ℕ))))⁻¹ := by
  classical
  cases n with
  | zero => simp
  | succ n =>
      have hpos : ¬ ∃ m : ℕ, (-((n + 1 : ℕ) : ℂ)) = m := by
        rintro ⟨m, hm⟩
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        linarith
      have hneg : ∃ m : ℕ, (-((n + 1 : ℕ) : ℂ)) = -(m : ℂ) := ⟨n + 1, rfl⟩
      simp only [genPower, hpos, hneg, ↓reduceDIte]
      have hm : hneg.choose = n + 1 := Nat.cast_injective (neg_inj.mp hneg.choose_spec.symm)
      rw [hm]

theorem genPower_of_not_int (L : NonuniformLattice) (ν s z : ℂ) {α : ℂ}
    (hα : ∀ k : ℤ, α ≠ k) :
    genPower L ν s z α =
      (latticeScale L) ^ α *
        (latticeGamma L (s - z + α) * latticeGamma L (s + z + ν + latticeAsym L + 1)) /
        (latticeGamma L (s - z) * latticeGamma L (s + z + ν - α + latticeAsym L + 1)) := by
  classical
  have hpos : ¬ ∃ n : ℕ, α = n := fun ⟨n, hn⟩ ↦ hα n (by exact_mod_cast hn)
  have hneg : ¬ ∃ n : ℕ, α = -(n : ℂ) := fun ⟨n, hn⟩ ↦ hα (-n) (by exact_mod_cast hn)
  simp only [genPower, hpos, hneg, ↓reduceDIte]

private lemma not_int_add_int_iff (α : ℂ) (k : ℤ) : (∀ m : ℤ, α + k ≠ m) ↔ (∀ m : ℤ, α ≠ m) :=
  ⟨fun h m hm ↦ h (m + k) (by push_cast; linear_combination hm),
   fun h m hm ↦ h (m - k) (by push_cast; linear_combination hm)⟩

private lemma not_int_sub_int_iff (α : ℂ) (k : ℤ) : (∀ m : ℤ, α - k ≠ m) ↔ (∀ m : ℤ, α ≠ m) := by
  simpa [sub_eq_add_neg] using not_int_add_int_iff α (-k)

private lemma genPower_natCast_eq_pochhammer (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ) :
    genPower L ν s z (n : ℂ) =
      (latticeScale L) ^ n * latticePochhammer L (s - z) n *
        latticePochhammer L (s + z + ν - n + latticeAsym L + 1) n := by
  rw [genPower_natCast]
  have hterm : ∀ k ∈ Finset.range n,
      L.shift ν s - L.shift ν (z - k) =
        latticeScale L * latticeNum L (s - z + k) *
          latticeNum L (s + z + ν - n + latticeAsym L + 1 + ((n - 1 - k : ℕ) : ℂ)) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [latticeDiff_factor, show s - (z - k) = s - z + k by ring]
    congr 2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, ← latticePochhammer_eq_prod]
  congr 1
  rw [latticePochhammer_eq_prod,
    ← Finset.prod_range_reflect (fun j ↦ latticeNum L (s + z + ν - n + latticeAsym L + 1 + j)) n]

private lemma genPower_neg_natCast_eq_pochhammer (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ) :
    genPower L ν s z (-(n : ℂ)) =
      ((latticeScale L) ^ n * latticePochhammer L (s - z - n) n *
        latticePochhammer L (s + z + ν + latticeAsym L + 1) n)⁻¹ := by
  rw [genPower_neg_natCast]
  congr 1
  have hterm : ∀ k ∈ Finset.range n,
      L.shift ν s - L.shift ν (z + (k + 1 : ℕ)) =
        latticeScale L * latticeNum L (s - z - n + ((n - 1 - k : ℕ) : ℂ)) *
          latticeNum L (s + z + ν + latticeAsym L + 1 + k) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [latticeDiff_factor]
    have ha1 : s - (z + ((k + 1 : ℕ) : ℂ)) = s - z - n + ((n - 1 - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      push_cast
      ring
    have ha2 : s + (z + ((k + 1 : ℕ) : ℂ)) + ν + latticeAsym L =
        s + z + ν + latticeAsym L + 1 + k := by
      push_cast
      ring
    rw [ha1, ha2]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, ← latticePochhammer_eq_prod]
  congr 2
  rw [latticePochhammer_eq_prod,
    ← Finset.prod_range_reflect (fun j ↦ latticeNum L (s - z - n + j)) n]

/-- Equivalence between `genPower` and the unified `latticeGamma` ratio away from integer
pole coincidences. -/
theorem genPower_eq_gammaRatio (L : NonuniformLattice) (ν s z α : ℂ)
    (hreg : (∀ k : ℤ, α ≠ k) ∨
      (latticeNonPole L (s - z) ∧ latticeNonPole L (s - z + α) ∧
        latticeNonPole L (s + z + ν + latticeAsym L + 1) ∧
        latticeNonPole L (s + z + ν - α + latticeAsym L + 1))) :
    genPower L ν s z α =
      (latticeScale L) ^ α *
        (latticeGamma L (s - z + α) * latticeGamma L (s + z + ν + latticeAsym L + 1)) /
        (latticeGamma L (s - z) * latticeGamma L (s + z + ν - α + latticeAsym L + 1)) := by
  by_cases hpos : ∃ n : ℕ, α = n
  · rcases hpos with ⟨n, rfl⟩
    have hnp := hreg.resolve_left (fun h ↦ h n rfl)
    rcases hnp with ⟨h1, _, _, h4⟩
    rw [genPower_natCast_eq_pochhammer, Complex.cpow_natCast,
      ← latticeGamma_add_nat_div_latticeGamma n h1,
      show s + z + ν + latticeAsym L + 1 = (s + z + ν - n + latticeAsym L + 1) + n by ring,
      ← latticeGamma_add_nat_div_latticeGamma n h4]
    have hg1 : latticeGamma L (s - z) ≠ 0 := latticeGamma_ne_zero h1
    have hg4 : latticeGamma L (s + z + ν - n + latticeAsym L + 1) ≠ 0 := latticeGamma_ne_zero h4
    field_simp [hg1, hg4]
  · by_cases hneg : ∃ n : ℕ, α = -(n : ℂ)
    · rcases hneg with ⟨n, rfl⟩
      have hnp := hreg.resolve_left (fun h ↦ h (-n) (by push_cast; rfl))
      rcases hnp with ⟨_, h2, h3, _⟩
      have hgam_z : latticeGamma L (s - z) =
          latticePochhammer L (s - z - n) n * latticeGamma L (s - z - n) := by
        have h := latticeGamma_add_nat (L := L) n (s := s - z - n) (fun j _ ↦ h2 j)
        rwa [sub_add_cancel] at h
      have hgam_v : latticeGamma L (s + z + ν - -(n : ℂ) + latticeAsym L + 1) =
          latticePochhammer L (s + z + ν + latticeAsym L + 1) n *
            latticeGamma L (s + z + ν + latticeAsym L + 1) := by
        have h := latticeGamma_add_nat (L := L) n (s := s + z + ν + latticeAsym L + 1)
          (fun j _ ↦ h3 j)
        rwa [show (s + z + ν + latticeAsym L + 1) + n =
          s + z + ν - -(n : ℂ) + latticeAsym L + 1 by ring] at h
      rw [genPower_neg_natCast_eq_pochhammer, Complex.cpow_neg, Complex.cpow_natCast,
        show s - z + -(n : ℂ) = s - z - n by ring, hgam_z, hgam_v]
      have hg2 : latticeGamma L (s - z - n) ≠ 0 := latticeGamma_ne_zero h2
      have hg3 : latticeGamma L (s + z + ν + latticeAsym L + 1) ≠ 0 := latticeGamma_ne_zero h3
      have hp2 : latticePochhammer L (s - z - n) n ≠ 0 :=
        latticePochhammer_ne_zero fun j _ ↦ h2 j
      have hp3 : latticePochhammer L (s + z + ν + latticeAsym L + 1) n ≠ 0 :=
        latticePochhammer_ne_zero fun j _ ↦ h3 j
      field_simp [hg2, hg3, hp2, hp3, latticeScale_ne_zero L]
    · have hnotint : ∀ k : ℤ, α ≠ k := by
        intro k hk
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · exact hpos ⟨n, by simpa using hk⟩
        · exact hneg ⟨n, by simpa using hk⟩
      exact genPower_of_not_int L ν s z hnotint

/-- Specialization of `genPower` to the canonical quadratic lattice `x(s) = s²` (`\ref{power}`). -/
theorem genPower_standardQuadratic (ν s z α : ℂ)
    (hreg : (∀ k : ℤ, α ≠ k) ∨
      (latticeNonPole standardQuadratic (s - z) ∧
        latticeNonPole standardQuadratic (s - z + α) ∧
        latticeNonPole standardQuadratic (s + z + ν + 1) ∧
        latticeNonPole standardQuadratic (s + z + ν - α + 1))) :
    genPower standardQuadratic ν s z α =
      (Complex.Gamma (s - z + α) * Complex.Gamma (s + z + ν + 1)) /
        (Complex.Gamma (s - z) * Complex.Gamma (s + z + ν - α + 1)) := by
  have hasym : latticeAsym standardQuadratic = 0 := by
    rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  have hscale : latticeScale standardQuadratic = 1 := by
    rw [standardQuadratic_def, latticeScale_quadratic]
  rw [genPower_eq_gammaRatio standardQuadratic ν s z α (by simpa [hasym] using hreg),
    hasym, hscale, Complex.one_cpow, one_mul, add_zero, add_zero, standardQuadratic_def]
  rfl

/-- Specialization of `genPower` to general quadratic lattices `c₁ s² + c₂ s + c₃`
(`\ref{power}`, Eq. `(520)`). -/
theorem genPower_quadratic_eq (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (ν s z α : ℂ)
    (hreg : (∀ k : ℤ, α ≠ k) ∨
      (latticeNonPole (.quadratic c₁ c₂ c₃ hc₁) (s - z) ∧
        latticeNonPole (.quadratic c₁ c₂ c₃ hc₁) (s - z + α) ∧
        latticeNonPole (.quadratic c₁ c₂ c₃ hc₁) (s + z + ν + c₂ / c₁ + 1) ∧
        latticeNonPole (.quadratic c₁ c₂ c₃ hc₁) (s + z + ν - α + c₂ / c₁ + 1))) :
    genPower (.quadratic c₁ c₂ c₃ hc₁) ν s z α =
      c₁ ^ α * (Complex.Gamma (s - z + α) * Complex.Gamma (s + z + ν + c₂ / c₁ + 1)) /
        (Complex.Gamma (s - z) * Complex.Gamma (s + z + ν - α + c₂ / c₁ + 1)) := by
  have hasym : latticeAsym (.quadratic c₁ c₂ c₃ hc₁) = c₂ / c₁ := rfl
  have hscale : latticeScale (.quadratic c₁ c₂ c₃ hc₁) = c₁ := rfl
  rw [genPower_eq_gammaRatio (.quadratic c₁ c₂ c₃ hc₁) ν s z α (by simpa [hasym] using hreg),
    hasym, hscale]
  rfl

private lemma ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hz), Complex.cpow_def_of_ne_zero hr_ne,
    Complex.cpow_def_of_ne_zero hz, Complex.log_mul hr_ne hz]
  · rw [add_mul, Complex.exp_add]
  · rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add]
    exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

/-- Specialization of `genPower` to `q`-quadratic lattices in terms of `QCalculus.qGamma`
when `c₁ / c₂` is a positive real ratio (so `q^{c'/2 - 1} > 0` avoids complex `cpow` branch jumps;
repaired form of Definition 10, Eq. (24)). -/
theorem genPower_qQuadratic_eq_qGamma (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (r : ℝ) (hr : 0 < r) (hc_rat : c₁ / c₂ = r)
    (ν s z α : ℂ)
    (hreg : (∀ k : ℤ, α ≠ k) ∨
      (latticeNonPole (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) (s - z) ∧
        latticeNonPole (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) (s - z + α) ∧
        latticeNonPole (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂)
          (s + z + ν + Complex.log (c₁ / c₂) / (Real.log q : ℂ) + 1) ∧
        latticeNonPole (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂)
          (s + z + ν - α + Complex.log (c₁ / c₂) / (Real.log q : ℂ) + 1))) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    let cp := Complex.log (c₁ / c₂) / (Real.log q : ℂ)
    genPower L ν s z α =
      (c₂ * ((1 - (q : ℂ)) ^ 2)) ^ α * (q : ℂ) ^ (-α * (s + ν / 2)) *
        (QCalculus.qGamma q (s - z + α) * QCalculus.qGamma q (s + z + ν + cp + 1)) /
        (QCalculus.qGamma q (s - z) * QCalculus.qGamma q (s + z + ν - α + cp + 1)) := by
  intro L cp
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hasym : latticeAsym L = cp := rfl
  rw [genPower_eq_gammaRatio L ν s z α (by simpa [L, hasym] using hreg)]
  change (latticeScale L) ^ α *
      (modQGamma q (s - z + α) * modQGamma q (s + z + ν + cp + 1)) /
      (modQGamma q (s - z) * modQGamma q (s + z + ν - α + cp + 1)) = _
  have hcp_real : cp = ((Real.log r / Real.log q : ℝ) : ℂ) := by
    dsimp [cp]
    rw [hc_rat, ← Complex.ofReal_log hr.le]
    push_cast
    rfl
  set uR : ℝ := r ^ ((1 : ℝ) / 2) * q⁻¹
  have huR_pos : 0 < uR := by positivity
  have huR_real : uR = Real.exp (Real.log q * (Real.log r / Real.log q / 2 - 1)) := by
    have hlogq : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne
    dsimp [uR]
    rw [show Real.log q * (Real.log r / Real.log q / 2 - 1) =
        Real.log r * ((1 : ℝ) / 2) - Real.log q by field_simp [hlogq],
      Real.exp_sub, Real.exp_log hq0, ← Real.rpow_def_of_pos hr]
    exact (div_eq_mul_inv _ q).symm
  have huR_eq : (uR : ℂ) = (q : ℂ) ^ (cp / 2 - 1) := by
    rw [huR_real, Complex.ofReal_exp, hcp_real, Complex.cpow_def_of_ne_zero hq_ne,
      ← Complex.ofReal_log hq0.le]
    push_cast
    rfl
  have hd_eq : ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) ^ 2 =
      (1 - (q : ℂ)) ^ 2 * (q : ℂ) ^ (-1 : ℂ) := by
    have hmul : (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) = (q : ℂ) ^ (1 / 2 : ℂ) := by
      conv_lhs => rhs; rw [← Complex.cpow_one (q : ℂ)]
      rw [← Complex.cpow_add _ _ hq_ne]; congr 1; ring
    have hsq : ((q : ℂ) ^ (-(1 / 2 : ℂ))) ^ 2 = (q : ℂ) ^ (-1 : ℂ) := by
      rw [sq, ← Complex.cpow_add _ _ hq_ne]; congr 1; ring
    rw [show (q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ)) =
        -((q : ℂ) ^ (-(1 / 2 : ℂ)) * (1 - (q : ℂ))) by rw [mul_sub, mul_one, hmul, neg_sub],
      neg_sq, mul_pow, hsq]
    ring
  have hscale_eq : latticeScale L = (uR : ℂ) * (c₂ * (1 - (q : ℂ)) ^ 2) := by
    have hs : latticeScale L = c₂ * (q : ℂ) ^ (cp / 2) *
        ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) ^ 2 := rfl
    rw [hs, hd_eq, huR_eq, show cp / 2 - 1 = cp / 2 + (-1 : ℂ) by ring,
      Complex.cpow_add _ _ hq_ne]
    ring
  have hc2q_ne : c₂ * (1 - (q : ℂ)) ^ 2 ≠ 0 :=
    mul_ne_zero hc₂ (pow_ne_zero 2 (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm))
  have hscale_cpow : (latticeScale L) ^ α =
      (c₂ * (1 - (q : ℂ)) ^ 2) ^ α * (q : ℂ) ^ (α * (cp / 2 - 1)) := by
    rw [hscale_eq, ofReal_pos_mul_cpow huR_pos hc2q_ne, mul_comm]
    congr 1
    have hlog_pow : Complex.log (uR : ℂ) = (Real.log q : ℂ) * (cp / 2 - 1) := by
      rw [huR_real, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, hcp_real]
      push_cast
      rfl
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr huR_pos.ne'),
      hlog_pow, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_log hq0.le]
    congr 1
    ring
  rw [hscale_cpow, modQGamma_def, modQGamma_def, modQGamma_def, modQGamma_def]
  have hpow_comb : (q : ℂ) ^ (α * (cp / 2 - 1)) *
      (((q : ℂ) ^ (-(s - z + α - 1) * (s - z + α - 2) / 4) *
        (q : ℂ) ^ (-(s + z + ν + cp + 1 - 1) * (s + z + ν + cp + 1 - 2) / 4)) /
      ((q : ℂ) ^ (-(s - z - 1) * (s - z - 2) / 4) *
        (q : ℂ) ^ (-(s + z + ν - α + cp + 1 - 1) *
          (s + z + ν - α + cp + 1 - 2) / 4))) =
      (q : ℂ) ^ (-α * (s + ν / 2)) := by
    rw [← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne,
      ← Complex.cpow_sub _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne]
    congr 1
    ring
  calc
    (c₂ * (1 - (q : ℂ)) ^ 2) ^ α * (q : ℂ) ^ (α * (cp / 2 - 1)) *
        ((q : ℂ) ^ (-(s - z + α - 1) * (s - z + α - 2) / 4) * QCalculus.qGamma q (s - z + α) *
          ((q : ℂ) ^ (-(s + z + ν + cp + 1 - 1) * (s + z + ν + cp + 1 - 2) / 4) *
            QCalculus.qGamma q (s + z + ν + cp + 1))) /
        ((q : ℂ) ^ (-(s - z - 1) * (s - z - 2) / 4) * QCalculus.qGamma q (s - z) *
          ((q : ℂ) ^ (-(s + z + ν - α + cp + 1 - 1) * (s + z + ν - α + cp + 1 - 2) / 4) *
            QCalculus.qGamma q (s + z + ν - α + cp + 1)))
        = (c₂ * (1 - (q : ℂ)) ^ 2) ^ α * ((q : ℂ) ^ (α * (cp / 2 - 1)) *
            (((q : ℂ) ^ (-(s - z + α - 1) * (s - z + α - 2) / 4) *
              (q : ℂ) ^ (-(s + z + ν + cp + 1 - 1) * (s + z + ν + cp + 1 - 2) / 4)) /
            ((q : ℂ) ^ (-(s - z - 1) * (s - z - 2) / 4) *
              (q : ℂ) ^ (-(s + z + ν - α + cp + 1 - 1) *
                (s + z + ν - α + cp + 1 - 2) / 4)))) *
            (QCalculus.qGamma q (s - z + α) * QCalculus.qGamma q (s + z + ν + cp + 1)) /
            (QCalculus.qGamma q (s - z) * QCalculus.qGamma q (s + z + ν - α + cp + 1)) := by
          ring
    _ = _ := by rw [hpow_comb]

/-- Specialization of `genPower` to the canonical `q`-quadratic lattice
`x(s) = (q^s + q⁻ˢ) / 2` (`\ref{power}`, Eq. `(508)` with `(1 - q)^{2α}`). -/
theorem genPower_standardQQuadratic_eq_qGamma (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (ν s z α : ℂ)
    (hreg : (∀ k : ℤ, α ≠ k) ∨
      (latticeNonPole (standardQQuadratic q hq0 hq1) (s - z) ∧
        latticeNonPole (standardQQuadratic q hq0 hq1) (s - z + α) ∧
        latticeNonPole (standardQQuadratic q hq0 hq1) (s + z + ν + 1) ∧
        latticeNonPole (standardQQuadratic q hq0 hq1) (s + z + ν - α + 1))) :
    genPower (standardQQuadratic q hq0 hq1) ν s z α =
      ((1 / 2 : ℂ) * (1 - (q : ℂ)) ^ 2) ^ α * (q : ℂ) ^ (-α * (s + ν / 2)) *
        (QCalculus.qGamma q (s - z + α) * QCalculus.qGamma q (s + z + ν + 1)) /
        (QCalculus.qGamma q (s - z) * QCalculus.qGamma q (s + z + ν - α + 1)) := by
  have hlog1 : Complex.log (((1 : ℂ) / 2) / ((1 : ℂ) / 2)) / (Real.log q : ℂ) = 0 := by
    rw [div_self (by norm_num), Complex.log_one, zero_div]
  have h := genPower_qQuadratic_eq_qGamma q hq0 hq1 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num)
    1 one_pos (by simp) ν s z α (by rw [← standardQQuadratic_def]; simpa [hlog1] using hreg)
  rw [standardQQuadratic_def]
  simpa [hlog1] using h

end GenPowerDefs

/-! ## Proposition `\ref{properties}`: Algebraic and difference identities for `genPower` -/

section GenPowerProperties

/-- Proposition `\ref{properties}` (1a), `ℕ`-exponent form (unconditional). -/
theorem genPower_natCast_mul_left (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ) :
    (L.shift ν s - L.shift ν z) * genPower L ν s (z - 1) (n : ℂ) =
      genPower L ν s z ((n + 1 : ℕ) : ℂ) := by
  rw [genPower_natCast, genPower_natCast, Finset.prod_range_succ', Nat.cast_zero, sub_zero,
    mul_comm (L.shift ν s - L.shift ν z)]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 2
  push_cast
  ring

/-- Proposition `\ref{properties}` (1b), `ℕ`-exponent form (unconditional). -/
theorem genPower_natCast_mul_right (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ) :
    genPower L ν s z (n : ℂ) * (L.shift ν s - L.shift ν (z - n)) =
      genPower L ν s z ((n + 1 : ℕ) : ℂ) := by
  rw [genPower_natCast, genPower_natCast, Finset.prod_range_succ]

/-- Proposition `\ref{properties}` (2a), `ℕ`-exponent form (unconditional). -/
theorem genPower_natCast_shift_mul_left (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ) :
    genPower L (ν - 1) (s + 1) z (n : ℂ) * (L.shift (ν - n) s - L.shift (ν - n) z) =
      genPower L ν s z ((n + 1 : ℕ) : ℂ) := by
  rw [genPower_natCast_eq_pochhammer, genPower_natCast_eq_pochhammer, latticeDiff_factor]
  have h1 : (s + 1) - z = s - z + 1 := by ring
  have h2 : (s + 1) + z + (ν - 1) - (n : ℂ) + latticeAsym L + 1 =
      s + z + ν - n + latticeAsym L + 1 := by ring
  rw [h1, h2]
  have hp1 : latticeNum L (s - z) * latticePochhammer L (s - z + 1) n =
      latticePochhammer L (s - z) (n + 1) := (latticePochhammer_succ_left L (s - z) n).symm
  have hp2 : latticePochhammer L (s + z + ν - n + latticeAsym L + 1) n *
      latticeNum L (s + z + (ν - n) + latticeAsym L) =
      latticePochhammer L (s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1) (n + 1) := by
    have hrhs :=
      latticePochhammer_succ_left L (s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1) n
    have ha : s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1 =
        s + z + (ν - n) + latticeAsym L := by push_cast; ring
    have hb : s + z + (ν - n) + latticeAsym L + 1 = s + z + ν - n + latticeAsym L + 1 := by ring
    rw [ha, hb] at hrhs
    rw [ha, mul_comm, ← hrhs]
  rw [pow_succ']
  calc
    (latticeScale L) ^ n * latticePochhammer L (s - z + 1) n *
        latticePochhammer L (s + z + ν - n + latticeAsym L + 1) n *
        (latticeScale L * latticeNum L (s - z) * latticeNum L (s + z + (ν - n) + latticeAsym L))
        = (latticeScale L * (latticeScale L) ^ n) *
            (latticeNum L (s - z) * latticePochhammer L (s - z + 1) n) *
            (latticePochhammer L (s + z + ν - n + latticeAsym L + 1) n *
              latticeNum L (s + z + (ν - n) + latticeAsym L)) := by ring
    _ = _ := by rw [hp1, hp2]

/-- Proposition `\ref{properties}` (2b), `ℕ`-exponent form (unconditional). -/
theorem genPower_natCast_shift_mul_right (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ) :
    (L.shift (ν - n) (s + n) - L.shift (ν - n) z) * genPower L (ν - 1) s z (n : ℂ) =
      genPower L ν s z ((n + 1 : ℕ) : ℂ) := by
  rw [genPower_natCast_eq_pochhammer, genPower_natCast_eq_pochhammer, latticeDiff_factor]
  have ha : s + (n : ℂ) - z = s - z + n := by ring
  have hb : s + (n : ℂ) + z + (ν - n) + latticeAsym L = s + z + ν + latticeAsym L := by ring
  have hc : s + z + (ν - 1) - (n : ℂ) + latticeAsym L + 1 =
      s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1 := by push_cast; ring
  rw [ha, hb, hc]
  have hp1 : latticePochhammer L (s - z) n * latticeNum L (s - z + n) =
      latticePochhammer L (s - z) (n + 1) := (latticePochhammer_succ L (s - z) n).symm
  have hp2 : latticePochhammer L (s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1) n *
      latticeNum L (s + z + ν + latticeAsym L) =
      latticePochhammer L (s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1) (n + 1) := by
    have hsucc := latticePochhammer_succ L (s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1) n
    have harg : s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1 + (n : ℂ) =
        s + z + ν + latticeAsym L := by push_cast; ring
    rw [harg] at hsucc
    exact hsucc.symm
  rw [pow_succ']
  calc
    latticeScale L * latticeNum L (s - z + n) * latticeNum L (s + z + ν + latticeAsym L) *
        ((latticeScale L) ^ n * latticePochhammer L (s - z) n *
          latticePochhammer L (s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1) n)
        = (latticeScale L * (latticeScale L) ^ n) *
            (latticePochhammer L (s - z) n * latticeNum L (s - z + n)) *
            (latticePochhammer L (s + z + ν - ((n + 1 : ℕ) : ℂ) + latticeAsym L + 1) n *
              latticeNum L (s + z + ν + latticeAsym L)) := by ring
    _ = _ := by rw [hp1, hp2]

/-- Proposition `\ref{properties}` (1a):
`[x_ν(s) - x_ν(z)] * [x_ν(s) - x_ν(z - 1)]^{(μ)} = [x_ν(s) - x_ν(z)]^{(μ + 1)}`. -/
theorem genPower_mul_left (L : NonuniformLattice) (ν s z μ : ℂ)
    (h1 : (∃ n : ℕ, μ = n) ∨ latticeNum L (s + z + ν + latticeAsym L) ≠ 0)
    (hneg : (∀ n : ℕ, μ ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift ν s - L.shift ν z ≠ 0) :
    (L.shift ν s - L.shift ν z) * genPower L ν s (z - 1) μ = genPower L ν s z (μ + 1) := by
  by_cases hpos : ∃ n : ℕ, μ = n
  · rcases hpos with ⟨n, rfl⟩
    simpa [Nat.cast_add, Nat.cast_one] using genPower_natCast_mul_left L ν s z n
  · by_cases hneg_ex : ∃ n : ℕ, μ = -(n : ℂ)
    · rcases hneg_ex with ⟨n, rfl⟩
      cases n with
      | zero => exact absurd ⟨0, by simp⟩ hpos
      | succ n =>
          have hne := hneg.resolve_left (fun h ↦ h n rfl)
          rw [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring,
            genPower_neg_natCast, genPower_neg_natCast]
          have hprod : ∏ k ∈ Finset.range (n + 1), (L.shift ν s - L.shift ν (z - 1 + (k + 1 : ℕ))) =
              (L.shift ν s - L.shift ν z) *
                ∏ k ∈ Finset.range n, (L.shift ν s - L.shift ν (z + (k + 1 : ℕ))) := by
            rw [Finset.prod_range_succ', mul_comm]
            congr 1
            · congr 2; push_cast; ring
            · refine Finset.prod_congr rfl fun k _ ↦ ?_
              congr 2; push_cast; ring
          rw [hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · have hnotint : ∀ k : ℤ, μ ≠ k := by
        intro k hk
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · exact hpos ⟨n, by simpa using hk⟩
        · exact hneg_ex ⟨n, by simpa using hk⟩
      have hnotint1 : ∀ k : ℤ, μ + 1 ≠ k := by
        simpa using (not_int_add_int_iff μ 1).mpr hnotint
      have hv := h1.resolve_left hpos
      rw [genPower_of_not_int L ν s (z - 1) hnotint, genPower_of_not_int L ν s z hnotint1,
        latticeDiff_factor]
      have hsc : latticeScale L * (latticeScale L) ^ μ = (latticeScale L) ^ (μ + 1) := by
        rw [add_comm μ 1, Complex.cpow_add _ _ (latticeScale_ne_zero L), Complex.cpow_one]
      have ha1 : s - (z - 1) + μ = s - z + μ + 1 := by ring
      have ha2 : s + (z - 1) + ν + latticeAsym L + 1 = s + z + ν + latticeAsym L := by ring
      have ha3 : s - (z - 1) = (s - z) + 1 := by ring
      have ha4 : s + (z - 1) + ν - μ + latticeAsym L + 1 =
          s + z + ν - (μ + 1) + latticeAsym L + 1 := by ring
      rw [ha1, ha2, ha3, ha4]
      have hv_gam : latticeGamma L (s + z + ν + latticeAsym L + 1) =
          latticeNum L (s + z + ν + latticeAsym L) * latticeGamma L (s + z + ν + latticeAsym L) :=
        latticeGamma_add_one hv
      by_cases hu : latticeNum L (s - z) = 0
      · have hg0 : latticeGamma L (s - z) = 0 := latticeGamma_eq_zero_of_latticeNum_eq_zero hu
        simp [hu, hg0]
      · have hu_gam : latticeGamma L (s - z + 1) = latticeNum L (s - z) * latticeGamma L (s - z) :=
          latticeGamma_add_one hu
        rw [hu_gam, hv_gam]
        by_cases hden1 : latticeGamma L (s - z) = 0
        · simp [hden1]
        · by_cases hden2 : latticeGamma L (s + z + ν - (μ + 1) + latticeAsym L + 1) = 0
          · simp [hden2]
          · field_simp [hu, hden1, hden2]
            calc latticeScale L * latticeScale L ^ μ * latticeGamma L (s - z + μ + 1) *
                  latticeGamma L (s + z + ν + latticeAsym L)
                = latticeGamma L (s + z + ν + latticeAsym L) *
                    (latticeScale L * latticeScale L ^ μ) * latticeGamma L (s - z + μ + 1) := by
                  ring
              _ = _ := by
                rw [hsc, show s - z + μ + 1 = s - z + (μ + 1) by ring]

/-- Proposition `\ref{properties}` (1b):
`[x_ν(s) - x_ν(z)]^{(μ)} * [x_ν(s) - x_ν(z - μ)] = [x_ν(s) - x_ν(z)]^{(μ + 1)}`. -/
theorem genPower_mul_right (L : NonuniformLattice) (ν s z μ : ℂ)
    (h1 : (∃ n : ℕ, μ = n) ∨ latticeNum L (s - z + μ) ≠ 0)
    (hneg : (∀ n : ℕ, μ ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift ν s - L.shift ν (z - μ) ≠ 0) :
    genPower L ν s z μ * (L.shift ν s - L.shift ν (z - μ)) = genPower L ν s z (μ + 1) := by
  by_cases hpos : ∃ n : ℕ, μ = n
  · rcases hpos with ⟨n, rfl⟩
    simpa [Nat.cast_add, Nat.cast_one] using genPower_natCast_mul_right L ν s z n
  · by_cases hneg_ex : ∃ n : ℕ, μ = -(n : ℂ)
    · rcases hneg_ex with ⟨n, rfl⟩
      cases n with
      | zero => exact absurd ⟨0, by simp⟩ hpos
      | succ n =>
          have hne := hneg.resolve_left (fun h ↦ h n rfl)
          rw [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring,
            genPower_neg_natCast, genPower_neg_natCast]
          have hprod : ∏ k ∈ Finset.range (n + 1), (L.shift ν s - L.shift ν (z + (k + 1 : ℕ))) =
              (∏ k ∈ Finset.range n, (L.shift ν s - L.shift ν (z + (k + 1 : ℕ)))) *
                (L.shift ν s - L.shift ν (z - (-((n + 1 : ℕ) : ℂ)))) := by
            rw [Finset.prod_range_succ]
            congr 1
            congr 2
            ring
          rw [hprod, mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · have hnotint : ∀ k : ℤ, μ ≠ k := by
        intro k hk
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · exact hpos ⟨n, by simpa using hk⟩
        · exact hneg_ex ⟨n, by simpa using hk⟩
      have hnotint1 : ∀ k : ℤ, μ + 1 ≠ k := by
        simpa using (not_int_add_int_iff μ 1).mpr hnotint
      have hu := h1.resolve_left hpos
      rw [genPower_of_not_int L ν s z hnotint, genPower_of_not_int L ν s z hnotint1,
        latticeDiff_factor]
      have hsc : (latticeScale L) ^ μ * latticeScale L = (latticeScale L) ^ (μ + 1) := by
        rw [Complex.cpow_add _ _ (latticeScale_ne_zero L), Complex.cpow_one]
      have ha1 : s - (z - μ) = s - z + μ := by ring
      have ha2 : s + (z - μ) + ν + latticeAsym L = s + z + ν - μ + latticeAsym L := by ring
      rw [ha1, ha2]
      have hu_gam : latticeGamma L (s - z + (μ + 1)) =
          latticeNum L (s - z + μ) * latticeGamma L (s - z + μ) := by
        rw [show s - z + (μ + 1) = (s - z + μ) + 1 by ring]
        exact latticeGamma_add_one hu
      by_cases hv : latticeNum L (s + z + ν - μ + latticeAsym L) = 0
      · have hg0 : latticeGamma L (s + z + ν - μ + latticeAsym L) = 0 :=
          latticeGamma_eq_zero_of_latticeNum_eq_zero hv
        have hr : s + z + ν - (μ + 1) + latticeAsym L + 1 =
            s + z + ν - μ + latticeAsym L := by ring
        simp [hv, hr, hg0]
      · have hv_gam : latticeGamma L (s + z + ν - μ + latticeAsym L + 1) =
            latticeNum L (s + z + ν - μ + latticeAsym L) *
              latticeGamma L (s + z + ν - μ + latticeAsym L) :=
          latticeGamma_add_one hv
        rw [hv_gam, show s + z + ν - (μ + 1) + latticeAsym L + 1 =
          s + z + ν - μ + latticeAsym L by ring, hu_gam]
        by_cases hden1 : latticeGamma L (s - z) = 0
        · simp [hden1]
        · by_cases hden2 : latticeGamma L (s + z + ν - μ + latticeAsym L) = 0
          · simp [hden2]
          · field_simp [hv, hden1, hden2]
            calc latticeScale L ^ μ * latticeGamma L (s - z + μ) *
                  latticeGamma L (s + z + ν + latticeAsym L + 1) * latticeScale L
                = latticeGamma L (s - z + μ) * latticeGamma L (s + z + ν + latticeAsym L + 1) *
                    (latticeScale L ^ μ * latticeScale L) := by ring
              _ = _ := by rw [hsc]

/-- Proposition `\ref{properties}` (2a):
`[x_{ν-1}(s+1) - x_{ν-1}(z)]^{(μ)} * [x_{ν-μ}(s) - x_{ν-μ}(z)] = [x_ν(s) - x_ν(z)]^{(μ+1)}`. -/
theorem genPower_shift_mul_left (L : NonuniformLattice) (ν s z μ : ℂ)
    (hneg : (∀ n : ℕ, μ ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift (ν - μ) s - L.shift (ν - μ) z ≠ 0) :
    genPower L (ν - 1) (s + 1) z μ * (L.shift (ν - μ) s - L.shift (ν - μ) z) =
      genPower L ν s z (μ + 1) := by
  by_cases hpos : ∃ n : ℕ, μ = n
  · rcases hpos with ⟨n, rfl⟩
    simpa [Nat.cast_add, Nat.cast_one] using genPower_natCast_shift_mul_left L ν s z n
  · by_cases hneg_ex : ∃ n : ℕ, μ = -(n : ℂ)
    · rcases hneg_ex with ⟨n, rfl⟩
      cases n with
      | zero => exact absurd ⟨0, by simp⟩ hpos
      | succ n =>
          have hne := hneg.resolve_left (fun h ↦ h n rfl)
          rw [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring,
            genPower_neg_natCast_eq_pochhammer, genPower_neg_natCast_eq_pochhammer,
            latticeDiff_factor]
          have ha1 : (s + 1) - z - ((n + 1 : ℕ) : ℂ) = s - z - n := by push_cast; ring
          have ha2 : (s + 1) + z + (ν - 1) + latticeAsym L + 1 =
              s + z + ν + latticeAsym L + 1 := by ring
          have ha3 : s + z + (ν - -((n + 1 : ℕ) : ℂ)) + latticeAsym L =
              s + z + ν + latticeAsym L + 1 + n := by push_cast; ring
          rw [ha1, ha2]
          have hp1 : latticePochhammer L (s - z - n) (n + 1) =
              latticePochhammer L (s - z - n) n * latticeNum L (s - z) := by
            rw [latticePochhammer_succ]
            congr 2; ring
          have hp2 : latticePochhammer L (s + z + ν + latticeAsym L + 1) (n + 1) =
              latticePochhammer L (s + z + ν + latticeAsym L + 1) n *
                latticeNum L (s + z + (ν - -((n + 1 : ℕ) : ℂ)) + latticeAsym L) := by
            rw [latticePochhammer_succ, ha3]
          rw [hp1, hp2]
          rw [latticeDiff_factor] at hne
          rw [mul_ne_zero_iff, mul_ne_zero_iff] at hne
          rcases hne with ⟨⟨hsnz, hsz_nz⟩, hv_nz⟩
          rw [pow_succ']
          by_cases hpA : latticePochhammer L (s - z - n) n = 0
          · simp [hpA]
          · by_cases hpB : latticePochhammer L (s + z + ν + latticeAsym L + 1) n = 0
            · simp [hpB]
            · field_simp [hsnz, hsz_nz, hv_nz, hpA, hpB]
    · have hnotint : ∀ k : ℤ, μ ≠ k := by
        intro k hk
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · exact hpos ⟨n, by simpa using hk⟩
        · exact hneg_ex ⟨n, by simpa using hk⟩
      have hnotint1 : ∀ k : ℤ, μ + 1 ≠ k := by
        simpa using (not_int_add_int_iff μ 1).mpr hnotint
      rw [genPower_of_not_int L (ν - 1) (s + 1) z hnotint,
        genPower_of_not_int L ν s z hnotint1, latticeDiff_factor]
      have hsc : (latticeScale L) ^ μ * latticeScale L = (latticeScale L) ^ (μ + 1) := by
        rw [Complex.cpow_add _ _ (latticeScale_ne_zero L), Complex.cpow_one]
      have ha1 : (s + 1) - z + μ = s - z + (μ + 1) := by ring
      have ha2 : (s + 1) + z + (ν - 1) + latticeAsym L + 1 =
          s + z + ν + latticeAsym L + 1 := by ring
      have ha3 : (s + 1) - z = s - z + 1 := by ring
      have ha4 : (s + 1) + z + (ν - 1) - μ + latticeAsym L + 1 =
          s + z + ν - μ + latticeAsym L + 1 := by ring
      have ha5 : s + z + (ν - μ) + latticeAsym L = s + z + ν - μ + latticeAsym L := by ring
      have ha6 : s + z + ν - (μ + 1) + latticeAsym L + 1 =
          s + z + ν - μ + latticeAsym L := by ring
      rw [ha1, ha2, ha3, ha4, ha5, ha6]
      by_cases hu : latticeNum L (s - z) = 0
      · have hg0 : latticeGamma L (s - z) = 0 := latticeGamma_eq_zero_of_latticeNum_eq_zero hu
        simp [hu, hg0]
      · by_cases hv : latticeNum L (s + z + ν - μ + latticeAsym L) = 0
        · have hg0 : latticeGamma L (s + z + ν - μ + latticeAsym L) = 0 :=
            latticeGamma_eq_zero_of_latticeNum_eq_zero hv
          simp [hv, hg0]
        · rw [latticeGamma_add_one hu, latticeGamma_add_one hv]
          by_cases hden1 : latticeGamma L (s - z) = 0
          · simp [hden1]
          · by_cases hden2 : latticeGamma L (s + z + ν - μ + latticeAsym L) = 0
            · simp [hden2]
            · field_simp [hu, hv, hden1, hden2]
              calc latticeScale L ^ μ * latticeGamma L (s - z + (μ + 1)) *
                    latticeGamma L (s + z + ν + latticeAsym L + 1) * latticeScale L
                  = latticeGamma L (s - z + (μ + 1)) *
                      latticeGamma L (s + z + ν + latticeAsym L + 1) *
                      (latticeScale L ^ μ * latticeScale L) := by ring
                _ = _ := by rw [hsc]

/-- Proposition `\ref{properties}` (2b):
`[x_{ν-μ}(s+μ) - x_{ν-μ}(z)] * [x_{ν-1}(s) - x_{ν-1}(z)]^{(μ)} = [x_ν(s) - x_ν(z)]^{(μ+1)}`. -/
theorem genPower_shift_mul_right (L : NonuniformLattice) (ν s z μ : ℂ)
    (h1 : (∃ n : ℕ, μ = n) ∨
      (latticeNum L (s - z + μ) ≠ 0 ∧ latticeNum L (s + z + ν + latticeAsym L) ≠ 0))
    (hneg : (∀ n : ℕ, μ ≠ -((n + 1 : ℕ) : ℂ)) ∨
      L.shift (ν - μ) (s + μ) - L.shift (ν - μ) z ≠ 0) :
    (L.shift (ν - μ) (s + μ) - L.shift (ν - μ) z) * genPower L (ν - 1) s z μ =
      genPower L ν s z (μ + 1) := by
  by_cases hpos : ∃ n : ℕ, μ = n
  · rcases hpos with ⟨n, rfl⟩
    simpa [Nat.cast_add, Nat.cast_one] using genPower_natCast_shift_mul_right L ν s z n
  · rcases h1.resolve_left hpos with ⟨hu, hv⟩
    by_cases hneg_ex : ∃ n : ℕ, μ = -(n : ℂ)
    · rcases hneg_ex with ⟨n, rfl⟩
      cases n with
      | zero => exact absurd ⟨0, by simp⟩ hpos
      | succ n =>
          have hne := hneg.resolve_left (fun h ↦ h n rfl)
          rw [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring,
            genPower_neg_natCast_eq_pochhammer, genPower_neg_natCast_eq_pochhammer,
            latticeDiff_factor]
          have ha1 : s + -((n + 1 : ℕ) : ℂ) - z = s - z - n - 1 := by push_cast; ring
          have ha2 : s + -((n + 1 : ℕ) : ℂ) + z + (ν - -((n + 1 : ℕ) : ℂ)) + latticeAsym L =
              s + z + ν + latticeAsym L := by ring
          have ha3 : s + z + (ν - 1) + latticeAsym L + 1 =
              s + z + ν + latticeAsym L := by ring
          have ha4 : s - z - ((n + 1 : ℕ) : ℂ) = s - z - n - 1 := by push_cast; ring
          rw [ha1, ha2, ha3, ha4]
          have hp1 : latticePochhammer L (s - z - n - 1) (n + 1) =
              latticeNum L (s - z - n - 1) * latticePochhammer L (s - z - n) n := by
            rw [latticePochhammer_succ_left]
            congr 1; congr 1; ring
          have hp2 : latticePochhammer L (s + z + ν + latticeAsym L) (n + 1) =
              latticeNum L (s + z + ν + latticeAsym L) *
                latticePochhammer L (s + z + ν + latticeAsym L + 1) n :=
            latticePochhammer_succ_left _ _ _
          rw [hp1, hp2]
          rw [latticeDiff_factor, ha1, ha2] at hne
          rw [mul_ne_zero_iff, mul_ne_zero_iff] at hne
          rcases hne with ⟨⟨hsnz, hsz_nz⟩, hv_nz⟩
          rw [pow_succ']
          by_cases hpA : latticePochhammer L (s - z - n) n = 0
          · simp [hpA]
          · by_cases hpB : latticePochhammer L (s + z + ν + latticeAsym L + 1) n = 0
            · simp [hpB]
            · field_simp [hsnz, hsz_nz, hv_nz, hpA, hpB]
    · have hnotint : ∀ k : ℤ, μ ≠ k := by
        intro k hk
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · exact hpos ⟨n, by simpa using hk⟩
        · exact hneg_ex ⟨n, by simpa using hk⟩
      have hnotint1 : ∀ k : ℤ, μ + 1 ≠ k := by
        simpa using (not_int_add_int_iff μ 1).mpr hnotint
      rw [genPower_of_not_int L (ν - 1) s z hnotint, genPower_of_not_int L ν s z hnotint1,
        latticeDiff_factor]
      have hsc : latticeScale L * (latticeScale L) ^ μ = (latticeScale L) ^ (μ + 1) := by
        rw [add_comm μ 1, Complex.cpow_add _ _ (latticeScale_ne_zero L), Complex.cpow_one]
      have ha1 : s + μ - z = s - z + μ := by ring
      have ha2 : s + μ + z + (ν - μ) + latticeAsym L = s + z + ν + latticeAsym L := by ring
      have ha3 : s + z + (ν - 1) + latticeAsym L + 1 = s + z + ν + latticeAsym L := by ring
      have ha4 : s + z + (ν - 1) - μ + latticeAsym L + 1 =
          s + z + ν - (μ + 1) + latticeAsym L + 1 := by ring
      rw [ha1, ha2, ha3, ha4, show s - z + (μ + 1) = (s - z + μ) + 1 by ring,
        latticeGamma_add_one hu, latticeGamma_add_one hv]
      by_cases hden1 : latticeGamma L (s - z) = 0
      · simp [hden1]
      · by_cases hden2 : latticeGamma L (s + z + ν - (μ + 1) + latticeAsym L + 1) = 0
        · simp [hden2]
        · field_simp [hden1, hden2]
          calc latticeScale L * latticeScale L ^ μ * latticeGamma L (s - z + μ) *
                latticeGamma L (s + z + ν + latticeAsym L)
              = latticeGamma L (s - z + μ) * latticeGamma L (s + z + ν + latticeAsym L) *
                  (latticeScale L * latticeScale L ^ μ) := by ring
            _ = _ := by rw [hsc]

/-- Proposition `\ref{properties}` (3a):
`Δ_z / Δx_{ν-μ+1}(z) ([x_ν(s) - x_ν(z)]^{(μ)}) = -[μ]_L [x_ν(s) - x_ν(z)]^{(μ-1)}`. -/
theorem deltaDiff_genPower (L : NonuniformLattice) (ν s z μ : ℂ)
    (hstep : fwdDiff (L.shift (ν - μ + 1)) z ≠ 0)
    (h1 : (∃ n : ℕ, μ - 1 = n) ∨ latticeNum L (s + (z + 1) + ν + latticeAsym L) ≠ 0)
    (h2 : (∃ n : ℕ, μ - 1 = n) ∨ latticeNum L (s - z + (μ - 1)) ≠ 0)
    (hneg1 : (∀ n : ℕ, μ - 1 ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift ν s - L.shift ν (z + 1) ≠ 0)
    (hneg2 : (∀ n : ℕ, μ - 1 ≠ -((n + 1 : ℕ) : ℂ)) ∨
      L.shift ν s - L.shift ν (z - (μ - 1)) ≠ 0) :
    L.deltaDiff (ν - μ + 1) (fun w ↦ genPower L ν s w μ) z =
      -latticeNum L μ * genPower L ν s z (μ - 1) := by
  have hm1 := genPower_mul_left L ν s (z + 1) (μ - 1) h1 hneg1
  have hm2 := genPower_mul_right L ν s z (μ - 1) h2 hneg2
  rw [add_sub_cancel_right, sub_add_cancel] at hm1
  rw [sub_add_cancel] at hm2
  have hdiff : fwdDiff (fun w ↦ genPower L ν s w μ) z =
      (L.shift ν (z - (μ - 1)) - L.shift ν (z + 1)) * genPower L ν s z (μ - 1) := by
    rw [fwdDiff_def, ← hm1, ← hm2]
    ring
  have hfac : L.shift ν (z - (μ - 1)) - L.shift ν (z + 1) =
      -latticeNum L μ * fwdDiff (L.shift (ν - μ + 1)) z := by
    rw [latticeDiff_factor, fwdDiff_shift_eq_latticeScale_mul]
    have ha1 : z - (μ - 1) - (z + 1) = -μ := by ring
    have ha2 : z - (μ - 1) + (z + 1) + ν + latticeAsym L =
        2 * z + (ν - μ + 1) + 1 + latticeAsym L := by ring
    rw [ha1, ha2, latticeNum_neg]
    ring
  rw [NonuniformLattice.deltaDiff_def, hdiff, hfac, mul_assoc, mul_comm (fwdDiff _ z), ← mul_assoc,
    mul_div_cancel_right₀ _ hstep]

/-- Proposition `\ref{properties}` (3a), `ℕ`-exponent form (only requiring nonzero step). -/
theorem deltaDiff_genPower_natCast (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ)
    (hstep : fwdDiff (L.shift (ν - n + 1)) z ≠ 0) :
    L.deltaDiff (ν - n + 1) (fun w ↦ genPower L ν s w (n : ℂ)) z =
      -latticeNum L n * genPower L ν s z ((n : ℂ) - 1) := by
  cases n with
  | zero =>
      simp only [Nat.cast_zero, sub_zero, latticeNum_zero, neg_zero, zero_mul, genPower_zero,
        NonuniformLattice.deltaDiff_def, fwdDiff_def, sub_self, zero_div]
  | succ n =>
      have hn : ((n + 1 : ℕ) : ℂ) - 1 = (n : ℂ) := by push_cast; ring
      exact deltaDiff_genPower L ν s z (n + 1 : ℕ) (by simpa using hstep)
        (Or.inl ⟨n, hn⟩) (Or.inl ⟨n, hn⟩)
        (Or.inl fun m hm ↦ by
          rw [hn] at hm
          have hre := congrArg Complex.re hm
          simp only [Complex.natCast_re, Complex.neg_re, Complex.add_re, Complex.one_re,
            Nat.cast_add, Nat.cast_one] at hre
          linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m])
        (Or.inl fun m hm ↦ by
          rw [hn] at hm
          have hre := congrArg Complex.re hm
          simp only [Complex.natCast_re, Complex.neg_re, Complex.add_re, Complex.one_re,
            Nat.cast_add, Nat.cast_one] at hre
          linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m])

/-- Backward-difference dual of Proposition `\ref{properties}` (3a):
`∇_t / ∇x_{ν-μ+1}(t) ([x_ν(s) - x_ν(t)]^{(μ)}) = -[μ]_L [x_ν(s) - x_ν(t - 1)]^{(μ-1)}`. -/
theorem nablaDiff_genPower_right (L : NonuniformLattice) (ν s t μ : ℂ)
    (hstep : bwdDiff (L.shift (ν - μ + 1)) t ≠ 0)
    (h1 : (∃ n : ℕ, μ - 1 = n) ∨ latticeNum L (s + t + ν + latticeAsym L) ≠ 0)
    (h2 : (∃ n : ℕ, μ - 1 = n) ∨ latticeNum L (s - (t - 1) + (μ - 1)) ≠ 0)
    (hneg1 : (∀ n : ℕ, μ - 1 ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift ν s - L.shift ν t ≠ 0)
    (hneg2 : (∀ n : ℕ, μ - 1 ≠ -((n + 1 : ℕ) : ℂ)) ∨
      L.shift ν s - L.shift ν (t - 1 - (μ - 1)) ≠ 0) :
    L.nablaDiff (ν - μ + 1) (fun w ↦ genPower L ν s w μ) t =
      -latticeNum L μ * genPower L ν s (t - 1) (μ - 1) := by
  have hrew : L.nablaDiff (ν - μ + 1) (fun w ↦ genPower L ν s w μ) t =
      L.deltaDiff (ν - μ + 1) (fun w ↦ genPower L ν s w μ) (t - 1) := by
    simp only [NonuniformLattice.nablaDiff_def, NonuniformLattice.deltaDiff_def,
      bwdDiff_eq_fwdDiff_sub_one]
  rw [hrew]
  have hs' : fwdDiff (L.shift (ν - μ + 1)) (t - 1) ≠ 0 := by
    rwa [← bwdDiff_eq_fwdDiff_sub_one]
  refine deltaDiff_genPower L ν s (t - 1) μ hs' ?_ h2 ?_ hneg2
  · simpa [sub_add_cancel] using h1
  · simpa [sub_add_cancel] using hneg1

/-- Proposition `\ref{properties}` (3b):
`-∇_s / ∇x_{ν+1}(s) ([x_{ν+1}(s) - x_{ν+1}(z)]^{(μ)}) = -[μ]_L [x_ν(s) - x_ν(z)]^{(μ-1)}`. -/
theorem nablaDiff_genPower (L : NonuniformLattice) (ν s z μ : ℂ)
    (hstep : bwdDiff (L.shift (ν + 1)) s ≠ 0)
    (h1 : (∃ n : ℕ, μ - 1 = n) ∨
      (latticeNum L (s - z + (μ - 1)) ≠ 0 ∧ latticeNum L (s + z + (ν + 1) + latticeAsym L) ≠ 0))
    (hneg1 : (∀ n : ℕ, μ - 1 ≠ -((n + 1 : ℕ) : ℂ)) ∨
      L.shift (ν - μ + 2) (s - 1) - L.shift (ν - μ + 2) z ≠ 0)
    (hneg2 : (∀ n : ℕ, μ - 1 ≠ -((n + 1 : ℕ) : ℂ)) ∨
      L.shift (ν - μ + 2) (s + μ - 1) - L.shift (ν - μ + 2) z ≠ 0) :
    -L.nablaDiff (ν + 1) (fun w ↦ genPower L (ν + 1) w z μ) s =
      -latticeNum L μ * genPower L ν s z (μ - 1) := by
  have ha1 : (ν + 1) - 1 = ν := by ring
  have ha2 : (ν + 1) - (μ - 1) = ν - μ + 2 := by ring
  have ha3 : s + (μ - 1) = s + μ - 1 := by ring
  have hm1 := genPower_shift_mul_left L (ν + 1) (s - 1) z (μ - 1) (by simpa [ha2] using hneg1)
  have hm2 := genPower_shift_mul_right L (ν + 1) s z (μ - 1) h1
    (by simpa [ha2, ha3] using hneg2)
  rw [ha1, sub_add_cancel] at hm1 hm2
  rw [sub_add_cancel] at hm1
  rw [ha2] at hm1 hm2
  rw [ha3] at hm2
  have hdiff : bwdDiff (fun w ↦ genPower L (ν + 1) w z μ) s =
      (L.shift (ν - μ + 2) (s + μ - 1) - L.shift (ν - μ + 2) (s - 1)) *
        genPower L ν s z (μ - 1) := by
    rw [bwdDiff_def, ← hm2, ← hm1]
    ring
  have hfac : L.shift (ν - μ + 2) (s + μ - 1) - L.shift (ν - μ + 2) (s - 1) =
      latticeNum L μ * bwdDiff (L.shift (ν + 1)) s := by
    rw [latticeDiff_factor, bwdDiff_shift_eq_latticeScale_mul]
    have hx1 : s + μ - 1 - (s - 1) = μ := by ring
    have hx2 : s + μ - 1 + (s - 1) + (ν - μ + 2) + latticeAsym L =
        2 * s + (ν + 1) - 1 + latticeAsym L := by ring
    rw [hx1, hx2]
    ring
  rw [NonuniformLattice.nablaDiff_def, hdiff, hfac]
  field_simp [hstep]

/-- Proposition `\ref{properties}` (3b), `ℕ`-exponent form (only requiring nonzero step). -/
theorem nablaDiff_genPower_natCast (L : NonuniformLattice) (ν s z : ℂ) (n : ℕ)
    (hstep : bwdDiff (L.shift (ν + 1)) s ≠ 0) :
    -L.nablaDiff (ν + 1) (fun w ↦ genPower L (ν + 1) w z (n : ℂ)) s =
      -latticeNum L n * genPower L ν s z ((n : ℂ) - 1) := by
  cases n with
  | zero =>
      simp only [Nat.cast_zero, latticeNum_zero, neg_zero, zero_mul, genPower_zero,
        NonuniformLattice.nablaDiff_def, bwdDiff_def, sub_self, zero_div, neg_zero]
  | succ n =>
      have hn : ((n + 1 : ℕ) : ℂ) - 1 = (n : ℂ) := by push_cast; ring
      refine nablaDiff_genPower L ν s z (n + 1 : ℕ) hstep (Or.inl ⟨n, hn⟩)
        (Or.inl fun m hm ↦ ?_) (Or.inl fun m hm ↦ ?_)
      · rw [hn] at hm
        have hre := congrArg Complex.re hm
        simp only [Complex.natCast_re, Complex.neg_re, Complex.add_re, Complex.one_re,
          Nat.cast_add, Nat.cast_one] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
      · rw [hn] at hm
        have hre := congrArg Complex.re hm
        simp only [Complex.natCast_re, Complex.neg_re, Complex.add_re, Complex.one_re,
          Nat.cast_add, Nat.cast_one] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

/-- Proposition `\ref{properties}` (4a):
`∇_z / ∇x_{ν-μ+1}(z) (1 / [x_ν(s) - x_ν(z)]^{(μ)}) = [μ]_L / [x_ν(s) - x_ν(z)]^{(μ+1)}`. -/
theorem nablaDiff_inv_genPower (L : NonuniformLattice) (ν s z μ : ℂ)
    (hstep : bwdDiff (L.shift (ν - μ + 1)) z ≠ 0)
    (hz0 : genPower L ν s z μ ≠ 0) (hz1 : genPower L ν s (z - 1) μ ≠ 0)
    (hzp : genPower L ν s z (μ + 1) ≠ 0)
    (h1 : (∃ n : ℕ, μ = n) ∨ latticeNum L (s + z + ν + latticeAsym L) ≠ 0)
    (h2 : (∃ n : ℕ, μ = n) ∨ latticeNum L (s - z + μ) ≠ 0)
    (hneg1 : (∀ n : ℕ, μ ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift ν s - L.shift ν z ≠ 0)
    (hneg2 : (∀ n : ℕ, μ ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift ν s - L.shift ν (z - μ) ≠ 0) :
    L.nablaDiff (ν - μ + 1) (fun w ↦ (genPower L ν s w μ)⁻¹) z =
      latticeNum L μ / genPower L ν s z (μ + 1) := by
  have hm1 := genPower_mul_left L ν s z μ h1 hneg1
  have hm2 := genPower_mul_right L ν s z μ h2 hneg2
  have hne1 : L.shift ν s - L.shift ν z ≠ 0 := fun h ↦ hzp (by rw [← hm1, h, zero_mul])
  have hne2 : L.shift ν s - L.shift ν (z - μ) ≠ 0 := fun h ↦ hzp (by rw [← hm2, h, mul_zero])
  have hinv1 : (genPower L ν s (z - 1) μ)⁻¹ =
      (L.shift ν s - L.shift ν z) / genPower L ν s z (μ + 1) := by
    rw [← hm1]
    field_simp [hz1, hne1]
  have hinv2 : (genPower L ν s z μ)⁻¹ =
      (L.shift ν s - L.shift ν (z - μ)) / genPower L ν s z (μ + 1) := by
    rw [← hm2]
    field_simp [hz0, hne2]
  have hdiff : bwdDiff (fun w ↦ (genPower L ν s w μ)⁻¹) z =
      (L.shift ν z - L.shift ν (z - μ)) / genPower L ν s z (μ + 1) := by
    rw [bwdDiff_def, hinv2, hinv1, ← sub_div]
    congr 1
    ring
  have hfac : L.shift ν z - L.shift ν (z - μ) =
      latticeNum L μ * bwdDiff (L.shift (ν - μ + 1)) z := by
    rw [latticeDiff_factor, bwdDiff_shift_eq_latticeScale_mul]
    have hx1 : z - (z - μ) = μ := by ring
    have hx2 : z + (z - μ) + ν + latticeAsym L = 2 * z + (ν - μ + 1) - 1 + latticeAsym L := by
      ring
    rw [hx1, hx2]
    ring
  rw [NonuniformLattice.nablaDiff_def, hdiff, hfac]
  field_simp [hstep, hzp]

/-- Proposition `\ref{properties}` (4b):
`-Δ_s / Δx_{ν-1}(s) (1 / [x_{ν-1}(s) - x_{ν-1}(z)]^{(μ)}) = [μ]_L / [x_ν(s) - x_ν(z)]^{(μ+1)}`. -/
theorem deltaDiff_inv_genPower (L : NonuniformLattice) (ν s z μ : ℂ)
    (hstep : fwdDiff (L.shift (ν - 1)) s ≠ 0)
    (hs0 : genPower L (ν - 1) s z μ ≠ 0) (hs1 : genPower L (ν - 1) (s + 1) z μ ≠ 0)
    (hsp : genPower L ν s z (μ + 1) ≠ 0)
    (h1 : (∃ n : ℕ, μ = n) ∨
      (latticeNum L (s - z + μ) ≠ 0 ∧ latticeNum L (s + z + ν + latticeAsym L) ≠ 0))
    (hneg1 : (∀ n : ℕ, μ ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift (ν - μ) s - L.shift (ν - μ) z ≠ 0)
    (hneg2 : (∀ n : ℕ, μ ≠ -((n + 1 : ℕ) : ℂ)) ∨
      L.shift (ν - μ) (s + μ) - L.shift (ν - μ) z ≠ 0) :
    -L.deltaDiff (ν - 1) (fun w ↦ (genPower L (ν - 1) w z μ)⁻¹) s =
      latticeNum L μ / genPower L ν s z (μ + 1) := by
  have hm1 := genPower_shift_mul_left L ν s z μ hneg1
  have hm2 := genPower_shift_mul_right L ν s z μ h1 hneg2
  have hne1 : L.shift (ν - μ) s - L.shift (ν - μ) z ≠ 0 :=
    fun h ↦ hsp (by rw [← hm1, h, mul_zero])
  have hne2 : L.shift (ν - μ) (s + μ) - L.shift (ν - μ) z ≠ 0 :=
    fun h ↦ hsp (by rw [← hm2, h, zero_mul])
  have hinv1 : (genPower L (ν - 1) (s + 1) z μ)⁻¹ =
      (L.shift (ν - μ) s - L.shift (ν - μ) z) / genPower L ν s z (μ + 1) := by
    rw [← hm1]
    field_simp [hs1, hne1]
  have hinv2 : (genPower L (ν - 1) s z μ)⁻¹ =
      (L.shift (ν - μ) (s + μ) - L.shift (ν - μ) z) / genPower L ν s z (μ + 1) := by
    rw [← hm2]
    field_simp [hs0, hne2]
  have hdiff : fwdDiff (fun w ↦ (genPower L (ν - 1) w z μ)⁻¹) s =
      (L.shift (ν - μ) s - L.shift (ν - μ) (s + μ)) / genPower L ν s z (μ + 1) := by
    rw [fwdDiff_def, hinv1, hinv2, ← sub_div]
    congr 1
    ring
  have hfac : L.shift (ν - μ) s - L.shift (ν - μ) (s + μ) =
      -latticeNum L μ * fwdDiff (L.shift (ν - 1)) s := by
    rw [latticeDiff_factor, fwdDiff_shift_eq_latticeScale_mul]
    have hx1 : s - (s + μ) = -μ := by ring
    have hx2 : s + (s + μ) + (ν - μ) + latticeAsym L =
        2 * s + (ν - 1) + 1 + latticeAsym L := by ring
    rw [hx1, hx2, latticeNum_neg]
    ring
  rw [NonuniformLattice.deltaDiff_def, hdiff, hfac]
  field_simp [hstep, hsp]

end GenPowerProperties

end Papers.arxiv_1910_05130
