module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Coviello Gonzalez, Marek Chrobak, "A
   Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips",
   arXiv:1908.09618, https://arxiv.org/abs/1908.09618. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Dyadic.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dyadic Concentrations, Precision, and Leading Bits

This module formalizes dyadic rational concentrations in `[0, 1]`, their binary precision
`precision` (`prec(c)`), and the leading equal-bit count `leadingBits` (`γ(t)`)
from Sections 1–3 of Coviello Gonzalez and Chrobak (`arXiv:1908.09618`).

## Main definitions

- `Papers.arxiv_1908_09618.IsDyadic`: predicate that a rational number has a power-of-two
  denominator (proved equivalent to membership in `Set.range Dyadic.toRat`).
- `Papers.arxiv_1908_09618.precision`: the binary precision `d` of a concentration `c`.
- `Papers.arxiv_1908_09618.leadingBits`: the number `γ(t)` of equal leading fractional bits
  of `t ∈ (0, 1)` excluding the least-significant `1` bit.

## Main results

- `Papers.arxiv_1908_09618.isDyadic_iff_exists_div_two_pow` and
  `Papers.arxiv_1908_09618.isDyadic_iff_exists_dyadic`: characterizations of dyadic rationals.
- `Papers.arxiv_1908_09618.precision_eq_of_odd_div_two_pow`: uniqueness of `c = a / 2 ^ d`
  with odd `a`.
- `Papers.arxiv_1908_09618.precision_four_mul_sub`: precision drops by `2` in each RPR step.
- `Papers.arxiv_1908_09618.leadingBits_bracket_of_lt_half`: exact dyadic bracket
  `1 / 2 ^ (γ + 1) ≤ t < 1 / 2 ^ γ` for `t < 1 / 2`.
- `Papers.arxiv_1908_09618.leadingBits_le_one_iff`: `γ(t) ≤ 1 ↔ 1 / 4 ≤ t ∧ t ≤ 3 / 4`.
-/

public section

namespace Papers.arxiv_1908_09618

/-- A rational number is *dyadic* if its reduced denominator is a power of `2`. -/
def IsDyadic (c : ℚ) : Prop :=
  ∃ d : ℕ, c.den = 2 ^ d

/-- The binary precision `prec(c)` of a concentration `c`, defined as `⌊log₂ c.den⌋`.
For a dyadic rational `c = a / 2 ^ d` with `a` odd, `precision c = d`. -/
def precision (c : ℚ) : ℕ :=
  Nat.log 2 c.den

/-- The number `γ(t)` of equal leading fractional bits in the binary representation of `t ∈ (0, 1)`,
excluding the least-significant `1` bit. -/
def leadingBits (t : ℚ) : ℕ :=
  precision t - 1 - Nat.log 2 (min t.num.natAbs (2 ^ precision t - t.num.natAbs))

/-- A dyadic rational has denominator equal to `2 ^ precision c`. -/
theorem den_eq_two_pow_precision {c : ℚ} (hc : IsDyadic c) : c.den = 2 ^ precision c := by
  rcases hc with ⟨d, hd⟩
  have hlog : precision c = d := by
    unfold precision
    rw [hd, Nat.log_pow (by decide : 1 < 2)]
  rw [hlog, hd]

/-- Characterization of `IsDyadic` via representation `c = a / 2 ^ d`. -/
theorem isDyadic_iff_exists_div_two_pow (c : ℚ) :
    IsDyadic c ↔ ∃ (a : ℤ) (d : ℕ), c = (a : ℚ) / (2 : ℚ) ^ d := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨c.num, d, ?_⟩
    have hnum := (Rat.num_div_den c).symm
    rw [hd] at hnum
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hnum
  · rintro ⟨a, d, rfl⟩
    have hden_dvd : ((a : ℚ) / (2 : ℚ) ^ d).den ∣ 2 ^ d := by
      have hdiv : ((a : ℚ) / (2 : ℚ) ^ d) = Rat.divInt a ((2 ^ d : ℕ) : ℤ) := by
        rw [Rat.divInt_eq_div]
        norm_cast
      rw [hdiv]
      exact Int.ofNat_dvd.mp (Rat.den_dvd a ((2 ^ d : ℕ) : ℤ))
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hden_dvd with ⟨k, -, hk⟩
    exact ⟨k, hk⟩

private theorem rat_den_of_dyadic (x : Dyadic) : ∃ d : ℕ, x.toRat.den = 2 ^ d := by
  match x with
  | .zero => exact ⟨0, rfl⟩
  | .ofOdd _ (.ofNat k) _ => exact ⟨k, rfl⟩
  | .ofOdd _ (.negSucc _) _ => exact ⟨0, rfl⟩

/-- Bridge to Lean/Mathlib's canonical `Dyadic` type: `c : ℚ` satisfies `IsDyadic c`
if and only if `c` is in the range of `Dyadic.toRat`. -/
theorem isDyadic_iff_exists_dyadic (c : ℚ) :
    IsDyadic c ↔ ∃ x : Dyadic, x.toRat = c := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨Dyadic.ofIntWithPrec c.num d, ?_⟩
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    have hnum := (Rat.num_div_den c).symm
    rw [hd] at hnum
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hnum.symm
  · rintro ⟨x, rfl⟩
    exact rat_den_of_dyadic x

/-- `0` is dyadic. -/
theorem isDyadic_zero : IsDyadic 0 :=
  ⟨0, rfl⟩

/-- `1` is dyadic. -/
theorem isDyadic_one : IsDyadic 1 :=
  ⟨0, rfl⟩

/-- Every integer cast to `ℚ` is dyadic. -/
theorem isDyadic_intCast (a : ℤ) : IsDyadic (a : ℚ) :=
  (isDyadic_iff_exists_div_two_pow _).mpr ⟨a, 0, by simp⟩

/-- Dyadic rationals are closed under addition. -/
theorem IsDyadic.add {x y : ℚ} (hx : IsDyadic x) (hy : IsDyadic y) : IsDyadic (x + y) := by
  rw [isDyadic_iff_exists_div_two_pow] at hx hy ⊢
  rcases hx with ⟨a, d₁, rfl⟩
  rcases hy with ⟨b, d₂, rfl⟩
  refine ⟨a * 2 ^ d₂ + b * 2 ^ d₁, d₁ + d₂, ?_⟩
  push_cast
  have h1 : (2 : ℚ) ^ d₁ ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ d₂ ≠ 0 := by positivity
  field_simp
  ring

/-- Dyadic rationals are closed under negation. -/
theorem IsDyadic.neg {x : ℚ} (hx : IsDyadic x) : IsDyadic (-x) := by
  rw [isDyadic_iff_exists_div_two_pow] at hx ⊢
  rcases hx with ⟨a, d, rfl⟩
  refine ⟨-a, d, ?_⟩
  simp [neg_div]

/-- Dyadic rationals are closed under subtraction. -/
theorem IsDyadic.sub {x y : ℚ} (hx : IsDyadic x) (hy : IsDyadic y) : IsDyadic (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Dyadic rationals are closed under multiplication. -/
theorem IsDyadic.mul {x y : ℚ} (hx : IsDyadic x) (hy : IsDyadic y) : IsDyadic (x * y) := by
  rw [isDyadic_iff_exists_div_two_pow] at hx hy ⊢
  rcases hx with ⟨a, d₁, rfl⟩
  rcases hy with ⟨b, d₂, rfl⟩
  refine ⟨a * b, d₁ + d₂, ?_⟩
  push_cast
  rw [pow_add]
  ring

/-- Dyadic rationals are closed under division by powers of `2`. -/
theorem IsDyadic.div_two_pow {x : ℚ} (hx : IsDyadic x) (k : ℕ) :
    IsDyadic (x / (2 : ℚ) ^ k) := by
  rw [isDyadic_iff_exists_div_two_pow] at hx ⊢
  rcases hx with ⟨a, d, rfl⟩
  refine ⟨a, d + k, ?_⟩
  rw [pow_add, div_div]

/-- Dyadic rationals are closed under `1 - 1` mixing `(x + y) / 2`. -/
theorem IsDyadic.avg {x y : ℚ} (hx : IsDyadic x) (hy : IsDyadic y) :
    IsDyadic ((x + y) / 2) := by
  simpa [pow_one] using (hx.add hy).div_two_pow 1

/-- If `c = a / 2 ^ d` with odd integer `a`, then `c` is dyadic with `precision c = d`
and `c.num = a`, `c.den = 2 ^ d`. -/
theorem num_den_of_odd_div_two_pow {a : ℤ} {d : ℕ} (ha : Odd a) :
    ((a : ℚ) / (2 : ℚ) ^ d).num = a ∧ ((a : ℚ) / (2 : ℚ) ^ d).den = 2 ^ d := by
  have hodd_nat : Odd a.natAbs := by
    rw [Nat.odd_iff]
    rcases ha with ⟨k, rfl⟩
    omega
  have hcop : Nat.Coprime a.natAbs (2 ^ d) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.prime_two.coprime_iff_not_dvd).mpr (by
      intro h2
      rcases h2 with ⟨k, hk⟩
      rcases hodd_nat with ⟨m, hm⟩
      omega)).symm
  let r : ℚ := ⟨a, 2 ^ d, by positivity, hcop⟩
  have hdiv : (a : ℚ) / (2 : ℚ) ^ d = r := by
    have hnum := Rat.num_div_den r
    simpa [r, Nat.cast_pow, Nat.cast_ofNat] using hnum
  rw [hdiv]
  exact ⟨rfl, rfl⟩

/-- Uniqueness of precision: if `c = a / 2 ^ d` for an odd integer `a`, then `IsDyadic c`
and `precision c = d`. -/
theorem precision_eq_of_odd_div_two_pow {c : ℚ} {a : ℤ} {d : ℕ} (ha : Odd a)
    (hc : c = (a : ℚ) / (2 : ℚ) ^ d) : IsDyadic c ∧ precision c = d := by
  subst hc
  have hden := (num_den_of_odd_div_two_pow (a := a) (d := d) ha).2
  refine ⟨⟨d, hden⟩, ?_⟩
  unfold precision
  rw [hden, Nat.log_pow (by decide : 1 < 2)]

/-- Every dyadic concentration `c ∈ (0, 1)` has `precision c ≥ 1`. -/
theorem one_le_precision {c : ℚ} (hc : IsDyadic c) (h0 : 0 < c) (h1 : c < 1) :
    1 ≤ precision c := by
  by_contra hlt
  have h0d : precision c = 0 := by omega
  have hden : c.den = 1 := by
    have := den_eq_two_pow_precision hc
    rw [h0d] at this
    simpa using this
  have hc_int : c = (c.num : ℚ) := by
    have := (Rat.num_div_den c).symm
    rw [hden] at this
    simpa using this
  rw [hc_int] at h0 h1
  have hnum0 : (0 : ℤ) < c.num := by exact_mod_cast h0
  have hnum1 : c.num < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Basic structural properties of the reduced numerator of a dyadic concentration `c ∈ (0, 1)`. -/
theorem dyadic_unit_num_props {c : ℚ} (hc : IsDyadic c) (h0 : 0 < c) (h1 : c < 1) :
    0 < c.num ∧ c.num < (2 : ℤ) ^ precision c ∧ Odd c.num ∧
      c = (c.num : ℚ) / (2 : ℚ) ^ precision c := by
  have hd : 1 ≤ precision c := one_le_precision hc h0 h1
  have hden : c.den = 2 ^ precision c := den_eq_two_pow_precision hc
  have hrepr : c = (c.num : ℚ) / (2 : ℚ) ^ precision c := by
    have := (Rat.num_div_den c).symm
    rw [hden] at this
    simpa [Nat.cast_pow, Nat.cast_ofNat] using this
  have hpos_pow : (0 : ℚ) < (2 : ℚ) ^ precision c := by positivity
  have hnum0 : 0 < c.num := by
    have hq : (0 : ℚ) < (c.num : ℚ) := by
      have h0' := h0
      rw [hrepr, div_pos_iff_of_pos_right hpos_pow] at h0'
      exact h0'
    exact_mod_cast hq
  have hnum1 : c.num < (2 : ℤ) ^ precision c := by
    have hq : (c.num : ℚ) < (2 : ℚ) ^ precision c := by
      have h1' := h1
      rw [hrepr, div_lt_one hpos_pow] at h1'
      exact h1'
    exact_mod_cast hq
  have hodd : Odd c.num := by
    have hcop : Nat.Coprime c.num.natAbs (2 ^ precision c) := by
      rw [← hden]
      exact c.reduced
    have hnot2 : ¬ (2 ∣ c.num.natAbs) := by
      intro h2
      have h2pow : 2 ∣ 2 ^ precision c := dvd_pow_self 2 (by omega)
      have hgcd : 2 ∣ Nat.gcd c.num.natAbs (2 ^ precision c) := Nat.dvd_gcd h2 h2pow
      rw [hcop.gcd_eq_one] at hgcd
      omega
    rw [Int.odd_iff]
    omega
  exact ⟨hnum0, hnum1, hodd, hrepr⟩

/-- Complement `1 - c` preserves binary precision for dyadic `c ∈ (0, 1)`. -/
theorem precision_one_sub {c : ℚ} (hc : IsDyadic c) (h0 : 0 < c) (h1 : c < 1) :
    precision (1 - c) = precision c := by
  rcases dyadic_unit_num_props hc h0 h1 with ⟨_, _, hodd, hrepr⟩
  set d := precision c
  set a := c.num
  have hd : 1 ≤ d := one_le_precision hc h0 h1
  have hcomp : 1 - c = (((2 : ℤ) ^ d - a : ℤ) : ℚ) / (2 : ℚ) ^ d := by
    conv_lhs => rw [hrepr]
    have hpow : (2 : ℚ) ^ d ≠ 0 := by positivity
    push_cast
    field_simp
  have hodd' : Odd ((2 : ℤ) ^ d - a) := by
    have heven : Even ((2 : ℤ) ^ d) := by
      refine ⟨(2 : ℤ) ^ (d - 1), ?_⟩
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    exact heven.sub_odd hodd
  exact (precision_eq_of_odd_div_two_pow hodd' hcomp).2

/-- The numerator of `1 - c` for dyadic `c ∈ (0, 1)` is `2 ^ precision c - c.num`. -/
theorem num_one_sub {c : ℚ} (hc : IsDyadic c) (h0 : 0 < c) (h1 : c < 1) :
    (1 - c).num = (2 : ℤ) ^ precision c - c.num := by
  rcases dyadic_unit_num_props hc h0 h1 with ⟨_, _, hodd, hrepr⟩
  set d := precision c
  set a := c.num
  have hd : 1 ≤ d := one_le_precision hc h0 h1
  have hcomp : 1 - c = (((2 : ℤ) ^ d - a : ℤ) : ℚ) / (2 : ℚ) ^ d := by
    conv_lhs => rw [hrepr]
    have hpow : (2 : ℚ) ^ d ≠ 0 := by positivity
    push_cast
    field_simp
  have hodd' : Odd ((2 : ℤ) ^ d - a) := by
    have heven : Even ((2 : ℤ) ^ d) := by
      refine ⟨(2 : ℤ) ^ (d - 1), ?_⟩
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    exact heven.sub_odd hodd
  rw [hcomp]
  exact (num_den_of_odd_div_two_pow hodd').1

/-- Each RPR step `t ↦ 4 * (t - k / 8)` reduces precision by `2` whenever `precision t ≥ 4`. -/
theorem precision_four_mul_sub {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1)
    (hd : 4 ≤ precision t) (k : ℤ) :
    IsDyadic (4 * (t - (k : ℚ) / 8)) ∧ precision (4 * (t - (k : ℚ) / 8)) = precision t - 2 := by
  rcases dyadic_unit_num_props ht h0 h1 with ⟨_, _, hodd, hrepr⟩
  set d := precision t
  set a := t.num
  have hstep :
      4 * (t - (k : ℚ) / 8) =
        ((a - k * (2 : ℤ) ^ (d - 3) : ℤ) : ℚ) / (2 : ℚ) ^ (d - 2) := by
    conv_lhs => rw [hrepr]
    have hpow2 : (2 : ℚ) ^ d = 4 * (2 : ℚ) ^ (d - 2) := by
      have : d = (d - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hpow3 : (2 : ℚ) ^ (d - 2) = 2 * (2 : ℚ) ^ (d - 3) := by
      have : d - 2 = (d - 3) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hne : (2 : ℚ) ^ (d - 2) ≠ 0 := by positivity
    push_cast
    rw [hpow2]
    field_simp
    rw [hpow3]
    ring
  have hodd' : Odd (a - k * (2 : ℤ) ^ (d - 3)) := by
    have heven : Even (k * (2 : ℤ) ^ (d - 3)) := by
      refine ⟨k * (2 : ℤ) ^ (d - 4), ?_⟩
      have : d - 3 = (d - 4) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    exact hodd.sub_even heven
  exact precision_eq_of_odd_div_two_pow hodd' hstep

/-- Multiplying a dyadic concentration by `2 ^ k` for `k < precision t` reduces precision by `k`. -/
theorem precision_two_pow_mul {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1)
    {k : ℕ} (hk : k < precision t) :
    IsDyadic ((2 : ℚ) ^ k * t) ∧ precision ((2 : ℚ) ^ k * t) = precision t - k := by
  rcases dyadic_unit_num_props ht h0 h1 with ⟨_, _, hodd, hrepr⟩
  set d := precision t
  set a := t.num
  have hstep : (2 : ℚ) ^ k * t = (a : ℚ) / (2 : ℚ) ^ (d - k) := by
    conv_lhs => rw [hrepr]
    have hpow : (2 : ℚ) ^ d = (2 : ℚ) ^ k * (2 : ℚ) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]
    have hne1 : (2 : ℚ) ^ k ≠ 0 := by positivity
    have hne2 : (2 : ℚ) ^ (d - k) ≠ 0 := by positivity
    field_simp
  exact precision_eq_of_odd_div_two_pow hodd hstep

/-- `leadingBits (1 / 2) = 0`. -/
theorem leadingBits_half : leadingBits (1 / 2) = 0 := by
  have hp : precision (1 / 2) = 1 :=
    (precision_eq_of_odd_div_two_pow (a := 1) (d := 1) ⟨0, by norm_num⟩ (by norm_num)).2
  unfold leadingBits
  rw [hp]
  simp

/-- Symmetry of `leadingBits`: `γ(1 - t) = γ(t)` for every dyadic `t ∈ (0, 1)`. -/
theorem leadingBits_one_sub {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1) :
    leadingBits (1 - t) = leadingBits t := by
  rcases dyadic_unit_num_props ht h0 h1 with ⟨hnum0, hnum1, _, _⟩
  set d := precision t
  have hprec : precision (1 - t) = d := precision_one_sub ht h0 h1
  have hnum : (1 - t).num = (2 : ℤ) ^ d - t.num := num_one_sub ht h0 h1
  have h2pow : ((2 ^ d : ℕ) : ℤ) = (2 : ℤ) ^ d := by push_cast; rfl
  have ha_le : t.num.natAbs ≤ 2 ^ d := by omega
  have hnatAbs : (1 - t).num.natAbs = 2 ^ d - t.num.natAbs := by omega
  unfold leadingBits
  rw [hprec, hnatAbs, Nat.sub_sub_self ha_le, min_comm]

/-- `leadingBits t ≤ precision t - 1` for every `t`. -/
theorem leadingBits_le_precision_sub_one (t : ℚ) : leadingBits t ≤ precision t - 1 :=
  Nat.sub_le _ _

/-- `leadingBits t < precision t` for every dyadic `t ∈ (0, 1)`. -/
theorem leadingBits_lt_precision {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1) :
    leadingBits t < precision t := by
  have hd : 1 ≤ precision t := one_le_precision ht h0 h1
  have hle : leadingBits t ≤ precision t - 1 := leadingBits_le_precision_sub_one t
  omega

/-- Exact dyadic bracket for `t < 1 / 2`: `1 / 2 ^ (γ(t) + 1) ≤ t < 1 / 2 ^ γ(t)`, `γ(t) ≥ 1`. -/
theorem leadingBits_bracket_of_lt_half {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t)
    (hhalf : t < 1 / 2) :
    1 ≤ leadingBits t ∧
      1 / (2 : ℚ) ^ (leadingBits t + 1) ≤ t ∧ t < 1 / (2 : ℚ) ^ leadingBits t := by
  have h1 : t < 1 := by linarith
  rcases dyadic_unit_num_props ht h0 h1 with ⟨hnum0, _, _, hrepr⟩
  set d := precision t
  set a := t.num
  set γ := leadingBits t
  have hd : 1 ≤ d := one_le_precision ht h0 h1
  have hnum_lt : a < (2 : ℤ) ^ (d - 1) := by
    have hpow : (2 : ℚ) ^ d = 2 * (2 : ℚ) ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hhalf' := hhalf
    rw [hrepr, hpow] at hhalf'
    have hq : (a : ℚ) < (2 : ℚ) ^ (d - 1) := by
      have hmul : (a : ℚ) / (2 * (2 : ℚ) ^ (d - 1)) * (2 * (2 : ℚ) ^ (d - 1)) <
          1 / 2 * (2 * (2 : ℚ) ^ (d - 1)) :=
        mul_lt_mul_of_pos_right hhalf' (by positivity)
      have hne : (2 : ℚ) ^ (d - 1) ≠ 0 := by positivity
      field_simp at hmul
      linarith
    exact_mod_cast hq
  have h2pow_sub : ((2 ^ (d - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (d - 1) := by push_cast; rfl
  have ha_pos : 0 < a.natAbs := by omega
  have ha_lt : a.natAbs < 2 ^ (d - 1) := by omega
  have hmin : min a.natAbs (2 ^ d - a.natAbs) = a.natAbs := by
    apply min_eq_left
    have hpow2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    omega
  set L := Nat.log 2 a.natAbs
  have hL_lt : L < d - 1 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr ha_lt
  have hgamma : γ = d - 1 - L := by
    change leadingBits t = d - 1 - L
    unfold leadingBits
    exact congrArg (d - 1 - Nat.log 2 ·) hmin
  have hgamma_ge : 1 ≤ γ := by omega
  have h2L_le : 2 ^ L ≤ a.natAbs := Nat.pow_log_le_self 2 (by omega)
  have ha_lt_2L1 : a.natAbs < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hnum_cast : (a : ℚ) = (a.natAbs : ℚ) := by
    have hza : a = (a.natAbs : ℤ) := by omega
    conv_lhs => rw [hza]
    exact Int.cast_natCast a.natAbs
  have hsum : L + (γ + 1) = d := by omega
  have hlow : 1 / (2 : ℚ) ^ (γ + 1) ≤ t := by
    rw [hrepr, hnum_cast]
    have hpow : (2 : ℚ) ^ d = (2 : ℚ) ^ L * (2 : ℚ) ^ (γ + 1) := by
      rw [← pow_add, hsum]
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq : ((2 : ℕ) ^ L : ℚ) ≤ (a.natAbs : ℚ) := by exact_mod_cast h2L_le
    push_cast at hq
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ (γ + 1) by positivity]
  have hhigh : t < 1 / (2 : ℚ) ^ γ := by
    rw [hrepr, hnum_cast]
    have hsum' : (L + 1) + γ = d := by omega
    have hpow : (2 : ℚ) ^ d = (2 : ℚ) ^ (L + 1) * (2 : ℚ) ^ γ := by
      rw [← pow_add, hsum']
    rw [hpow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hq : (a.natAbs : ℚ) < ((2 : ℕ) ^ (L + 1) : ℚ) := by exact_mod_cast ha_lt_2L1
    push_cast at hq
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ γ by positivity]
  exact ⟨hgamma_ge, hlow, hhigh⟩

/-- Exact dyadic bracket for `t > 1 / 2`: `1 / 2 ^ (γ(t) + 1) ≤ 1 - t < 1 / 2 ^ γ(t)`. -/
theorem leadingBits_bracket_of_half_lt {t : ℚ} (ht : IsDyadic t) (hhalf : 1 / 2 < t)
    (h1 : t < 1) :
    1 ≤ leadingBits t ∧
      1 / (2 : ℚ) ^ (leadingBits t + 1) ≤ 1 - t ∧ 1 - t < 1 / (2 : ℚ) ^ leadingBits t := by
  have h0 : 0 < t := by linarith
  have hcomp_dy : IsDyadic (1 - t) := isDyadic_one.sub ht
  have hbr := leadingBits_bracket_of_lt_half hcomp_dy (by linarith) (by linarith)
  rwa [leadingBits_one_sub ht h0 h1] at hbr

/-- `t < 1 / 4` implies `2 ≤ leadingBits t` and `1 / 4 ≤ 2 ^ (γ - 1) * t < 1 / 2`. -/
theorem leadingBits_of_lt_quarter {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (hq : t < 1 / 4) :
    2 ≤ leadingBits t ∧
      1 / 4 ≤ (2 : ℚ) ^ (leadingBits t - 1) * t ∧ (2 : ℚ) ^ (leadingBits t - 1) * t < 1 / 2 := by
  have hbr := leadingBits_bracket_of_lt_half ht h0 (by linarith)
  rcases hbr with ⟨hge1, hlow, hhigh⟩
  have hge2 : 2 ≤ leadingBits t := by
    by_contra hlt
    have heq1 : leadingBits t = 1 := by omega
    rw [heq1] at hlow
    norm_num at hlow
    linarith
  have hpow_hi : (2 : ℚ) ^ leadingBits t = 2 * (2 : ℚ) ^ (leadingBits t - 1) := by
    have : leadingBits t = (leadingBits t - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hpow_lo : (2 : ℚ) ^ (leadingBits t + 1) = 4 * (2 : ℚ) ^ (leadingBits t - 1) := by
    have : leadingBits t + 1 = (leadingBits t - 1) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (leadingBits t - 1) := by positivity
  refine ⟨hge2, ?_, ?_⟩
  · rw [hpow_lo] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow hpos.le
    have hne : (2 : ℚ) ^ (leadingBits t - 1) ≠ 0 := by positivity
    field_simp at hmul
    linarith
  · rw [hpow_hi] at hhigh
    have hmul := mul_lt_mul_of_pos_left hhigh hpos
    have hne : (2 : ℚ) ^ (leadingBits t - 1) ≠ 0 := by positivity
    field_simp at hmul
    linarith

/-- Characterization of the middle interval `[1/4, 3/4]` via `leadingBits t ≤ 1`. -/
theorem leadingBits_le_one_iff {t : ℚ} (ht : IsDyadic t) (h0 : 0 < t) (h1 : t < 1) :
    leadingBits t ≤ 1 ↔ 1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
  constructor
  · intro hle
    constructor
    · by_contra hlt
      push Not at hlt
      have := (leadingBits_of_lt_quarter ht h0 hlt).1
      omega
    · by_contra hgt
      push Not at hgt
      have hcomp := (leadingBits_of_lt_quarter (isDyadic_one.sub ht) (by linarith) (by linarith)).1
      rw [leadingBits_one_sub ht h0 h1] at hcomp
      omega
  · rintro ⟨hlo, hhi⟩
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · have hbr := leadingBits_bracket_of_lt_half ht h0 hlt
      by_contra hgt1
      push Not at hgt1
      have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ leadingBits t := by
        have h2 : (2 : ℕ) ^ 2 ≤ 2 ^ leadingBits t := Nat.pow_le_pow_right (by decide) (by omega)
        have hq : ((2 : ℕ) ^ 2 : ℚ) ≤ ((2 : ℕ) ^ leadingBits t : ℚ) := by exact_mod_cast h2
        norm_num at hq
        exact hq
      have hinv : 1 / (2 : ℚ) ^ leadingBits t ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith [hbr.2.2]
    · rw [leadingBits_half]
      omega
    · have hbr := leadingBits_bracket_of_half_lt ht hgt h1
      by_contra hgt1
      push Not at hgt1
      have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ leadingBits t := by
        have h2 : (2 : ℕ) ^ 2 ≤ 2 ^ leadingBits t := Nat.pow_le_pow_right (by decide) (by omega)
        have hq : ((2 : ℕ) ^ 2 : ℚ) ≤ ((2 : ℕ) ^ leadingBits t : ℚ) := by exact_mod_cast h2
        norm_num at hq
        exact hq
      have hinv : 1 / (2 : ℚ) ^ leadingBits t ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith [hbr.2.2]

/-- Paper example (Section 1): for `t = .00001011₂ = 11/256`, `precision t = 8` and `γ(t) = 4`. -/
theorem leadingBits_example_eleven_over_256 :
    precision (11 / 256) = 8 ∧ leadingBits (11 / 256) = 4 := by
  have hp : precision (11 / 256) = 8 :=
    (precision_eq_of_odd_div_two_pow (a := 11) (d := 8) ⟨5, by norm_num⟩ (by norm_num)).2
  have hnum : ((11 / 256 : ℚ)).num = 11 := by
    have hq : (11 / 256 : ℚ) = ((11 : ℤ) : ℚ) / (2 : ℚ) ^ 8 := by norm_num
    rw [hq]
    exact (num_den_of_odd_div_two_pow (a := 11) (d := 8) ⟨5, by norm_num⟩).1
  refine ⟨hp, ?_⟩
  unfold leadingBits
  rw [hp, hnum]
  have hmin : min (11 : ℤ).natAbs (2 ^ 8 - (11 : ℤ).natAbs) = 11 := by decide
  rw [hmin]
  have hlog : Nat.log 2 11 = 3 := by
    rw [Nat.log_eq_iff (by decide)]
    omega
  omega

/-- Paper example (Section 1): for `t = .1111₂ = 15/16`, `precision t = 4` and `γ(t) = 3`. -/
theorem leadingBits_example_fifteen_over_16 :
    precision (15 / 16) = 4 ∧ leadingBits (15 / 16) = 3 := by
  have hp : precision (15 / 16) = 4 :=
    (precision_eq_of_odd_div_two_pow (a := 15) (d := 4) ⟨7, by norm_num⟩ (by norm_num)).2
  have hnum : ((15 / 16 : ℚ)).num = 15 := by
    have hq : (15 / 16 : ℚ) = ((15 : ℤ) : ℚ) / (2 : ℚ) ^ 4 := by norm_num
    rw [hq]
    exact (num_den_of_odd_div_two_pow (a := 15) (d := 4) ⟨7, by norm_num⟩).1
  refine ⟨hp, ?_⟩
  unfold leadingBits
  rw [hp, hnum]
  have hmin : min (15 : ℤ).natAbs (2 ^ 4 - (15 : ℤ).natAbs) = 1 := by decide
  rw [hmin, Nat.log_one_right]

end Papers.arxiv_1908_09618
