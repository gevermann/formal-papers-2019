module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myunghyun Jung, Donggyun Kim, "Dynamic
   Structures of Monomials on $p$-adic Integers for Small Primes $p$", arXiv:1909.05605,
   https://arxiv.org/abs/1909.05605. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1909_05605.LiftsOdd
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.FinCases
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Foundations for $\mathbb{Z}_5$ and Minimal Decompositions ($m \equiv 0 \pmod 5$)

This module formalizes under standard Lean axioms the $5$-adic foundations and the
$m \equiv 0 \pmod 5$ minimal decompositions from Section 5 of Myunghyun Jung and Donggyun Kim,
*Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`):

1. **Canonical $4$-th root of unity $\mathfrak{i} \in \mathbb{Z}_5$, coset decomposition, and
   $5$-adic LTE laws**: Teichmüller construction of `padicFiveI` ($\mathfrak{i} \equiv 2 \pmod 5$,
   $\mathfrak{i}^2 = -1$, $\mathfrak{i} \equiv 2 + 5 + 2 \cdot 5^2 \pmod{5^3}$), factorization of
   $X^5 - X$ over $\mathbb{Z}_5$, coset decomposition of $\mathbb{Z}_5$ modulo $5$, $5$-adic
   principal-unit power congruences and valuations, monomial iterate and multiplier formulas,
   attracting-basin helpers, and the punctured-ball partition `puncturedSubball`.
2. **Minimal decompositions for $m \equiv 0 \pmod 5$**: complete Fan--Liao minimal decompositions,
   fixed points, periodic points, and exact attracting basins for $m \equiv 0 \pmod{10}$
   (`thm_Z5_mod10_eq_0`), $m \equiv 5 \pmod{20}$ (`thm_Z5_mod20_eq_5`), and
   $m \equiv 15 \pmod{20}$ (`thm_Z5_mod20_eq_15`).

## Main declarations

- `Papers.arxiv_1909_05605.instFactPrimeFive`,
  `Papers.arxiv_1909_05605.padicFiveI`, `Papers.arxiv_1909_05605.padicFiveI_sq`,
  `Papers.arxiv_1909_05605.padicFiveI_pow_three`,
  `Papers.arxiv_1909_05605.padicFiveI_pow_four`,
  `Papers.arxiv_1909_05605.padicFiveI_pow_mod_four`,
  `Papers.arxiv_1909_05605.neg_padicFiveI_pow_mod_four`,
  `Papers.arxiv_1909_05605.isUnit_padicFiveI`,
  `Papers.arxiv_1909_05605.toZMod_padicFiveI`,
  `Papers.arxiv_1909_05605.toZMod_neg_padicFiveI`,
  `Papers.arxiv_1909_05605.toZModPow_three_padicFiveI`,
  `Papers.arxiv_1909_05605.toZModPow_three_neg_padicFiveI`,
  `Papers.arxiv_1909_05605.X_pow_five_sub_X_eq`,
  `Papers.arxiv_1909_05605.ncard_roots_five`,
  `Papers.arxiv_1909_05605.mem_padicBall_five_one_iff_toZMod`,
  `Papers.arxiv_1909_05605.padicBall_padicFiveI_one`,
  `Papers.arxiv_1909_05605.padicBall_neg_padicFiveI_one`,
  `Papers.arxiv_1909_05605.padicBall_neg_one_five_one`,
  `Papers.arxiv_1909_05605.disjoint_padicBall_five_one`,
  `Papers.arxiv_1909_05605.univ_eq_union_padicBall_five_one`,
  `Papers.arxiv_1909_05605.univ_eq_union_padicBall_roots_five`,
  `Papers.arxiv_1909_05605.roots_five_partition`.
- `Papers.arxiv_1909_05605.dvd_one_add_five_pow_mul_pow_five_sub`,
  `Papers.arxiv_1909_05605.dvd_one_add_five_pow_mul_pow_five_pow_sub`,
  `Papers.arxiv_1909_05605.dvd_one_add_five_pow_mul_pow_five_pow_mul_sub`,
  `Papers.arxiv_1909_05605.enatVal_eq_natCast_iff_dvd`,
  `Papers.arxiv_1909_05605.enatVal_one_add_five_pow_mul_pow_five_pow_mul_sub_one`,
  `Papers.arxiv_1909_05605.monomialPoly_polyIterate`,
  `Papers.arxiv_1909_05605.cycleMultiplier_monomialPoly`,
  `Papers.arxiv_1909_05605.attractingBasin_monomialMap_zero`,
  `Papers.arxiv_1909_05605.disjoint_attractingBasin_of_isClosed_disjoint`,
  `Papers.arxiv_1909_05605.puncturedSubball`,
  `Papers.arxiv_1909_05605.enatVal_sub_eq_of_mem_puncturedSubball`,
  `Papers.arxiv_1909_05605.pairwise_disjoint_puncturedSubball`,
  `Papers.arxiv_1909_05605.biUnion_puncturedSubball`.
- `Papers.arxiv_1909_05605.thm_Z5_mod10_eq_0`,
  `Papers.arxiv_1909_05605.thm_Z5_mod20_eq_5`,
  `Papers.arxiv_1909_05605.thm_Z5_mod20_eq_15`.

## Source correspondence

- Section 5, introductory factorization of $x^5 - x$ over $\mathbb{Z}_5$: `padicFiveI`,
  `padicFiveI_sq`, `toZMod_padicFiveI`, `toZModPow_three_padicFiveI`,
  `toZModPow_three_neg_padicFiveI`, `X_pow_five_sub_X_eq`.
- Section 5, Theorem 5.1 (1)--(3): `thm_Z5_mod10_eq_0`, `thm_Z5_mod20_eq_5`,
  `thm_Z5_mod20_eq_15`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-- Primality of $5$, scoped to `Papers.arxiv_1909_05605`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Canonical Root $\mathfrak{i} \in \mathbb{Z}_5$, Coset Decomposition, and $5$-adic LTE -/

section PadicFiveIAndLTE

/-- The canonical $4$-th root of unity $\mathfrak{i} \in \mathbb{Z}_5$ satisfying
$\mathfrak{i}^2 = -1$ and $\mathfrak{i} \equiv 2 \pmod 5$, defined as the Teichmüller
representative of $2 \in \mathbb{Z}_5^\times$. -/
noncomputable def padicFiveI : ℤ_[5] :=
  (((TauCeti.padicIntUnitsEquivProd 5
    (PadicInt.isUnit_natCast_iff.mpr (by decide : ¬ 5 ∣ 2)).unit).1 : ℤ_[5]ˣ) : ℤ_[5])

lemma padicFiveI_def :
    padicFiveI =
      (((TauCeti.padicIntUnitsEquivProd 5
        (PadicInt.isUnit_natCast_iff.mpr (by decide : ¬ 5 ∣ 2)).unit).1 : ℤ_[5]ˣ) : ℤ_[5]) := rfl

/-- The Teichmüller element `padicFiveI` is a unit in $\mathbb{Z}_5$. -/
theorem isUnit_padicFiveI : IsUnit padicFiveI :=
  ((TauCeti.padicIntUnitsEquivProd 5
    (PadicInt.isUnit_natCast_iff.mpr (by decide : ¬ 5 ∣ 2)).unit).1 : ℤ_[5]ˣ).isUnit

/-- Reduction of `padicFiveI` modulo $5$ equals $2 \in \mathrm{ZMod}\,5$. -/
@[simp]
theorem toZMod_padicFiveI : PadicInt.toZMod padicFiveI = 2 := by
  rw [padicFiveI_def, TauCeti.toZMod_padicIntUnitsEquivProd_apply_fst, IsUnit.unit_spec,
    map_natCast]
  rfl

/-- Reduction of `-padicFiveI` modulo $5$ equals $3 \in \mathrm{ZMod}\,5$. -/
theorem toZMod_neg_padicFiveI : PadicInt.toZMod (-padicFiveI) = 3 := by
  rw [map_neg, toZMod_padicFiveI]
  decide

/-- `padicFiveI` is a $4$-th root of unity in $\mathbb{Z}_5$: $\mathfrak{i}^4 = 1$. -/
@[simp]
theorem padicFiveI_pow_four : padicFiveI ^ 4 = 1 := by
  rw [padicFiveI_def]
  set ζ := (TauCeti.padicIntUnitsEquivProd 5
    (PadicInt.isUnit_natCast_iff.mpr (by decide : ¬ 5 ∣ 2)).unit).1
  have hmem : (ζ : ℤ_[5]ˣ) ^ (5 - 1) = 1 := (mem_rootsOfUnity (5 - 1) (ζ : ℤ_[5]ˣ)).mp ζ.2
  have hval := congrArg (Units.val : ℤ_[5]ˣ → ℤ_[5]) hmem
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hval

/-- `padicFiveI` is a square root of $-1$ in $\mathbb{Z}_5$: $\mathfrak{i}^2 = -1$. -/
@[simp]
theorem padicFiveI_sq : padicFiveI ^ 2 = -1 := by
  have hmul : (padicFiveI ^ 2 - 1) * (padicFiveI ^ 2 + 1) = 0 := by
    calc (padicFiveI ^ 2 - 1) * (padicFiveI ^ 2 + 1)
      _ = padicFiveI ^ 4 - 1 := by ring
      _ = 0 := by rw [padicFiveI_pow_four, sub_self]
  have hne : padicFiveI ^ 2 - 1 ≠ 0 := fun h0 ↦ by
    have hm := congrArg PadicInt.toZMod h0
    simp only [map_sub, map_pow, map_one, map_zero, toZMod_padicFiveI] at hm
    exact (by decide : ((2 : ZMod 5) ^ 2 - 1) ≠ 0) hm
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left hne)

/-- Cubing `padicFiveI` negates it: $\mathfrak{i}^3 = -\mathfrak{i}$. -/
theorem padicFiveI_pow_three : padicFiveI ^ 3 = -padicFiveI := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, padicFiveI_sq, pow_one, neg_one_mul]

/-- Raising `padicFiveI` to any exponent $n$ depends only on $n \bmod 4$. -/
theorem padicFiveI_pow_mod_four (n : ℕ) : padicFiveI ^ n = padicFiveI ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, padicFiveI_pow_four, one_pow, one_mul]

/-- Raising `-padicFiveI` to any exponent $n$ depends only on $n \bmod 4$. -/
theorem neg_padicFiveI_pow_mod_four (n : ℕ) : (-padicFiveI) ^ n = (-padicFiveI) ^ (n % 4) := by
  have h4 : (-padicFiveI) ^ 4 = 1 := by
    rw [even_iff_two_dvd.mpr (by decide : 2 ∣ 4) |>.neg_pow, padicFiveI_pow_four]
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h4, one_pow, one_mul]

/-- First three $5$-adic digits of $\mathfrak{i}$:
$\mathfrak{i} \equiv 2 + 5 + 2 \cdot 5^2 \pmod{5^3}$. -/
theorem toZModPow_three_padicFiveI : PadicInt.toZModPow 3 padicFiveI = 2 + 5 + 2 * 5 ^ 2 := by
  have hprod : (padicFiveI - 57) * (padicFiveI + 57) = (5 : ℤ_[5]) ^ 3 * (-26) := by
    calc (padicFiveI - 57) * (padicFiveI + 57)
      _ = padicFiveI ^ 2 - 3249 := by ring
      _ = -1 - 3249 := by rw [padicFiveI_sq]
      _ = (5 : ℤ_[5]) ^ 3 * (-26) := by norm_num
  have hu : IsUnit (padicFiveI + 57) := by
    by_contra hnu
    have hdvd : (5 : ℤ_[5]) ∣ padicFiveI + 57 := PadicInt.not_isUnit_iff_dvd.mp hnu
    have h0 : PadicInt.toZMod (padicFiveI + 57) = 0 :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdvd
    have h4 : PadicInt.toZMod (padicFiveI + 57) = 4 := by
      simp only [map_add, toZMod_padicFiveI, map_ofNat]
      decide
    exact (by decide : (4 : ZMod 5) ≠ 0) (h4.symm.trans h0)
  have hdvd3 : (5 : ℤ_[5]) ^ 3 ∣ padicFiveI - 57 :=
    hu.dvd_mul_right.mp ⟨-26, hprod⟩
  have heq : PadicInt.toZModPow 3 padicFiveI = PadicInt.toZModPow 3 (57 : ℤ_[5]) :=
    ((PadicInt.toZModPow_eq_iff_dvd_sub 3).mpr (by simpa using hdvd3)).symm
  rw [heq, map_ofNat]
  decide

/-- First three $5$-adic digits of $-\mathfrak{i}$:
$-\mathfrak{i} \equiv 3 + 3 \cdot 5 + 2 \cdot 5^2 \pmod{5^3}$. -/
theorem toZModPow_three_neg_padicFiveI :
    PadicInt.toZModPow 3 (-padicFiveI) = 3 + 3 * 5 + 2 * 5 ^ 2 := by
  rw [map_neg, toZModPow_three_padicFiveI]
  decide

/-- Linear factorization of $X^5 - X$ over $\mathbb{Z}_5$ into its five Teichmüller factors:
$X^5 - X = X (X - 1) (X + 1) (X - \mathfrak{i}) (X + \mathfrak{i})$. -/
theorem X_pow_five_sub_X_eq :
    (X : ℤ_[5][X]) ^ 5 - X =
      X * (X - 1) * (X + 1) * (X - C padicFiveI) * (X + C padicFiveI) := by
  have hquad : (X - C padicFiveI) * (X + C padicFiveI) = (X : ℤ_[5][X]) ^ 2 + 1 := by
    calc (X - C padicFiveI) * (X + C padicFiveI)
      _ = X ^ 2 - C (padicFiveI ^ 2) := by rw [map_pow]; ring
      _ = X ^ 2 + 1 := by rw [padicFiveI_sq, map_neg, map_one, sub_neg_eq_add]
  rw [mul_assoc (X * (X - 1) * (X + 1)), hquad]
  ring

private lemma ne_of_toZMod_five_ne {x y : ℤ_[5]} (h : PadicInt.toZMod x ≠ PadicInt.toZMod y) :
    x ≠ y :=
  fun hxy ↦ h (congrArg PadicInt.toZMod hxy)

/-- Distinctness of the five Teichmüller roots $\{0, 1, -1, \mathfrak{i}, -\mathfrak{i}\}$ in
$\mathbb{Z}_5$, expressed via exact set cardinality $5$. -/
theorem ncard_roots_five :
    ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5]).ncard = 5 := by
  have h01 : (0 : ℤ_[5]) ≠ 1 := zero_ne_one
  have h0n1 : (0 : ℤ_[5]) ≠ -1 :=
    ne_of_toZMod_five_ne (by rw [map_zero, map_neg, map_one]; decide)
  have h0i : (0 : ℤ_[5]) ≠ padicFiveI :=
    ne_of_toZMod_five_ne (by rw [map_zero, toZMod_padicFiveI]; decide)
  have h0ni : (0 : ℤ_[5]) ≠ -padicFiveI :=
    ne_of_toZMod_five_ne (by rw [map_zero, toZMod_neg_padicFiveI]; decide)
  have h1n1 : (1 : ℤ_[5]) ≠ -1 :=
    ne_of_toZMod_five_ne (by rw [map_one, map_neg, map_one]; decide)
  have h1i : (1 : ℤ_[5]) ≠ padicFiveI :=
    ne_of_toZMod_five_ne (by rw [map_one, toZMod_padicFiveI]; decide)
  have h1ni : (1 : ℤ_[5]) ≠ -padicFiveI :=
    ne_of_toZMod_five_ne (by rw [map_one, toZMod_neg_padicFiveI]; decide)
  have hn1i : (-1 : ℤ_[5]) ≠ padicFiveI :=
    ne_of_toZMod_five_ne (by rw [map_neg, map_one, toZMod_padicFiveI]; decide)
  have hn1ni : (-1 : ℤ_[5]) ≠ -padicFiveI :=
    ne_of_toZMod_five_ne (by rw [map_neg, map_one, toZMod_neg_padicFiveI]; decide)
  have hini : padicFiveI ≠ -padicFiveI :=
    ne_of_toZMod_five_ne (by rw [toZMod_padicFiveI, toZMod_neg_padicFiveI]; decide)
  rw [Set.ncard_insert_of_notMem (by simp [h01, h0n1, h0i, h0ni]),
    Set.ncard_insert_of_notMem (by simp [h1n1, h1i, h1ni]),
    Set.ncard_insert_of_notMem (by simp [hn1i, hn1ni]),
    Set.ncard_pair hini]

/-- Membership in a level-$1$ $5$-adic ball `padicBall 5 c 1` is equivalent to equality modulo
$5$. -/
theorem mem_padicBall_five_one_iff_toZMod {x c : ℤ_[5]} :
    x ∈ padicBall 5 c 1 ↔ PadicInt.toZMod x = PadicInt.toZMod c := by
  rw [mem_padicBall_iff, pow_one, ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, sub_eq_zero]

/-- The level-$1$ ball centered at $\mathfrak{i}$ equals $2 + 5\mathbb{Z}_5$. -/
theorem padicBall_padicFiveI_one : padicBall 5 padicFiveI 1 = padicBall 5 2 1 := by
  refine padicBall_eq_of_mem ?_
  rw [mem_padicBall_five_one_iff_toZMod, toZMod_padicFiveI, map_ofNat]

/-- The level-$1$ ball centered at $-\mathfrak{i}$ equals $3 + 5\mathbb{Z}_5$. -/
theorem padicBall_neg_padicFiveI_one : padicBall 5 (-padicFiveI) 1 = padicBall 5 3 1 := by
  refine padicBall_eq_of_mem ?_
  rw [mem_padicBall_five_one_iff_toZMod, toZMod_neg_padicFiveI, map_ofNat]

/-- The level-$1$ ball centered at $-1 \in \mathbb{Z}_5$ equals $4 + 5\mathbb{Z}_5$. -/
theorem padicBall_neg_one_five_one : padicBall 5 (-1) 1 = padicBall 5 4 1 := by
  refine padicBall_eq_of_mem ?_
  rw [mem_padicBall_five_one_iff_toZMod, map_neg, map_one, map_ofNat]
  decide

/-- Level-$1$ $5$-adic balls with distinct residue centers modulo $5$ are disjoint. -/
theorem disjoint_padicBall_five_one {c₁ c₂ : ℤ_[5]}
    (hne : PadicInt.toZMod c₁ ≠ PadicInt.toZMod c₂) :
    Disjoint (padicBall 5 c₁ 1) (padicBall 5 c₂ 1) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_padicBall_five_one_iff_toZMod] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- Coset decomposition of $\mathbb{Z}_5$ into the five standard level-$1$ residue balls
$0 + 5\mathbb{Z}_5, \dots, 4 + 5\mathbb{Z}_5$. -/
theorem univ_eq_union_padicBall_five_one :
    padicBall 5 0 1 ∪ padicBall 5 1 1 ∪ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1 =
      Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_padicBall_five_one_iff_toZMod, map_zero,
    map_one, map_ofNat]
  have hr : PadicInt.toZMod x = 0 ∨ PadicInt.toZMod x = 1 ∨ PadicInt.toZMod x = 2 ∨
      PadicInt.toZMod x = 3 ∨ PadicInt.toZMod x = 4 := by
    generalize PadicInt.toZMod x = r
    revert r
    decide
  tauto

/-- Coset decomposition of $\mathbb{Z}_5$ into the five Teichmüller level-$1$ balls around
$0, 1, -1, \mathfrak{i}, -\mathfrak{i}$. -/
theorem univ_eq_union_padicBall_roots_five :
    padicBall 5 0 1 ∪ padicBall 5 1 1 ∪ padicBall 5 (-1) 1 ∪
        padicBall 5 padicFiveI 1 ∪ padicBall 5 (-padicFiveI) 1 = Set.univ := by
  rw [padicBall_neg_one_five_one, padicBall_padicFiveI_one, padicBall_neg_padicFiveI_one,
    ← univ_eq_union_padicBall_five_one]
  ext x
  simp only [Set.mem_union]
  tauto

/-- Single-step $5$-adic lifting-the-exponent congruence: for $r \ge 1$ and $w \in \mathbb{Z}_5$,
$(1 + 5^r w)^5 \equiv 1 + 5^{r+1} w \pmod{5^{r+2}}$. -/
theorem dvd_one_add_five_pow_mul_pow_five_sub {r : ℕ} (hr : 1 ≤ r) (w : ℤ_[5]) :
    (5 : ℤ_[5]) ^ (r + 2) ∣
      (1 + (5 : ℤ_[5]) ^ r * w) ^ 5 - (1 + (5 : ℤ_[5]) ^ (r + 1) * w) := by
  let y : ℤ_[5] := (5 : ℤ_[5]) ^ r * w
  have hexp : (1 + y) ^ 5 - (1 + (5 : ℤ_[5]) ^ (r + 1) * w) =
      (5 : ℤ_[5]) ^ (2 * r + 1) * (w ^ 2 * (2 + 2 * y + y ^ 2)) +
        (5 : ℤ_[5]) ^ (5 * r) * w ^ 5 := by
    dsimp only [y]
    rw [pow_succ, show 2 * r + 1 = r + r + 1 by omega, pow_succ, pow_add,
      show 5 * r = r * 5 by ring, pow_mul]
    ring
  rw [hexp]
  exact dvd_add
    (dvd_mul_of_dvd_left (pow_dvd_pow (5 : ℤ_[5]) (by omega : r + 2 ≤ 2 * r + 1)) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow (5 : ℤ_[5]) (by omega : r + 2 ≤ 5 * r)) _)

/-- Prime-power $5$-adic lifting-the-exponent congruence: for $r \ge 1$, $w \in \mathbb{Z}_5$, and
$t \in \mathbb{N}$, $(1 + 5^r w)^{5^t} \equiv 1 + 5^{r+t} w \pmod{5^{r+t+1}}$. -/
theorem dvd_one_add_five_pow_mul_pow_five_pow_sub {r : ℕ} (hr : 1 ≤ r) (w : ℤ_[5]) (t : ℕ) :
    (5 : ℤ_[5]) ^ (r + t + 1) ∣
      (1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t) - (1 + (5 : ℤ_[5]) ^ (r + t) * w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨u, hu⟩
    have hbase : (1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t) =
        1 + (5 : ℤ_[5]) ^ (r + t) * (w + (5 : ℤ_[5]) * u) := by
      calc (1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t)
        _ = (1 + (5 : ℤ_[5]) ^ (r + t) * w) + (5 : ℤ_[5]) ^ (r + t + 1) * u :=
          eq_add_of_sub_eq' hu
        _ = 1 + (5 : ℤ_[5]) ^ (r + t) * (w + (5 : ℤ_[5]) * u) := by rw [pow_succ]; ring
    rw [pow_succ 5 t, pow_mul, hbase]
    have hstep := dvd_one_add_five_pow_mul_pow_five_sub (by omega : 1 ≤ r + t)
      (w + (5 : ℤ_[5]) * u)
    rcases hstep with ⟨v, hv⟩
    refine ⟨v + u, ?_⟩
    have hlin : (1 + (5 : ℤ_[5]) ^ (r + t + 1) * (w + (5 : ℤ_[5]) * u)) -
        (1 + (5 : ℤ_[5]) ^ (r + (t + 1)) * w) = (5 : ℤ_[5]) ^ (r + (t + 1) + 1) * u := by
      rw [show r + (t + 1) = r + t + 1 by omega, pow_succ (5 : ℤ_[5]) (r + t + 1)]
      ring
    rw [show r + t + 2 = r + (t + 1) + 1 by omega] at hv
    linear_combination hv + hlin

/-- General $5$-adic lifting-the-exponent congruence: for $r \ge 1$, $w \in \mathbb{Z}_5$, and
$t, k \in \mathbb{N}$,
$(1 + 5^r w)^{5^t k} \equiv 1 + k \cdot 5^{r+t} w \pmod{5^{r+t+1}}$. -/
theorem dvd_one_add_five_pow_mul_pow_five_pow_mul_sub {r : ℕ} (hr : 1 ≤ r) (w : ℤ_[5])
    (t k : ℕ) :
    (5 : ℤ_[5]) ^ (r + t + 1) ∣
      (1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t * k) -
        (1 + (k : ℤ_[5]) * (5 : ℤ_[5]) ^ (r + t) * w) := by
  rcases dvd_one_add_five_pow_mul_pow_five_pow_sub hr w t with ⟨u, hu⟩
  let z : ℤ_[5] := w + (5 : ℤ_[5]) * u
  have hbase : (1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t) = 1 + (5 : ℤ_[5]) ^ (r + t) * z := by
    dsimp only [z]
    calc (1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t)
      _ = (1 + (5 : ℤ_[5]) ^ (r + t) * w) + (5 : ℤ_[5]) ^ (r + t + 1) * u :=
        eq_add_of_sub_eq' hu
      _ = 1 + (5 : ℤ_[5]) ^ (r + t) * (w + (5 : ℤ_[5]) * u) := by rw [pow_succ]; ring
  rw [pow_mul, hbase]
  have hk_step : (5 : ℤ_[5]) ^ (r + t + 1) ∣
      (1 + (5 : ℤ_[5]) ^ (r + t) * z) ^ k - (1 + (k : ℤ_[5]) * ((5 : ℤ_[5]) ^ (r + t) * z)) := by
    have hsq := Ideal.mem_span_singleton.mp
      (Ideal.one_add_mul_pow_sub_mem_span_sq ((5 : ℤ_[5]) ^ (r + t)) z k)
    rw [← pow_mul] at hsq
    exact (pow_dvd_pow (5 : ℤ_[5]) (by omega : r + t + 1 ≤ (r + t) * 2)).trans hsq
  rcases hk_step with ⟨v, hv⟩
  refine ⟨v + (k : ℤ_[5]) * u, ?_⟩
  have hrem : (1 + (k : ℤ_[5]) * ((5 : ℤ_[5]) ^ (r + t) * z)) -
      (1 + (k : ℤ_[5]) * (5 : ℤ_[5]) ^ (r + t) * w) =
      (5 : ℤ_[5]) ^ (r + t + 1) * ((k : ℤ_[5]) * u) := by
    dsimp only [z]
    rw [pow_succ]
    ring
  linear_combination hv + hrem

/-- Exact extended-natural $p$-adic valuation characterization via divisibility by $p^n$ and
non-divisibility by $p^{n+1}$. -/
theorem enatVal_eq_natCast_iff_dvd {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ} :
    PadicInt.enatVal x = (n : ℕ∞) ↔
      (p : ℤ_[p]) ^ n ∣ x ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x := by
  rw [← PadicInt.le_enatVal_iff_pow_dvd, ← PadicInt.le_enatVal_iff_pow_dvd]
  cases PadicInt.enatVal x with
  | top => simp
  | coe m =>
    exact ⟨fun h ↦ by
        have hm : m = n := by exact_mod_cast h
        rw [hm]
        exact ⟨le_rfl, fun hlt ↦ by
          have hle : n + 1 ≤ n := by exact_mod_cast hlt
          omega⟩,
      fun ⟨h1, h2⟩ ↦ by
        have hm1 : n ≤ m := by exact_mod_cast h1
        have hm2 : ¬ n + 1 ≤ m := fun hlt ↦ h2 (by exact_mod_cast hlt)
        have hm : m = n := by omega
        rw [hm]⟩

/-- Exact $5$-adic valuation of $(1 + 5^r w)^{5^t k} - 1$ for $r \ge 1$, $5 \nmid k$, and
$5 \nmid w$: $v_5((1 + 5^r w)^{5^t k} - 1) = r + t$. -/
theorem enatVal_one_add_five_pow_mul_pow_five_pow_mul_sub_one {r t k : ℕ} {w : ℤ_[5]}
    (hr : 1 ≤ r) (hk : ¬ 5 ∣ k) (hw : ¬ (5 : ℤ_[5]) ∣ w) :
    PadicInt.enatVal ((1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t * k) - 1) = ((r + t : ℕ) : ℕ∞) := by
  rcases dvd_one_add_five_pow_mul_pow_five_pow_mul_sub hr w t k with ⟨v, hv⟩
  have hfactor : (1 + (5 : ℤ_[5]) ^ r * w) ^ (5 ^ t * k) - 1 =
      (5 : ℤ_[5]) ^ (r + t) * ((k : ℤ_[5]) * w + (5 : ℤ_[5]) * v) := by
    rw [pow_succ] at hv
    linear_combination hv
  rw [enatVal_eq_natCast_iff_dvd, hfactor]
  refine ⟨dvd_mul_right _ _, fun hdvd ↦ ?_⟩
  rw [pow_succ] at hdvd
  have h5ne : (5 : ℤ_[5]) ≠ 0 := by norm_num
  have hdvd_unit : (5 : ℤ_[5]) ∣ (k : ℤ_[5]) * w + (5 : ℤ_[5]) * v :=
    (mul_dvd_mul_iff_left (pow_ne_zero (r + t) h5ne)).mp hdvd
  have hmod0 : PadicInt.toZMod ((k : ℤ_[5]) * w + (5 : ℤ_[5]) * v) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdvd_unit
  have h5z : PadicInt.toZMod (5 : ℤ_[5]) = 0 := by rw [map_ofNat]; decide
  rw [map_add, map_mul, map_mul, h5z, zero_mul, add_zero, map_natCast] at hmod0
  have hk0 : (k : ZMod 5) ≠ 0 := fun h ↦ hk ((ZMod.natCast_eq_zero_iff k 5).mp h)
  have hw0 : PadicInt.toZMod w ≠ 0 :=
    fun h ↦ hw ((PadicInt.toZMod_eq_zero_iff_dvd w).mp h)
  exact hw0 ((mul_eq_zero.mp hmod0).resolve_left hk0)

/-- The $k$-th polynomial iterate of `monomialPoly p m` is `monomialPoly p (m ^ k)`. -/
theorem monomialPoly_polyIterate (p m k : ℕ) [Fact p.Prime] :
    (monomialPoly p m).polyIterate k = monomialPoly p (m ^ k) := by
  induction k with
  | zero => simp [monomialPoly_def]
  | succ k ih =>
    rw [Polynomial.polyIterate_succ, ih, monomialPoly_def, monomialPoly_def, monomialPoly_def,
      Polynomial.X_pow_comp, ← pow_mul, pow_succ]

/-- Explicit closed form for the length-$k$ cycle multiplier of `monomialPoly p m`: for all
$m, k \in \mathbb{N}$, $a_l(x) = m^k x^{m^k - 1}$. -/
theorem cycleMultiplier_monomialPoly (p m k : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    cycleMultiplier (monomialPoly p m) k x = ((m ^ k : ℕ) : ℤ_[p]) * x ^ (m ^ k - 1) := by
  rw [cycleMultiplier_eq_eval_derivative_polyIterate, monomialPoly_polyIterate,
    eval_derivative_monomialPoly]

/-- For every prime $p$ and exponent $m \ge 2$, the attracting basin of $\{0\}$ under
`monomialMap p m` is the maximal ideal $p\mathbb{Z}_p = \mathrm{padicBall}\,p\,0\,1$. -/
theorem attractingBasin_monomialMap_zero (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) :
    attractingBasin (monomialMap p m) {0} = padicBall p 0 1 := by
  refine Subset.antisymm (fun x hx ↦ ?_) (prop_pZp_attracting_basin p hm).2.2.2
  by_contra hxnot
  have hndvd : ¬ (p : ℤ_[p]) ∣ x := by simpa using hxnot
  have hnorm1 : ‖x‖ = 1 :=
    PadicInt.isUnit_iff.mp (not_not.mp (mt PadicInt.not_isUnit_iff_dvd.mp hndvd))
  have htend := (mem_attractingBasin_singleton_iff.mp hx).norm
  rw [norm_zero] at htend
  have hconst : (fun n : ℕ ↦ ‖(monomialMap p m)^[n] x‖) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    rw [monomialMap_iterate, norm_pow, hnorm1, one_pow]
  rw [hconst] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Disjoint closed subsets $A_1, A_2 \subseteq \mathbb{Z}_p$ have disjoint attracting basins under
any self-map $f : \mathbb{Z}_p \to \mathbb{Z}_p$. -/
theorem disjoint_attractingBasin_of_isClosed_disjoint {p : ℕ} [Fact p.Prime] {f : ℤ_[p] → ℤ_[p]}
    {A₁ A₂ : Set ℤ_[p]} (h₁ : IsClosed A₁) (h₂ : IsClosed A₂) (hd : Disjoint A₁ A₂) :
    Disjoint (attractingBasin f A₁) (attractingBasin f A₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_attractingBasin_iff] at hx₁ hx₂
  rcases isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (f^[n] x)) with
    ⟨z₀, -, φ, hφ, hlim⟩
  have hz₁ : Metric.infDist z₀ A₁ = 0 := tendsto_nhds_unique
    (((Metric.continuous_infDist_pt A₁).tendsto z₀).comp hlim) (hx₁.2.comp hφ.tendsto_atTop)
  have hz₂ : Metric.infDist z₀ A₂ = 0 := tendsto_nhds_unique
    (((Metric.continuous_infDist_pt A₂).tendsto z₀).comp hlim) (hx₂.2.comp hφ.tendsto_atTop)
  exact Set.disjoint_left.mp hd ((h₁.mem_iff_infDist_zero hx₁.1).mpr hz₁)
    ((h₂.mem_iff_infDist_zero hx₂.1).mpr hz₂)

/-- Standard level-$(t + l + 1)$ subball $\zeta + 5^{l+1}(i + 1) + 5^{l+2} a + 5^{t+l+1}
\mathbb{Z}_5$ partitioning the punctured ball $(\zeta + 5\mathbb{Z}_5) \setminus \{\zeta\}$ for
$t \ge 1$. -/
noncomputable def puncturedSubball (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    Set ℤ_[5] :=
  padicBall 5
    (ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5]))
    (t + l + 1)

lemma puncturedSubball_def (ζ : ℤ_[5]) (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    puncturedSubball ζ t l a i =
      padicBall 5
        (ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
          (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5]))
        (t + l + 1) := rfl

private lemma digitCode_lt_pow_five {t : ℕ} (ht : 1 ≤ t) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    i.val + 1 + 5 * a.val < 5 ^ t := by
  have hi : i.val < 4 := i.isLt
  have ha : a.val < 5 ^ (t - 1) := a.isLt
  have hpow : 5 ^ t = 5 * 5 ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
  omega

/-- Every element $x \in \mathrm{puncturedSubball}\,\zeta\,t\,l\,a\,i$ (for $t \ge 1$) satisfies
$v_5(x - \zeta) = l + 1$. -/
theorem enatVal_sub_eq_of_mem_puncturedSubball {ζ x : ℤ_[5]} {t l : ℕ} (ht : 1 ≤ t)
    {a : Fin (5 ^ (t - 1))} {i : Fin 4} (hx : x ∈ puncturedSubball ζ t l a i) :
    PadicInt.enatVal (x - ζ) = ((l + 1 : ℕ) : ℕ∞) := by
  let c := ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
    (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
  let n : ℕ := i.val + 1 + 5 * a.val
  have hc_sub : c - ζ = (5 : ℤ_[5]) ^ (l + 1) * (n : ℤ_[5]) := by
    dsimp only [c, n]
    rw [show l + 2 = (l + 1) + 1 by omega, pow_succ]
    push_cast
    ring
  have hn_ndvd : ¬ (5 : ℤ_[5]) ∣ (n : ℤ_[5]) := by
    have hiff := PadicInt.pow_p_dvd_natCast_iff (p := 5) 1 n
    simp only [pow_one, Nat.cast_ofNat] at hiff
    rw [hiff]
    have hi : i.val < 4 := i.isLt
    dsimp only [n]
    omega
  have hn_val : PadicInt.enatVal (n : ℤ_[5]) = 0 := by
    change PadicInt.enatVal (n : ℤ_[5]) = ((0 : ℕ) : ℕ∞)
    rw [enatVal_eq_natCast_iff_dvd]
    simpa using hn_ndvd
  have h5val : PadicInt.enatVal (5 : ℤ_[5]) = 1 := by
    simpa using PadicInt.enatVal_p (p := 5)
  have hc_val : PadicInt.enatVal (c - ζ) = ((l + 1 : ℕ) : ℕ∞) := by
    rw [hc_sub, PadicInt.enatVal_mul, PadicInt.enatVal_pow, h5val, mul_one, hn_val, add_zero]
  have hxc_val : ((t + l + 1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (x - c) := by
    rw [PadicInt.le_enatVal_iff_pow_dvd]
    exact hx
  have hlt : PadicInt.enatVal (c - ζ) < PadicInt.enatVal (x - c) := by
    rw [hc_val]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : l + 1 < t + l + 1)) hxc_val
  rw [show x - ζ = (c - ζ) + (x - c) by ring,
    PadicInt.enatVal_add_eq_min_of_ne hlt.ne, min_eq_left hlt.le, hc_val]

/-- For $t \ge 1$ and $\zeta \in \mathbb{Z}_5$, the subballs `puncturedSubball ζ t l a i` are
pairwise disjoint across $(l, a, i) \in \mathbb{N} \times \mathrm{Fin}(5^{t-1}) \times
\mathrm{Fin}\,4$. -/
theorem pairwise_disjoint_puncturedSubball (ζ : ℤ_[5]) {t : ℕ} (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (5 ^ (t - 1)) × Fin 4 ↦
      Disjoint (puncturedSubball ζ t p.1 p.2.1 p.2.2)
        (puncturedSubball ζ t q.1 q.2.1 q.2.2)) := by
  rintro ⟨l₁, a₁, i₁⟩ ⟨l₂, a₂, i₂⟩ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hl_eq : l₁ = l₂ := by
    have hv₁ := enatVal_sub_eq_of_mem_puncturedSubball ht hx₁
    have hv₂ := enatVal_sub_eq_of_mem_puncturedSubball ht hx₂
    have hsucc : l₁ + 1 = l₂ + 1 := by exact_mod_cast hv₁.symm.trans hv₂
    omega
  subst hl_eq
  rw [puncturedSubball_def, mem_padicBall_iff] at hx₁ hx₂
  let n₁ : ℕ := i₁.val + 1 + 5 * a₁.val
  let n₂ : ℕ := i₂.val + 1 + 5 * a₂.val
  have hdiff : (5 : ℤ_[5]) ^ (t + l₁ + 1) ∣
      (5 : ℤ_[5]) ^ (l₁ + 1) * ((n₁ : ℤ_[5]) - (n₂ : ℤ_[5])) := by
    have hd₁ : (5 : ℤ_[5]) ^ (t + l₁ + 1) ∣
        x - (ζ + (5 : ℤ_[5]) ^ (l₁ + 1) * (n₁ : ℤ_[5])) := by
      convert hx₁ using 2
      dsimp only [n₁]
      rw [show l₁ + 2 = (l₁ + 1) + 1 by omega, pow_succ]
      push_cast; ring
    have hd₂ : (5 : ℤ_[5]) ^ (t + l₁ + 1) ∣
        x - (ζ + (5 : ℤ_[5]) ^ (l₁ + 1) * (n₂ : ℤ_[5])) := by
      convert hx₂ using 2
      dsimp only [n₂]
      rw [show l₁ + 2 = (l₁ + 1) + 1 by omega, pow_succ]
      push_cast; ring
    convert dvd_sub hd₂ hd₁ using 1
    ring
  rw [show t + l₁ + 1 = (l₁ + 1) + t by omega, pow_add] at hdiff
  have h5ne : (5 : ℤ_[5]) ≠ 0 := by norm_num
  have hdvd_t : (5 : ℤ_[5]) ^ t ∣ (n₁ : ℤ_[5]) - (n₂ : ℤ_[5]) :=
    (mul_dvd_mul_iff_left (pow_ne_zero (l₁ + 1) h5ne)).mp hdiff
  have hmod_eq : (n₁ : ZMod (5 ^ t)) = (n₂ : ZMod (5 ^ t)) := by
    have hto := (PadicInt.toZModPow_eq_iff_dvd_sub t).mpr hdvd_t
    simpa only [map_natCast] using hto.symm
  have hval_eq := congrArg ZMod.val hmod_eq
  have : NeZero (5 ^ t) := ⟨pow_ne_zero t (by decide)⟩
  rw [ZMod.val_natCast_of_lt (digitCode_lt_pow_five ht a₁ i₁),
    ZMod.val_natCast_of_lt (digitCode_lt_pow_five ht a₂ i₂)] at hval_eq
  have hi₁ : i₁.val < 4 := i₁.isLt
  have hi₂ : i₂.val < 4 := i₂.isLt
  have hi_eq : i₁ = i₂ := Fin.ext (by omega)
  have ha_eq : a₁ = a₂ := Fin.ext (by omega)
  exact hne (by subst hi_eq ha_eq; rfl)

/-- For $t \ge 1$ and $\zeta \in \mathbb{Z}_5$, the union of `puncturedSubball ζ t l a i` over
$(l, a, i)$ equals the punctured level-$1$ ball $(\zeta + 5\mathbb{Z}_5) \setminus \{\zeta\}$. -/
theorem biUnion_puncturedSubball (ζ : ℤ_[5]) {t : ℕ} (ht : 1 ≤ t) :
    (⋃ (l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4), puncturedSubball ζ t l a i) =
      padicBall 5 ζ 1 \ {ζ} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hxB, hxne⟩ ↦ ?_)
  · simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨l, a, i, hxl⟩
    have hv := enatVal_sub_eq_of_mem_puncturedSubball ht hxl
    refine ⟨?_, ?_⟩
    · rw [mem_padicBall_iff_enatVal, hv]
      exact_mod_cast (by omega : 1 ≤ l + 1)
    · rw [Set.mem_singleton_iff]
      intro hxz
      rw [hxz, sub_self, PadicInt.enatVal_zero] at hv
      exact ENat.natCast_ne_top _ hv.symm
  · rw [Set.mem_singleton_iff] at hxne
    have hne0 : x - ζ ≠ 0 := sub_ne_zero.mpr hxne
    have hge1 : (1 : ℕ∞) ≤ PadicInt.enatVal (x - ζ) := mem_padicBall_iff_enatVal.mp hxB
    have hne_top : PadicInt.enatVal (x - ζ) ≠ ⊤ := (PadicInt.enatVal_ne_top_iff _).mpr hne0
    let v : ℕ := (PadicInt.enatVal (x - ζ)).toNat
    have hv_eq : PadicInt.enatVal (x - ζ) = (v : ℕ∞) := (ENat.natCast_toNat hne_top).symm
    have hv1 : 1 ≤ v := by exact_mod_cast (hv_eq ▸ hge1)
    let l : ℕ := v - 1
    have hvl : v = l + 1 := (Nat.sub_add_cancel hv1).symm
    rw [hvl] at hv_eq
    rcases enatVal_eq_natCast_iff_dvd.mp hv_eq with ⟨hdvd_l1, hndvd_l2⟩
    let u : ℤ_[5] := divideByPPow 5 (l + 1) (x - ζ)
    have hu_mul : (5 : ℤ_[5]) ^ (l + 1) * u = x - ζ := pow_mul_divideByPPow hdvd_l1
    have hu_ndvd : ¬ (5 : ℤ_[5]) ∣ u := fun hdu ↦ hndvd_l2 <| by
      rw [pow_succ, ← hu_mul]
      exact mul_dvd_mul_left _ hdu
    have : NeZero (5 ^ t) := ⟨pow_ne_zero t (by decide)⟩
    let n : ℕ := (PadicInt.toZModPow t u).val
    have hn_lt : n < 5 ^ t := ZMod.val_lt _
    have hu_n : (5 : ℤ_[5]) ^ t ∣ u - (n : ℤ_[5]) :=
      (PadicInt.toZModPow_eq_iff_dvd_sub t).mp (by rw [map_natCast]; exact ZMod.natCast_zmod_val _)
    have hn_mod5 : n % 5 ≠ 0 := fun hm0 ↦ hu_ndvd <| by
      have hd5_t : (5 : ℤ_[5]) ∣ u - (n : ℤ_[5]) :=
        (dvd_pow_self (5 : ℤ_[5]) (by omega : t ≠ 0)).trans hu_n
      have hd5_n : (5 : ℤ_[5]) ∣ (n : ℤ_[5]) := by
        have hiff := PadicInt.pow_p_dvd_natCast_iff (p := 5) 1 n
        simp only [pow_one, Nat.cast_ofNat] at hiff
        exact hiff.mpr (Nat.dvd_of_mod_eq_zero hm0)
      simpa using dvd_add hd5_t hd5_n
    have hn_mod_lt : n % 5 < 5 := Nat.mod_lt n (by decide)
    let i : Fin 4 := ⟨n % 5 - 1, by omega⟩
    have ha_lt : n / 5 < 5 ^ (t - 1) := by
      apply Nat.div_lt_of_lt_mul
      simpa [show 5 * 5 ^ (t - 1) = 5 ^ t by
        conv_rhs => rw [← Nat.sub_add_cancel ht, pow_succ']] using hn_lt
    let a : Fin (5 ^ (t - 1)) := ⟨n / 5, ha_lt⟩
    have hni : (i.val + 1) + 5 * a.val = n := by
      dsimp only [i, a]
      have h1 : n % 5 - 1 + 1 = n % 5 := by omega
      rw [h1, Nat.mod_add_div]
    simp only [Set.mem_iUnion]
    refine ⟨l, a, i, ?_⟩
    rw [puncturedSubball_def, mem_padicBall_iff]
    have hcenter : x - (ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
        (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])) =
        (5 : ℤ_[5]) ^ (l + 1) * (u - (n : ℤ_[5])) := by
      have hn_cast : ((n : ℕ) : ℤ_[5]) =
          ((i.val + 1 : ℕ) : ℤ_[5]) + 5 * (a.val : ℤ_[5]) := by
        rw [← hni]
        push_cast
        ring
      rw [hn_cast, show l + 2 = (l + 1) + 1 by omega, pow_succ]
      linear_combination -hu_mul
    rw [hcenter, show t + l + 1 = (l + 1) + t by omega, pow_add]
    exact mul_dvd_mul_left _ hu_n

end PadicFiveIAndLTE

/-! ### 2. Minimal Decompositions for $m \equiv 0 \pmod 5$ -/

section ModFiveZero

private lemma padicBall_subset_attractingBasin_fixedPt_five_dvd {m : ℕ}
    (hm5 : 5 ∣ m) {z : ℤ_[5]} (hz : z ^ m = z) :
    padicBall 5 z 1 ⊆ attractingBasin (monomialMap 5 m) {z} := by
  have hfix : Function.IsFixedPt (fun y ↦ (monomialPoly 5 m).eval y) z := by
    change (monomialPoly 5 m).eval z = z
    rw [eval_monomialPoly_apply, monomialMap_apply, hz]
  have hcyc : IsCycleAtLevel (monomialPoly 5 m) 1 1 {PadicInt.toZModPow 1 z} := by
    rw [isCycleAtLevel_singleton_iff]
    exact ⟨le_rfl, by rw [evalModPow_toZModPow, eval_monomialPoly_apply, monomialMap_apply, hz]⟩
  have hgt : GrowsTailsAtLevel (monomialPoly 5 m) 1 1 {PadicInt.toZModPow 1 z} := by
    rw [growsTailsAtLevel_iff_exists]
    refine ⟨hcyc, z, by simp [mem_cycleCylinder_iff], ?_⟩
    rw [cycleMultiplier_one, eval_derivative_monomialPoly, map_mul, map_natCast,
      (ZMod.natCast_eq_zero_iff m 5).mpr hm5, zero_mul]
  simpa only [eval_monomialPoly] using
    padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevel hfix hgt

private lemma mem_padicBall_one_iterate_two_of_even {m : ℕ} (hm2 : 2 ∣ m) {x : ℤ_[5]}
    (hx : PadicInt.toZMod x ≠ 0) :
    (monomialMap 5 m)^[2] x ∈ padicBall 5 1 1 := by
  rw [mem_padicBall_five_one_iff_toZMod, map_one, monomialMap_iterate, map_pow]
  rcases hm2 with ⟨k, rfl⟩
  have hm4 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
  rw [hm4, pow_mul]
  have hu4 : (PadicInt.toZMod x) ^ 4 = 1 := by
    generalize hr : PadicInt.toZMod x = r at hx ⊢
    fin_cases r <;> first | contradiction | decide
  rw [hu4, one_pow]

/-- For $m \ge 2$ with $m \equiv 0 \pmod{10}$, the monomial map $f(x) = x^m$ on $\mathbb{Z}_5$ has
no minimal components, fixed-point set $\{0, 1\} = \mathrm{periodicPts}(f)$, and exact attracting
basins $5\mathbb{Z}_5$ around $\{0\}$ and $\mathbb{Z}_5^\times$ around $\{1\}$. -/
theorem thm_Z5_mod10_eq_0 {m : ℕ} (hm : 2 ≤ m) (hm10 : m % 10 = 0) :
    IsMinimalDecomposition (monomialMap 5 m) ({0, 1} : Set ℤ_[5]) PEmpty.elim
      ((padicBall 5 0 1 \ {0}) ∪ (padicBall 5 1 1 \ {1}) ∪
        padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} = {0, 1} ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 ∧
    attractingBasin (monomialMap 5 m) {1} =
      padicBall 5 1 1 ∪ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1 := by
  let f := monomialMap 5 m
  let P : Set ℤ_[5] := {0, 1}
  let B : Set ℤ_[5] := (padicBall 5 0 1 \ {0}) ∪ (padicBall 5 1 1 \ {1}) ∪
    padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1
  have hm5 : 5 ∣ m := by omega
  have hm2 : 2 ∣ m := by omega
  have hbas0_eq : attractingBasin f {0} = padicBall 5 0 1 := attractingBasin_monomialMap_zero 5 hm
  have hbas1_sub1 : padicBall 5 1 1 ⊆ attractingBasin f {1} :=
    padicBall_subset_attractingBasin_fixedPt_five_dvd hm5 (one_pow m)
  let U₁ : Set ℤ_[5] := padicBall 5 1 1 ∪ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1
  have hbas1_sub : U₁ ⊆ attractingBasin f {1} := by
    intro x hx
    rcases hx with ((hx1 | hx2) | hx3) | hx4
    · exact hbas1_sub1 hx1
    · rw [← mem_attractingBasin_iterate_iff 2]
      exact hbas1_sub1 (mem_padicBall_one_iterate_two_of_even hm2
        (by rw [mem_padicBall_five_one_iff_toZMod.mp hx2, map_ofNat]; decide))
    · rw [← mem_attractingBasin_iterate_iff 2]
      exact hbas1_sub1 (mem_padicBall_one_iterate_two_of_even hm2
        (by rw [mem_padicBall_five_one_iff_toZMod.mp hx3, map_ofNat]; decide))
    · rw [← mem_attractingBasin_iterate_iff 2]
      exact hbas1_sub1 (mem_padicBall_one_iterate_two_of_even hm2
        (by rw [mem_padicBall_five_one_iff_toZMod.mp hx4, map_ofNat]; decide))
  have hdisj_bas : Disjoint (attractingBasin f {0}) (attractingBasin f {1}) :=
    disjoint_attractingBasin_of_isClosed_disjoint isClosed_singleton isClosed_singleton
      (Set.disjoint_singleton.mpr zero_ne_one)
  have hbas1_eq : attractingBasin f {1} = U₁ := by
    refine Subset.antisymm (fun x hx ↦ ?_) hbas1_sub
    have huniv : x ∈ padicBall 5 0 1 ∪ U₁ := by
      have hu : padicBall 5 0 1 ∪ U₁ = Set.univ := by
        dsimp only [U₁]
        rw [← univ_eq_union_padicBall_five_one]
        ext y; simp only [Set.mem_union]; tauto
      rw [hu]; exact Set.mem_univ x
    rcases huniv with hx0 | hxU
    · exact False.elim (Set.disjoint_left.mp hdisj_bas (hbas0_eq.symm ▸ hx0) hx)
    · exact hxU
  have hfix0 : Function.IsFixedPt f 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt f 1 := one_pow m
  have hrange0 : (Set.range fun n : ℕ ↦ f^[n] (0 : ℤ_[5])) = {0} := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hfix0.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩
  have hrange1 : (Set.range fun n : ℕ ↦ f^[n] (1 : ℤ_[5])) = {1} := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hfix1.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩
  have h0_mem : (0 : ℤ_[5]) ∈ padicBall 5 0 1 := center_mem_padicBall 5 0 1
  have h1_mem : (1 : ℤ_[5]) ∈ padicBall 5 1 1 := center_mem_padicBall 5 1 1
  have huniv_PB : P ∪ (⋃ i : PEmpty, PEmpty.elim i) ∪ B = Set.univ := by
    rw [Set.iUnion_of_empty, Set.union_empty]
    rw [← univ_eq_union_padicBall_five_one]
    ext x
    simp only [P, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · intro hx; rcases hx with (rfl | rfl) | (((⟨hx, _⟩ | ⟨hx, _⟩) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl h0_mem)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h1_mem)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    · intro hx; rcases hx with (((hx | hx) | hx) | hx) | hx
      · by_cases hx0 : x = 0
        · exact Or.inl (Or.inl hx0)
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, hx0⟩))))
      · by_cases hx1 : x = 1
        · exact Or.inl (Or.inr hx1)
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, hx1⟩))))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inr (Or.inl (Or.inr hx))
      · exact Or.inr (Or.inr hx)
  have hPB : Disjoint P B := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl) hxB
    · rcases hxB with (((⟨_, hne⟩ | ⟨hx1, _⟩) | hx2) | hx3) | hx4
      · exact hne rfl
      · exact (by decide : (0 : ZMod 5) ≠ 1)
          (by simpa only [map_zero, map_one] using mem_padicBall_five_one_iff_toZMod.mp hx1)
      · exact (by decide : (0 : ZMod 5) ≠ 2)
          (by simpa only [map_zero, map_ofNat] using mem_padicBall_five_one_iff_toZMod.mp hx2)
      · exact (by decide : (0 : ZMod 5) ≠ 3)
          (by simpa only [map_zero, map_ofNat] using mem_padicBall_five_one_iff_toZMod.mp hx3)
      · exact (by decide : (0 : ZMod 5) ≠ 4)
          (by simpa only [map_zero, map_ofNat] using mem_padicBall_five_one_iff_toZMod.mp hx4)
    · rcases hxB with (((⟨hx0, _⟩ | ⟨_, hne⟩) | hx2) | hx3) | hx4
      · exact (by decide : (1 : ZMod 5) ≠ 0)
          (by simpa only [map_one, map_zero] using mem_padicBall_five_one_iff_toZMod.mp hx0)
      · exact hne rfl
      · exact (by decide : (1 : ZMod 5) ≠ 2)
          (by simpa only [map_one, map_ofNat] using mem_padicBall_five_one_iff_toZMod.mp hx2)
      · exact (by decide : (1 : ZMod 5) ≠ 3)
          (by simpa only [map_one, map_ofNat] using mem_padicBall_five_one_iff_toZMod.mp hx3)
      · exact (by decide : (1 : ZMod 5) ≠ 4)
          (by simpa only [map_one, map_ofNat] using mem_padicBall_five_one_iff_toZMod.mp hx4)
  have hdecomp : IsMinimalDecomposition f P PEmpty.elim B :=
    isMinimalDecomposition_of_components huniv_PB
      (by simp) hPB (by simp) (fun i ↦ PEmpty.elim i)
      (by rintro x (rfl | rfl); exacts [⟨1, zero_lt_one, hfix0⟩, ⟨1, zero_lt_one, hfix1⟩])
      (by rintro x (rfl | rfl); exacts [by rw [hfix0.eq]; simp [P], by rw [hfix1.eq]; simp [P]])
      (Set.toFinite _) (fun i ↦ PEmpty.elim i)
      (fun x hxB ↦ Or.inl <| by
        rcases hxB with (((⟨hx0, _⟩ | ⟨hx1, _⟩) | hx2) | hx3) | hx4
        · exact ⟨0, by simp [P], by rw [hrange0, hbas0_eq]; exact hx0⟩
        · exact ⟨1, by simp [P], by rw [hrange1, hbas1_eq]; exact Or.inl (Or.inl (Or.inl hx1))⟩
        · exact ⟨1, by simp [P], by rw [hrange1, hbas1_eq]; exact Or.inl (Or.inl (Or.inr hx2))⟩
        · exact ⟨1, by simp [P], by rw [hrange1, hbas1_eq]; exact Or.inl (Or.inr hx3)⟩
        · exact ⟨1, by simp [P], by rw [hrange1, hbas1_eq]; exact Or.inr hx4⟩)
  have hfix_set : {x : ℤ_[5] | Function.IsFixedPt f x} = P := by
    refine Subset.antisymm (fun x hx ↦ ?_) (by rintro x (rfl | rfl); exacts [hfix0, hfix1])
    rw [hdecomp.2.2.2.1.1]
    exact ⟨1, zero_lt_one, hx⟩
  exact ⟨hdecomp, hfix_set, hbas0_eq, hbas1_eq⟩

/-- Partition of $\mathbb{Z}_5$ into the five Teichmüller roots $\{0, 1, -1, \mathfrak{i},
-\mathfrak{i}\}$ and the five corresponding punctured level-$1$ balls. -/
theorem roots_five_partition :
    ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5]) ∪
      ((padicBall 5 0 1 \ {0}) ∪ (padicBall 5 1 1 \ {1}) ∪
        (padicBall 5 2 1 \ {padicFiveI}) ∪ (padicBall 5 3 1 \ {-padicFiveI}) ∪
        (padicBall 5 4 1 \ {-1})) = Set.univ ∧
    Disjoint ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5])
      ((padicBall 5 0 1 \ {0}) ∪ (padicBall 5 1 1 \ {1}) ∪
        (padicBall 5 2 1 \ {padicFiveI}) ∪ (padicBall 5 3 1 \ {-padicFiveI}) ∪
        (padicBall 5 4 1 \ {-1})) := by
  have hi2 : padicFiveI ∈ padicBall 5 2 1 := by
    rw [← padicBall_padicFiveI_one]; exact center_mem_padicBall 5 padicFiveI 1
  have hni3 : -padicFiveI ∈ padicBall 5 3 1 := by
    rw [← padicBall_neg_padicFiveI_one]; exact center_mem_padicBall 5 (-padicFiveI) 1
  have hn14 : (-1 : ℤ_[5]) ∈ padicBall 5 4 1 := by
    rw [← padicBall_neg_one_five_one]; exact center_mem_padicBall 5 (-1) 1
  have h00 : (0 : ℤ_[5]) ∈ padicBall 5 0 1 := center_mem_padicBall 5 0 1
  have h11 : (1 : ℤ_[5]) ∈ padicBall 5 1 1 := center_mem_padicBall 5 1 1
  refine ⟨?_, ?_⟩
  · rw [← univ_eq_union_padicBall_five_one]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro ((rfl | rfl | rfl | rfl | rfl) |
        ((((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl h00)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h11)))
      · exact Or.inr hn14
      · exact Or.inl (Or.inl (Or.inr hi2))
      · exact Or.inl (Or.inr hni3)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    · rintro ((((hx | hx) | hx) | hx) | hx)
      · by_cases h : x = 0
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, h⟩))))
      · by_cases h : x = 1
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, h⟩))))
      · by_cases h : x = padicFiveI
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨hx, h⟩)))
      · by_cases h : x = -padicFiveI
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inl (Or.inr ⟨hx, h⟩))
      · by_cases h : x = -1
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr ⟨hx, h⟩)
  · rw [Set.disjoint_left]
    have hmod : ∀ {x : ℤ_[5]} {r : ℕ}, x ∈ padicBall 5 (r : ℤ_[5]) 1 →
        PadicInt.toZMod x = (r : ZMod 5) :=
      fun hx ↦ (mem_padicBall_five_one_iff_toZMod.mp hx).trans (map_natCast _ _)
    rintro x (rfl | rfl | rfl | rfl | rfl)
      ((((⟨hx, hne⟩ | ⟨hx, hne⟩) | ⟨hx, hne⟩) | ⟨hx, hne⟩) | ⟨hx, hne⟩)
    · exact hne rfl
    · exact (by decide : (0 : ZMod 5) ≠ 1) (by simpa using hmod hx)
    · exact (by decide : (0 : ZMod 5) ≠ 2) (by simpa using hmod hx)
    · exact (by decide : (0 : ZMod 5) ≠ 3) (by simpa using hmod hx)
    · exact (by decide : (0 : ZMod 5) ≠ 4) (by simpa using hmod hx)
    · exact (by decide : (1 : ZMod 5) ≠ 0) (by simpa using hmod hx)
    · exact hne rfl
    · exact (by decide : (1 : ZMod 5) ≠ 2) (by simpa using hmod hx)
    · exact (by decide : (1 : ZMod 5) ≠ 3) (by simpa using hmod hx)
    · exact (by decide : (1 : ZMod 5) ≠ 4) (by simpa using hmod hx)
    · exact (by decide : (-1 : ZMod 5) ≠ 0) (by simpa using hmod hx)
    · exact (by decide : (-1 : ZMod 5) ≠ 1) (by simpa using hmod hx)
    · exact (by decide : (-1 : ZMod 5) ≠ 2) (by simpa using hmod hx)
    · exact (by decide : (-1 : ZMod 5) ≠ 3) (by simpa using hmod hx)
    · exact hne rfl
    · exact (by decide : (2 : ZMod 5) ≠ 0) (by simpa using hmod hx)
    · exact (by decide : (2 : ZMod 5) ≠ 1) (by simpa using hmod hx)
    · exact hne rfl
    · exact (by decide : (2 : ZMod 5) ≠ 3) (by simpa using hmod hx)
    · exact (by decide : (2 : ZMod 5) ≠ 4) (by simpa using hmod hx)
    · exact (by decide : (3 : ZMod 5) ≠ 0) (by simpa [toZMod_neg_padicFiveI] using hmod hx)
    · exact (by decide : (3 : ZMod 5) ≠ 1) (by simpa [toZMod_neg_padicFiveI] using hmod hx)
    · exact (by decide : (3 : ZMod 5) ≠ 2) (by simpa [toZMod_neg_padicFiveI] using hmod hx)
    · exact hne rfl
    · exact (by decide : (3 : ZMod 5) ≠ 4) (by simpa [toZMod_neg_padicFiveI] using hmod hx)

private lemma eq_of_subset_of_univ_five {α : Type*} {B₀ B₁ B₂ B₃ B₄ A₀ A₁ A₂ A₃ A₄ : Set α}
    (huniv : B₀ ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ = Set.univ)
    (hs₀ : B₀ ⊆ A₀) (hs₁ : B₁ ⊆ A₁) (hs₂ : B₂ ⊆ A₂) (hs₃ : B₃ ⊆ A₃) (hs₄ : B₄ ⊆ A₄)
    (hd01 : Disjoint A₀ A₁) (hd02 : Disjoint A₀ A₂) (hd03 : Disjoint A₀ A₃)
    (hd04 : Disjoint A₀ A₄) (hd12 : Disjoint A₁ A₂) (hd13 : Disjoint A₁ A₃)
    (hd14 : Disjoint A₁ A₄) (hd23 : Disjoint A₂ A₃) (hd24 : Disjoint A₂ A₄)
    (hd34 : Disjoint A₃ A₄) :
    A₀ = B₀ ∧ A₁ = B₁ ∧ A₂ = B₂ ∧ A₃ = B₃ ∧ A₄ = B₄ := by
  have memB (x : α) : x ∈ B₀ ∨ x ∈ B₁ ∨ x ∈ B₂ ∨ x ∈ B₃ ∨ x ∈ B₄ := by
    have h : x ∈ B₀ ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ := huniv.symm ▸ Set.mem_univ x
    simpa only [Set.mem_union, or_assoc] using h
  refine ⟨Subset.antisymm (fun x hx ↦ ?_) hs₀, Subset.antisymm (fun x hx ↦ ?_) hs₁,
    Subset.antisymm (fun x hx ↦ ?_) hs₂, Subset.antisymm (fun x hx ↦ ?_) hs₃,
    Subset.antisymm (fun x hx ↦ ?_) hs₄⟩
  · rcases memB x with h | h | h | h | h
    · exact h
    · exact False.elim (Set.disjoint_left.mp hd01 hx (hs₁ h))
    · exact False.elim (Set.disjoint_left.mp hd02 hx (hs₂ h))
    · exact False.elim (Set.disjoint_left.mp hd03 hx (hs₃ h))
    · exact False.elim (Set.disjoint_left.mp hd04 hx (hs₄ h))
  · rcases memB x with h | h | h | h | h
    · exact False.elim (Set.disjoint_right.mp hd01 hx (hs₀ h))
    · exact h
    · exact False.elim (Set.disjoint_left.mp hd12 hx (hs₂ h))
    · exact False.elim (Set.disjoint_left.mp hd13 hx (hs₃ h))
    · exact False.elim (Set.disjoint_left.mp hd14 hx (hs₄ h))
  · rcases memB x with h | h | h | h | h
    · exact False.elim (Set.disjoint_right.mp hd02 hx (hs₀ h))
    · exact False.elim (Set.disjoint_right.mp hd12 hx (hs₁ h))
    · exact h
    · exact False.elim (Set.disjoint_left.mp hd23 hx (hs₃ h))
    · exact False.elim (Set.disjoint_left.mp hd24 hx (hs₄ h))
  · rcases memB x with h | h | h | h | h
    · exact False.elim (Set.disjoint_right.mp hd03 hx (hs₀ h))
    · exact False.elim (Set.disjoint_right.mp hd13 hx (hs₁ h))
    · exact False.elim (Set.disjoint_right.mp hd23 hx (hs₂ h))
    · exact h
    · exact False.elim (Set.disjoint_left.mp hd34 hx (hs₄ h))
  · rcases memB x with h | h | h | h | h
    · exact False.elim (Set.disjoint_right.mp hd04 hx (hs₀ h))
    · exact False.elim (Set.disjoint_right.mp hd14 hx (hs₁ h))
    · exact False.elim (Set.disjoint_right.mp hd24 hx (hs₂ h))
    · exact False.elim (Set.disjoint_right.mp hd34 hx (hs₃ h))
    · exact h

/-- For $m \ge 2$ with $m \equiv 5 \pmod{20}$, the monomial map $f(x) = x^m$ on $\mathbb{Z}_5$ has
no minimal components, fixed-point set $\{0, 1, -1, \mathfrak{i}, -\mathfrak{i}\}$, and exact
level-$1$ attracting balls around each of the five fixed points. -/
theorem thm_Z5_mod20_eq_5 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 5) :
    IsMinimalDecomposition (monomialMap 5 m)
      ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5]) PEmpty.elim
      ((padicBall 5 0 1 \ {0}) ∪ (padicBall 5 1 1 \ {1}) ∪
        (padicBall 5 2 1 \ {padicFiveI}) ∪ (padicBall 5 3 1 \ {-padicFiveI}) ∪
        (padicBall 5 4 1 \ {-1})) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} =
      {0, 1, -1, padicFiveI, -padicFiveI} ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 ∧
    attractingBasin (monomialMap 5 m) {1} = padicBall 5 1 1 ∧
    attractingBasin (monomialMap 5 m) {padicFiveI} = padicBall 5 2 1 ∧
    attractingBasin (monomialMap 5 m) {-padicFiveI} = padicBall 5 3 1 ∧
    attractingBasin (monomialMap 5 m) {-1} = padicBall 5 4 1 := by
  let f := monomialMap 5 m
  let P : Set ℤ_[5] := {0, 1, -1, padicFiveI, -padicFiveI}
  let B : Set ℤ_[5] := (padicBall 5 0 1 \ {0}) ∪ (padicBall 5 1 1 \ {1}) ∪
    (padicBall 5 2 1 \ {padicFiveI}) ∪ (padicBall 5 3 1 \ {-padicFiveI}) ∪
    (padicBall 5 4 1 \ {-1})
  have hm5 : 5 ∣ m := by omega
  have hm4 : m % 4 = 1 := by omega
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hfix0 : Function.IsFixedPt f 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt f 1 := one_pow m
  have hfixn1 : Function.IsFixedPt f (-1) := hodd.neg_one_pow
  have hfixi : Function.IsFixedPt f padicFiveI := by
    change padicFiveI ^ m = padicFiveI
    rw [padicFiveI_pow_mod_four, hm4, pow_one]
  have hfixni : Function.IsFixedPt f (-padicFiveI) := by
    change (-padicFiveI) ^ m = -padicFiveI
    rw [neg_padicFiveI_pow_mod_four, hm4, pow_one]
  have hsub0 : padicBall 5 0 1 ⊆ attractingBasin f {0} := (prop_pZp_attracting_basin 5 hm).2.2.2
  have hsub1 : padicBall 5 1 1 ⊆ attractingBasin f {1} :=
    padicBall_subset_attractingBasin_fixedPt_five_dvd hm5 hfix1
  have hsub2 : padicBall 5 2 1 ⊆ attractingBasin f {padicFiveI} := by
    rw [← padicBall_padicFiveI_one]
    exact padicBall_subset_attractingBasin_fixedPt_five_dvd hm5 hfixi
  have hsub3 : padicBall 5 3 1 ⊆ attractingBasin f {-padicFiveI} := by
    rw [← padicBall_neg_padicFiveI_one]
    exact padicBall_subset_attractingBasin_fixedPt_five_dvd hm5 hfixni
  have hsub4 : padicBall 5 4 1 ⊆ attractingBasin f {-1} := by
    rw [← padicBall_neg_one_five_one]
    exact padicBall_subset_attractingBasin_fixedPt_five_dvd hm5 hfixn1
  have hd_sing : ∀ {a b : ℤ_[5]}, PadicInt.toZMod a ≠ PadicInt.toZMod b →
      Disjoint (attractingBasin f {a}) (attractingBasin f {b}) :=
    fun hne ↦ disjoint_attractingBasin_of_isClosed_disjoint isClosed_singleton isClosed_singleton
      (Set.disjoint_singleton.mpr (ne_of_toZMod_five_ne hne))
  rcases eq_of_subset_of_univ_five univ_eq_union_padicBall_five_one
    hsub0 hsub1 hsub2 hsub3 hsub4
    (hd_sing (by rw [map_zero, map_one]; decide))
    (hd_sing (by rw [map_zero, toZMod_padicFiveI]; decide))
    (hd_sing (by rw [map_zero, toZMod_neg_padicFiveI]; decide))
    (hd_sing (by rw [map_zero, map_neg, map_one]; decide))
    (hd_sing (by rw [map_one, toZMod_padicFiveI]; decide))
    (hd_sing (by rw [map_one, toZMod_neg_padicFiveI]; decide))
    (hd_sing (by rw [map_one, map_neg, map_one]; decide))
    (hd_sing (by rw [toZMod_padicFiveI, toZMod_neg_padicFiveI]; decide))
    (hd_sing (by rw [toZMod_padicFiveI, map_neg, map_one]; decide))
    (hd_sing (by rw [toZMod_neg_padicFiveI, map_neg, map_one]; decide))
    with ⟨hb0, hb1, hb2, hb3, hb4⟩
  rcases roots_five_partition with ⟨huniv_PB, hPB⟩
  have hrng : ∀ {z : ℤ_[5]}, Function.IsFixedPt f z →
      (Set.range fun n : ℕ ↦ f^[n] z) = {z} := fun hz ↦ by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hz.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩
  have hPfix : ∀ z ∈ P, Function.IsFixedPt f z := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    exacts [hfix0, hfix1, hfixn1, hfixi, hfixni]
  have hdecomp : IsMinimalDecomposition f P PEmpty.elim B :=
    isMinimalDecomposition_of_components (by simpa [P, B] using huniv_PB) (by simp) hPB (by simp)
      (fun i ↦ PEmpty.elim i)
      (fun z hz ↦ ⟨1, zero_lt_one, hPfix z hz⟩)
      (fun z hz ↦ by rw [(hPfix z hz).eq]; exact hz)
      (Set.toFinite _) (fun i ↦ PEmpty.elim i)
      (fun x hxB ↦ Or.inl <| by
        rcases hxB with ((((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩)
        · exact ⟨0, by simp [P], by rw [hrng hfix0, hb0]; exact hx⟩
        · exact ⟨1, by simp [P], by rw [hrng hfix1, hb1]; exact hx⟩
        · exact ⟨padicFiveI, by simp [P], by rw [hrng hfixi, hb2]; exact hx⟩
        · exact ⟨-padicFiveI, by simp [P], by rw [hrng hfixni, hb3]; exact hx⟩
        · exact ⟨-1, by simp [P], by rw [hrng hfixn1, hb4]; exact hx⟩)
  have hfix_set : {x : ℤ_[5] | Function.IsFixedPt f x} = P := by
    refine Subset.antisymm (fun x hx ↦ ?_) hPfix
    rw [hdecomp.2.2.2.1.1]; exact ⟨1, zero_lt_one, hx⟩
  exact ⟨hdecomp, hfix_set, hb0, hb1, hb2, hb3, hb4⟩

/-- For $m \ge 2$ with $m \equiv 15 \pmod{20}$, the monomial map $f(x) = x^m$ on $\mathbb{Z}_5$ has
no minimal components, periodic-point set $\{0, 1, -1, \mathfrak{i}, -\mathfrak{i}\}$ consisting of
three fixed points $\{0, 1, -1\}$ and one $2$-cycle $\{\mathfrak{i}, -\mathfrak{i}\}$, and exact
attracting basins $5\mathbb{Z}_5$, $1 + 5\mathbb{Z}_5$, $4 + 5\mathbb{Z}_5$, and
$(2 + 5\mathbb{Z}_5) \cup (3 + 5\mathbb{Z}_5)$. -/
theorem thm_Z5_mod20_eq_15 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 15) :
    IsMinimalDecomposition (monomialMap 5 m)
      ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5]) PEmpty.elim
      ((padicBall 5 0 1 \ {0}) ∪ (padicBall 5 1 1 \ {1}) ∪
        (padicBall 5 2 1 \ {padicFiveI}) ∪ (padicBall 5 3 1 \ {-padicFiveI}) ∪
        (padicBall 5 4 1 \ {-1})) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} = {0, 1, -1} ∧
    monomialMap 5 m padicFiveI = -padicFiveI ∧
    monomialMap 5 m (-padicFiveI) = padicFiveI ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 ∧
    attractingBasin (monomialMap 5 m) {1} = padicBall 5 1 1 ∧
    attractingBasin (monomialMap 5 m) {-1} = padicBall 5 4 1 ∧
    attractingBasin (monomialMap 5 m) {padicFiveI, -padicFiveI} =
      padicBall 5 2 1 ∪ padicBall 5 3 1 := by
  let f := monomialMap 5 m
  let P : Set ℤ_[5] := {0, 1, -1, padicFiveI, -padicFiveI}
  let B : Set ℤ_[5] := (padicBall 5 0 1 \ {0}) ∪ (padicBall 5 1 1 \ {1}) ∪
    (padicBall 5 2 1 \ {padicFiveI}) ∪ (padicBall 5 3 1 \ {-padicFiveI}) ∪
    (padicBall 5 4 1 \ {-1})
  have hm5 : 5 ∣ m := by omega
  have hm4 : m % 4 = 3 := by omega
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hfix0 : Function.IsFixedPt f 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt f 1 := one_pow m
  have hfixn1 : Function.IsFixedPt f (-1) := hodd.neg_one_pow
  have hfi : f padicFiveI = -padicFiveI := by
    change padicFiveI ^ m = -padicFiveI
    rw [padicFiveI_pow_mod_four, hm4, padicFiveI_pow_three]
  have hfni : f (-padicFiveI) = padicFiveI := by
    change (-padicFiveI) ^ m = padicFiveI
    rw [neg_padicFiveI_pow_mod_four, hm4, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one,
      even_iff_two_dvd.mpr (by decide : 2 ∣ 2) |>.neg_pow, padicFiveI_sq, neg_one_mul, neg_neg]
  have hsub0 : padicBall 5 0 1 ⊆ attractingBasin f {0} := (prop_pZp_attracting_basin 5 hm).2.2.2
  have hsub1 : padicBall 5 1 1 ⊆ attractingBasin f {1} :=
    padicBall_subset_attractingBasin_fixedPt_five_dvd hm5 hfix1
  have hsub4 : padicBall 5 4 1 ⊆ attractingBasin f {-1} := by
    rw [← padicBall_neg_one_five_one]
    exact padicBall_subset_attractingBasin_fixedPt_five_dvd hm5 hfixn1
  let σ₂₃ : Finset (ZMod (5 ^ 1)) := {2, 3}
  have hcyc23 : IsCycleAtLevel (monomialPoly 5 m) 1 2 σ₂₃ := by
    rw [isCycleAtLevel_pair_iff]
    refine ⟨le_rfl, by decide, ?_, ?_⟩
    · rw [evalModPow_monomialPoly]
      have h2m : (2 : ZMod (5 ^ 1)) ^ m = (2 : ZMod (5 ^ 1)) ^ (m % 4) := by
        have h24 : (2 : ZMod (5 ^ 1)) ^ 4 = 1 := by decide
        conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, h24, one_pow, one_mul]
      rw [h2m, hm4]; decide
    · rw [evalModPow_monomialPoly]
      have h3m : (3 : ZMod (5 ^ 1)) ^ m = (3 : ZMod (5 ^ 1)) ^ (m % 4) := by
        have h34 : (3 : ZMod (5 ^ 1)) ^ 4 = 1 := by decide
        conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, h34, one_pow, one_mul]
      rw [h3m, hm4]; decide
  have hgt23 : GrowsTailsAtLevel (monomialPoly 5 m) 1 2 σ₂₃ := by
    rw [growsTailsAtLevel_iff_exists]
    refine ⟨hcyc23, padicFiveI, ?_, ?_⟩
    · rw [mem_cycleCylinder_iff]
      have hto : PadicInt.toZModPow 1 padicFiveI = 2 := by
        have hmem : padicFiveI ∈ padicBall 5 2 1 := by
          rw [← padicBall_padicFiveI_one]
          exact center_mem_padicBall 5 padicFiveI 1
        simpa only [map_ofNat] using mem_padicBall_iff_toZModPow.mp hmem
      rw [hto]; simp [σ₂₃]
    · rw [cycleMultiplier_monomialPoly 5 m 2, map_mul, map_natCast,
        (ZMod.natCast_eq_zero_iff (m ^ 2) 5).mpr (dvd_pow hm5 (by decide)), zero_mul]
  have hsub23 : padicBall 5 2 1 ∪ padicBall 5 3 1 ⊆
      attractingBasin f {padicFiveI, -padicFiveI} := by
    rcases exists_periodicOrbit_of_growsTailsAtLevel hgt23 with
      ⟨huniq_fix, z₀, _, _, hO_fin, hO_ncard, hO_per, _, hbas_cyl, huniq_ball⟩
    rw [eval_monomialPoly] at huniq_fix hO_fin hO_ncard hO_per hbas_cyl huniq_ball
    let O := Set.range fun n : ℕ ↦ f^[n] z₀
    have hi_fix2 : Function.IsFixedPt (f^[2]) padicFiveI := by
      change f (f padicFiveI) = padicFiveI
      rw [hfi, hfni]
    have hni_fix2 : Function.IsFixedPt (f^[2]) (-padicFiveI) := by
      change f (f (-padicFiveI)) = -padicFiveI
      rw [hfni, hfi]
    have h2_mem : (2 : ZMod (5 ^ 1)) ∈ σ₂₃ := by simp [σ₂₃]
    have h3_mem : (3 : ZMod (5 ^ 1)) ∈ σ₂₃ := by simp [σ₂₃]
    have hval2 : ((2 : ZMod (5 ^ 1)).val : ℤ_[5]) = 2 := by
      rw [show (2 : ZMod (5 ^ 1)).val = 2 by decide]
      norm_num
    have hval3 : ((3 : ZMod (5 ^ 1)).val : ℤ_[5]) = 3 := by
      rw [show (3 : ZMod (5 ^ 1)).val = 3 by decide]
      norm_num
    have hi_in_O : padicFiveI ∈ O := by
      rcases huniq_ball 2 h2_mem with ⟨w, ⟨hwO, hwB⟩, _⟩
      rcases huniq_fix 2 h2_mem with ⟨u, -, huU⟩
      have hi_mem : padicFiveI ∈ padicBall 5 (((2 : ZMod (5 ^ 1)).val : ℤ_[5])) 1 := by
        rw [hval2, ← padicBall_padicFiveI_one]
        exact center_mem_padicBall 5 padicFiveI 1
      have hw_eq : w = padicFiveI :=
        (huU w ⟨hwB, hO_per w hwO⟩).trans (huU padicFiveI ⟨hi_mem, hi_fix2⟩).symm
      rwa [← hw_eq]
    have hni_in_O : -padicFiveI ∈ O := by
      rcases huniq_ball 3 h3_mem with ⟨w, ⟨hwO, hwB⟩, _⟩
      rcases huniq_fix 3 h3_mem with ⟨u, -, huU⟩
      have hni_mem : -padicFiveI ∈ padicBall 5 (((3 : ZMod (5 ^ 1)).val : ℤ_[5])) 1 := by
        rw [hval3, ← padicBall_neg_padicFiveI_one]
        exact center_mem_padicBall 5 (-padicFiveI) 1
      have hw_eq : w = -padicFiveI :=
        (huU w ⟨hwB, hO_per w hwO⟩).trans (huU (-padicFiveI) ⟨hni_mem, hni_fix2⟩).symm
      rwa [← hw_eq]
    have hini : padicFiveI ≠ -padicFiveI :=
      ne_of_toZMod_five_ne (by rw [toZMod_padicFiveI, toZMod_neg_padicFiveI]; decide)
    have hO_eq : ({padicFiveI, -padicFiveI} : Set ℤ_[5]) = O :=
      Set.eq_of_subset_of_ncard_le
        (by rintro y (rfl | rfl); exacts [hi_in_O, hni_in_O])
        (by rw [hO_ncard, Set.ncard_pair hini]) hO_fin
    have hcyl_eq : cycleCylinder 1 σ₂₃ = padicBall 5 2 1 ∪ padicBall 5 3 1 := by
      ext x
      rw [cycleCylinder_eq_biUnion_padicBall]
      simp only [σ₂₃, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
        Set.mem_union]
      constructor
      · rintro ⟨a, rfl | rfl, hxa⟩
        · exact Or.inl (by simpa [hval2] using hxa)
        · exact Or.inr (by simpa [hval3] using hxa)
      · rintro (hx2 | hx3)
        · exact ⟨2, Or.inl rfl, by simpa [hval2] using hx2⟩
        · exact ⟨3, Or.inr rfl, by simpa [hval3] using hx3⟩
    rw [hO_eq, ← hcyl_eq]
    exact hbas_cyl
  have huniv4 : padicBall 5 0 1 ∪ padicBall 5 1 1 ∪ padicBall 5 4 1 ∪
      (padicBall 5 2 1 ∪ padicBall 5 3 1) = Set.univ := by
    rw [← univ_eq_union_padicBall_five_one]
    ext x; simp only [Set.mem_union]; tauto
  have hcl_pair : IsClosed ({padicFiveI, -padicFiveI} : Set ℤ_[5]) :=
    (Set.toFinite _).isClosed
  have hd01 : Disjoint (attractingBasin f {0}) (attractingBasin f {1}) :=
    disjoint_attractingBasin_of_isClosed_disjoint isClosed_singleton isClosed_singleton
      (Set.disjoint_singleton.mpr zero_ne_one)
  have hd04 : Disjoint (attractingBasin f {0}) (attractingBasin f {-1}) :=
    disjoint_attractingBasin_of_isClosed_disjoint isClosed_singleton isClosed_singleton
      (Set.disjoint_singleton.mpr
        (ne_of_toZMod_five_ne (by rw [map_zero, map_neg, map_one]; decide)))
  have hd14 : Disjoint (attractingBasin f {1}) (attractingBasin f {-1}) :=
    disjoint_attractingBasin_of_isClosed_disjoint isClosed_singleton isClosed_singleton
      (Set.disjoint_singleton.mpr
        (ne_of_toZMod_five_ne (by rw [map_one, map_neg, map_one]; decide)))
  have hd0_23 : Disjoint (attractingBasin f {0}) (attractingBasin f {padicFiveI, -padicFiveI}) :=
    disjoint_attractingBasin_of_isClosed_disjoint isClosed_singleton hcl_pair
      (Set.disjoint_singleton_left.mpr (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨ne_of_toZMod_five_ne (by rw [map_zero, toZMod_padicFiveI]; decide),
          ne_of_toZMod_five_ne (by rw [map_zero, toZMod_neg_padicFiveI]; decide)⟩))
  have hd1_23 : Disjoint (attractingBasin f {1}) (attractingBasin f {padicFiveI, -padicFiveI}) :=
    disjoint_attractingBasin_of_isClosed_disjoint isClosed_singleton hcl_pair
      (Set.disjoint_singleton_left.mpr (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨ne_of_toZMod_five_ne (by rw [map_one, toZMod_padicFiveI]; decide),
          ne_of_toZMod_five_ne (by rw [map_one, toZMod_neg_padicFiveI]; decide)⟩))
  have hd4_23 : Disjoint (attractingBasin f {-1}) (attractingBasin f {padicFiveI, -padicFiveI}) :=
    disjoint_attractingBasin_of_isClosed_disjoint isClosed_singleton hcl_pair
      (Set.disjoint_singleton_left.mpr (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨ne_of_toZMod_five_ne (by rw [map_neg, map_one, toZMod_padicFiveI]; decide),
          ne_of_toZMod_five_ne (by rw [map_neg, map_one, toZMod_neg_padicFiveI]; decide)⟩))
  have mem4 (x : ℤ_[5]) : x ∈ padicBall 5 0 1 ∨ x ∈ padicBall 5 1 1 ∨ x ∈ padicBall 5 4 1 ∨
      x ∈ padicBall 5 2 1 ∪ padicBall 5 3 1 := by
    have h : x ∈ padicBall 5 0 1 ∪ padicBall 5 1 1 ∪ padicBall 5 4 1 ∪
        (padicBall 5 2 1 ∪ padicBall 5 3 1) := huniv4.symm ▸ Set.mem_univ x
    rcases h with ((h | h) | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have hb0 : attractingBasin f {0} = padicBall 5 0 1 := attractingBasin_monomialMap_zero 5 hm
  have hb1 : attractingBasin f {1} = padicBall 5 1 1 :=
    Subset.antisymm (fun x hx ↦ by
      rcases mem4 x with h | h | h | h
      · exact False.elim (Set.disjoint_right.mp hd01 hx (hsub0 h))
      · exact h
      · exact False.elim (Set.disjoint_left.mp hd14 hx (hsub4 h))
      · exact False.elim (Set.disjoint_left.mp hd1_23 hx (hsub23 h))) hsub1
  have hb4 : attractingBasin f {-1} = padicBall 5 4 1 :=
    Subset.antisymm (fun x hx ↦ by
      rcases mem4 x with h | h | h | h
      · exact False.elim (Set.disjoint_right.mp hd04 hx (hsub0 h))
      · exact False.elim (Set.disjoint_right.mp hd14 hx (hsub1 h))
      · exact h
      · exact False.elim (Set.disjoint_left.mp hd4_23 hx (hsub23 h))) hsub4
  have hb23 : attractingBasin f {padicFiveI, -padicFiveI} = padicBall 5 2 1 ∪ padicBall 5 3 1 :=
    Subset.antisymm (fun x hx ↦ by
      rcases mem4 x with h | h | h | h
      · exact False.elim (Set.disjoint_right.mp hd0_23 hx (hsub0 h))
      · exact False.elim (Set.disjoint_right.mp hd1_23 hx (hsub1 h))
      · exact False.elim (Set.disjoint_right.mp hd4_23 hx (hsub4 h))
      · exact h) hsub23
  rcases roots_five_partition with ⟨huniv_PB, hPB⟩
  have hrng : ∀ {z : ℤ_[5]}, Function.IsFixedPt f z →
      (Set.range fun n : ℕ ↦ f^[n] z) = {z} := fun hz ↦ by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hz.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩
  have hrng_i : (Set.range fun n : ℕ ↦ f^[n] padicFiveI) = {padicFiveI, -padicFiveI} := by
    have hper2 : Function.IsPeriodicPt f 2 padicFiveI := by
      change f (f padicFiveI) = padicFiveI; rw [hfi, hfni]
    ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rw [← hper2.iterate_mod_apply n]
      have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
      interval_cases (n % 2)
      · exact Or.inl rfl
      · exact Or.inr hfi
    · exact fun hy ↦ hy.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, hfi.trans h.symm⟩)
  have hPper : P ⊆ Function.periodicPts f := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, zero_lt_one, hfix0⟩
    · exact ⟨1, zero_lt_one, hfix1⟩
    · exact ⟨1, zero_lt_one, hfixn1⟩
    · exact ⟨2, by decide, by change f (f padicFiveI) = padicFiveI; rw [hfi, hfni]⟩
    · exact ⟨2, by decide, by change f (f (-padicFiveI)) = -padicFiveI; rw [hfni, hfi]⟩
  have hPmaps : Set.MapsTo f P P := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    · rw [hfix0.eq]; simp [P]
    · rw [hfix1.eq]; simp [P]
    · rw [hfixn1.eq]; simp [P]
    · rw [hfi]; simp [P]
    · rw [hfni]; simp [P]
  have hdecomp : IsMinimalDecomposition f P PEmpty.elim B :=
    isMinimalDecomposition_of_components (by simpa [P, B] using huniv_PB) (by simp) hPB (by simp)
      (fun i ↦ PEmpty.elim i)
      hPper hPmaps (Set.toFinite _) (fun i ↦ PEmpty.elim i)
      (fun x hxB ↦ Or.inl <| by
        rcases hxB with ((((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩)
        · exact ⟨0, by simp [P], by rw [hrng hfix0, hb0]; exact hx⟩
        · exact ⟨1, by simp [P], by rw [hrng hfix1, hb1]; exact hx⟩
        · exact ⟨padicFiveI, by simp [P], by rw [hrng_i, hb23]; exact Or.inl hx⟩
        · exact ⟨padicFiveI, by simp [P], by rw [hrng_i, hb23]; exact Or.inr hx⟩
        · exact ⟨-1, by simp [P], by rw [hrng hfixn1, hb4]; exact hx⟩)
  have hfix_set : {x : ℤ_[5] | Function.IsFixedPt f x} = {0, 1, -1} := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (by rintro x (rfl | rfl | rfl); exacts [hfix0, hfix1, hfixn1])
    have hxP : x ∈ P := by rw [hdecomp.2.2.2.1.1]; exact ⟨1, zero_lt_one, hx⟩
    rcases hxP with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exfalso
      have hne : padicFiveI ≠ -padicFiveI :=
        ne_of_toZMod_five_ne (by rw [toZMod_padicFiveI, toZMod_neg_padicFiveI]; decide)
      exact hne (hx.eq.symm.trans hfi)
    · exfalso
      have hne : -padicFiveI ≠ padicFiveI :=
        ne_of_toZMod_five_ne (by rw [toZMod_neg_padicFiveI, toZMod_padicFiveI]; decide)
      exact hne (hx.eq.symm.trans hfni)
  exact ⟨hdecomp, hfix_set, hfi, hfni, hb0, hb1, hb4, hb23⟩

end ModFiveZero

end Papers.arxiv_1909_05605
