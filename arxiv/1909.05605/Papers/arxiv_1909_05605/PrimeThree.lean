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

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Minimal Decompositions of Monomials on $\mathbb{Z}_3$ ($m \equiv 0, 1 \pmod 3$)

This module formalizes under standard Lean axioms the $3$-adic foundations and the
$m \equiv 0, 1 \pmod 3$ cases of Section 4 of Myunghyun Jung and Donggyun Kim,
*Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`);
the remaining $m \equiv 2 \pmod 3$ case is formalized in
`Papers.arxiv_1909_05605.PrimeThreeModTwo`:

1. **$3$-adic foundations and lifting-the-exponent congruences**: level-$1$ residue-ball partition
   of $\mathbb{Z}_3$, exact attracting basin $3\mathbb{Z}_3$ of $\{0\}$, principal-unit power
   congruences $(1 + 3^r w)^{3^t k} \equiv 1 + k \cdot 3^{r+t} w \pmod{3^{r+t+1}}$ for $r \ge 1$,
   and the shell partition `puncturedSubballZ3` of $(\pm 1 + 3\mathbb{Z}_3) \setminus \{\pm 1\}$.
2. **Case $m \equiv 0 \pmod 3$ (`thm_Z3_mod6_eq_0`, `thm_Z3_mod6_eq_3`)**:
   there are no clopen minimal components; every point outside $\{0, 1\}$ (for
   $m \equiv 0 \pmod 6$) or $\{0, 1, -1\}$ (for $m \equiv 3 \pmod 6$) is attracted to a fixed
   point.
3. **Case $m \equiv 1 \pmod 3$ (`minCompZ3Mod6Eq1`, `minCompZ3Mod6Eq4`, `prop_Z3_mod6_eq_1`,
   `prop_Z3_mod6_eq_4`, `thm_Z3_mod6_eq_1`, `thm_Z3_mod6_eq_4`)**:
   with $t = \nu_3(m - 1) \ge 1$, the map $x \mapsto x^m$ has $4 \cdot 3^{t - 1}$ (when
   $m \equiv 1 \pmod 6$) or $2 \cdot 3^{t - 1}$ (when $m \equiv 4 \pmod 6$) growing $1$-cycles at
   every level $L \ge t + 1$, and infinitely many single-ball minimal components of radius
   $3^{-(t + l + 1)}$.

## Main declarations

- `Papers.arxiv_1909_05605.signUnitZ3`,
  `Papers.arxiv_1909_05605.dvd_one_add_three_pow_mul_pow_three_pow_mul_sub`,
  `Papers.arxiv_1909_05605.enatVal_one_add_three_pow_mul_pow_three_pow_mul_sub_one`,
  `Papers.arxiv_1909_05605.puncturedSubballZ3`.
- `Papers.arxiv_1909_05605.thm_Z3_mod6_eq_0`,
  `Papers.arxiv_1909_05605.thm_Z3_mod6_eq_3`.
- `Papers.arxiv_1909_05605.minCompZ3Mod6Eq1`,
  `Papers.arxiv_1909_05605.minCompZ3Mod6Eq4`,
  `Papers.arxiv_1909_05605.prop_Z3_mod6_eq_1`,
  `Papers.arxiv_1909_05605.prop_Z3_mod6_eq_4`,
  `Papers.arxiv_1909_05605.thm_Z3_mod6_eq_1`,
  `Papers.arxiv_1909_05605.thm_Z3_mod6_eq_4`.

## Source correspondence

- Section 4, Theorem 4.1 (1)--(2) ($m \equiv 0, 3 \pmod 6$): `thm_Z3_mod6_eq_0`,
  `thm_Z3_mod6_eq_3`.
- Section 4, Proposition 4.2 and Theorem 4.3 (1)--(2)
  ($m \equiv 1, 4 \pmod 6$): `minCompZ3Mod6Eq1`, `minCompZ3Mod6Eq4`, `prop_Z3_mod6_eq_1`,
  `prop_Z3_mod6_eq_4`, `thm_Z3_mod6_eq_1`, `thm_Z3_mod6_eq_4`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. $3$-adic Foundations, Lifting-the-Exponent Laws, and Shell Partition -/

section ThreeAdicFoundations

private lemma three_dvd_iff_toZMod_eq_zero (x : ℤ_[3]) :
    (3 : ℤ_[3]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  simpa using (PadicInt.toZMod_eq_zero_iff_dvd (p := 3) x).symm

private lemma three_pow_dvd_iff_le_enatVal (n : ℕ) (x : ℤ_[3]) :
    (3 : ℤ_[3]) ^ n ∣ x ↔ (n : ℕ∞) ≤ PadicInt.enatVal x := by
  simpa using (PadicInt.le_enatVal_iff_pow_dvd (p := 3) x n).symm

private lemma toZModPow_three_eq_iff_dvd_sub (n : ℕ) {x y : ℤ_[3]} :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (3 : ℤ_[3]) ^ n ∣ y - x := by
  simpa using PadicInt.toZModPow_eq_iff_dvd_sub (p := 3) n (x := x) (y := y)

private lemma three_pow_dvd_natCast_iff (n a : ℕ) :
    (3 : ℤ_[3]) ^ n ∣ (a : ℤ_[3]) ↔ 3 ^ n ∣ a := by
  simpa using PadicInt.pow_p_dvd_natCast_iff (p := 3) (n := n) (a := a)

private lemma three_ne_zero_Z3 : (3 : ℤ_[3]) ≠ 0 := by
  simp

private lemma enatVal_three_Z3 : PadicInt.enatVal (3 : ℤ_[3]) = 1 := by
  simpa using PadicInt.enatVal_p (p := 3)

/-- Membership in a level-$1$ $3$-adic ball is equivalent to equality modulo $3$. -/
theorem mem_padicBall_three_one_iff_toZMod {c x : ℤ_[3]} :
    x ∈ padicBall 3 c 1 ↔ PadicInt.toZMod x = PadicInt.toZMod c := by
  rw [mem_padicBall_iff, pow_one, ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, sub_eq_zero]

/-- The level-$1$ $3$-adic ball $2 + 3\mathbb{Z}_3$ equals $-1 + 3\mathbb{Z}_3$. -/
theorem padicBall_two_eq_neg_one_Z3 : padicBall 3 2 1 = padicBall 3 (-1) 1 := by
  apply padicBall_eq_of_mem
  rw [mem_padicBall_three_one_iff_toZMod, map_ofNat, map_neg, map_one]
  decide

/-- Every element of $\mathrm{ZMod}\,3$ is $0$, $1$, or $-1$. -/
theorem zmod_three_cases (u : ZMod 3) : u = 0 ∨ u = 1 ∨ u = -1 := by
  revert u; decide

/-- Residue-class decomposition $\mathbb{Z}_3 = 3\mathbb{Z}_3 \cup (1 + 3\mathbb{Z}_3) \cup
(-1 + 3\mathbb{Z}_3)$. -/
theorem univ_eq_union_balls_Z3 :
    padicBall 3 0 1 ∪ padicBall 3 1 1 ∪ padicBall 3 (-1) 1 = (Set.univ : Set ℤ_[3]) := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_padicBall_three_one_iff_toZMod, map_zero,
    map_one, map_neg]
  rcases zmod_three_cases (PadicInt.toZMod x) with h0 | h1 | hn1
  · exact Or.inl (Or.inl h0)
  · exact Or.inl (Or.inr h1)
  · exact Or.inr hn1

/-- Level-$1$ $3$-adic balls with distinct residue centers modulo $3$ are disjoint. -/
theorem disjoint_padicBall_three_one {c₁ c₂ : ℤ_[3]}
    (hne : PadicInt.toZMod c₁ ≠ PadicInt.toZMod c₂) :
    Disjoint (padicBall 3 c₁ 1) (padicBall 3 c₂ 1) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rw [← mem_padicBall_three_one_iff_toZMod.mp hx₁, ← mem_padicBall_three_one_iff_toZMod.mp hx₂]

/-- The level-$1$ balls $3\mathbb{Z}_3$ and $1 + 3\mathbb{Z}_3$ are disjoint. -/
theorem disjoint_balls_Z3_01 : Disjoint (padicBall 3 0 1) (padicBall 3 1 1) :=
  disjoint_padicBall_three_one (by rw [map_zero, map_one]; decide)

/-- The level-$1$ balls $3\mathbb{Z}_3$ and $-1 + 3\mathbb{Z}_3$ are disjoint. -/
theorem disjoint_balls_Z3_0n1 : Disjoint (padicBall 3 0 1) (padicBall 3 (-1) 1) :=
  disjoint_padicBall_three_one (by rw [map_zero, map_neg, map_one]; decide)

/-- The level-$1$ balls $1 + 3\mathbb{Z}_3$ and $-1 + 3\mathbb{Z}_3$ are disjoint. -/
theorem disjoint_balls_Z3_1n1 : Disjoint (padicBall 3 1 1) (padicBall 3 (-1) 1) :=
  disjoint_padicBall_three_one (by rw [map_one, map_neg, map_one]; decide)

/-- Distinctness $0 \neq -1$ in $\mathbb{Z}_3$. -/
theorem zero_ne_neg_one_Z3 : (0 : ℤ_[3]) ≠ -1 := fun h ↦ by
  have h' := congrArg (PadicInt.toZMod (p := 3)) h
  rw [map_zero, map_neg, map_one] at h'
  exact (by decide : (0 : ZMod 3) ≠ -1) h'

/-- Distinctness $1 \neq -1$ in $\mathbb{Z}_3$. -/
theorem one_ne_neg_one_Z3 : (1 : ℤ_[3]) ≠ -1 := fun h ↦ by
  have h' := congrArg (PadicInt.toZMod (p := 3)) h
  rw [map_one, map_neg, map_one] at h'
  exact (by decide : (1 : ZMod 3) ≠ -1) h'

/-- Any monomial map $x \mapsto x^m$ maps $1 + 3\mathbb{Z}_3$ into itself. -/
theorem mapsTo_monomialMap_ball_one_Z3 (m : ℕ) :
    Set.MapsTo (monomialMap 3 m) (padicBall 3 1 1) (padicBall 3 1 1) := by
  intro x hx
  rw [mem_padicBall_three_one_iff_toZMod] at hx ⊢
  rw [monomialMap_apply, map_pow, hx, map_one, one_pow]

/-- Any even monomial map $x \mapsto x^m$ maps $-1 + 3\mathbb{Z}_3$ into $1 + 3\mathbb{Z}_3$. -/
theorem monomialMap_mem_ball_one_of_even_Z3 {m : ℕ} (hm_even : Even m) {x : ℤ_[3]}
    (hx : x ∈ padicBall 3 (-1) 1) :
    monomialMap 3 m x ∈ padicBall 3 1 1 := by
  rw [mem_padicBall_three_one_iff_toZMod] at hx ⊢
  rw [monomialMap_apply, map_pow, hx, map_neg, map_one, hm_even.neg_one_pow]

/-- For every $m \ge 2$, the attracting basin of $\{0\}$ under `monomialMap 3 m` is
$3\mathbb{Z}_3$. -/
theorem attractingBasin_zero_Z3 {m : ℕ} (hm : 2 ≤ m) :
    attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 := by
  refine Subset.antisymm (fun x hx ↦ ?_) (prop_pZp_attracting_basin 3 hm).2.2.2
  rw [mem_attractingBasin_singleton_iff] at hx
  have hev := hx.eventually ((isOpen_padicBall 3 0 1).mem_nhds (center_mem_padicBall 3 0 1))
  rcases hev.exists with ⟨n, hn⟩
  have hn' : (monomialMap 3 m)^[n] x ∈ padicBall 3 0 1 := hn
  rw [mem_padicBall_three_one_iff_toZMod, map_zero, monomialMap_iterate, map_pow] at hn'
  rw [mem_padicBall_three_one_iff_toZMod, map_zero]
  exact eq_zero_of_pow_eq_zero hn'

/-- Distinct points in $\mathbb{Z}_3$ have disjoint singleton attracting basins. -/
theorem disjoint_attractingBasin_singleton_Z3 {f : ℤ_[3] → ℤ_[3]} {z₁ z₂ : ℤ_[3]}
    (hne : z₁ ≠ z₂) :
    Disjoint (attractingBasin f {z₁}) (attractingBasin f {z₂}) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rw [mem_attractingBasin_singleton_iff] at hx₁ hx₂
  exact tendsto_nhds_unique hx₁ hx₂

/-- The forward orbit of a fixed point $z$ is the singleton $\{z\}$. -/
theorem range_iterate_of_isFixedPt_Z3 {X : Type*} {f : X → X} {z : X}
    (hfix : Function.IsFixedPt f z) :
    (Set.range fun n : ℕ ↦ f^[n] z) = {z} := by
  ext y
  simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hfix.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩

/-- If every periodic point in a minimal decomposition is fixed, then the periodic-point set $P$
coincides with the fixed-point set. -/
theorem fixedPts_eq_of_isMinimalDecomposition_Z3 {ι : Type*} {f : ℤ_[3] → ℤ_[3]}
    {P : Set ℤ_[3]} {M : ι → Set ℤ_[3]} {B : Set ℤ_[3]}
    (hdec : IsMinimalDecomposition f P M B) (hPfix : ∀ y ∈ P, Function.IsFixedPt f y) :
    {x : ℤ_[3] | Function.IsFixedPt f x} = P := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ hPfix x hx)
  rw [hdec.2.2.2.1.1]
  exact ⟨1, Nat.one_pos, hx⟩

/-- The two nonzero Teichmüller units in $\mathbb{Z}_3$: `signUnitZ3 0 = 1` and
`signUnitZ3 1 = -1`. -/
noncomputable def signUnitZ3 (j : Fin 2) : ℤ_[3] :=
  if j = 0 then 1 else -1

lemma signUnitZ3_def (j : Fin 2) : signUnitZ3 j = if j = 0 then 1 else -1 := rfl

@[simp, grind =]
lemma signUnitZ3_zero : signUnitZ3 0 = 1 := rfl

@[simp, grind =]
lemma signUnitZ3_one : signUnitZ3 1 = -1 := rfl

/-- `signUnitZ3 j` is either $1$ or $-1$. -/
theorem signUnitZ3_eq_one_or_neg_one (j : Fin 2) : signUnitZ3 j = 1 ∨ signUnitZ3 j = -1 := by
  fin_cases j <;> simp

/-- Every `signUnitZ3 j` squares to $1$. -/
@[simp]
theorem signUnitZ3_sq (j : Fin 2) : signUnitZ3 j ^ 2 = 1 := by
  fin_cases j <;> norm_num

/-- Every `signUnitZ3 j` is a unit in $\mathbb{Z}_3$. -/
theorem isUnit_signUnitZ3 (j : Fin 2) : IsUnit (signUnitZ3 j) := by
  fin_cases j
  · exact isUnit_one
  · exact isUnit_one.neg

/-- Characterization of `PadicInt.enatVal x = n` via exact $3$-power divisibility. -/
theorem enatVal_eq_natCast_iff_dvd_Z3 {x : ℤ_[3]} {n : ℕ} :
    PadicInt.enatVal x = (n : ℕ∞) ↔
      (3 : ℤ_[3]) ^ n ∣ x ∧ ¬ (3 : ℤ_[3]) ^ (n + 1) ∣ x := by
  rw [three_pow_dvd_iff_le_enatVal, three_pow_dvd_iff_le_enatVal]
  cases PadicInt.enatVal x with
  | top => simp
  | coe m =>
    exact ⟨fun h ↦ by
        have hm : m = n := by exact_mod_cast h
        rw [hm]
        exact ⟨le_rfl, fun hlt ↦ by have hle : n + 1 ≤ n := Nat.cast_le.mp hlt; omega⟩,
      fun ⟨h1, h2⟩ ↦ by
        have hm1 : n ≤ m := by exact_mod_cast h1
        have hm2 : ¬ n + 1 ≤ m := fun hlt ↦ h2 (by exact_mod_cast hlt)
        have hm : m = n := by omega
        rw [hm]⟩

/-- Factorization $n = 3^{\nu_3(n)} k$ with $3 \nmid k$ for any nonzero $n \in \mathbb{N}$. -/
theorem exists_pow_three_mul_not_dvd_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∃ k : ℕ, n = 3 ^ padicValNat 3 n * k ∧ ¬ 3 ∣ k := by
  let t := padicValNat 3 n
  have hv : PadicInt.enatVal (n : ℤ_[3]) = (t : ℕ∞) :=
    PadicInt.enatVal_natCast_eq_padicValNat hn
  have hdvd : 3 ^ t ∣ n := by
    rw [← three_pow_dvd_natCast_iff, three_pow_dvd_iff_le_enatVal, hv]
  have hndvd : ¬ 3 ^ (t + 1) ∣ n := by
    rw [← three_pow_dvd_natCast_iff, three_pow_dvd_iff_le_enatVal, hv]
    exact mod_cast Nat.not_succ_le_self t
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, hk, fun h3k ↦ hndvd ?_⟩
  rcases h3k with ⟨q, rfl⟩
  exact ⟨q, by rw [hk, pow_succ]; ring⟩

/-- Any nonzero multiple of $3$ has $3$-adic valuation at least $1$. -/
theorem one_le_padicValNat_three_of_dvd {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n) :
    1 ≤ padicValNat 3 n := by
  have hv : PadicInt.enatVal (n : ℤ_[3]) = (padicValNat 3 n : ℕ∞) :=
    PadicInt.enatVal_natCast_eq_padicValNat hn
  have hle : ((1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (n : ℤ_[3]) := by
    rw [← three_pow_dvd_iff_le_enatVal, three_pow_dvd_natCast_iff, pow_one]
    exact h3
  rw [hv] at hle
  exact Nat.cast_le.mp hle

/-- Single-step $3$-adic lifting-the-exponent congruence: for $r \ge 1$ and $w \in \mathbb{Z}_3$,
$(1 + 3^r w)^3 \equiv 1 + 3^{r+1} w \pmod{3^{r+2}}$. -/
theorem dvd_one_add_three_pow_mul_pow_three_sub {r : ℕ} (hr : 1 ≤ r) (w : ℤ_[3]) :
    (3 : ℤ_[3]) ^ (r + 2) ∣
      (1 + (3 : ℤ_[3]) ^ r * w) ^ 3 - (1 + (3 : ℤ_[3]) ^ (r + 1) * w) := by
  have hexp : (1 + (3 : ℤ_[3]) ^ r * w) ^ 3 - (1 + (3 : ℤ_[3]) ^ (r + 1) * w) =
      (3 : ℤ_[3]) ^ (2 * r + 1) * w ^ 2 + (3 : ℤ_[3]) ^ (3 * r) * w ^ 3 := by
    rw [pow_succ, show 2 * r + 1 = r + r + 1 by omega, pow_succ, pow_add,
      show 3 * r = r * 3 by ring, pow_mul]
    ring
  rw [hexp]
  exact dvd_add
    (dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ_[3]) (by omega : r + 2 ≤ 2 * r + 1)) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ_[3]) (by omega : r + 2 ≤ 3 * r)) _)

/-- Prime-power $3$-adic lifting-the-exponent congruence: for $r \ge 1$, $w \in \mathbb{Z}_3$, and
$t \in \mathbb{N}$, $(1 + 3^r w)^{3^t} \equiv 1 + 3^{r+t} w \pmod{3^{r+t+1}}$. -/
theorem dvd_one_add_three_pow_mul_pow_three_pow_sub {r : ℕ} (hr : 1 ≤ r) (w : ℤ_[3]) (t : ℕ) :
    (3 : ℤ_[3]) ^ (r + t + 1) ∣
      (1 + (3 : ℤ_[3]) ^ r * w) ^ (3 ^ t) - (1 + (3 : ℤ_[3]) ^ (r + t) * w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨u, hu⟩
    have hbase : (1 + (3 : ℤ_[3]) ^ r * w) ^ (3 ^ t) =
        1 + (3 : ℤ_[3]) ^ (r + t) * (w + (3 : ℤ_[3]) * u) := by
      calc (1 + (3 : ℤ_[3]) ^ r * w) ^ (3 ^ t)
        _ = (1 + (3 : ℤ_[3]) ^ (r + t) * w) + (3 : ℤ_[3]) ^ (r + t + 1) * u :=
          eq_add_of_sub_eq' hu
        _ = 1 + (3 : ℤ_[3]) ^ (r + t) * (w + (3 : ℤ_[3]) * u) := by rw [pow_succ]; ring
    rw [pow_succ 3 t, pow_mul, hbase]
    rcases dvd_one_add_three_pow_mul_pow_three_sub (by omega : 1 ≤ r + t)
      (w + (3 : ℤ_[3]) * u) with ⟨v, hv⟩
    refine ⟨v + u, ?_⟩
    have hlin : (1 + (3 : ℤ_[3]) ^ (r + t + 1) * (w + (3 : ℤ_[3]) * u)) -
        (1 + (3 : ℤ_[3]) ^ (r + (t + 1)) * w) = (3 : ℤ_[3]) ^ (r + (t + 1) + 1) * u := by
      rw [show r + (t + 1) = r + t + 1 by omega, pow_succ (3 : ℤ_[3]) (r + t + 1)]
      ring
    rw [show r + t + 2 = r + (t + 1) + 1 by omega] at hv
    linear_combination hv + hlin

/-- General $3$-adic lifting-the-exponent congruence: for $r \ge 1$, $w \in \mathbb{Z}_3$, and
$t, k \in \mathbb{N}$,
$(1 + 3^r w)^{3^t k} \equiv 1 + k \cdot 3^{r+t} w \pmod{3^{r+t+1}}$. -/
theorem dvd_one_add_three_pow_mul_pow_three_pow_mul_sub {r : ℕ} (hr : 1 ≤ r) (w : ℤ_[3])
    (t k : ℕ) :
    (3 : ℤ_[3]) ^ (r + t + 1) ∣
      (1 + (3 : ℤ_[3]) ^ r * w) ^ (3 ^ t * k) -
        (1 + (k : ℤ_[3]) * (3 : ℤ_[3]) ^ (r + t) * w) := by
  rcases dvd_one_add_three_pow_mul_pow_three_pow_sub hr w t with ⟨u, hu⟩
  let z : ℤ_[3] := w + (3 : ℤ_[3]) * u
  have hbase : (1 + (3 : ℤ_[3]) ^ r * w) ^ (3 ^ t) = 1 + (3 : ℤ_[3]) ^ (r + t) * z := by
    dsimp only [z]
    calc (1 + (3 : ℤ_[3]) ^ r * w) ^ (3 ^ t)
      _ = (1 + (3 : ℤ_[3]) ^ (r + t) * w) + (3 : ℤ_[3]) ^ (r + t + 1) * u :=
        eq_add_of_sub_eq' hu
      _ = 1 + (3 : ℤ_[3]) ^ (r + t) * (w + (3 : ℤ_[3]) * u) := by rw [pow_succ]; ring
  rw [pow_mul, hbase]
  have hk_step : (3 : ℤ_[3]) ^ (r + t + 1) ∣
      (1 + (3 : ℤ_[3]) ^ (r + t) * z) ^ k - (1 + (k : ℤ_[3]) * ((3 : ℤ_[3]) ^ (r + t) * z)) := by
    have hsq := Ideal.mem_span_singleton.mp
      (Ideal.one_add_mul_pow_sub_mem_span_sq ((3 : ℤ_[3]) ^ (r + t)) z k)
    rw [← pow_mul] at hsq
    exact (pow_dvd_pow (3 : ℤ_[3]) (by omega : r + t + 1 ≤ (r + t) * 2)).trans hsq
  rcases hk_step with ⟨v, hv⟩
  refine ⟨v + (k : ℤ_[3]) * u, ?_⟩
  have hrem : (1 + (k : ℤ_[3]) * ((3 : ℤ_[3]) ^ (r + t) * z)) -
      (1 + (k : ℤ_[3]) * (3 : ℤ_[3]) ^ (r + t) * w) =
      (3 : ℤ_[3]) ^ (r + t + 1) * ((k : ℤ_[3]) * u) := by
    dsimp only [z]
    rw [pow_succ]
    ring
  linear_combination hv + hrem

/-- Exact $3$-adic valuation of $(1 + 3^r w)^{3^t k} - 1$ for $r \ge 1$, $3 \nmid k$, and
$3 \nmid w$: $v_3((1 + 3^r w)^{3^t k} - 1) = r + t$. -/
theorem enatVal_one_add_three_pow_mul_pow_three_pow_mul_sub_one {r t k : ℕ} {w : ℤ_[3]}
    (hr : 1 ≤ r) (hk : ¬ 3 ∣ k) (hw : ¬ (3 : ℤ_[3]) ∣ w) :
    PadicInt.enatVal ((1 + (3 : ℤ_[3]) ^ r * w) ^ (3 ^ t * k) - 1) = ((r + t : ℕ) : ℕ∞) := by
  rcases dvd_one_add_three_pow_mul_pow_three_pow_mul_sub hr w t k with ⟨v, hv⟩
  have hfactor : (1 + (3 : ℤ_[3]) ^ r * w) ^ (3 ^ t * k) - 1 =
      (3 : ℤ_[3]) ^ (r + t) * ((k : ℤ_[3]) * w + (3 : ℤ_[3]) * v) := by
    rw [pow_succ] at hv
    linear_combination hv
  rw [enatVal_eq_natCast_iff_dvd_Z3, hfactor]
  refine ⟨dvd_mul_right _ _, fun hdvd ↦ ?_⟩
  rw [pow_succ] at hdvd
  have hdvd_u : (3 : ℤ_[3]) ∣ (k : ℤ_[3]) * w + (3 : ℤ_[3]) * v :=
    (mul_dvd_mul_iff_left (pow_ne_zero (r + t) three_ne_zero_Z3)).mp hdvd
  have hmod0 : PadicInt.toZMod ((k : ℤ_[3]) * w + (3 : ℤ_[3]) * v) = 0 :=
    (three_dvd_iff_toZMod_eq_zero _).mp hdvd_u
  have h30 : PadicInt.toZMod (3 : ℤ_[3]) = 0 := (three_dvd_iff_toZMod_eq_zero 3).mp dvd_rfl
  rw [map_add, map_mul, map_mul, h30, zero_mul, add_zero, map_natCast] at hmod0
  have hk0 : (k : ZMod 3) ≠ 0 := fun h ↦ hk ((ZMod.natCast_eq_zero_iff k 3).mp h)
  have hw0 : PadicInt.toZMod w ≠ 0 := fun h ↦ hw ((three_dvd_iff_toZMod_eq_zero w).mpr h)
  exact hw0 ((mul_eq_zero.mp hmod0).resolve_left hk0)

/-- Signed $3$-adic valuation law: for $\varepsilon \in \{1, -1\}$, $x \in (\varepsilon +
3\mathbb{Z}_3) \setminus \{\varepsilon\}$, and $e = 3^t k$ with $3 \nmid k$ and
$\varepsilon^e = 1$, we have $v_3(x^e - 1) = v_3(x - \varepsilon) + t$. -/
theorem enatVal_pow_sub_one_of_sign_Z3 {ε x : ℤ_[3]} {t k : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hx : x ∈ padicBall 3 ε 1) (hxne : x ≠ ε)
    (hk : ¬ 3 ∣ k) (hεe : ε ^ (3 ^ t * k) = 1) :
    PadicInt.enatVal (x ^ (3 ^ t * k) - 1) = PadicInt.enatVal (x - ε) + (t : ℕ∞) := by
  have hge1 : (1 : ℕ∞) ≤ PadicInt.enatVal (x - ε) := mem_padicBall_iff_enatVal.mp hx
  have hne_top : PadicInt.enatVal (x - ε) ≠ ⊤ :=
    (PadicInt.enatVal_ne_top_iff _).mpr (sub_ne_zero.mpr hxne)
  let r : ℕ := (PadicInt.enatVal (x - ε)).toNat
  have hr_eq : PadicInt.enatVal (x - ε) = (r : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  have hr1 : 1 ≤ r := by exact_mod_cast (hr_eq ▸ hge1)
  rcases enatVal_eq_natCast_iff_dvd_Z3.mp hr_eq with ⟨hdvd_r, hndvd_r1⟩
  let u : ℤ_[3] := divideByPPow 3 r (x - ε)
  have hu_mul : (3 : ℤ_[3]) ^ r * u = x - ε := pow_mul_divideByPPow hdvd_r
  have hu_ndvd : ¬ (3 : ℤ_[3]) ∣ u := fun hdu ↦ hndvd_r1 <| by
    rw [pow_succ, ← hu_mul]; exact mul_dvd_mul_left _ hdu
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεu_ndvd : ¬ (3 : ℤ_[3]) ∣ ε * u := fun hdu ↦ hu_ndvd <| by
    rcases hdu with ⟨q, hq⟩
    exact ⟨ε * q, by calc u = ε ^ 2 * u := by rw [hε_sq, one_mul]
      _ = ε * (ε * u) := by ring
      _ = 3 * (ε * q) := by rw [hq]; ring⟩
  have hx_eq : x = ε * (1 + (3 : ℤ_[3]) ^ r * (ε * u)) := by
    calc x = ε + (x - ε) := by ring
      _ = ε + ε ^ 2 * ((3 : ℤ_[3]) ^ r * u) := by rw [hε_sq, one_mul, hu_mul]
      _ = ε * (1 + (3 : ℤ_[3]) ^ r * (ε * u)) := by ring
  rw [hr_eq, hx_eq, mul_pow, hεe, one_mul,
    enatVal_one_add_three_pow_mul_pow_three_pow_mul_sub_one hr1 hk hεu_ndvd, Nat.cast_add]

/-- Exact $3$-adic valuation of $x^{e + 1} - x$ on $(\varepsilon + 3\mathbb{Z}_3) \setminus
\{\varepsilon\}$ when $e = 3^t k$, $3 \nmid k$, and $\varepsilon^e = 1$. -/
theorem enatVal_pow_succ_sub_self_Z3 {ε x : ℤ_[3]} {t k : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hx : x ∈ padicBall 3 ε 1) (hxne : x ≠ ε)
    (hk : ¬ 3 ∣ k) (hεe : ε ^ (3 ^ t * k) = 1) :
    PadicInt.enatVal (x ^ (3 ^ t * k + 1) - x) = PadicInt.enatVal (x - ε) + (t : ℕ∞) := by
  have hx_ndvd : ¬ (3 : ℤ_[3]) ∣ x := fun h3x ↦ by
    have hx0 : PadicInt.toZMod x = 0 := (three_dvd_iff_toZMod_eq_zero x).mp h3x
    have hxε := mem_padicBall_three_one_iff_toZMod.mp hx
    rw [hx0] at hxε
    rcases hε with rfl | rfl
    · simp at hxε
    · simp at hxε
  have hval_x : PadicInt.enatVal x = 0 :=
    enatVal_eq_natCast_iff_dvd_Z3.mpr ⟨by simp, by simpa using hx_ndvd⟩
  have hfac : x ^ (3 ^ t * k + 1) - x = x * (x ^ (3 ^ t * k) - 1) := by rw [pow_succ']; ring
  rw [hfac, PadicInt.enatVal_mul, hval_x, zero_add,
    enatVal_pow_sub_one_of_sign_Z3 hε hx hxne hk hεe]

/-- Standard level-$(t + l + 1)$ subball
$\varepsilon + 3^{l+1}(i + 1) + 3^{l+2} a + 3^{t+l+1}\mathbb{Z}_3$ partitioning the punctured ball
$(\varepsilon + 3\mathbb{Z}_3) \setminus \{\varepsilon\}$ for $t \ge 1$. -/
noncomputable def puncturedSubballZ3 (ε : ℤ_[3]) (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i : Fin 2) :
    Set ℤ_[3] :=
  padicBall 3
    (ε + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
      (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
    (t + l + 1)

lemma puncturedSubballZ3_def (ε : ℤ_[3]) (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i : Fin 2) :
    puncturedSubballZ3 ε t l a i =
      padicBall 3
        (ε + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
          (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
        (t + l + 1) := rfl

private lemma digitCode_lt_pow_three {t : ℕ} (ht : 1 ≤ t) (a : Fin (3 ^ (t - 1))) (i : Fin 2) :
    i.val + 1 + 3 * a.val < 3 ^ t := by
  have hi : i.val < 2 := i.isLt
  have ha : a.val < 3 ^ (t - 1) := a.isLt
  have hpow : 3 ^ t = 3 * 3 ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
  omega

/-- Every point $x \in \mathrm{puncturedSubballZ3}\,\varepsilon\,t\,l\,a\,i$ ($t \ge 1$) satisfies
$v_3(x - \varepsilon) = l + 1$. -/
theorem enatVal_sub_eq_of_mem_puncturedSubballZ3 {ε x : ℤ_[3]} {t l : ℕ} (ht : 1 ≤ t)
    {a : Fin (3 ^ (t - 1))} {i : Fin 2} (hx : x ∈ puncturedSubballZ3 ε t l a i) :
    PadicInt.enatVal (x - ε) = ((l + 1 : ℕ) : ℕ∞) := by
  let c := ε + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
    (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])
  let n : ℕ := i.val + 1 + 3 * a.val
  have hc_sub : c - ε = (3 : ℤ_[3]) ^ (l + 1) * (n : ℤ_[3]) := by
    dsimp only [c, n]
    rw [show l + 2 = (l + 1) + 1 by omega, pow_succ]
    push_cast
    ring
  have hn_ndvd : ¬ (3 : ℤ_[3]) ∣ (n : ℤ_[3]) := by
    rw [← pow_one (3 : ℤ_[3]), three_pow_dvd_natCast_iff, pow_one]
    have hi : i.val < 2 := i.isLt
    dsimp only [n]
    omega
  have hn_val : PadicInt.enatVal (n : ℤ_[3]) = 0 :=
    enatVal_eq_natCast_iff_dvd_Z3.mpr ⟨by simp, by simpa using hn_ndvd⟩
  have hc_val : PadicInt.enatVal (c - ε) = ((l + 1 : ℕ) : ℕ∞) := by
    rw [hc_sub, PadicInt.enatVal_mul, PadicInt.enatVal_pow, enatVal_three_Z3, mul_one, hn_val,
      add_zero]
  have hxc_val : ((t + l + 1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (x - c) := by
    rw [PadicInt.le_enatVal_iff_pow_dvd]
    exact hx
  have hlt : PadicInt.enatVal (c - ε) < PadicInt.enatVal (x - c) := by
    rw [hc_val]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : l + 1 < t + l + 1)) hxc_val
  rw [show x - ε = (c - ε) + (x - c) by ring,
    PadicInt.enatVal_add_eq_min_of_ne hlt.ne, min_eq_left hlt.le, hc_val]

/-- For $t \ge 1$ and $\varepsilon \in \mathbb{Z}_3$, the subballs
`puncturedSubballZ3 ε t l a i` are pairwise disjoint across
$(l, a, i) \in \mathbb{N} \times \mathrm{Fin}(3^{t-1}) \times \mathrm{Fin}\,2$. -/
theorem pairwise_disjoint_puncturedSubballZ3 (ε : ℤ_[3]) {t : ℕ} (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (3 ^ (t - 1)) × Fin 2 ↦
      Disjoint (puncturedSubballZ3 ε t p.1 p.2.1 p.2.2)
        (puncturedSubballZ3 ε t q.1 q.2.1 q.2.2)) := by
  rintro ⟨l₁, a₁, i₁⟩ ⟨l₂, a₂, i₂⟩ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hl_eq : l₁ = l₂ := by
    have hv₁ := enatVal_sub_eq_of_mem_puncturedSubballZ3 ht hx₁
    have hv₂ := enatVal_sub_eq_of_mem_puncturedSubballZ3 ht hx₂
    have hsucc : l₁ + 1 = l₂ + 1 := by exact_mod_cast hv₁.symm.trans hv₂
    omega
  subst hl_eq
  let n₁ : ℕ := i₁.val + 1 + 3 * a₁.val
  let n₂ : ℕ := i₂.val + 1 + 3 * a₂.val
  rw [puncturedSubballZ3_def, mem_padicBall_iff] at hx₁ hx₂
  have hdiff : (3 : ℤ_[3]) ^ (t + l₁ + 1) ∣
      (3 : ℤ_[3]) ^ (l₁ + 1) * ((n₁ : ℤ_[3]) - (n₂ : ℤ_[3])) := by
    have hd₁ : (3 : ℤ_[3]) ^ (t + l₁ + 1) ∣
        x - (ε + (3 : ℤ_[3]) ^ (l₁ + 1) * (n₁ : ℤ_[3])) := by
      convert hx₁ using 2
      dsimp only [n₁]
      rw [show l₁ + 2 = (l₁ + 1) + 1 by omega, pow_succ]
      push_cast; ring
    have hd₂ : (3 : ℤ_[3]) ^ (t + l₁ + 1) ∣
        x - (ε + (3 : ℤ_[3]) ^ (l₁ + 1) * (n₂ : ℤ_[3])) := by
      convert hx₂ using 2
      dsimp only [n₂]
      rw [show l₁ + 2 = (l₁ + 1) + 1 by omega, pow_succ]
      push_cast; ring
    convert dvd_sub hd₂ hd₁ using 1
    ring
  rw [show t + l₁ + 1 = (l₁ + 1) + t by omega, pow_add] at hdiff
  have hdvd_t : (3 : ℤ_[3]) ^ t ∣ (n₁ : ℤ_[3]) - (n₂ : ℤ_[3]) :=
    (mul_dvd_mul_iff_left (pow_ne_zero (l₁ + 1) three_ne_zero_Z3)).mp hdiff
  have hmod_eq : (n₁ : ZMod (3 ^ t)) = (n₂ : ZMod (3 ^ t)) := by
    have hto := (toZModPow_three_eq_iff_dvd_sub t).mpr hdvd_t
    simpa only [map_natCast] using hto.symm
  have hval_eq := congrArg ZMod.val hmod_eq
  have : NeZero (3 ^ t) := ⟨pow_ne_zero t (by decide)⟩
  rw [ZMod.val_natCast_of_lt (digitCode_lt_pow_three ht a₁ i₁),
    ZMod.val_natCast_of_lt (digitCode_lt_pow_three ht a₂ i₂)] at hval_eq
  have hi₁ : i₁.val < 2 := i₁.isLt
  have hi₂ : i₂.val < 2 := i₂.isLt
  have hn_eq : i₁.val + 1 + 3 * a₁.val = i₂.val + 1 + 3 * a₂.val := hval_eq
  have hi_eq : i₁ = i₂ := Fin.ext (by omega)
  have ha_eq : a₁ = a₂ := Fin.ext (by omega)
  exact hne (by subst hi_eq ha_eq; rfl)

/-- For $t \ge 1$ and $\varepsilon \in \mathbb{Z}_3$, the union of
`puncturedSubballZ3 ε t l a i` over $(l, a, i)$ equals
$(\varepsilon + 3\mathbb{Z}_3) \setminus \{\varepsilon\}$. -/
theorem biUnion_puncturedSubballZ3 (ε : ℤ_[3]) {t : ℕ} (ht : 1 ≤ t) :
    (⋃ (l : ℕ) (a : Fin (3 ^ (t - 1))) (i : Fin 2), puncturedSubballZ3 ε t l a i) =
      padicBall 3 ε 1 \ {ε} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hxB, hxne⟩ ↦ ?_)
  · simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨l, a, i, hxl⟩
    have hv := enatVal_sub_eq_of_mem_puncturedSubballZ3 ht hxl
    refine ⟨?_, ?_⟩
    · rw [mem_padicBall_iff_enatVal, hv]
      exact_mod_cast (by omega : 1 ≤ l + 1)
    · rw [Set.mem_singleton_iff]
      intro hxε
      rw [hxε, sub_self, PadicInt.enatVal_zero] at hv
      exact ENat.natCast_ne_top _ hv.symm
  · rw [Set.mem_singleton_iff] at hxne
    have hne0 : x - ε ≠ 0 := sub_ne_zero.mpr hxne
    have hge1 : (1 : ℕ∞) ≤ PadicInt.enatVal (x - ε) := mem_padicBall_iff_enatVal.mp hxB
    have hne_top : PadicInt.enatVal (x - ε) ≠ ⊤ := (PadicInt.enatVal_ne_top_iff _).mpr hne0
    let v : ℕ := (PadicInt.enatVal (x - ε)).toNat
    have hv_eq : PadicInt.enatVal (x - ε) = (v : ℕ∞) := (ENat.natCast_toNat hne_top).symm
    have hv1 : 1 ≤ v := by exact_mod_cast (hv_eq ▸ hge1)
    let l : ℕ := v - 1
    have hvl : v = l + 1 := (Nat.sub_add_cancel hv1).symm
    rw [hvl] at hv_eq
    rcases enatVal_eq_natCast_iff_dvd_Z3.mp hv_eq with ⟨hdvd_l1, hndvd_l2⟩
    let u : ℤ_[3] := divideByPPow 3 (l + 1) (x - ε)
    have hu_mul : (3 : ℤ_[3]) ^ (l + 1) * u = x - ε := pow_mul_divideByPPow hdvd_l1
    have hu_ndvd : ¬ (3 : ℤ_[3]) ∣ u := fun hdu ↦ hndvd_l2 <| by
      rw [pow_succ, ← hu_mul]; exact mul_dvd_mul_left _ hdu
    have : NeZero (3 ^ t) := ⟨pow_ne_zero t (by decide)⟩
    let n : ℕ := (PadicInt.toZModPow t u).val
    have hn_lt : n < 3 ^ t := ZMod.val_lt _
    have hu_n : (3 : ℤ_[3]) ^ t ∣ u - (n : ℤ_[3]) := by
      rw [← toZModPow_three_eq_iff_dvd_sub, map_natCast]
      exact (ZMod.natCast_zmod_val _)
    have hn_mod3 : n % 3 ≠ 0 := fun hm0 ↦ hu_ndvd <| by
      have hd3_t : (3 : ℤ_[3]) ∣ u - (n : ℤ_[3]) :=
        (dvd_pow_self (3 : ℤ_[3]) (by omega : t ≠ 0)).trans hu_n
      have hd3_n : (3 : ℤ_[3]) ∣ (n : ℤ_[3]) := by
        rw [← pow_one (3 : ℤ_[3]), three_pow_dvd_natCast_iff, pow_one]
        exact Nat.dvd_of_mod_eq_zero hm0
      simpa using dvd_add hd3_t hd3_n
    have hn_mod_lt : n % 3 < 3 := Nat.mod_lt n (by decide)
    let i : Fin 2 := ⟨n % 3 - 1, by omega⟩
    have ha_lt : n / 3 < 3 ^ (t - 1) := by
      apply Nat.div_lt_of_lt_mul
      simpa [show 3 * 3 ^ (t - 1) = 3 ^ t by
        conv_rhs => rw [← Nat.sub_add_cancel ht, pow_succ']] using hn_lt
    let a : Fin (3 ^ (t - 1)) := ⟨n / 3, ha_lt⟩
    have hni : (i.val + 1) + 3 * a.val = n := by
      dsimp only [i, a]
      have h1 : n % 3 - 1 + 1 = n % 3 := by omega
      rw [h1, Nat.mod_add_div]
    simp only [Set.mem_iUnion]
    refine ⟨l, a, i, ?_⟩
    rw [puncturedSubballZ3_def, mem_padicBall_iff]
    have hcenter : x - (ε + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
        (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])) =
        (3 : ℤ_[3]) ^ (l + 1) * (u - (n : ℤ_[3])) := by
      have hn_cast : ((n : ℕ) : ℤ_[3]) =
          ((i.val + 1 : ℕ) : ℤ_[3]) + 3 * (a.val : ℤ_[3]) := by
        rw [← hni]; push_cast; ring
      rw [hn_cast, show l + 2 = (l + 1) + 1 by omega, pow_succ]
      linear_combination -hu_mul
    rw [hcenter, show t + l + 1 = (l + 1) + t by omega, pow_add]
    exact mul_dvd_mul_left _ hu_n

end ThreeAdicFoundations

/-! ### 2. Case $m \equiv 0 \pmod 3$ ($m \equiv 0, 3 \pmod 6$) -/

section ModThreeZero

private lemma padicBall_subset_attractingBasin_of_mod3_eq_0 {m : ℕ}
    (hm3 : m % 3 = 0) {z : ℤ_[3]} (hfix : Function.IsFixedPt (monomialMap 3 m) z) :
    padicBall 3 z 1 ⊆ attractingBasin (monomialMap 3 m) {z} := by
  rw [← eval_monomialPoly m] at hfix ⊢
  refine padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevel hfix ?_
  rw [growsTailsAtLevel_iff_exists]
  have hcyc : IsCycleAtLevel (monomialPoly 3 m) 1 1 {PadicInt.toZModPow 1 z} := by
    rw [isCycleAtLevel_singleton_iff, evalModPow_toZModPow, hfix.eq]
    exact ⟨le_rfl, rfl⟩
  refine ⟨hcyc, z, Finset.mem_singleton_self _, ?_⟩
  rw [cycleMultiplier_one, eval_derivative_monomialPoly, map_mul, map_natCast]
  have hm0 : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).mpr (Nat.dvd_of_mod_eq_zero hm3)
  rw [hm0, zero_mul]

/-- For $m \ge 2$ with $m \equiv 0 \pmod 6$, the monomial map $x \mapsto x^m$ on $\mathbb{Z}_3$ has
fixed-point set $\{0, 1\}$, no clopen minimal components, and minimal decomposition
$\mathbb{Z}_3 = \{0, 1\} \sqcup ((3\mathbb{Z}_3 \setminus \{0\}) \cup
((1 + 3\mathbb{Z}_3) \setminus \{1\}) \cup (-1 + 3\mathbb{Z}_3))$, where the attracting basin of
$\{0\}$ is $3\mathbb{Z}_3$ and the attracting basin of $\{1\}$ is
$(1 + 3\mathbb{Z}_3) \cup (-1 + 3\mathbb{Z}_3)$. -/
theorem thm_Z3_mod6_eq_0 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 0) :
    IsMinimalDecomposition (monomialMap 3 m) ({0, 1} : Set ℤ_[3]) PEmpty.elim
      ((padicBall 3 0 1 \ {0}) ∪ (padicBall 3 1 1 \ {1}) ∪ padicBall 3 (-1) 1) ∧
    {x : ℤ_[3] | Function.IsFixedPt (monomialMap 3 m) x} = {0, 1} ∧
    attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 ∧
    attractingBasin (monomialMap 3 m) {1} = padicBall 3 1 1 ∪ padicBall 3 (-1) 1 := by
  have hm3 : m % 3 = 0 := by omega
  have hm_even : Even m := ⟨m / 2, by omega⟩
  have hfix0 : Function.IsFixedPt (monomialMap 3 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 3 m) 1 := one_pow m
  have hbas0 : attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 :=
    attractingBasin_zero_Z3 hm
  have hbas1_one : padicBall 3 1 1 ⊆ attractingBasin (monomialMap 3 m) {1} :=
    padicBall_subset_attractingBasin_of_mod3_eq_0 hm3 hfix1
  have hbas1_sub :
      padicBall 3 1 1 ∪ padicBall 3 (-1) 1 ⊆ attractingBasin (monomialMap 3 m) {1} := by
    rintro x (hx1 | hxn1)
    · exact hbas1_one hx1
    · rw [preimage_subset_attractingBasin]
      exact hbas1_one (monomialMap_mem_ball_one_of_even_Z3 hm_even hxn1)
  have hbas1 : attractingBasin (monomialMap 3 m) {1} = padicBall 3 1 1 ∪ padicBall 3 (-1) 1 := by
    refine Subset.antisymm (fun x hx ↦ ?_) hbas1_sub
    have hx_univ : x ∈ padicBall 3 0 1 ∪ padicBall 3 1 1 ∪ padicBall 3 (-1) 1 :=
      univ_eq_union_balls_Z3.symm ▸ Set.mem_univ x
    rcases hx_univ with (hx0 | hx1) | hxn1
    · exfalso
      exact Set.disjoint_left.mp
        (disjoint_attractingBasin_singleton_Z3 (f := monomialMap 3 m) zero_ne_one)
        (hbas0.symm ▸ hx0) hx
    · exact Or.inl hx1
    · exact Or.inr hxn1
  let P : Set ℤ_[3] := {0, 1}
  let B : Set ℤ_[3] := (padicBall 3 0 1 \ {0}) ∪ (padicBall 3 1 1 \ {1}) ∪ padicBall 3 (-1) 1
  have hPfix : ∀ y ∈ P, Function.IsFixedPt (monomialMap 3 m) y := by
    rintro y (rfl | rfl)
    exacts [hfix0, hfix1]
  have huniv : P ∪ (⋃ i : PEmpty, PEmpty.elim i) ∪ B = Set.univ := by
    rw [Set.iUnion_of_empty, Set.union_empty, ← univ_eq_union_balls_Z3]
    ext x
    simp only [P, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    have h0 : x = 0 → x ∈ padicBall 3 0 1 := fun h ↦ h ▸ center_mem_padicBall 3 0 1
    have h1 : x = 1 → x ∈ padicBall 3 1 1 := fun h ↦ h ▸ center_mem_padicBall 3 1 1
    tauto
  have hPB : Disjoint P B := by
    refine Set.disjoint_left.mpr fun x hxP hxB ↦ ?_
    rcases hxP with rfl | rfl
    · rcases hxB with (⟨_, hne⟩ | ⟨hx1, _⟩) | hxn1
      · exact hne rfl
      · exact Set.disjoint_left.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 0 1) hx1
      · exact Set.disjoint_left.mp disjoint_balls_Z3_0n1 (center_mem_padicBall 3 0 1) hxn1
    · rcases hxB with (⟨hx0, _⟩ | ⟨_, hne⟩) | hxn1
      · exact Set.disjoint_right.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 1 1) hx0
      · exact hne rfl
      · exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 (center_mem_padicBall 3 1 1) hxn1
  have hdec : IsMinimalDecomposition (monomialMap 3 m) P PEmpty.elim B :=
    isMinimalDecomposition_of_components huniv (by simp) hPB (by simp) (fun i ↦ PEmpty.elim i)
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
      (Set.toFinite _) (fun i ↦ PEmpty.elim i)
      (fun x hxB ↦ Or.inl <| by
        rcases hxB with (⟨hx0, _⟩ | ⟨hx1, _⟩) | hxn1
        · exact ⟨0, by simp [P], by rw [range_iterate_of_isFixedPt_Z3 hfix0, hbas0]; exact hx0⟩
        · exact ⟨1, by simp [P],
            by rw [range_iterate_of_isFixedPt_Z3 hfix1, hbas1]; exact Or.inl hx1⟩
        · exact ⟨1, by simp [P],
            by rw [range_iterate_of_isFixedPt_Z3 hfix1, hbas1]; exact Or.inr hxn1⟩)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_Z3 hdec hPfix, hbas0, hbas1⟩

/-- For $m \ge 2$ with $m \equiv 3 \pmod 6$, the monomial map $x \mapsto x^m$ on $\mathbb{Z}_3$ has
fixed-point set $\{0, 1, -1\}$, no clopen minimal components, and minimal decomposition
$\mathbb{Z}_3 = \{0, 1, -1\} \sqcup ((3\mathbb{Z}_3 \setminus \{0\}) \cup
((1 + 3\mathbb{Z}_3) \setminus \{1\}) \cup ((-1 + 3\mathbb{Z}_3) \setminus \{-1\}))$, with exact
attracting basins $3\mathbb{Z}_3$, $1 + 3\mathbb{Z}_3$, and $-1 + 3\mathbb{Z}_3$ around $\{0\}$,
$\{1\}$, and $\{-1\}$, respectively. -/
theorem thm_Z3_mod6_eq_3 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 3) :
    IsMinimalDecomposition (monomialMap 3 m) ({0, 1, -1} : Set ℤ_[3]) PEmpty.elim
      ((padicBall 3 0 1 \ {0}) ∪ (padicBall 3 1 1 \ {1}) ∪ (padicBall 3 (-1) 1 \ {-1})) ∧
    {x : ℤ_[3] | Function.IsFixedPt (monomialMap 3 m) x} = {0, 1, -1} ∧
    attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 ∧
    attractingBasin (monomialMap 3 m) {1} = padicBall 3 1 1 ∧
    attractingBasin (monomialMap 3 m) {-1} = padicBall 3 (-1) 1 := by
  have hm3 : m % 3 = 0 := by omega
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hfix0 : Function.IsFixedPt (monomialMap 3 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 3 m) 1 := one_pow m
  have hfixn1 : Function.IsFixedPt (monomialMap 3 m) (-1) := hodd.neg_one_pow
  have hsub0 : padicBall 3 0 1 ⊆ attractingBasin (monomialMap 3 m) {0} :=
    (prop_pZp_attracting_basin 3 hm).2.2.2
  have hsub1 : padicBall 3 1 1 ⊆ attractingBasin (monomialMap 3 m) {1} :=
    padicBall_subset_attractingBasin_of_mod3_eq_0 hm3 hfix1
  have hsubn1 : padicBall 3 (-1) 1 ⊆ attractingBasin (monomialMap 3 m) {-1} :=
    padicBall_subset_attractingBasin_of_mod3_eq_0 hm3 hfixn1
  have hd01 := disjoint_attractingBasin_singleton_Z3 (f := monomialMap 3 m) zero_ne_one
  have hd0n1 := disjoint_attractingBasin_singleton_Z3 (f := monomialMap 3 m) zero_ne_neg_one_Z3
  have hd1n1 := disjoint_attractingBasin_singleton_Z3 (f := monomialMap 3 m) one_ne_neg_one_Z3
  have hbas0 : attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 :=
    attractingBasin_zero_Z3 hm
  have hbas1 : attractingBasin (monomialMap 3 m) {1} = padicBall 3 1 1 := by
    refine Subset.antisymm (fun x hx ↦ ?_) hsub1
    rcases (univ_eq_union_balls_Z3.symm ▸ Set.mem_univ x :
        x ∈ padicBall 3 0 1 ∪ padicBall 3 1 1 ∪ padicBall 3 (-1) 1) with (hx0 | hx1) | hxn1
    · exact False.elim (Set.disjoint_left.mp hd01 (hsub0 hx0) hx)
    · exact hx1
    · exact False.elim (Set.disjoint_left.mp hd1n1 hx (hsubn1 hxn1))
  have hbasn1 : attractingBasin (monomialMap 3 m) {-1} = padicBall 3 (-1) 1 := by
    refine Subset.antisymm (fun x hx ↦ ?_) hsubn1
    rcases (univ_eq_union_balls_Z3.symm ▸ Set.mem_univ x :
        x ∈ padicBall 3 0 1 ∪ padicBall 3 1 1 ∪ padicBall 3 (-1) 1) with (hx0 | hx1) | hxn1
    · exact False.elim (Set.disjoint_left.mp hd0n1 (hsub0 hx0) hx)
    · exact False.elim (Set.disjoint_left.mp hd1n1 (hsub1 hx1) hx)
    · exact hxn1
  let P : Set ℤ_[3] := {0, 1, -1}
  let B : Set ℤ_[3] :=
    (padicBall 3 0 1 \ {0}) ∪ (padicBall 3 1 1 \ {1}) ∪ (padicBall 3 (-1) 1 \ {-1})
  have hPfix : ∀ y ∈ P, Function.IsFixedPt (monomialMap 3 m) y := by
    rintro y (rfl | rfl | rfl)
    exacts [hfix0, hfix1, hfixn1]
  have huniv : P ∪ (⋃ i : PEmpty, PEmpty.elim i) ∪ B = Set.univ := by
    rw [Set.iUnion_of_empty, Set.union_empty, ← univ_eq_union_balls_Z3]
    ext x
    simp only [P, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    have h0 : x = 0 → x ∈ padicBall 3 0 1 := fun h ↦ h ▸ center_mem_padicBall 3 0 1
    have h1 : x = 1 → x ∈ padicBall 3 1 1 := fun h ↦ h ▸ center_mem_padicBall 3 1 1
    have hn1 : x = -1 → x ∈ padicBall 3 (-1) 1 := fun h ↦ h ▸ center_mem_padicBall 3 (-1) 1
    tauto
  have hPB : Disjoint P B := by
    refine Set.disjoint_left.mpr fun x hxP hxB ↦ ?_
    rcases hxP with rfl | rfl | rfl
    · rcases hxB with (⟨_, hne⟩ | ⟨hx1, _⟩) | ⟨hxn1, _⟩
      · exact hne rfl
      · exact Set.disjoint_left.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 0 1) hx1
      · exact Set.disjoint_left.mp disjoint_balls_Z3_0n1 (center_mem_padicBall 3 0 1) hxn1
    · rcases hxB with (⟨hx0, _⟩ | ⟨_, hne⟩) | ⟨hxn1, _⟩
      · exact Set.disjoint_right.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 1 1) hx0
      · exact hne rfl
      · exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 (center_mem_padicBall 3 1 1) hxn1
    · rcases hxB with (⟨hx0, _⟩ | ⟨hx1, _⟩) | ⟨_, hne⟩
      · exact Set.disjoint_right.mp disjoint_balls_Z3_0n1 (center_mem_padicBall 3 (-1) 1) hx0
      · exact Set.disjoint_right.mp disjoint_balls_Z3_1n1 (center_mem_padicBall 3 (-1) 1) hx1
      · exact hne rfl
  have hdec : IsMinimalDecomposition (monomialMap 3 m) P PEmpty.elim B :=
    isMinimalDecomposition_of_components huniv (by simp) hPB (by simp) (fun i ↦ PEmpty.elim i)
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
      (Set.toFinite _) (fun i ↦ PEmpty.elim i)
      (fun x hxB ↦ Or.inl <| by
        rcases hxB with (⟨hx0, _⟩ | ⟨hx1, _⟩) | ⟨hxn1, _⟩
        · exact ⟨0, by simp [P], by rw [range_iterate_of_isFixedPt_Z3 hfix0, hbas0]; exact hx0⟩
        · exact ⟨1, by simp [P], by rw [range_iterate_of_isFixedPt_Z3 hfix1, hbas1]; exact hx1⟩
        · exact ⟨-1, by simp [P],
            by rw [range_iterate_of_isFixedPt_Z3 hfixn1, hbasn1]; exact hxn1⟩)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_Z3 hdec hPfix, hbas0, hbas1, hbasn1⟩

end ModThreeZero

/-! ### 3. Case $m \equiv 1 \pmod 3$ ($m \equiv 1, 4 \pmod 6$) -/

section ModThreeOne

/-- Cylinder of a singleton residue `{PadicInt.toZModPow L c}` equals `padicBall 3 c L`. -/
theorem cycleCylinder_singleton_toZModPow_Z3 (L : ℕ) (c : ℤ_[3]) :
    cycleCylinder L {PadicInt.toZModPow L c} = padicBall 3 c L := by
  ext x
  rw [mem_cycleCylinder_iff, Finset.mem_singleton, mem_padicBall_iff_toZModPow]

/-- Every point $x \in \varepsilon + 3^{l+1}(i + 1) + 3^{l+2}\mathbb{Z}_3$ ($i \in \mathrm{Fin}\,2$)
satisfies $v_3(x - \varepsilon) = l + 1$. -/
theorem enatVal_sub_eq_of_mem_shell_ball_Z3 {ε x : ℤ_[3]} {l : ℕ} {i : Fin 2}
    (hx : x ∈ padicBall 3 (ε + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3])) (l + 2)) :
    PadicInt.enatVal (x - ε) = ((l + 1 : ℕ) : ℕ∞) := by
  let c : ℤ_[3] := ε + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3])
  have hi_ndvd : ¬ (3 : ℤ_[3]) ∣ ((i.val + 1 : ℕ) : ℤ_[3]) := by
    rw [← pow_one (3 : ℤ_[3]), three_pow_dvd_natCast_iff, pow_one]
    have hi : i.val < 2 := i.isLt
    omega
  have hi_val : PadicInt.enatVal ((i.val + 1 : ℕ) : ℤ_[3]) = 0 :=
    enatVal_eq_natCast_iff_dvd_Z3.mpr ⟨by simp, by simpa using hi_ndvd⟩
  have hc_val : PadicInt.enatVal (c - ε) = ((l + 1 : ℕ) : ℕ∞) := by
    rw [show c - ε = (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) by dsimp [c]; ring,
      PadicInt.enatVal_mul, PadicInt.enatVal_pow, enatVal_three_Z3, mul_one, hi_val, add_zero]
  have hxc_val : ((l + 2 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (x - c) :=
    (three_pow_dvd_iff_le_enatVal (l + 2) (x - c)).mp hx
  have hlt : PadicInt.enatVal (c - ε) < PadicInt.enatVal (x - c) := by
    rw [hc_val]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : l + 1 < l + 2)) hxc_val
  rw [show x - ε = (c - ε) + (x - c) by ring,
    PadicInt.enatVal_add_eq_min_of_ne hlt.ne, min_eq_left hlt.le, hc_val]

private noncomputable def subballCenter (ε : ℤ_[3]) (t l : ℕ) (a : Fin (3 ^ (t - 1)))
    (i : Fin 2) : ℤ_[3] :=
  ε + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) + (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3])

private lemma enatVal_monomial_sub_self_mod3_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 1)
    {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm : ε ^ (m - 1) = 1)
    (hx : x ∈ padicBall 3 ε 1) (hxne : x ≠ ε) :
    PadicInt.enatVal (x ^ m - x) = PadicInt.enatVal (x - ε) + (padicValNat 3 (m - 1) : ℕ∞) := by
  rcases exists_pow_three_mul_not_dvd_of_ne_zero (by omega : m - 1 ≠ 0) with ⟨k, hk_eq, hk3⟩
  have hm_eq : m = 3 ^ padicValNat 3 (m - 1) * k + 1 := by omega
  rw [hk_eq] at hεm
  conv_lhs => rw [hm_eq]
  exact enatVal_pow_succ_sub_self_Z3 hε hx hxne hk3 hεm

private lemma growsAtLevel_singleton_of_enatVal_mod3_eq_1 {m L : ℕ} (hm3 : m % 3 = 1)
    (hL : 1 ≤ L) {ε x : ℤ_[3]} (hεm : ε ^ (m - 1) = 1) (hx : x ∈ padicBall 3 ε 1)
    (hv : PadicInt.enatVal (x ^ m - x) = (L : ℕ∞)) :
    GrowsAtLevel (monomialPoly 3 m) L 1 {PadicInt.toZModPow L x} := by
  rcases enatVal_eq_natCast_iff_dvd_Z3.mp hv with ⟨hdvd, hndvd⟩
  have hcyc : IsCycleAtLevel (monomialPoly 3 m) L 1 {PadicInt.toZModPow L x} := by
    rw [isCycleAtLevel_singleton_iff, evalModPow_toZModPow, eval_monomialPoly_apply,
      monomialMap_apply]
    exact ⟨hL, ((toZModPow_three_eq_iff_dvd_sub L).mpr hdvd).symm⟩
  rw [growsAtLevel_iff_exists]
  refine ⟨hcyc, x, Finset.mem_singleton_self _, ?_, ?_⟩
  · rw [cycleMultiplier_one, eval_derivative_monomialPoly, map_mul, map_natCast, map_pow,
      mem_padicBall_three_one_iff_toZMod.mp hx, ← map_pow, hεm, map_one, mul_one,
      ← ZMod.natCast_mod m 3, hm3]
    simp
  · intro h0
    apply hndvd
    have h3 : (3 : ℤ_[3]) ∣ cycleShift (monomialPoly 3 m) L 1 x :=
      (three_dvd_iff_toZMod_eq_zero _).mpr h0
    have hmul := mul_dvd_mul_left ((3 : ℤ_[3]) ^ L) h3
    have hps := pow_mul_cycleShift hcyc (Finset.mem_singleton_self _)
    simp only [Nat.cast_ofNat, eval_monomialPoly_apply, monomialMap_apply,
      Function.iterate_one] at hps
    rwa [← pow_succ, hps] at hmul

private lemma isLiftAtLevel_growsForever_mod3_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 1)
    {ε : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm : ε ^ (m - 1) = 1) (l : ℕ) (i : Fin 2) :
    let t := padicValNat 3 (m - 1)
    let c₀ : ZMod (3 ^ (l + 2)) :=
      PadicInt.toZModPow (l + 2)
        (ε + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]))
    ∀ (k' : ℕ) (τ : Finset (ZMod (3 ^ (t + l + 1)))),
      IsLiftAtLevel (monomialPoly 3 m) (l + 2) (t + l + 1) {c₀} k' τ →
        k' = 1 ∧ GrowsForeverFromLevel (monomialPoly 3 m) (t + l + 1) 1 τ := by
  intro t c₀ k' τ ⟨hle, hcyc, him⟩
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  rcases hcyc.nonempty with ⟨y, hyτ⟩
  rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 3) (t + l + 1)) y with ⟨x, rfl⟩
  have hproj : PadicInt.toZModPow (l + 2) x = c₀ := by
    have hmem : ZMod.castHom (pow_dvd_pow 3 hle) (ZMod (3 ^ (l + 2)))
        (PadicInt.toZModPow (t + l + 1) x) ∈ ({c₀} : Finset (ZMod (3 ^ (l + 2)))) :=
      him ▸ Finset.mem_image_of_mem _ hyτ
    rw [Finset.mem_singleton, ZMod.castHom_apply, PadicInt.cast_toZModPow (l + 2) (t + l + 1) hle]
      at hmem
    exact hmem
  have hv_x : PadicInt.enatVal (x - ε) = ((l + 1 : ℕ) : ℕ∞) :=
    enatVal_sub_eq_of_mem_shell_ball_Z3 (mem_padicBall_iff_toZModPow.mpr hproj)
  have hx_ball : x ∈ padicBall 3 ε 1 := by
    rw [mem_padicBall_iff_enatVal, hv_x]; exact_mod_cast (by omega : 1 ≤ l + 1)
  have hxne : x ≠ ε := fun h ↦ by
    rw [h, sub_self, PadicInt.enatVal_zero] at hv_x
    exact ENat.natCast_ne_top _ hv_x.symm
  have hv_fx : PadicInt.enatVal (x ^ m - x) = ((t + l + 1 : ℕ) : ℕ∞) := by
    rw [enatVal_monomial_sub_self_mod3_eq_1 hm hm3 hε hεm hx_ball hxne, hv_x, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  have hg : GrowsAtLevel (monomialPoly 3 m) (t + l + 1) 1 {PadicInt.toZModPow (t + l + 1) x} :=
    growsAtLevel_singleton_of_enatVal_mod3_eq_1 hm3 (by omega) hεm hx_ball hv_fx
  have hfix_y : evalModPow (monomialPoly 3 m) (t + l + 1) (PadicInt.toZModPow (t + l + 1) x) =
      PadicInt.toZModPow (t + l + 1) x :=
    (isCycleAtLevel_singleton_iff.mp hg.1).2
  have hk'1 : k' = 1 := by
    rw [← hcyc.minimalPeriod_eq hyτ, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix_y]
  subst hk'1
  have hτ_eq : τ = {PadicInt.toZModPow (t + l + 1) x} := by
    have horb := (hcyc.forall_mem _ hyτ).2.2
    simpa using horb
  subst hτ_eq
  exact ⟨rfl, growsForeverFromLevel_of_growsAtLevel le_rfl (by omega : 2 ≤ t + l + 1) hg⟩

private lemma growsAtLevel_one_of_subballCenter_mod3_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 1)
    {ε : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm : ε ^ (m - 1) = 1) (l : ℕ)
    (a : Fin (3 ^ (padicValNat 3 (m - 1) - 1))) (i : Fin 2) :
    let t := padicValNat 3 (m - 1)
    GrowsAtLevel (monomialPoly 3 m) (t + l + 1) 1
      {PadicInt.toZModPow (t + l + 1) (subballCenter ε t l a i)} := by
  intro t
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  let c := subballCenter ε t l a i
  have hc_sub : c ∈ puncturedSubballZ3 ε t l a i := center_mem_padicBall 3 c (t + l + 1)
  have hv_c := enatVal_sub_eq_of_mem_puncturedSubballZ3 ht1 hc_sub
  have hc_ball : c ∈ padicBall 3 ε 1 := by
    rw [mem_padicBall_iff_enatVal, hv_c]; exact_mod_cast (by omega : 1 ≤ l + 1)
  have hc_ne : c ≠ ε := fun h ↦ by
    rw [h, sub_self, PadicInt.enatVal_zero] at hv_c
    exact ENat.natCast_ne_top _ hv_c.symm
  have hv_fc : PadicInt.enatVal (c ^ m - c) = ((t + l + 1 : ℕ) : ℕ∞) := by
    rw [enatVal_monomial_sub_self_mod3_eq_1 hm hm3 hε hεm hc_ball hc_ne, hv_c, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  exact growsAtLevel_singleton_of_enatVal_mod3_eq_1 hm3 (by omega) hεm hc_ball hv_fc

private lemma exists_subballCenter_of_growsAtLevel_one {m l : ℕ} (hm : 2 ≤ m) (hm3 : m % 3 = 1)
    {ε x : ℤ_[3]} (hε : ε = 1 ∨ ε = -1) (hεm : ε ^ (m - 1) = 1)
    (hx_ball : x ∈ padicBall 3 ε 1)
    (hg : GrowsAtLevel (monomialPoly 3 m) (padicValNat 3 (m - 1) + l + 1) 1
      {PadicInt.toZModPow (padicValNat 3 (m - 1) + l + 1) x}) :
    let t := padicValNat 3 (m - 1)
    ∃ (a : Fin (3 ^ (t - 1))) (i : Fin 2),
      PadicInt.toZModPow (t + l + 1) x =
        PadicInt.toZModPow (t + l + 1) (subballCenter ε t l a i) := by
  intro t
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hx_cyl : x ∈ cycleCylinder (t + l + 1) {PadicInt.toZModPow (t + l + 1) x} :=
    Finset.mem_singleton_self _
  have hb0 : PadicInt.toZMod (cycleShift (monomialPoly 3 m) (t + l + 1) 1 x) ≠ 0 :=
    (hg.2 x hx_cyl).2
  have hval_b : cycleValB (monomialPoly 3 m) (t + l + 1) 1 x = 0 :=
    enatVal_eq_natCast_iff_dvd_Z3.mpr ⟨by simp, by
      simpa [three_dvd_iff_toZMod_eq_zero] using hb0⟩
  have hv_fx : PadicInt.enatVal (x ^ m - x) = ((t + l + 1 : ℕ) : ℕ∞) := by
    have h := enatVal_iterate_sub_eq_add_cycleValB hg.1 hx_cyl
    rw [hval_b, add_zero] at h
    simpa [eval_monomialPoly_apply] using h
  have hxne : x ≠ ε := fun hxeq ↦ by
    have hfix : x ^ m = x := by
      rw [hxeq, show m = (m - 1) + 1 by omega, pow_succ', hεm, mul_one]
    rw [hfix, sub_self, PadicInt.enatVal_zero] at hv_fx
    exact ENat.natCast_ne_top _ hv_fx.symm
  have hx_mem : x ∈ padicBall 3 ε 1 \ {ε} := ⟨hx_ball, hxne⟩
  rw [← biUnion_puncturedSubballZ3 ε ht1, Set.mem_iUnion] at hx_mem
  rcases hx_mem with ⟨l', hx_mem⟩
  rw [Set.mem_iUnion] at hx_mem
  rcases hx_mem with ⟨a, hx_mem⟩
  rw [Set.mem_iUnion] at hx_mem
  rcases hx_mem with ⟨i, hx_sub⟩
  have hv_sub := enatVal_sub_eq_of_mem_puncturedSubballZ3 ht1 hx_sub
  have hveq : PadicInt.enatVal (x ^ m - x) = ((l' + 1 + t : ℕ) : ℕ∞) := by
    rw [enatVal_monomial_sub_self_mod3_eq_1 hm hm3 hε hεm hx_ball hxne, hv_sub, ← Nat.cast_add]
  have hl_eq : l' = l := by
    have hcast : l' + 1 + t = t + l + 1 := by exact_mod_cast hveq.symm.trans hv_fx
    omega
  subst hl_eq
  refine ⟨a, i, ?_⟩
  rw [puncturedSubballZ3_def, mem_padicBall_iff_toZModPow] at hx_sub
  exact hx_sub

/-- For $m \ge 2$ with $m \equiv 1 \pmod 6$ and $t = \nu_3(m - 1)$, we have $t \ge 1$, the monomial
polynomial $X^m$ has exactly $4 \cdot 3^{t - 1}$ growing $1$-cycles at every level $L \ge t + 1$,
and every lift at level $t + l + 1$ of $\{\pm 1 + 3^{l+1} i\}$ ($i \in \{1, 2\}$) has length $1$
and grows forever. -/
theorem prop_Z3_mod6_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 1) :
    let t := padicValNat 3 (m - 1)
    1 ≤ t ∧
    (∀ L : ℕ, t + 1 ≤ L →
      {σ : Finset (ZMod (3 ^ L)) | GrowsAtLevel (monomialPoly 3 m) L 1 σ}.ncard =
        4 * 3 ^ (t - 1)) ∧
    (∀ (l : ℕ) (i j : Fin 2),
      let c₀ : ZMod (3 ^ (l + 2)) :=
        PadicInt.toZModPow (l + 2)
          (signUnitZ3 j + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]))
      ∀ (k' : ℕ) (τ : Finset (ZMod (3 ^ (t + l + 1)))),
        IsLiftAtLevel (monomialPoly 3 m) (l + 2) (t + l + 1) {c₀} k' τ →
          k' = 1 ∧ GrowsForeverFromLevel (monomialPoly 3 m) (t + l + 1) 1 τ) := by
  intro t
  have hm3 : m % 3 = 1 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hm1_even : Even (m - 1) := ⟨(m - 1) / 2, by omega⟩
  have hsign_pow : ∀ j : Fin 2, (signUnitZ3 j) ^ (m - 1) = 1 := fun j ↦ by
    fin_cases j
    · simp
    · simpa using hm1_even.neg_one_pow
  refine ⟨ht1, fun L hL ↦ ?_, fun l i j ↦
    isLiftAtLevel_growsForever_mod3_eq_1 hm hm3 (signUnitZ3_eq_one_or_neg_one j) (hsign_pow j) l i⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = t + l + 1 := ⟨L - t - 1, by omega⟩
  let φ : Fin (3 ^ (t - 1)) × Fin 2 × Fin 2 → Finset (ZMod (3 ^ (t + l + 1))) :=
    fun p ↦ {PadicInt.toZModPow (t + l + 1) (subballCenter (signUnitZ3 p.2.2) t l p.1 p.2.1)}
  have hset : {σ : Finset (ZMod (3 ^ (t + l + 1))) |
      GrowsAtLevel (monomialPoly 3 m) (t + l + 1) 1 σ} = Set.range φ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, φ]
    constructor
    · intro hg
      rcases Finset.card_eq_one.mp hg.1.card_eq with ⟨u, rfl⟩
      rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 3) (t + l + 1)) u with ⟨x, rfl⟩
      have ha1 := (hg.2 x (Finset.mem_singleton_self _)).1
      have hx_ne0 : PadicInt.toZMod x ≠ 0 := fun hx0 ↦ by
        rw [cycleMultiplier_one, eval_derivative_monomialPoly, map_mul, map_pow, hx0,
          zero_pow (by omega : m - 1 ≠ 0), mul_zero] at ha1
        exact zero_ne_one ha1
      have hj_ex : ∃ j : Fin 2, x ∈ padicBall 3 (signUnitZ3 j) 1 := by
        rcases zmod_three_cases (PadicInt.toZMod x) with h0 | h1 | hn1
        · exact False.elim (hx_ne0 h0)
        · exact ⟨0, by rw [mem_padicBall_three_one_iff_toZMod, signUnitZ3_zero, map_one]; exact h1⟩
        · exact ⟨1, by
            rw [mem_padicBall_three_one_iff_toZMod, signUnitZ3_one, map_neg, map_one]; exact hn1⟩
      rcases hj_ex with ⟨j, hx_ball⟩
      rcases exists_subballCenter_of_growsAtLevel_one hm hm3 (signUnitZ3_eq_one_or_neg_one j)
        (hsign_pow j) hx_ball hg with ⟨a, i, hto⟩
      exact ⟨a, i, j, by rw [hto]⟩
    · rintro ⟨a, i, j, rfl⟩
      exact growsAtLevel_one_of_subballCenter_mod3_eq_1 hm hm3 (signUnitZ3_eq_one_or_neg_one j)
        (hsign_pow j) l a i
  have hinj : Function.Injective φ := by
    rintro ⟨a₁, i₁, j₁⟩ ⟨a₂, i₂, j₂⟩ hφ
    have hto := Finset.singleton_injective hφ
    let c₁ := subballCenter (signUnitZ3 j₁) t l a₁ i₁
    have hc₁_mem₁ : c₁ ∈ puncturedSubballZ3 (signUnitZ3 j₁) t l a₁ i₁ :=
      center_mem_padicBall 3 c₁ (t + l + 1)
    have hc₁_mem₂ : c₁ ∈ puncturedSubballZ3 (signUnitZ3 j₂) t l a₂ i₂ :=
      mem_padicBall_iff_toZModPow.mpr hto
    have hj_eq : j₁ = j₂ := by
      have hv₁ := enatVal_sub_eq_of_mem_puncturedSubballZ3 ht1 hc₁_mem₁
      have hv₂ := enatVal_sub_eq_of_mem_puncturedSubballZ3 ht1 hc₁_mem₂
      have hb₁ : c₁ ∈ padicBall 3 (signUnitZ3 j₁) 1 := by
        rw [mem_padicBall_iff_enatVal, hv₁]; exact_mod_cast (by omega : 1 ≤ l + 1)
      have hb₂ : c₁ ∈ padicBall 3 (signUnitZ3 j₂) 1 := by
        rw [mem_padicBall_iff_enatVal, hv₂]; exact_mod_cast (by omega : 1 ≤ l + 1)
      fin_cases j₁ <;> fin_cases j₂
      · rfl
      · exact False.elim (Set.disjoint_left.mp disjoint_balls_Z3_1n1 hb₁ hb₂)
      · exact False.elim (Set.disjoint_right.mp disjoint_balls_Z3_1n1 hb₁ hb₂)
      · rfl
    subst hj_eq
    by_contra hne
    have hne' : (l, a₁, i₁) ≠ (l, a₂, i₂) := fun h ↦ by
      injection h with _ h2; injection h2 with ha hi; exact hne (by subst ha hi; rfl)
    exact Set.disjoint_left.mp (pairwise_disjoint_puncturedSubballZ3 (signUnitZ3 j₁) ht1 hne')
      hc₁_mem₁ hc₁_mem₂
  rw [hset, Set.ncard_range_of_injective hinj]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  ring

/-- For $m \ge 2$ with $m \equiv 4 \pmod 6$ and $t = \nu_3(m - 1)$, we have $t \ge 1$, the monomial
polynomial $X^m$ has exactly $2 \cdot 3^{t - 1}$ growing $1$-cycles at every level $L \ge t + 1$,
and every lift at level $t + l + 1$ of $\{1 + 3^{l+1} i\}$ ($i \in \{1, 2\}$) has length $1$ and
grows forever. -/
theorem prop_Z3_mod6_eq_4 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 4) :
    let t := padicValNat 3 (m - 1)
    1 ≤ t ∧
    (∀ L : ℕ, t + 1 ≤ L →
      {σ : Finset (ZMod (3 ^ L)) | GrowsAtLevel (monomialPoly 3 m) L 1 σ}.ncard =
        2 * 3 ^ (t - 1)) ∧
    (∀ (l : ℕ) (i : Fin 2),
      let c₀ : ZMod (3 ^ (l + 2)) :=
        PadicInt.toZModPow (l + 2)
          (1 + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]))
      ∀ (k' : ℕ) (τ : Finset (ZMod (3 ^ (t + l + 1)))),
        IsLiftAtLevel (monomialPoly 3 m) (l + 2) (t + l + 1) {c₀} k' τ →
          k' = 1 ∧ GrowsForeverFromLevel (monomialPoly 3 m) (t + l + 1) 1 τ) := by
  intro t
  have hm3 : m % 3 = 1 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hm_even : Even m := ⟨m / 2, by omega⟩
  refine ⟨ht1, fun L hL ↦ ?_, fun l i ↦
    isLiftAtLevel_growsForever_mod3_eq_1 hm hm3 (Or.inl rfl) (one_pow _) l i⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = t + l + 1 := ⟨L - t - 1, by omega⟩
  let φ : Fin (3 ^ (t - 1)) × Fin 2 → Finset (ZMod (3 ^ (t + l + 1))) :=
    fun p ↦ {PadicInt.toZModPow (t + l + 1) (subballCenter 1 t l p.1 p.2)}
  have hset : {σ : Finset (ZMod (3 ^ (t + l + 1))) |
      GrowsAtLevel (monomialPoly 3 m) (t + l + 1) 1 σ} = Set.range φ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, φ]
    constructor
    · intro hg
      rcases Finset.card_eq_one.mp hg.1.card_eq with ⟨u, rfl⟩
      rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 3) (t + l + 1)) u with ⟨x, rfl⟩
      have hx_cyl : x ∈ cycleCylinder (t + l + 1) {PadicInt.toZModPow (t + l + 1) x} :=
        Finset.mem_singleton_self _
      have ha1 := (hg.2 x hx_cyl).1
      have hx_ne0 : PadicInt.toZMod x ≠ 0 := fun hx0 ↦ by
        rw [cycleMultiplier_one, eval_derivative_monomialPoly, map_mul, map_pow, hx0,
          zero_pow (by omega : m - 1 ≠ 0), mul_zero] at ha1
        exact zero_ne_one ha1
      have hx_ball : x ∈ padicBall 3 1 1 := by
        rcases zmod_three_cases (PadicInt.toZMod x) with h0 | h1 | hn1
        · exact False.elim (hx_ne0 h0)
        · rw [mem_padicBall_three_one_iff_toZMod, map_one]; exact h1
        · exfalso
          have hdvd : (3 : ℤ_[3]) ^ (t + l + 1) ∣ x ^ m - x := by
            simpa [eval_monomialPoly_apply] using dvd_iterate_sub_of_mem_cycleCylinder hg.1 hx_cyl
          have hdvd1 : (3 : ℤ_[3]) ∣ x ^ m - x :=
            (dvd_pow_self (3 : ℤ_[3]) (by omega)).trans hdvd
          have h0 := (three_dvd_iff_toZMod_eq_zero _).mp hdvd1
          rw [map_sub, map_pow, hn1, hm_even.neg_one_pow] at h0
          exact (by decide : (1 : ZMod 3) - (-1) ≠ 0) h0
      rcases exists_subballCenter_of_growsAtLevel_one hm hm3 (Or.inl rfl) (one_pow _) hx_ball hg
        with ⟨a, i, hto⟩
      exact ⟨a, i, by rw [hto]⟩
    · rintro ⟨a, i, rfl⟩
      exact growsAtLevel_one_of_subballCenter_mod3_eq_1 hm hm3 (Or.inl rfl) (one_pow _) l a i
  have hinj : Function.Injective φ := by
    rintro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ hφ
    have hto := Finset.singleton_injective hφ
    let c₁ := subballCenter 1 t l a₁ i₁
    have hc₁_mem₁ : c₁ ∈ puncturedSubballZ3 1 t l a₁ i₁ := center_mem_padicBall 3 c₁ (t + l + 1)
    have hc₁_mem₂ : c₁ ∈ puncturedSubballZ3 1 t l a₂ i₂ := mem_padicBall_iff_toZModPow.mpr hto
    by_contra hne
    have hne' : (l, a₁, i₁) ≠ (l, a₂, i₂) := fun h ↦ by
      injection h with _ h2; injection h2 with ha hi; exact hne (by subst ha hi; rfl)
    exact Set.disjoint_left.mp (pairwise_disjoint_puncturedSubballZ3 1 ht1 hne') hc₁_mem₁ hc₁_mem₂
  rw [hset, Set.ncard_range_of_injective hinj]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Minimal component $M_{l,a,i,j} = (-1)^j + 3^{l+1}(i + 1) + 3^{l+2} a + 3^{t+l+1}\mathbb{Z}_3$
of $x \mapsto x^m$ on $\mathbb{Z}_3$ when $m \equiv 1 \pmod 6$ and $t = \nu_3(m - 1)$. -/
noncomputable def minCompZ3Mod6Eq1 (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i j : Fin 2) : Set ℤ_[3] :=
  padicBall 3
    (signUnitZ3 j + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
      (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
    (t + l + 1)

lemma minCompZ3Mod6Eq1_def (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i j : Fin 2) :
    minCompZ3Mod6Eq1 t l a i j =
      padicBall 3
        (signUnitZ3 j + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
          (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
        (t + l + 1) := rfl

@[simp, grind =]
lemma minCompZ3Mod6Eq1_zero (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i : Fin 2) :
    minCompZ3Mod6Eq1 t l a i 0 =
      padicBall 3
        (1 + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
          (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
        (t + l + 1) := rfl

@[simp, grind =]
lemma minCompZ3Mod6Eq1_one (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i : Fin 2) :
    minCompZ3Mod6Eq1 t l a i 1 =
      padicBall 3
        (-1 + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
          (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
        (t + l + 1) := rfl

private lemma minCompZ3Mod6Eq1_eq_punctured (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i j : Fin 2) :
    minCompZ3Mod6Eq1 t l a i j = puncturedSubballZ3 (signUnitZ3 j) t l a i := rfl

/-- Minimal component $M_{l,a,i} = 1 + 3^{l+1}(i + 1) + 3^{l+2} a + 3^{t+l+1}\mathbb{Z}_3$ of
$x \mapsto x^m$ on $\mathbb{Z}_3$ when $m \equiv 4 \pmod 6$ and $t = \nu_3(m - 1)$. -/
noncomputable def minCompZ3Mod6Eq4 (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i : Fin 2) : Set ℤ_[3] :=
  padicBall 3
    (1 + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
      (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
    (t + l + 1)

lemma minCompZ3Mod6Eq4_def (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i : Fin 2) :
    minCompZ3Mod6Eq4 t l a i =
      padicBall 3
        (1 + (3 : ℤ_[3]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[3]) +
          (3 : ℤ_[3]) ^ (l + 2) * (a.val : ℤ_[3]))
        (t + l + 1) := rfl

private lemma minCompZ3Mod6Eq4_eq_punctured (t l : ℕ) (a : Fin (3 ^ (t - 1))) (i : Fin 2) :
    minCompZ3Mod6Eq4 t l a i = puncturedSubballZ3 1 t l a i := rfl

private lemma biUnion_minCompZ3Mod6Eq1 {t : ℕ} (ht : 1 ≤ t) :
    (⋃ idx : ℕ × Fin (3 ^ (t - 1)) × Fin 2 × Fin 2,
        minCompZ3Mod6Eq1 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) =
      (padicBall 3 1 1 \ {1}) ∪ (padicBall 3 (-1) 1 \ {-1}) := by
  rw [← biUnion_puncturedSubballZ3 1 ht, ← biUnion_puncturedSubballZ3 (-1) ht]
  ext x
  simp only [minCompZ3Mod6Eq1_eq_punctured, Set.mem_iUnion, Set.mem_union, Prod.exists]
  constructor
  · rintro ⟨l, a, i, j, hx⟩
    fin_cases j
    · exact Or.inl ⟨l, a, i, by simpa using hx⟩
    · exact Or.inr ⟨l, a, i, by simpa using hx⟩
  · rintro (⟨l, a, i, hx⟩ | ⟨l, a, i, hx⟩)
    · exact ⟨l, a, i, 0, by simpa using hx⟩
    · exact ⟨l, a, i, 1, by simpa using hx⟩

private lemma pairwise_disjoint_minCompZ3Mod6Eq1 {t : ℕ} (ht : 1 ≤ t) :
    Pairwise (fun p q : ℕ × Fin (3 ^ (t - 1)) × Fin 2 × Fin 2 ↦
      Disjoint (minCompZ3Mod6Eq1 t p.1 p.2.1 p.2.2.1 p.2.2.2)
        (minCompZ3Mod6Eq1 t q.1 q.2.1 q.2.2.1 q.2.2.2)) := by
  rintro ⟨l₁, a₁, i₁, j₁⟩ ⟨l₂, a₂, i₂, j₂⟩ hne
  dsimp only
  rw [minCompZ3Mod6Eq1_eq_punctured, minCompZ3Mod6Eq1_eq_punctured]
  by_cases hj : j₁ = j₂
  · subst hj
    have hne' : (l₁, a₁, i₁) ≠ (l₂, a₂, i₂) := fun h ↦ by
      injection h with hl h2; injection h2 with ha hi; exact hne (by subst hl ha hi; rfl)
    have hd := @pairwise_disjoint_puncturedSubballZ3 (signUnitZ3 j₁) t ht (l₁, a₁, i₁) (l₂, a₂, i₂)
      hne'
    exact hd
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hb₁ : x ∈ padicBall 3 (signUnitZ3 j₁) 1 := by
      rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubballZ3 ht hx₁]
      exact_mod_cast (by omega : 1 ≤ l₁ + 1)
    have hb₂ : x ∈ padicBall 3 (signUnitZ3 j₂) 1 := by
      rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubballZ3 ht hx₂]
      exact_mod_cast (by omega : 1 ≤ l₂ + 1)
    fin_cases j₁ <;> fin_cases j₂
    · exact hj rfl
    · exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 hb₁ hb₂
    · exact Set.disjoint_right.mp disjoint_balls_Z3_1n1 hb₁ hb₂
    · exact hj rfl

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_3$ for $m \ge 2$ with
$m \equiv 1 \pmod 6$: with $t = \nu_3(m - 1)$, $\mathbb{Z}_3$ decomposes into the fixed-point set
$\{0, 1, -1\}$, the pairwise-disjoint minimal balls `minCompZ3Mod6Eq1 t l a i j`, and the
attracting-basin remainder $3\mathbb{Z}_3 \setminus \{0\}$ of $\{0\}$. -/
theorem thm_Z3_mod6_eq_1 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 1) :
    let t := padicValNat 3 (m - 1)
    IsMinimalDecomposition (monomialMap 3 m) ({0, 1, -1} : Set ℤ_[3])
      (fun idx : ℕ × Fin (3 ^ (t - 1)) × Fin 2 × Fin 2 ↦
        minCompZ3Mod6Eq1 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
      (padicBall 3 0 1 \ {0}) ∧
    {x : ℤ_[3] | Function.IsFixedPt (monomialMap 3 m) x} = {0, 1, -1} ∧
    attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 := by
  intro t
  have hm3 : m % 3 = 1 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm1_even : Even (m - 1) := ⟨(m - 1) / 2, by omega⟩
  have hsign_pow : ∀ j : Fin 2, (signUnitZ3 j) ^ (m - 1) = 1 := fun j ↦ by
    fin_cases j
    · simp
    · simpa using hm1_even.neg_one_pow
  have hfix0 : Function.IsFixedPt (monomialMap 3 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 3 m) 1 := one_pow m
  have hfixn1 : Function.IsFixedPt (monomialMap 3 m) (-1) := hodd.neg_one_pow
  have hbas0 : attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 :=
    attractingBasin_zero_Z3 hm
  let P : Set ℤ_[3] := {0, 1, -1}
  let M : ℕ × Fin (3 ^ (t - 1)) × Fin 2 × Fin 2 → Set ℤ_[3] :=
    fun idx ↦ minCompZ3Mod6Eq1 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  let B : Set ℤ_[3] := padicBall 3 0 1 \ {0}
  have hunionM : (⋃ idx, M idx) = (padicBall 3 1 1 \ {1}) ∪ (padicBall 3 (-1) 1 \ {-1}) :=
    biUnion_minCompZ3Mod6Eq1 ht1
  have huniv : P ∪ (⋃ idx, M idx) ∪ B = Set.univ := by
    rw [hunionM, ← univ_eq_union_balls_Z3]
    ext x
    simp only [P, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    have h0 : x = 0 → x ∈ padicBall 3 0 1 := fun h ↦ h ▸ center_mem_padicBall 3 0 1
    have h1 : x = 1 → x ∈ padicBall 3 1 1 := fun h ↦ h ▸ center_mem_padicBall 3 1 1
    have hn1 : x = -1 → x ∈ padicBall 3 (-1) 1 := fun h ↦ h ▸ center_mem_padicBall 3 (-1) 1
    tauto
  have hPM : Disjoint P (⋃ idx, M idx) := by
    rw [hunionM, Set.disjoint_left]
    rintro x (rfl | rfl | rfl) (⟨hx1, hne1⟩ | ⟨hxn1, hnen1⟩)
    · exact Set.disjoint_left.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 0 1) hx1
    · exact Set.disjoint_left.mp disjoint_balls_Z3_0n1 (center_mem_padicBall 3 0 1) hxn1
    · exact hne1 rfl
    · exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 (center_mem_padicBall 3 1 1) hxn1
    · exact Set.disjoint_right.mp disjoint_balls_Z3_1n1 (center_mem_padicBall 3 (-1) 1) hx1
    · exact hnen1 rfl
  have hPB : Disjoint P B := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl | rfl) ⟨hx0, hne0⟩
    · exact hne0 rfl
    · exact Set.disjoint_right.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 1 1) hx0
    · exact Set.disjoint_right.mp disjoint_balls_Z3_0n1 (center_mem_padicBall 3 (-1) 1) hx0
  have hMB : Disjoint (⋃ idx, M idx) B := by
    rw [hunionM, Set.disjoint_left]
    rintro x (⟨hx1, _⟩ | ⟨hxn1, _⟩) ⟨hx0, _⟩
    · exact Set.disjoint_left.mp disjoint_balls_Z3_01 hx0 hx1
    · exact Set.disjoint_left.mp disjoint_balls_Z3_0n1 hx0 hxn1
  have hPfix : ∀ y ∈ P, Function.IsFixedPt (monomialMap 3 m) y := by
    rintro y (rfl | rfl | rfl)
    exacts [hfix0, hfix1, hfixn1]
  have hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[3] × ℕ), M idx = ⋃ cl ∈ S, padicBall 3 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 3 m) (M idx) := by
    rintro ⟨l, a, i, j⟩
    let c := subballCenter (signUnitZ3 j) t l a i
    have hg := growsAtLevel_one_of_subballCenter_mod3_eq_1 hm hm3
      (signUnitZ3_eq_one_or_neg_one j) (hsign_pow j) l a i
    have hmin : Dynamics.IsMinimalSubset (monomialMap 3 m) (M (l, a, i, j)) := by
      have h := isMinimalSubset_of_growsAtLevel le_rfl (by omega : 2 ≤ t + l + 1) hg
      rwa [eval_monomialPoly, cycleCylinder_singleton_toZModPow_Z3] at h
    exact ⟨isClopen_padicBall 3 c (t + l + 1),
      ⟨{(c, t + l + 1)}, by simp [M, minCompZ3Mod6Eq1_def, c, subballCenter]⟩, hmin⟩
  have hdec : IsMinimalDecomposition (monomialMap 3 m) P M B :=
    isMinimalDecomposition_of_components huniv hPM hPB hMB (pairwise_disjoint_minCompZ3Mod6Eq1 ht1)
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
      (Set.toFinite _) hM
      (fun x hxB ↦ Or.inl ⟨0, by simp [P], by
        rw [range_iterate_of_isFixedPt_Z3 hfix0, hbas0]; exact hxB.1⟩)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_Z3 hdec hPfix, hbas0⟩

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_3$ for $m \ge 2$ with
$m \equiv 4 \pmod 6$: with $t = \nu_3(m - 1)$, $\mathbb{Z}_3$ decomposes into the fixed-point set
$\{0, 1\}$, the pairwise-disjoint minimal balls `minCompZ3Mod6Eq4 t l a i`, and the attracting-basin
remainder $(3\mathbb{Z}_3 \setminus \{0\}) \cup (2 + 3\mathbb{Z}_3)$, where $3\mathbb{Z}_3$ is the
attracting basin of $\{0\}$ and $2 + 3\mathbb{Z}_3$ lies in the attracting basin of
$1 + 3\mathbb{Z}_3$. -/
theorem thm_Z3_mod6_eq_4 {m : ℕ} (hm : 2 ≤ m) (hm6 : m % 6 = 4) :
    let t := padicValNat 3 (m - 1)
    IsMinimalDecomposition (monomialMap 3 m) ({0, 1} : Set ℤ_[3])
      (fun idx : ℕ × Fin (3 ^ (t - 1)) × Fin 2 ↦
        minCompZ3Mod6Eq4 t idx.1 idx.2.1 idx.2.2)
      ((padicBall 3 0 1 \ {0}) ∪ padicBall 3 2 1) ∧
    {x : ℤ_[3] | Function.IsFixedPt (monomialMap 3 m) x} = {0, 1} ∧
    attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 ∧
    padicBall 3 2 1 ⊆ attractingBasin (monomialMap 3 m) (padicBall 3 1 1) := by
  intro t
  have hm3 : m % 3 = 1 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_three_of_dvd (by omega) (by omega)
  have hm_even : Even m := ⟨m / 2, by omega⟩
  have hfix0 : Function.IsFixedPt (monomialMap 3 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 3 m) 1 := one_pow m
  have hbas0 : attractingBasin (monomialMap 3 m) {0} = padicBall 3 0 1 :=
    attractingBasin_zero_Z3 hm
  have hbas21 : padicBall 3 2 1 ⊆ attractingBasin (monomialMap 3 m) (padicBall 3 1 1) := by
    intro x hx
    rw [padicBall_two_eq_neg_one_Z3] at hx
    exact mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 1) (mapsTo_monomialMap_ball_one_Z3 m)
      (by simpa using monomialMap_mem_ball_one_of_even_Z3 hm_even hx)
  let P : Set ℤ_[3] := {0, 1}
  let M : ℕ × Fin (3 ^ (t - 1)) × Fin 2 → Set ℤ_[3] :=
    fun idx ↦ minCompZ3Mod6Eq4 t idx.1 idx.2.1 idx.2.2
  let B : Set ℤ_[3] := (padicBall 3 0 1 \ {0}) ∪ padicBall 3 2 1
  have hunionM : (⋃ idx, M idx) = padicBall 3 1 1 \ {1} := by
    rw [← biUnion_puncturedSubballZ3 1 ht1]
    ext x
    simp only [M, minCompZ3Mod6Eq4_eq_punctured, Set.mem_iUnion, Prod.exists]
  have huniv : P ∪ (⋃ idx, M idx) ∪ B = Set.univ := by
    rw [hunionM, ← univ_eq_union_balls_Z3]
    ext x
    simp only [P, B, padicBall_two_eq_neg_one_Z3, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_sdiff]
    have h0 : x = 0 → x ∈ padicBall 3 0 1 := fun h ↦ h ▸ center_mem_padicBall 3 0 1
    have h1 : x = 1 → x ∈ padicBall 3 1 1 := fun h ↦ h ▸ center_mem_padicBall 3 1 1
    tauto
  have hPM : Disjoint P (⋃ idx, M idx) := by
    rw [hunionM, Set.disjoint_left]
    rintro x (rfl | rfl) ⟨hx1, hne1⟩
    · exact Set.disjoint_left.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 0 1) hx1
    · exact hne1 rfl
  have hPB : Disjoint P B := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl) (⟨hx0, hne0⟩ | hx2)
    · exact hne0 rfl
    · rw [padicBall_two_eq_neg_one_Z3] at hx2
      exact Set.disjoint_left.mp disjoint_balls_Z3_0n1 (center_mem_padicBall 3 0 1) hx2
    · exact Set.disjoint_right.mp disjoint_balls_Z3_01 (center_mem_padicBall 3 1 1) hx0
    · rw [padicBall_two_eq_neg_one_Z3] at hx2
      exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 (center_mem_padicBall 3 1 1) hx2
  have hMB : Disjoint (⋃ idx, M idx) B := by
    rw [hunionM, Set.disjoint_left]
    rintro x ⟨hx1, _⟩ (⟨hx0, _⟩ | hx2)
    · exact Set.disjoint_left.mp disjoint_balls_Z3_01 hx0 hx1
    · rw [padicBall_two_eq_neg_one_Z3] at hx2
      exact Set.disjoint_left.mp disjoint_balls_Z3_1n1 hx1 hx2
  have hMpair : Pairwise (fun p q ↦ Disjoint (M p) (M q)) :=
    pairwise_disjoint_puncturedSubballZ3 1 ht1
  have hPfix : ∀ y ∈ P, Function.IsFixedPt (monomialMap 3 m) y := by
    rintro y (rfl | rfl)
    exacts [hfix0, hfix1]
  have hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[3] × ℕ), M idx = ⋃ cl ∈ S, padicBall 3 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 3 m) (M idx) := by
    rintro ⟨l, a, i⟩
    let c := subballCenter 1 t l a i
    have hg := growsAtLevel_one_of_subballCenter_mod3_eq_1 hm hm3 (Or.inl rfl) (one_pow _) l a i
    have hmin : Dynamics.IsMinimalSubset (monomialMap 3 m) (M (l, a, i)) := by
      have h := isMinimalSubset_of_growsAtLevel le_rfl (by omega : 2 ≤ t + l + 1) hg
      rwa [eval_monomialPoly, cycleCylinder_singleton_toZModPow_Z3] at h
    exact ⟨isClopen_padicBall 3 c (t + l + 1),
      ⟨{(c, t + l + 1)}, by simp [M, minCompZ3Mod6Eq4_def, c, subballCenter]⟩, hmin⟩
  have hdec : IsMinimalDecomposition (monomialMap 3 m) P M B :=
    isMinimalDecomposition_of_components huniv hPM hPB hMB hMpair
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
      (Set.toFinite _) hM
      (fun x hxB ↦ by
        rcases hxB with ⟨hx0, _⟩ | hx2
        · exact Or.inl ⟨0, by simp [P], by
            rw [range_iterate_of_isFixedPt_Z3 hfix0, hbas0]; exact hx0⟩
        · rw [padicBall_two_eq_neg_one_Z3] at hx2
          have hfx : monomialMap 3 m x ∈ padicBall 3 1 1 :=
            monomialMap_mem_ball_one_of_even_Z3 hm_even hx2
          by_cases hfx1 : monomialMap 3 m x = 1
          · refine Or.inl ⟨1, by simp [P], ?_⟩
            rw [range_iterate_of_isFixedPt_Z3 hfix1, preimage_subset_attractingBasin, hfx1]
            exact mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 0)
              (fun y hy ↦ by rw [Set.mem_singleton_iff] at hy ⊢; rw [hy]; exact hfix1.eq) rfl
          · have hfx_mem : monomialMap 3 m x ∈ ⋃ idx, M idx := by
              rw [hunionM]; exact ⟨hfx, hfx1⟩
            rcases Set.mem_iUnion.mp hfx_mem with ⟨idx, hidx⟩
            exact Or.inr ⟨idx, mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 1)
              (hM idx).2.2.mapsTo (by simpa using hidx)⟩)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_Z3 hdec hPfix, hbas0, hbas21⟩

end ModThreeOne

end Papers.arxiv_1909_05605
