module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanveer Iqbal, Syed Ahtsham Ul Haq Bokhary,
   "Paired domination and 2- distance Paired domination of the flower graph $f_{n\times m}$",
   arXiv:1907.01210 (v1), https://arxiv.org/abs/1907.01210. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_01210.PetalBounds
public import Papers.arxiv_1907_01210.UpperBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Paired and 2-Distance Paired Domination Numbers of $f_{n \times m}$

Combines the unified parametric lower bound (`flowerDistPairedTarget_le_distPairedDomNum`) and
explicit parametric upper bound (`distPairedDomNum_flowerGraph_le_bound`) to determine the exact
$k$-distance paired domination number $\gamma_p^k(f_{n \times m})$ for all $n \ge 3$, $k \ge 1$,
and $m \ge \max(3, k + 1)$, and specializes to the closed-form rational-ceiling formulas for the
paired domination number $\gamma_p(f_{n \times m})$ ($k = 1$) and the $2$-distance paired
domination number $\gamma_p^2(f_{n \times m})$ ($k = 2$) for all $n, m \ge 3$ under standard Lean
axioms.

## Main declarations

- **Parametric master theorem**:
  - `Papers.arxiv_1907_01210.flowerDistPairedTarget_eq_distPairedDomBound`
  - `Papers.arxiv_1907_01210.distPairedDomNum_flowerGraph`
- **Paired domination number $\gamma_p(f_{n \times m})$**:
  - `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph`,
    `Papers.arxiv_1907_01210.coe_pairedDomNum_flowerGraph`
  - `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_of_mod_four_eq_zero`,
    `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_of_mod_four_eq_one`,
    `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_of_mod_four_eq_two`,
    `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_of_mod_four_eq_three`
- **2-distance paired domination number $\gamma_p^2(f_{n \times m})$**:
  - `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph`,
    `Papers.arxiv_1907_01210.coe_twoDistPairedDomNum_flowerGraph`
  - `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_of_mod_six_eq_zero`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_of_mod_six_eq_one`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_of_mod_six_eq_two`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_of_mod_six_eq_three`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_of_mod_six_eq_four`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_of_mod_six_eq_five`
- **Concrete evaluations and optimality of the $f_{3 \times 5}$ counterexample**:
  - `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_three_five`,
    `Papers.arxiv_1907_01210.card_counterexampleDp35_eq_pairedDomNum`
  - `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_three_four`,
    `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_four_nine`,
    `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_five_six`,
    `Papers.arxiv_1907_01210.pairedDomNum_flowerGraph_four_seven`
  - `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_four_six`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_three_seven`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_five_eight`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_five_nine`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_four_ten`,
    `Papers.arxiv_1907_01210.twoDistPairedDomNum_flowerGraph_three_five`

## Source correspondence

Corresponds to `arXiv:1907.01210v1`,
`Paired_domination_and_2_paired_domination_of_flower_graph.tex`:
- Section 2 (lines 159–361): exact formula for $\gamma_p(f_{n \times m})$ for $m, n \ge 3$ across
  all residue classes of $m \bmod 4$.
- Section 3 (lines 364–723): exact formula for $\gamma_p^2(f_{n \times m})$ for $m, n \ge 3$ across
  all residue classes of $m \bmod 6$.

## Formalization notes

Both main theorems of `arXiv:1907.01210v1` hold unconditionally as stated for all $m, n \ge 3$.
Note minor display typos in the concluding summary lines of individual prose subcases (lines 253
and 291 repeat $2\lceil \frac{nm - 2n}{4} \rceil$ after proving $2\lceil \frac{nm - n}{4} \rceil$,
line 651 writes $m \equiv 4 \pmod{6}$ in the header of Case 6 for $m \equiv 5 \pmod{6}$, and line
720 writes $2\lceil \frac{nm - 5n}{6} \rceil$ after proving $2\lceil \frac{nm - 3n}{6} \rceil$),
whereas the main theorem displays (lines 159–170 and 364–378) state the exact formulas proved here.
-/

public section

namespace Papers.arxiv_1907_01210

/-! ### 1. Parametric Master Theorem -/

/-- Agreement of the parametric lower-bound target `flowerDistPairedTarget` and parametric
upper-bound formula `distPairedDomBound` for all `n`, `m`, and `k`. -/
theorem flowerDistPairedTarget_eq_distPairedDomBound (n m k : ℕ) :
    flowerDistPairedTarget n m k = distPairedDomBound n m k := by
  rw [flowerDistPairedTarget_def, distPairedDomBound_def]

/-- Exact `k`-distance paired domination number $\gamma_p^k(f_{n \times m})$ of the flower graph
for all `3 ≤ n`, `1 ≤ k`, and `max 3 (k + 1) ≤ m`. -/
theorem distPairedDomNum_flowerGraph {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : max 3 (k + 1) ≤ m) :
    distPairedDomNum (flowerGraph n m) k = flowerDistPairedTarget n m k :=
  le_antisymm
    ((distPairedDomNum_flowerGraph_le_bound hn hk hm).trans_eq
      (flowerDistPairedTarget_eq_distPairedDomBound n m k).symm)
    (flowerDistPairedTarget_le_distPairedDomNum hn hk hm)

/-! ### 2. Rational-Ceiling Arithmetic Helpers -/

private lemma natCeil_rat_div_eq {a b : ℕ} (hb : 1 ≤ b) :
    ⌈(a : ℚ) / b⌉₊ = (a + b - 1) / b := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := by positivity
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.div_eq_of_lt (by omega : b - 1 < b)]
  · let q : ℕ := (a + b - 1) / b
    have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hb
    have hdm : b * q + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod (a + b - 1) b
    have hrem : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) hb
    have hmul : b * q = b * (q - 1) + b := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    have hlo : b * (q - 1) < a := by omega
    have hhi : a ≤ b * q := by omega
    rw [show (a + b - 1) / b = q from rfl, Nat.ceil_eq_iff (by omega),
      lt_div_iff₀ hb_pos, div_le_iff₀ hb_pos]
    refine ⟨?_, ?_⟩
    · have hcast : ((b * (q - 1) : ℕ) : ℚ) = ((q - 1 : ℕ) : ℚ) * (b : ℚ) := by
        rw [Nat.cast_mul, mul_comm]
      exact hcast ▸ Nat.cast_lt.mpr hlo
    · have hcast : ((b * q : ℕ) : ℚ) = (q : ℚ) * (b : ℚ) := by
        rw [Nat.cast_mul, mul_comm]
      exact hcast ▸ Nat.cast_le.mpr hhi

private lemma coe_natCeil_rat_div {a b : ℕ} :
    (⌈(a : ℚ) / b⌉₊ : ℤ) = ⌈(a : ℚ) / b⌉ := by
  have hx_nonneg : (0 : ℚ) ≤ (a : ℚ) / b := by positivity
  let c : ℕ := ⌈(a : ℚ) / b⌉₊
  have hc_def : ⌈(a : ℚ) / b⌉₊ = c := rfl
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · have hx_le : (a : ℚ) / b ≤ 0 := Nat.ceil_eq_zero.mp (hc_def.trans h0)
    have hx_eq : (a : ℚ) / b = 0 := le_antisymm hx_le hx_nonneg
    rw [hc_def, h0]
    simp [hx_eq]
  · obtain ⟨hlo, hhi⟩ := (Nat.ceil_eq_iff (Nat.ne_of_gt hpos)).mp hc_def
    rw [hc_def]
    symm
    rw [Int.ceil_eq_iff, Int.cast_natCast]
    refine ⟨?_, hhi⟩
    rwa [← Nat.cast_one, ← Nat.cast_sub hpos]

private lemma rat_sub_div_eq_natCast {u v d : ℕ} (huv : v ≤ u) :
    ((u : ℚ) - (v : ℚ)) / (d : ℚ) = ((u - v : ℕ) : ℚ) / (d : ℚ) := by
  rw [Nat.cast_sub huv]

/-! ### 3. Paired Domination Number $\gamma_p(f_{n \times m})$ -/

/-- Exact paired domination number $\gamma_p(f_{n \times m})$ of the flower graph for all
`3 ≤ n` and `3 ≤ m`, expressed with `Nat.ceil` over `ℚ` across the residue classes of `m % 4`. -/
theorem pairedDomNum_flowerGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    pairedDomNum (flowerGraph n m) =
      if m % 4 = 0 then 2 * ⌈((n : ℚ) * m - 2 * n) / 4⌉₊
      else if m % 4 = 1 ∨ m % 4 = 2 then 2 * ⌈((n : ℚ) * m - n) / 4⌉₊
      else 2 * ⌈(3 * (n : ℚ) * m - 5 * n) / 12⌉₊ := by
  rw [← distPairedDomNum_one, distPairedDomNum_flowerGraph hn le_rfl (by omega),
    flowerDistPairedTarget_def]
  dsimp only
  rw [show 2 * (1 + 1) = 4 from rfl]
  have hdiv := Nat.div_add_mod m 4
  have hrem := Nat.mod_lt m (by decide : 0 < 4)
  have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp only [h0, ↓reduceIte]
    have hle : 2 * n ≤ n * m := by nlinarith
    have hq : ((n : ℚ) * m - 2 * n) / 4 = ((n * m - 2 * n : ℕ) : ℚ) / (4 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 4) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 4 * (m / 4 - 1) + 4 := by omega
    have hnm : n * m - 2 * n + 4 - 1 = 4 * (n * (m / 4 - 1)) + (2 * n + 3) := by
      have : n * m = 4 * (n * (m / 4 - 1)) + 4 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega
  · simp only [h1, Nat.one_ne_zero, true_or, ↓reduceIte]
    have hle : n ≤ n * m := by nlinarith
    have hq : ((n : ℚ) * m - n) / 4 = ((n * m - n : ℕ) : ℚ) / (4 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 4) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 4 * (m / 4) + 1 := by omega
    have hnm : n * m - n + 4 - 1 = 4 * (n * (m / 4)) + 3 := by
      have : n * m = 4 * (n * (m / 4)) + n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega
  · simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_true, ↓reduceIte]
    have hle : n ≤ n * m := by nlinarith
    have hq : ((n : ℚ) * m - n) / 4 = ((n * m - n : ℕ) : ℚ) / (4 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 4) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 4 * (m / 4) + 2 := by omega
    have hnm : n * m - n + 4 - 1 = 4 * (n * (m / 4)) + (n + 3) := by
      have : n * m = 4 * (n * (m / 4)) + 2 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega
  · simp only [h3, Nat.reduceEqDiff, or_self, ↓reduceIte]
    have hle : 5 * n ≤ 3 * n * m := by nlinarith
    have hq : (3 * (n : ℚ) * m - 5 * n) / 12 = ((3 * n * m - 5 * n : ℕ) : ℚ) / (12 : ℕ) := by
      simpa [mul_assoc] using rat_sub_div_eq_natCast (d := 12) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 4 * (m / 4) + 3 := by omega
    have hnm : 3 * n * m - 5 * n + 12 - 1 = 12 * (n * (m / 4)) + (4 * n + 11) := by
      have : 3 * n * m = 12 * (n * (m / 4)) + 9 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega

/-- Integer-ceiling (`Int.ceil`) formulation of the exact paired domination number
$\gamma_p(f_{n \times m})$ for all `3 ≤ n` and `3 ≤ m`. -/
theorem coe_pairedDomNum_flowerGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (pairedDomNum (flowerGraph n m) : ℤ) =
      if m % 4 = 0 then 2 * ⌈((n : ℚ) * m - 2 * n) / 4⌉
      else if m % 4 = 1 ∨ m % 4 = 2 then 2 * ⌈((n : ℚ) * m - n) / 4⌉
      else 2 * ⌈(3 * (n : ℚ) * m - 5 * n) / 12⌉ := by
  rw [pairedDomNum_flowerGraph hn hm]
  split_ifs
  · have hq : ((n : ℚ) * m - 2 * n) / 4 = ((n * m - 2 * n : ℕ) : ℚ) / (4 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 4) (by nlinarith : 2 * n ≤ n * m)
    rw [Nat.cast_mul, Nat.cast_ofNat, hq, coe_natCeil_rat_div]
  · have hq : ((n : ℚ) * m - n) / 4 = ((n * m - n : ℕ) : ℚ) / (4 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 4) (by nlinarith : n ≤ n * m)
    rw [Nat.cast_mul, Nat.cast_ofNat, hq, coe_natCeil_rat_div]
  · have hq : (3 * (n : ℚ) * m - 5 * n) / 12 = ((3 * n * m - 5 * n : ℕ) : ℚ) / (12 : ℕ) := by
      simpa [mul_assoc] using rat_sub_div_eq_natCast (d := 12) (by nlinarith : 5 * n ≤ 3 * n * m)
    rw [Nat.cast_mul, Nat.cast_ofNat, hq, coe_natCeil_rat_div]

/-- Paired domination number $\gamma_p(f_{n \times m})$ when `m % 4 = 0`. -/
theorem pairedDomNum_flowerGraph_of_mod_four_eq_zero {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 4 = 0) :
    pairedDomNum (flowerGraph n m) = 2 * ⌈((n : ℚ) * m - 2 * n) / 4⌉₊ := by
  rw [pairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-- Paired domination number $\gamma_p(f_{n \times m})$ when `m % 4 = 1`. -/
theorem pairedDomNum_flowerGraph_of_mod_four_eq_one {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 4 = 1) :
    pairedDomNum (flowerGraph n m) = 2 * ⌈((n : ℚ) * m - n) / 4⌉₊ := by
  rw [pairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-- Paired domination number $\gamma_p(f_{n \times m})$ when `m % 4 = 2`. -/
theorem pairedDomNum_flowerGraph_of_mod_four_eq_two {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 4 = 2) :
    pairedDomNum (flowerGraph n m) = 2 * ⌈((n : ℚ) * m - n) / 4⌉₊ := by
  rw [pairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-- Paired domination number $\gamma_p(f_{n \times m})$ when `m % 4 = 3`. -/
theorem pairedDomNum_flowerGraph_of_mod_four_eq_three {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 4 = 3) :
    pairedDomNum (flowerGraph n m) = 2 * ⌈(3 * (n : ℚ) * m - 5 * n) / 12⌉₊ := by
  rw [pairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-! ### 4. 2-Distance Paired Domination Number $\gamma_p^2(f_{n \times m})$ -/

/-- Exact `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ of the flower graph
for all `3 ≤ n` and `3 ≤ m`, expressed with `Nat.ceil` over `ℚ` across the residue classes of
`m % 6`. -/
theorem twoDistPairedDomNum_flowerGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    distPairedDomNum (flowerGraph n m) 2 =
      if m % 6 = 0 ∨ m % 6 = 5 then 2 * ⌈((n : ℚ) * m - 3 * n) / 6⌉₊
      else if m % 6 = 1 ∨ m % 6 = 2 then 2 * ⌈((n : ℚ) * m - n) / 6⌉₊
      else if m % 6 = 3 then 2 * ⌈(5 * (n : ℚ) * m - 9 * n) / 30⌉₊
      else 2 * ⌈(2 * (n : ℚ) * m - 5 * n) / 12⌉₊ := by
  rw [distPairedDomNum_flowerGraph hn (by decide) (by omega), flowerDistPairedTarget_def]
  dsimp only
  rw [show 2 * (2 + 1) = 6 from rfl]
  have hdiv := Nat.div_add_mod m 6
  have hrem := Nat.mod_lt m (by decide : 0 < 6)
  have hcases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · simp only [h0, true_or, ↓reduceIte]
    have hle : 3 * n ≤ n * m := by nlinarith
    have hq : ((n : ℚ) * m - 3 * n) / 6 = ((n * m - 3 * n : ℕ) : ℚ) / (6 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 6) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 6 * (m / 6 - 1) + 6 := by omega
    have hnm : n * m - 3 * n + 6 - 1 = 6 * (n * (m / 6 - 1)) + (3 * n + 5) := by
      have : n * m = 6 * (n * (m / 6 - 1)) + 6 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega
  · simp only [h1, Nat.reduceEqDiff, or_self, true_or, ↓reduceIte]
    have hle : n ≤ n * m := by nlinarith
    have hq : ((n : ℚ) * m - n) / 6 = ((n * m - n : ℕ) : ℚ) / (6 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 6) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 6 * (m / 6) + 1 := by omega
    have hnm : n * m - n + 6 - 1 = 6 * (n * (m / 6)) + 5 := by
      have : n * m = 6 * (n * (m / 6)) + n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega
  · simp only [h2, Nat.reduceEqDiff, or_self, or_true, ↓reduceIte]
    have hle : n ≤ n * m := by nlinarith
    have hq : ((n : ℚ) * m - n) / 6 = ((n * m - n : ℕ) : ℚ) / (6 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 6) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 6 * (m / 6) + 2 := by omega
    have hnm : n * m - n + 6 - 1 = 6 * (n * (m / 6)) + (n + 5) := by
      have : n * m = 6 * (n * (m / 6)) + 2 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega
  · simp only [h3, Nat.reduceEqDiff, or_self, ↓reduceIte]
    have hle : 9 * n ≤ 5 * n * m := by nlinarith
    have hq : (5 * (n : ℚ) * m - 9 * n) / 30 = ((5 * n * m - 9 * n : ℕ) : ℚ) / (30 : ℕ) := by
      simpa [mul_assoc] using rat_sub_div_eq_natCast (d := 30) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 6 * (m / 6) + 3 := by omega
    have hnm : 5 * n * m - 9 * n + 30 - 1 = 30 * (n * (m / 6)) + (6 * n + 29) := by
      have : 5 * n * m = 30 * (n * (m / 6)) + 15 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega
  · simp only [h4, Nat.reduceEqDiff, or_self, ↓reduceIte]
    have hle : 5 * n ≤ 2 * n * m := by nlinarith
    have hq : (2 * (n : ℚ) * m - 5 * n) / 12 = ((2 * n * m - 5 * n : ℕ) : ℚ) / (12 : ℕ) := by
      simpa [mul_assoc] using rat_sub_div_eq_natCast (d := 12) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 6 * (m / 6) + 4 := by omega
    have hnm : 2 * n * m - 5 * n + 12 - 1 = 12 * (n * (m / 6)) + (3 * n + 11) := by
      have : 2 * n * m = 12 * (n * (m / 6)) + 8 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega
  · simp only [h5, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_true, ↓reduceIte]
    have hle : 3 * n ≤ n * m := by nlinarith
    have hq : ((n : ℚ) * m - 3 * n) / 6 = ((n * m - 3 * n : ℕ) : ℚ) / (6 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 6) hle
    rw [hq, natCeil_rat_div_eq (by decide)]
    have hm_eq : m = 6 * (m / 6) + 5 := by omega
    have hnm : n * m - 3 * n + 6 - 1 = 6 * (n * (m / 6)) + (2 * n + 5) := by
      have : n * m = 6 * (n * (m / 6)) + 5 * n := by (conv_lhs => rw [hm_eq]); ring
      omega
    rw [hnm, Nat.mul_add_div (by decide)]
    omega

/-- Integer-ceiling (`Int.ceil`) formulation of the exact `2`-distance paired domination number
$\gamma_p^2(f_{n \times m})$ for all `3 ≤ n` and `3 ≤ m`. -/
theorem coe_twoDistPairedDomNum_flowerGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (distPairedDomNum (flowerGraph n m) 2 : ℤ) =
      if m % 6 = 0 ∨ m % 6 = 5 then 2 * ⌈((n : ℚ) * m - 3 * n) / 6⌉
      else if m % 6 = 1 ∨ m % 6 = 2 then 2 * ⌈((n : ℚ) * m - n) / 6⌉
      else if m % 6 = 3 then 2 * ⌈(5 * (n : ℚ) * m - 9 * n) / 30⌉
      else 2 * ⌈(2 * (n : ℚ) * m - 5 * n) / 12⌉ := by
  rw [twoDistPairedDomNum_flowerGraph hn hm]
  split_ifs
  · have hq : ((n : ℚ) * m - 3 * n) / 6 = ((n * m - 3 * n : ℕ) : ℚ) / (6 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 6) (by nlinarith : 3 * n ≤ n * m)
    rw [Nat.cast_mul, Nat.cast_ofNat, hq, coe_natCeil_rat_div]
  · have hq : ((n : ℚ) * m - n) / 6 = ((n * m - n : ℕ) : ℚ) / (6 : ℕ) := by
      simpa using rat_sub_div_eq_natCast (d := 6) (by nlinarith : n ≤ n * m)
    rw [Nat.cast_mul, Nat.cast_ofNat, hq, coe_natCeil_rat_div]
  · have hq : (5 * (n : ℚ) * m - 9 * n) / 30 = ((5 * n * m - 9 * n : ℕ) : ℚ) / (30 : ℕ) := by
      simpa [mul_assoc] using rat_sub_div_eq_natCast (d := 30) (by nlinarith : 9 * n ≤ 5 * n * m)
    rw [Nat.cast_mul, Nat.cast_ofNat, hq, coe_natCeil_rat_div]
  · have hq : (2 * (n : ℚ) * m - 5 * n) / 12 = ((2 * n * m - 5 * n : ℕ) : ℚ) / (12 : ℕ) := by
      simpa [mul_assoc] using rat_sub_div_eq_natCast (d := 12) (by nlinarith : 5 * n ≤ 2 * n * m)
    rw [Nat.cast_mul, Nat.cast_ofNat, hq, coe_natCeil_rat_div]

/-- `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when `m % 6 = 0`. -/
theorem twoDistPairedDomNum_flowerGraph_of_mod_six_eq_zero {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 6 = 0) :
    distPairedDomNum (flowerGraph n m) 2 = 2 * ⌈((n : ℚ) * m - 3 * n) / 6⌉₊ := by
  rw [twoDistPairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-- `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when `m % 6 = 1`. -/
theorem twoDistPairedDomNum_flowerGraph_of_mod_six_eq_one {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 6 = 1) :
    distPairedDomNum (flowerGraph n m) 2 = 2 * ⌈((n : ℚ) * m - n) / 6⌉₊ := by
  rw [twoDistPairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-- `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when `m % 6 = 2`. -/
theorem twoDistPairedDomNum_flowerGraph_of_mod_six_eq_two {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 6 = 2) :
    distPairedDomNum (flowerGraph n m) 2 = 2 * ⌈((n : ℚ) * m - n) / 6⌉₊ := by
  rw [twoDistPairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-- `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when `m % 6 = 3`. -/
theorem twoDistPairedDomNum_flowerGraph_of_mod_six_eq_three {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 6 = 3) :
    distPairedDomNum (flowerGraph n m) 2 = 2 * ⌈(5 * (n : ℚ) * m - 9 * n) / 30⌉₊ := by
  rw [twoDistPairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-- `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when `m % 6 = 4`. -/
theorem twoDistPairedDomNum_flowerGraph_of_mod_six_eq_four {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 6 = 4) :
    distPairedDomNum (flowerGraph n m) 2 = 2 * ⌈(2 * (n : ℚ) * m - 5 * n) / 12⌉₊ := by
  rw [twoDistPairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-- `2`-distance paired domination number $\gamma_p^2(f_{n \times m})$ when `m % 6 = 5`. -/
theorem twoDistPairedDomNum_flowerGraph_of_mod_six_eq_five {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : m % 6 = 5) :
    distPairedDomNum (flowerGraph n m) 2 = 2 * ⌈((n : ℚ) * m - 3 * n) / 6⌉₊ := by
  rw [twoDistPairedDomNum_flowerGraph hn hm]
  simp [hmod]

/-! ### 5. Concrete Evaluations and Optimality of `counterexampleDp35` -/

/-- Exact paired domination number of $f_{3 \times 5}$: $\gamma_p(f_{3 \times 5}) = 6$. -/
theorem pairedDomNum_flowerGraph_three_five : pairedDomNum (flowerGraph 3 5) = 6 := by
  rw [← distPairedDomNum_one, distPairedDomNum_flowerGraph (by decide) (by decide) (by decide),
    flowerDistPairedTarget_def]
  decide

/-- The boundary-matched counterexample `counterexampleDp35` realizes the minimum paired domination
cardinality $\gamma_p(f_{3 \times 5}) = 6$. -/
theorem card_counterexampleDp35_eq_pairedDomNum :
    counterexampleDp35.card = pairedDomNum (flowerGraph 3 5) := by
  rw [card_counterexampleDp35, pairedDomNum_flowerGraph_three_five]

/-- Concrete evaluation for $m \equiv 0 \pmod{4}$: $\gamma_p(f_{3 \times 4}) = 4$. -/
theorem pairedDomNum_flowerGraph_three_four : pairedDomNum (flowerGraph 3 4) = 4 := by
  rw [← distPairedDomNum_one, distPairedDomNum_flowerGraph (by decide) (by decide) (by decide),
    flowerDistPairedTarget_def]
  decide

/-- Concrete evaluation for $m \equiv 1 \pmod{4}$: $\gamma_p(f_{4 \times 9}) = 16$. -/
theorem pairedDomNum_flowerGraph_four_nine : pairedDomNum (flowerGraph 4 9) = 16 := by
  rw [← distPairedDomNum_one, distPairedDomNum_flowerGraph (by decide) (by decide) (by decide),
    flowerDistPairedTarget_def]
  decide

/-- Concrete evaluation for $m \equiv 2 \pmod{4}$: $\gamma_p(f_{5 \times 6}) = 14$. -/
theorem pairedDomNum_flowerGraph_five_six : pairedDomNum (flowerGraph 5 6) = 14 := by
  rw [← distPairedDomNum_one, distPairedDomNum_flowerGraph (by decide) (by decide) (by decide),
    flowerDistPairedTarget_def]
  decide

/-- Concrete evaluation for $m \equiv 3 \pmod{4}$: $\gamma_p(f_{4 \times 7}) = 12$. -/
theorem pairedDomNum_flowerGraph_four_seven : pairedDomNum (flowerGraph 4 7) = 12 := by
  rw [← distPairedDomNum_one, distPairedDomNum_flowerGraph (by decide) (by decide) (by decide),
    flowerDistPairedTarget_def]
  decide

/-- Concrete evaluation for $m \equiv 0 \pmod{6}$: $\gamma_p^2(f_{4 \times 6}) = 4$. -/
theorem twoDistPairedDomNum_flowerGraph_four_six : distPairedDomNum (flowerGraph 4 6) 2 = 4 := by
  rw [distPairedDomNum_flowerGraph (by decide) (by decide) (by decide), flowerDistPairedTarget_def]
  decide

/-- Concrete evaluation for $m \equiv 1 \pmod{6}$: $\gamma_p^2(f_{3 \times 7}) = 6$. -/
theorem twoDistPairedDomNum_flowerGraph_three_seven : distPairedDomNum (flowerGraph 3 7) 2 = 6 := by
  rw [distPairedDomNum_flowerGraph (by decide) (by decide) (by decide), flowerDistPairedTarget_def]
  decide

/-- Concrete evaluation for $m \equiv 2 \pmod{6}$: $\gamma_p^2(f_{5 \times 8}) = 12$. -/
theorem twoDistPairedDomNum_flowerGraph_five_eight : distPairedDomNum (flowerGraph 5 8) 2 = 12 := by
  rw [distPairedDomNum_flowerGraph (by decide) (by decide) (by decide), flowerDistPairedTarget_def]
  decide

/-- Concrete evaluation for $m \equiv 3 \pmod{6}$: $\gamma_p^2(f_{5 \times 9}) = 12$. -/
theorem twoDistPairedDomNum_flowerGraph_five_nine : distPairedDomNum (flowerGraph 5 9) 2 = 12 := by
  rw [distPairedDomNum_flowerGraph (by decide) (by decide) (by decide), flowerDistPairedTarget_def]
  decide

/-- Concrete evaluation for $m \equiv 4 \pmod{6}$: $\gamma_p^2(f_{4 \times 10}) = 10$. -/
theorem twoDistPairedDomNum_flowerGraph_four_ten : distPairedDomNum (flowerGraph 4 10) 2 = 10 := by
  rw [distPairedDomNum_flowerGraph (by decide) (by decide) (by decide), flowerDistPairedTarget_def]
  decide

/-- Concrete evaluation for $m \equiv 5 \pmod{6}$: $\gamma_p^2(f_{3 \times 5}) = 2$. -/
theorem twoDistPairedDomNum_flowerGraph_three_five : distPairedDomNum (flowerGraph 3 5) 2 = 2 := by
  rw [distPairedDomNum_flowerGraph (by decide) (by decide) (by decide), flowerDistPairedTarget_def]
  decide

end Papers.arxiv_1907_01210
