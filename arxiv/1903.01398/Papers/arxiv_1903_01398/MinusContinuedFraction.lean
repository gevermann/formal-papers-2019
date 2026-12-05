module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Glass, Joshua Wagner, "Arithmetical
   Structures on Paths With a Doubled Edge", arXiv:1903.01398 (v1),
   https://arxiv.org/abs/1903.01398.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minus-Continued-Fraction Lengths and Quadratic Signs

Number-theoretic infrastructure for counting smooth and general arithmetical structures on paths
with a doubled edge (`wagner-glass-2-20-19.tex`,
`arXiv:1903.01398v1`, Sections 2 and 4).

Given integers $x_1 > 0$ and $x_2 \ge 0$, iterating the least nonnegative residue step
$x_i \equiv -x_{i-2} \pmod{x_{i-1}}$ produces a strictly decreasing positive prefix followed by
zeros; its positive length $F(x_1, x_2)$ governs the arm lengths of smooth arithmetical structures
on $\mathcal{P}_{m,n}$. Together with the integer sign classification of $x^2 - \gamma x + 1$ for
$\gamma > 2$, these results supply the arithmetic backbone for the smooth structure counts on
$\mathcal{P}_{1,n}$, $\mathcal{P}_{2,n}$, and $\mathcal{P}_{3,n}$.

## Main declarations

- **Least negative modular residue** (`negMod`):
  - `Papers.arxiv_1903_01398.negMod`, `Papers.arxiv_1903_01398.negMod_def`,
    `Papers.arxiv_1903_01398.negMod_eq_sub_mod`, `Papers.arxiv_1903_01398.negMod_coe_int`,
    `Papers.arxiv_1903_01398.negMod_lt`, `Papers.arxiv_1903_01398.dvd_add_negMod`,
    `Papers.arxiv_1903_01398.eq_negMod_of_lt_of_dvd_add`,
    `Papers.arxiv_1903_01398.eq_negMod_iff`, `Papers.arxiv_1903_01398.negMod_mul_left`,
    `Papers.arxiv_1903_01398.gcd_negMod`.
- **Minus-continued-fraction sequence and length function $F(x_1, x_2)$**:
  - `Papers.arxiv_1903_01398.mcfSeq`, `Papers.arxiv_1903_01398.mcfSeq_def`,
    `Papers.arxiv_1903_01398.mcfSeq_succ`, `Papers.arxiv_1903_01398.mcfSeq_mul`,
    `Papers.arxiv_1903_01398.mcfLen`, `Papers.arxiv_1903_01398.mcfLen_def`,
    `Papers.arxiv_1903_01398.mcfLen_pos_right`,
    `Papers.arxiv_1903_01398.mcfSeq_pos_iff_lt_mcfLen`,
    `Papers.arxiv_1903_01398.isGreatest_pos_mcfSeq`,
    `Papers.arxiv_1903_01398.mcfLen_eight_five`.
- **Periodicity, shift, scaling, and closed formulas for $F$**:
  - `Papers.arxiv_1903_01398.mcfLen_add_mul_left`,
    `Papers.arxiv_1903_01398.mcfLen_add_mul_right`, `Papers.arxiv_1903_01398.mcfLen_mul`,
    `Papers.arxiv_1903_01398.mcfLen_pred`, `Papers.arxiv_1903_01398.mcfLen_one`,
    `Papers.arxiv_1903_01398.mcfLen_two`, `Papers.arxiv_1903_01398.mcfLen_three`,
    `Papers.arxiv_1903_01398.mcfEpsFour`, `Papers.arxiv_1903_01398.mcfEpsFour_def`,
    `Papers.arxiv_1903_01398.four_dvd_add_mcfEpsFour`, `Papers.arxiv_1903_01398.mcfLen_four`.
- **Integer sign lemma for $x^2 - \gamma x + 1$**:
  - `Papers.arxiv_1903_01398.quadSign_neg_iff`, `Papers.arxiv_1903_01398.quadSign_pos_iff`,
    `Papers.arxiv_1903_01398.quadSign_ne_zero`.

## Source correspondence

- Section 2 (`wagner-glass-2-20-19.tex`, `lines 320–357`):
  - Definition 2.5 (`lines 320–322`): `Papers.arxiv_1903_01398.negMod`,
    `Papers.arxiv_1903_01398.mcfSeq`, `Papers.arxiv_1903_01398.mcfLen`,
    `Papers.arxiv_1903_01398.isGreatest_pos_mcfSeq`.
  - Example $F(8, 5) = 4$ (`line 324`): `Papers.arxiv_1903_01398.mcfLen_eight_five`.
  - Lemma 2.7 (`lines 336–342`):
    `Papers.arxiv_1903_01398.mcfLen_add_mul_left`,
    `Papers.arxiv_1903_01398.mcfLen_add_mul_right`.
  - Lemma 2.8 (`lines 346–357`): `Papers.arxiv_1903_01398.mcfEpsFour`,
    `Papers.arxiv_1903_01398.four_dvd_add_mcfEpsFour`, `Papers.arxiv_1903_01398.mcfLen_four`.
- Section 4 (`lines 432–438`):
  - Lemma 4.1 (`lines 432–438`): `Papers.arxiv_1903_01398.quadSign_neg_iff`,
    `Papers.arxiv_1903_01398.quadSign_pos_iff`.
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Least nonnegative residue of `-a` modulo `b` -/

/-- Least nonnegative residue of `-a` modulo `b`, totalized on `ℕ` by setting `negMod a 0 = 0`. -/
def negMod (a b : ℕ) : ℕ :=
  if b = 0 then 0 else ((-(a : ℤ)).emod (b : ℤ)).toNat

private lemma int_emod_eq_mod (x y : ℤ) : x.emod y = x % y := rfl

theorem negMod_def (a b : ℕ) :
    negMod a b = if b = 0 then 0 else ((-(a : ℤ)).emod (b : ℤ)).toNat := by rfl

@[simp, grind =]
theorem negMod_zero_right (a : ℕ) : negMod a 0 = 0 := by rfl

/-- Coercion of `negMod a b` to `ℤ` equals the Euclidean remainder `(-(a : ℤ)).emod (b : ℤ)`
whenever `0 < b`. -/
theorem negMod_coe_int {a b : ℕ} (hb : 0 < b) :
    (negMod a b : ℤ) = (-(a : ℤ)).emod (b : ℤ) := by
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  have hnonneg : 0 ≤ (-(a : ℤ)) % (b : ℤ) := Int.emod_nonneg _ (by positivity)
  rw [negMod_def, ite_eq_right_iff.mpr fun h ↦ (hb0 h).elim, int_emod_eq_mod,
    Int.toNat_of_nonneg hnonneg]

/-- `negMod a b` is strictly less than `b` whenever `0 < b`. -/
theorem negMod_lt {a b : ℕ} (hb : 0 < b) : negMod a b < b := by
  have hlt : (-(a : ℤ)).emod (b : ℤ) < (b : ℤ) := by
    rw [int_emod_eq_mod]
    exact Int.emod_lt_of_pos _ (by positivity)
  rw [← negMod_coe_int hb] at hlt
  exact Int.ofNat_lt.mp hlt

theorem negMod_le (a b : ℕ) : negMod a b ≤ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact Nat.le_of_lt (negMod_lt hb)

/-- For `0 < b`, `b` divides `a + negMod a b`. -/
theorem dvd_add_negMod {a b : ℕ} (hb : 0 < b) : b ∣ a + negMod a b := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  rw [negMod_coe_int hb, int_emod_eq_mod]
  exact Int.dvd_of_emod_eq_zero (by rw [Int.add_emod_emod]; simp)

/-- Uniqueness of `negMod a b`: any natural number `r < b` with `b ∣ a + r` equals `negMod a b`. -/
theorem eq_negMod_of_lt_of_dvd_add {a b r : ℕ} (hr : r < b) (hdvd : b ∣ a + r) :
    r = negMod a b := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hdvd_int : (b : ℤ) ∣ (a : ℤ) + (r : ℤ) := by exact_mod_cast hdvd
  rcases hdvd_int with ⟨q, hq⟩
  have heq : (-(a : ℤ)) = (r : ℤ) + (b : ℤ) * (-q) := by linarith
  have hmod : (-(a : ℤ)).emod (b : ℤ) = (r : ℤ) := by
    rw [int_emod_eq_mod, heq, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)]
  have hcoe : (negMod a b : ℤ) = (r : ℤ) := by rw [negMod_coe_int hb, hmod]
  exact Int.ofNat.inj hcoe.symm

/-- Characterization of `negMod a b` as the unique `r < b` such that `b ∣ a + r`. -/
theorem eq_negMod_iff {a b r : ℕ} (hb : 0 < b) :
    r = negMod a b ↔ r < b ∧ b ∣ a + r :=
  ⟨fun h ↦ h ▸ ⟨negMod_lt hb, dvd_add_negMod hb⟩,
    fun ⟨hr, hdvd⟩ ↦ eq_negMod_of_lt_of_dvd_add hr hdvd⟩

/-- Purely `ℕ`-arithmetic formula `negMod a b = (b - a % b) % b`, valid for all `a b : ℕ`. -/
theorem negMod_eq_sub_mod (a b : ℕ) : negMod a b = (b - a % b) % b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · symm
    apply eq_negMod_of_lt_of_dvd_add (Nat.mod_lt _ hb)
    rcases Nat.eq_zero_or_pos (a % b) with hrem | hrem
    · rw [hrem, Nat.sub_zero, Nat.mod_self, add_zero]
      exact Nat.dvd_of_mod_eq_zero hrem
    · have hlt : a % b < b := Nat.mod_lt a hb
      have hsub_lt : b - a % b < b := Nat.sub_lt hb hrem
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hdiv : a + (b - a % b) = b * (a / b + 1) := by
        have h1 := Nat.div_add_mod a b
        have h2 : b * (a / b + 1) = b * (a / b) + b := by ring
        omega
      exact ⟨a / b + 1, hdiv⟩

@[simp, grind =] theorem negMod_zero_left (b : ℕ) : negMod 0 b = 0 := by
  rw [negMod_eq_sub_mod]; simp

@[simp, grind =] theorem negMod_one_right (a : ℕ) : negMod a 1 = 0 := by
  rw [negMod_eq_sub_mod, Nat.mod_one]

@[simp, grind =] theorem negMod_self (a : ℕ) : negMod a a = 0 := by
  rw [negMod_eq_sub_mod]; simp

@[simp, grind =]
theorem negMod_eq_zero {a b : ℕ} : negMod a b = 0 ↔ b = 0 ∨ b ∣ a := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · simp only [Nat.ne_of_gt hb, false_or]
    refine ⟨fun h ↦ ?_, fun hdvd ↦ (eq_negMod_of_lt_of_dvd_add hb (by simpa using hdvd)).symm⟩
    have hdvd := dvd_add_negMod (a := a) hb
    rwa [h, add_zero] at hdvd

theorem negMod_eq_zero_iff_dvd {a b : ℕ} (hb : 0 < b) : negMod a b = 0 ↔ b ∣ a := by
  simp [Nat.ne_of_gt hb]

theorem negMod_pos_iff {a b : ℕ} (hb : 0 < b) : 0 < negMod a b ↔ ¬ b ∣ a := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, negMod_eq_zero_iff_dvd hb]

@[simp, grind =] theorem negMod_mod_left (a b : ℕ) : negMod (a % b) b = negMod a b := by
  rw [negMod_eq_sub_mod, negMod_eq_sub_mod, Nat.mod_mod]

@[simp, grind =] theorem negMod_add_mul_right (a k b : ℕ) : negMod (a + k * b) b = negMod a b := by
  rw [negMod_eq_sub_mod, negMod_eq_sub_mod, Nat.add_mul_mod_self_right]

@[simp, grind =] theorem negMod_add_mul_left (a b k : ℕ) : negMod (a + b * k) b = negMod a b := by
  rw [mul_comm b k, negMod_add_mul_right]

@[simp, grind =] theorem negMod_mul_add (k b a : ℕ) : negMod (k * b + a) b = negMod a b := by
  rw [add_comm, negMod_add_mul_right]

@[simp, grind =] theorem negMod_add_right (a b : ℕ) : negMod (a + b) b = negMod a b := by
  simpa using negMod_add_mul_right a 1 b

@[simp, grind =] theorem negMod_add_left (b a : ℕ) : negMod (b + a) b = negMod a b := by
  rw [add_comm, negMod_add_right]

/-- When `0 < a < b`, the least nonnegative residue of `-a` modulo `b` is `b - a`. -/
theorem negMod_of_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) : negMod a b = b - a :=
  (eq_negMod_of_lt_of_dvd_add (by omega) ⟨1, by omega⟩).symm

/-- Multiplicative homogeneity of `negMod`: scaling both arguments by `c` scales the residue. -/
@[simp, grind =]
theorem negMod_mul_left (c a b : ℕ) : negMod (c * a) (c * b) = c * negMod a b := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · symm
      apply eq_negMod_of_lt_of_dvd_add
      · exact Nat.mul_lt_mul_of_pos_left (negMod_lt hb) hc
      · rw [← mul_add]
        exact mul_dvd_mul_left c (dvd_add_negMod hb)

theorem negMod_mul_right (a b c : ℕ) : negMod (a * c) (b * c) = negMod a b * c := by
  rw [mul_comm a c, mul_comm b c, negMod_mul_left, mul_comm]

/-- Greatest common divisor invariance under a minus-continued-fraction step (`0 < b`). -/
theorem gcd_negMod {a b : ℕ} (hb : 0 < b) : Nat.gcd b (negMod a b) = Nat.gcd a b := by
  rcases dvd_add_negMod (a := a) hb with ⟨q, hq⟩
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_left b (negMod a b))
    rcases Nat.gcd_dvd_left b (negMod a b) with ⟨c₁, hc₁⟩
    rcases Nat.gcd_dvd_right b (negMod a b) with ⟨c₂, hc₂⟩
    rw [← Int.natCast_dvd_natCast]
    refine ⟨(c₁ : ℤ) * (q : ℤ) - (c₂ : ℤ), ?_⟩
    have hq' : (a : ℤ) + (negMod a b : ℤ) = (b : ℤ) * (q : ℤ) := by exact_mod_cast hq
    have hc₁' : (b : ℤ) = (Nat.gcd b (negMod a b) : ℤ) * (c₁ : ℤ) := by exact_mod_cast hc₁
    have hc₂' : (negMod a b : ℤ) = (Nat.gcd b (negMod a b) : ℤ) * (c₂ : ℤ) := by
      exact_mod_cast hc₂
    rw [hc₁', hc₂'] at hq'
    linarith [show (Nat.gcd b (negMod a b) : ℤ) * ((c₁ : ℤ) * (q : ℤ) - (c₂ : ℤ)) =
      (Nat.gcd b (negMod a b) : ℤ) * (c₁ : ℤ) * (q : ℤ) -
        (Nat.gcd b (negMod a b) : ℤ) * (c₂ : ℤ) by ring]
  · apply Nat.dvd_gcd (Nat.gcd_dvd_right a b)
    rcases Nat.gcd_dvd_left a b with ⟨c₁, hc₁⟩
    rcases Nat.gcd_dvd_right a b with ⟨c₂, hc₂⟩
    rw [← Int.natCast_dvd_natCast]
    refine ⟨(c₂ : ℤ) * (q : ℤ) - (c₁ : ℤ), ?_⟩
    have hq' : (a : ℤ) + (negMod a b : ℤ) = (b : ℤ) * (q : ℤ) := by exact_mod_cast hq
    have hc₁' : (a : ℤ) = (Nat.gcd a b : ℤ) * (c₁ : ℤ) := by exact_mod_cast hc₁
    have hc₂' : (b : ℤ) = (Nat.gcd a b : ℤ) * (c₂ : ℤ) := by exact_mod_cast hc₂
    rw [hc₁', hc₂'] at hq'
    linarith [show (Nat.gcd a b : ℤ) * ((c₂ : ℤ) * (q : ℤ) - (c₁ : ℤ)) =
      (Nat.gcd a b : ℤ) * (c₂ : ℤ) * (q : ℤ) - (Nat.gcd a b : ℤ) * (c₁ : ℤ) by ring]

/-! ### Minus-continued-fraction sequence `mcfSeq` and length `mcfLen` -/

/-- Zero-indexed minus-continued-fraction residue sequence starting from `(x₁, x₂)`:
`mcfSeq x₁ x₂ 0 = x₁`, `mcfSeq x₁ x₂ 1 = x₂`, and
`mcfSeq x₁ x₂ (k + 2) = negMod (mcfSeq x₁ x₂ k) (mcfSeq x₁ x₂ (k + 1))`.
The 1-based sequence `{x_i}_{i ≥ 1}` corresponds to `i ↦ mcfSeq x₁ x₂ (i - 1)`. -/
def mcfSeq (x₁ x₂ : ℕ) : ℕ → ℕ
  | 0 => x₁
  | 1 => x₂
  | k + 2 => negMod (mcfSeq x₁ x₂ k) (mcfSeq x₁ x₂ (k + 1))

theorem mcfSeq_def (x₁ x₂ k : ℕ) :
    mcfSeq x₁ x₂ k =
      match k with
      | 0 => x₁
      | 1 => x₂
      | j + 2 => negMod (mcfSeq x₁ x₂ j) (mcfSeq x₁ x₂ (j + 1)) := by
  rcases k with _ | _ | j <;> rfl

@[simp, grind =] theorem mcfSeq_zero (x₁ x₂ : ℕ) : mcfSeq x₁ x₂ 0 = x₁ := by rfl
@[simp, grind =] theorem mcfSeq_one (x₁ x₂ : ℕ) : mcfSeq x₁ x₂ 1 = x₂ := by rfl

@[simp, grind =]
theorem mcfSeq_add_two (x₁ x₂ k : ℕ) :
    mcfSeq x₁ x₂ (k + 2) = negMod (mcfSeq x₁ x₂ k) (mcfSeq x₁ x₂ (k + 1)) := by rfl

/-- Shift identity for `mcfSeq`: advancing the index by one steps `(x₁, x₂)` to
`(x₂, negMod x₁ x₂)`. -/
theorem mcfSeq_succ (x₁ x₂ : ℕ) :
    ∀ k : ℕ, mcfSeq x₁ x₂ (k + 1) = mcfSeq x₂ (negMod x₁ x₂) k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    rw [mcfSeq_add_two, mcfSeq_succ x₁ x₂ k, mcfSeq_succ x₁ x₂ (k + 1), mcfSeq_add_two]

@[simp, grind =]
theorem mcfSeq_zero_zero : ∀ k : ℕ, mcfSeq 0 0 k = 0
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp [mcfSeq_zero_zero k, mcfSeq_zero_zero (k + 1)]

@[simp, grind =]
theorem mcfSeq_zero_right_succ (x₁ k : ℕ) : mcfSeq x₁ 0 (k + 1) = 0 := by
  rw [mcfSeq_succ, negMod_zero_right, mcfSeq_zero_zero]

/-- Multiplicative scaling of the minus-continued-fraction sequence. -/
theorem mcfSeq_mul (c x₁ x₂ : ℕ) : ∀ k : ℕ, mcfSeq (c * x₁) (c * x₂) k = c * mcfSeq x₁ x₂ k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    rw [mcfSeq_add_two, mcfSeq_mul c x₁ x₂ k, mcfSeq_mul c x₁ x₂ (k + 1), negMod_mul_left,
      mcfSeq_add_two]

/-- Strict decrease of `mcfSeq` at every positive entry after index `0`. -/
theorem mcfSeq_succ_lt {x₁ x₂ k : ℕ} (hk : 1 ≤ k) (hpos : 0 < mcfSeq x₁ x₂ k) :
    mcfSeq x₁ x₂ (k + 1) < mcfSeq x₁ x₂ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact negMod_lt hpos

/-- Neighbour-sum divisibility along `mcfSeq` whenever the middle term is positive. -/
theorem mcfSeq_dvd_add {x₁ x₂ k : ℕ} (hpos : 0 < mcfSeq x₁ x₂ (k + 1)) :
    mcfSeq x₁ x₂ (k + 1) ∣ mcfSeq x₁ x₂ k + mcfSeq x₁ x₂ (k + 2) :=
  dvd_add_negMod hpos

/-- Once `mcfSeq x₁ x₂` hits `0` at an index `k ≥ 1`, all subsequent entries are `0`. -/
theorem mcfSeq_eq_zero_of_le {x₁ x₂ k j : ℕ} (hk : 1 ≤ k) (hz : mcfSeq x₁ x₂ k = 0)
    (hkj : k ≤ j) : mcfSeq x₁ x₂ j = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero => simpa using hz
  | succ d ih =>
    obtain ⟨m, hm⟩ : ∃ m, k + d = m + 1 := ⟨k + d - 1, by omega⟩
    rw [show k + (d + 1) = (k + d) + 1 by omega, hm, mcfSeq_add_two, ← hm, ih (by omega),
      negMod_zero_right]

/-- Length `F(x₁, x₂)` of the positive prefix of the minus-continued-fraction sequence starting
from `(x₁, x₂)`, totalized with `mcfLen 0 0 = 0`. For `0 < x₁`, this equals the greatest
1-based index `i` such that `mcfSeq x₁ x₂ (i - 1) > 0`. -/
def mcfLen (x₁ x₂ : ℕ) : ℕ :=
  if h : x₂ = 0 then
    if x₁ = 0 then 0 else 1
  else
    1 + mcfLen x₂ (negMod x₁ x₂)
termination_by x₂
decreasing_by
  exact negMod_lt (Nat.pos_of_ne_zero h)

theorem mcfLen_def (x₁ x₂ : ℕ) :
    mcfLen x₁ x₂ =
      if x₂ = 0 then (if x₁ = 0 then 0 else 1) else 1 + mcfLen x₂ (negMod x₁ x₂) := by
  rw [mcfLen]
  split_ifs <;> rfl

@[simp, grind =]
theorem mcfLen_zero_zero : mcfLen 0 0 = 0 := by
  rw [mcfLen_def]; simp

theorem mcfLen_zero_right (x₁ : ℕ) : mcfLen x₁ 0 = if x₁ = 0 then 0 else 1 := by
  rw [mcfLen_def]; simp

@[simp, grind =] theorem mcfLen_zero_right_of_pos {x₁ : ℕ} (hx₁ : 0 < x₁) : mcfLen x₁ 0 = 1 := by
  simp [mcfLen_zero_right, Nat.ne_of_gt hx₁]

/-- Recursive step equation for `mcfLen`: when `0 < x₂`,
`mcfLen x₁ x₂ = 1 + mcfLen x₂ (negMod x₁ x₂)`. -/
theorem mcfLen_pos_right {x₁ x₂ : ℕ} (hx₂ : 0 < x₂) :
    mcfLen x₁ x₂ = 1 + mcfLen x₂ (negMod x₁ x₂) := by
  rw [mcfLen_def]; simp [Nat.ne_of_gt hx₂]

theorem mcfLen_pos {x₁ : ℕ} (hx₁ : 0 < x₁) (x₂ : ℕ) : 0 < mcfLen x₁ x₂ := by
  rcases Nat.eq_zero_or_pos x₂ with rfl | hx₂
  · simp [hx₁]
  · rw [mcfLen_pos_right hx₂]; omega

theorem one_le_mcfLen {x₁ : ℕ} (hx₁ : 0 < x₁) (x₂ : ℕ) : 1 ≤ mcfLen x₁ x₂ := mcfLen_pos hx₁ x₂

theorem two_le_mcfLen {x₁ x₂ : ℕ} (hx₂ : 0 < x₂) : 2 ≤ mcfLen x₁ x₂ := by
  rw [mcfLen_pos_right hx₂]; have h := one_le_mcfLen hx₂ (negMod x₁ x₂); omega

theorem mcfLen_eq_one_iff {x₁ x₂ : ℕ} : mcfLen x₁ x₂ = 1 ↔ 0 < x₁ ∧ x₂ = 0 := by
  rcases Nat.eq_zero_or_pos x₂ with rfl | hx₂
  · simp [mcfLen_zero_right, Nat.pos_iff_ne_zero]
  · have h2 := two_le_mcfLen (x₁ := x₁) hx₂; omega

/-- For `0 < x₁`, `mcfLen x₁ x₂ = 2` holds if and only if `0 < x₂` and `x₂ ∣ x₁`. -/
theorem mcfLen_eq_two_iff {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) :
    mcfLen x₁ x₂ = 2 ↔ 0 < x₂ ∧ x₂ ∣ x₁ := by
  rcases Nat.eq_zero_or_pos x₂ with rfl | hx₂
  · simp [hx₁]
  · rw [mcfLen_pos_right hx₂]; simp only [hx₂, true_and]
    rw [show (1 + mcfLen x₂ (negMod x₁ x₂) = 2) ↔ mcfLen x₂ (negMod x₁ x₂) = 1 by omega,
      mcfLen_eq_one_iff]
    simp [hx₂, negMod_eq_zero_iff_dvd hx₂]

/-- For `0 < x₁`, the `k`-th 0-based entry `mcfSeq x₁ x₂ k` is positive if and only if
`k < mcfLen x₁ x₂`. -/
theorem mcfSeq_pos_iff_lt_mcfLen {x₁ x₂ k : ℕ} (hx₁ : 0 < x₁) :
    0 < mcfSeq x₁ x₂ k ↔ k < mcfLen x₁ x₂ := by
  induction x₂ using Nat.strongRecOn generalizing x₁ k with
  | ind x₂ ih =>
    rcases Nat.eq_zero_or_pos x₂ with rfl | hx₂
    · rw [mcfLen_zero_right_of_pos hx₁]; rcases k with _ | k <;> simp [hx₁]
    · rw [mcfLen_pos_right hx₂]
      rcases k with _ | k
      · simp [hx₁]
      · rw [mcfSeq_succ, ih (negMod x₁ x₂) (negMod_lt hx₂) hx₂]; omega

theorem mcfSeq_eq_zero_iff_mcfLen_le {x₁ x₂ k : ℕ} (hx₁ : 0 < x₁) :
    mcfSeq x₁ x₂ k = 0 ↔ mcfLen x₁ x₂ ≤ k := by
  rw [← not_iff_not]; push Not
  simpa [Nat.pos_iff_ne_zero] using mcfSeq_pos_iff_lt_mcfLen (x₂ := x₂) (k := k) hx₁

theorem mcfSeq_mcfLen_sub_one_pos {x₁ : ℕ} (hx₁ : 0 < x₁) (x₂ : ℕ) :
    0 < mcfSeq x₁ x₂ (mcfLen x₁ x₂ - 1) := by
  rw [mcfSeq_pos_iff_lt_mcfLen hx₁]; have h := mcfLen_pos hx₁ x₂; omega

@[simp, grind =]
theorem mcfSeq_mcfLen_eq_zero (x₁ x₂ : ℕ) : mcfSeq x₁ x₂ (mcfLen x₁ x₂) = 0 := by
  rcases Nat.eq_zero_or_pos x₁ with rfl | hx₁
  · rcases Nat.eq_zero_or_pos x₂ with rfl | hx₂
    · simp
    · rw [mcfLen_pos_right hx₂, negMod_zero_left, mcfLen_zero_right_of_pos hx₂]; simp [mcfSeq]
  · exact (mcfSeq_eq_zero_iff_mcfLen_le hx₁).mpr le_rfl

/-- Sequence characterization of `mcfLen`: for `0 < x₁`, `mcfLen x₁ x₂` is the greatest 1-based
index `i ≥ 1` whose sequence entry `mcfSeq x₁ x₂ (i - 1)` is positive. -/
theorem isGreatest_pos_mcfSeq {x₁ : ℕ} (hx₁ : 0 < x₁) (x₂ : ℕ) :
    IsGreatest {i : ℕ | 1 ≤ i ∧ 0 < mcfSeq x₁ x₂ (i - 1)} (mcfLen x₁ x₂) := by
  refine ⟨⟨one_le_mcfLen hx₁ x₂, mcfSeq_mcfLen_sub_one_pos hx₁ x₂⟩, fun i ⟨_, hipos⟩ ↦ ?_⟩
  rw [mcfSeq_pos_iff_lt_mcfLen hx₁] at hipos; omega

/-- Benchmark evaluation `F(8, 5) = 4`, corresponding to the residue sequence `8, 5, 2, 1, 0`. -/
theorem mcfLen_eight_five : mcfLen 8 5 = 4 := by
  rw [mcfLen_pos_right (by decide), show negMod 8 5 = 2 by decide,
    mcfLen_pos_right (by decide), show negMod 5 2 = 1 by decide,
    mcfLen_pos_right (by decide), show negMod 2 1 = 0 by decide]; simp

/-! ### Periodicity, shift, and scaling properties of `mcfLen` -/

/-- Left-periodicity of `mcfLen`: adding any multiple of `y` to the first argument leaves
`F(x + k y, y) = F(x, y)` unchanged. -/
@[simp, grind =]
theorem mcfLen_add_mul_left (x y k : ℕ) : mcfLen (x + k * y) y = mcfLen x y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · rw [mcfLen_pos_right hy, mcfLen_pos_right hy, negMod_add_mul_right]

@[simp, grind =] theorem mcfLen_mul_add_left (k y x : ℕ) : mcfLen (k * y + x) y = mcfLen x y := by
  rw [add_comm, mcfLen_add_mul_left]

@[simp, grind =] theorem mcfLen_add_left (x y : ℕ) : mcfLen (x + y) y = mcfLen x y := by
  simpa using mcfLen_add_mul_left x y 1

/-- Right-shift property of `mcfLen`: for `0 < x`, adding `k * x` to the second argument
increments `F(x, k x + y) = k + F(x, y)` by `k`. -/
theorem mcfLen_add_mul_right {x y : ℕ} (hx : 0 < x) (k : ℕ) :
    mcfLen x (k * x + y) = k + mcfLen x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1) * x + y = x + (k * x + y) := by ring
    rw [hstep]
    set z := k * x + y
    rcases Nat.eq_zero_or_pos z with hz | hz
    · rw [hz, add_zero, mcfLen_pos_right hx, negMod_self, mcfLen_zero_right_of_pos hx]
      have hk0 : k = 0 := by nlinarith
      have hy0 : y = 0 := by omega
      subst hk0 hy0; simp [hx]
    · have hxz : 0 < x + z := by omega
      rw [mcfLen_pos_right hxz, negMod_of_lt hx (by omega : x < x + z),
        show x + z - x = z by omega, mcfLen_add_left x z, ih]; omega

theorem mcfLen_add_right {x : ℕ} (hx : 0 < x) (y : ℕ) : mcfLen x (x + y) = 1 + mcfLen x y := by
  simpa using mcfLen_add_mul_right (y := y) hx 1

theorem mcfLen_mul_right {x : ℕ} (hx : 0 < x) (k : ℕ) : mcfLen x (k * x) = k + 1 := by
  simpa [hx] using mcfLen_add_mul_right (y := 0) hx k

/-- Multiplicative scaling invariance of `mcfLen`: for `0 < c`, `F(c x, c y) = F(x, y)`. -/
theorem mcfLen_mul {c x y : ℕ} (hc : 0 < c) : mcfLen (c * x) (c * y) = mcfLen x y := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [mcfLen_zero_right, Nat.ne_of_gt hc]
    · rw [mcfLen_pos_right (Nat.mul_pos hc hy), mcfLen_pos_right hy, negMod_mul_left,
        ih (negMod x y) (negMod_lt hy)]

/-- Consecutive-argument evaluation `F(n + 1, n) = n + 1`. -/
@[simp, grind =]
theorem mcfLen_succ_left (n : ℕ) : mcfLen (n + 1) n = n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mcfLen_pos_right (Nat.succ_pos n)]
    have hmod : negMod (n + 2) (n + 1) = n := by
      rw [show n + 2 = 1 + (n + 1) by omega, negMod_add_right]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact negMod_of_lt Nat.one_pos (by omega)
    rw [hmod, ih]; omega

/-- Consecutive-argument evaluation `F(n, n - 1) = n` for `1 ≤ n`. -/
theorem mcfLen_pred {n : ℕ} (hn : 1 ≤ n) : mcfLen n (n - 1) = n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp

/-! ### Closed formulas for `F(1, x)`, `F(2, x)`, `F(3, x)`, and `F(4, x)` -/

/-- Closed formula `F(1, x) = x + 1` for all `x : ℕ`. -/
@[simp, grind =] theorem mcfLen_one (x : ℕ) : mcfLen 1 x = x + 1 := by
  simpa [add_comm] using mcfLen_mul_right Nat.one_pos x

/-- Closed formula `F(2, x) = (x + 3) / 2` for all `x : ℕ`. -/
theorem mcfLen_two (x : ℕ) : mcfLen 2 x = (x + 3) / 2 := by
  have hdiv : x = x / 2 * 2 + x % 2 := (Nat.div_add_mod' x 2).symm
  conv_lhs => rw [hdiv]
  rw [mcfLen_add_mul_right (by decide : 0 < 2) (x / 2)]
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hr | hr <;> rw [hr]
  · simp; omega
  · have h21 : mcfLen 2 1 = 2 := mcfLen_succ_left 1; omega

/-- Closed formula `F(3, x) = x / 3 + x % 3 + 1` for all `x : ℕ`. -/
theorem mcfLen_three (x : ℕ) : mcfLen 3 x = x / 3 + x % 3 + 1 := by
  have hdiv : x = x / 3 * 3 + x % 3 := (Nat.div_add_mod' x 3).symm
  conv_lhs => rw [hdiv]
  rw [mcfLen_add_mul_right (by decide : 0 < 3) (x / 3)]
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with hr | hr | hr <;> rw [hr]
  · simp
  · have h31 : mcfLen 3 1 = 2 := by
      rw [mcfLen_pos_right Nat.one_pos, negMod_one_right, mcfLen_zero_right_of_pos Nat.one_pos]
    omega
  · have h32 : mcfLen 3 2 = 3 := mcfLen_succ_left 2; omega

/-- Modular correction constant `ε_x ∈ {4, 7, 6, 13}` depending on `x mod 4` so that
`F(4, x) = (x + ε_x) / 4` with `4 ∣ x + ε_x`. -/
def mcfEpsFour (x : ℕ) : ℕ :=
  match x % 4 with | 0 => 4 | 1 => 7 | 2 => 6 | _ => 13

theorem mcfEpsFour_def (x : ℕ) :
    mcfEpsFour x = match x % 4 with | 0 => 4 | 1 => 7 | 2 => 6 | _ => 13 := by rfl

@[simp, grind =] theorem mcfEpsFour_mod (x : ℕ) : mcfEpsFour (x % 4) = mcfEpsFour x := by
  simp [mcfEpsFour]

@[simp, grind =]
theorem mcfEpsFour_add_mul_four (x k : ℕ) : mcfEpsFour (x + k * 4) = mcfEpsFour x := by
  simp [mcfEpsFour, Nat.add_mul_mod_self_right]

@[simp, grind =]
theorem mcfEpsFour_four_mul_add (k x : ℕ) : mcfEpsFour (4 * k + x) = mcfEpsFour x := by
  rw [mul_comm 4 k, add_comm, mcfEpsFour_add_mul_four]

@[simp, grind =] theorem mcfEpsFour_zero : mcfEpsFour 0 = 4 := by rfl
@[simp, grind =] theorem mcfEpsFour_one : mcfEpsFour 1 = 7 := by rfl
@[simp, grind =] theorem mcfEpsFour_two : mcfEpsFour 2 = 6 := by rfl
@[simp, grind =] theorem mcfEpsFour_three : mcfEpsFour 3 = 13 := by rfl

theorem mcfEpsFour_of_mod_eq_zero {x : ℕ} (h : x % 4 = 0) : mcfEpsFour x = 4 := by
  rw [← mcfEpsFour_mod, h]; rfl

theorem mcfEpsFour_of_mod_eq_one {x : ℕ} (h : x % 4 = 1) : mcfEpsFour x = 7 := by
  rw [← mcfEpsFour_mod, h]; rfl

theorem mcfEpsFour_of_mod_eq_two {x : ℕ} (h : x % 4 = 2) : mcfEpsFour x = 6 := by
  rw [← mcfEpsFour_mod, h]; rfl

theorem mcfEpsFour_of_mod_eq_three {x : ℕ} (h : x % 4 = 3) : mcfEpsFour x = 13 := by
  rw [← mcfEpsFour_mod, h]; rfl

theorem mcfEpsFour_eq_ite (x : ℕ) :
    mcfEpsFour x =
      if x % 4 = 0 then 4 else if x % 4 = 1 then 7 else if x % 4 = 2 then 6 else 13 := by
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with hr | hr | hr | hr
  · simp [hr, mcfEpsFour_of_mod_eq_zero hr]
  · simp [hr, mcfEpsFour_of_mod_eq_one hr]
  · simp [hr, mcfEpsFour_of_mod_eq_two hr]
  · simp [hr, mcfEpsFour_of_mod_eq_three hr]

/-- Exact divisibility `4 ∣ x + mcfEpsFour x` for every `x : ℕ`. -/
theorem four_dvd_add_mcfEpsFour (x : ℕ) : 4 ∣ x + mcfEpsFour x := by
  rw [mcfEpsFour_eq_ite]; split_ifs <;> omega

/-- Exact linear form `4 * F(4, x) = x + ε_x` without division truncation. -/
theorem four_mul_mcfLen_four (x : ℕ) : 4 * mcfLen 4 x = x + mcfEpsFour x := by
  have hdiv : x = x / 4 * 4 + x % 4 := (Nat.div_add_mod' x 4).symm
  conv_lhs => rw [hdiv]
  rw [mcfLen_add_mul_right (by decide : 0 < 4) (x / 4), mcfEpsFour_eq_ite]
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with hr | hr | hr | hr <;>
    rw [hr]
  · simp; omega
  · have h41 : mcfLen 4 1 = 2 := by
      rw [mcfLen_pos_right Nat.one_pos, negMod_one_right, mcfLen_zero_right_of_pos Nat.one_pos]
    simp; omega
  · have h42 : mcfLen 4 2 = 2 := by
      rw [mcfLen_pos_right (by decide), show negMod 4 2 = 0 by decide,
        mcfLen_zero_right_of_pos (by decide)]
    simp; omega
  · have h43 : mcfLen 4 3 = 4 := mcfLen_succ_left 3
    simp; omega

/-- Closed formula `F(4, x) = (x + ε_x) / 4` for every `x : ℕ`. -/
theorem mcfLen_four (x : ℕ) : mcfLen 4 x = (x + mcfEpsFour x) / 4 := by
  rw [← four_mul_mcfLen_four, Nat.mul_div_right _ (by decide)]

/-! ### Integer sign classification of `x^2 - γ x + 1` -/

private lemma quadSign_pos_of_out {γ x : ℤ} (hγ : 2 < γ) (hx : x ≤ 0 ∨ γ ≤ x) :
    0 < x ^ 2 - γ * x + 1 := by
  rcases hx with hx | hx
  · have hprod : 0 ≤ x * (x - γ) := mul_nonneg_of_nonpos_of_nonpos hx (by omega)
    nlinarith
  · have hprod : 0 ≤ x * (x - γ) := mul_nonneg (by omega) (by omega)
    nlinarith

/-- For an integer `γ > 2`, the quadratic `x^2 - γ x + 1` is strictly negative at an integer `x`
if and only if `1 ≤ x ≤ γ - 1`. -/
theorem quadSign_neg_iff {γ x : ℤ} (hγ : 2 < γ) :
    x ^ 2 - γ * x + 1 < 0 ↔ 1 ≤ x ∧ x ≤ γ - 1 := by
  refine ⟨fun hneg ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · by_contra hout
    have hout' : x ≤ 0 ∨ γ ≤ x := by omega
    have hpos := quadSign_pos_of_out hγ hout'; omega
  · have hprod : (x - 1) * (x - γ + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    nlinarith

/-- For an integer `γ > 2`, the quadratic `x^2 - γ x + 1` is strictly positive at an integer `x`
if and only if `x ≤ 0` or `γ ≤ x`. -/
theorem quadSign_pos_iff {γ x : ℤ} (hγ : 2 < γ) :
    0 < x ^ 2 - γ * x + 1 ↔ x ≤ 0 ∨ γ ≤ x := by
  refine ⟨fun hpos ↦ ?_, quadSign_pos_of_out hγ⟩
  by_contra hmid
  have hmid' : 1 ≤ x ∧ x ≤ γ - 1 := by omega
  have hneg := (quadSign_neg_iff hγ).mpr hmid'; omega

/-- For an integer `γ > 2`, `x^2 - γ x + 1` has no integer roots. -/
theorem quadSign_ne_zero {γ x : ℤ} (hγ : 2 < γ) : x ^ 2 - γ * x + 1 ≠ 0 := by
  by_cases hmid : 1 ≤ x ∧ x ≤ γ - 1
  · exact ne_of_lt ((quadSign_neg_iff hγ).mpr hmid)
  · have hout : x ≤ 0 ∨ γ ≤ x := by omega
    exact ne_of_gt (quadSign_pos_of_out hγ hout)

end Papers.arxiv_1903_01398

end
