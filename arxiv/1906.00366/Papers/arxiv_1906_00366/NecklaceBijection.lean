module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven S Poon, "Partition function of the cyclic group", arXiv:1906.00366,
https://arxiv.org/abs/1906.00366. Original paper copyright (c) 2019 The author. Released under
the CC BY license (International 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.RingTheory.Multiplicity
public import Papers.arxiv_1906_00366.MainFormula
public import Papers.arxiv_1906_00366.NecklaceCount

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necklace Correspondence for Cyclic Group Partitions

This module formalizes Sections 4.2 and 4.3, Theorem 3, and Figure 2 of
`stevenspoon2019partition.tex` (`arXiv:1906.00366`), establishing the exact cardinality
correspondence between distinct-part partitions of $n \in \mathbb{Z}/m\mathbb{Z}$ and
frequency-restricted binary necklaces of length $m$. All results are proved under standard Lean
axioms.

## Main declarations

- **Integer odd part and $2$-power Ramanujan sums**:
  `Papers.arxiv_1906_00366.oddPartInt`,
  `Papers.arxiv_1906_00366.oddPartInt_def`,
  `Papers.arxiv_1906_00366.oddPartInt_zero`,
  `Papers.arxiv_1906_00366.pow_two_mul_oddPartInt`,
  `Papers.arxiv_1906_00366.odd_oddPartInt_natAbs`,
  `Papers.arxiv_1906_00366.intRamanujanSum_oddPartInt`,
  `Papers.arxiv_1906_00366.intRamanujanSum_two_pow_of_lt`,
  `Papers.arxiv_1906_00366.intRamanujanSum_two_pow_of_eq`,
  `Papers.arxiv_1906_00366.intRamanujanSum_two_pow_of_le`.
- **Cutting equivalence and subtraction identity**:
  `Papers.arxiv_1906_00366.card_necklace_weight_freq_two_pow_mul`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_necklaceDivCount_sub`.
- **Theorem 3 (four-case correspondence)**:
  `Papers.arxiv_1906_00366.cycPartixCount_eq_necklaceDivCount_of_not_twoVal`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_necklaceDivCount_of_twoVal_lt`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_necklaceDivCount_two_mul_of_twoVal_eq`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_necklaceDivCount_gcd_div_two_of_twoVal_le`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_necklaceDivCount_cases`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_necklaceDivCount_padicValNat`.
- **Identity-element correspondence and $m = 8$ verification**:
  `Papers.arxiv_1906_00366.cycPartixCount_zero_eq_card_necklace_of_not_twoVal`,
  `Papers.arxiv_1906_00366.cycPartixCount_zero_eq_card_necklace_ne_twoVal`,
  `Papers.arxiv_1906_00366.sum_cycPartixCount_zero_eq_card_necklace_filtered`,
  `Papers.arxiv_1906_00366.sum_cycPartixCount_zero_eq_card_necklace_of_odd`,
  `Papers.arxiv_1906_00366.sum_cycPartixCount_eight_zero`,
  `Papers.arxiv_1906_00366.card_necklace_bool_eight_excluded`,
  and the row-by-row $m = 8$ verifications matching `fig:Necklace8`.

## Source correspondence

Corresponds to `stevenspoon2019partition.tex`
(`arXiv:1906.00366`):

- : `oddPartInt`, $2$-power Ramanujan-sum evaluations,
  `card_necklace_weight_freq_two_pow_mul`, and `cycPartixCount_eq_necklaceDivCount_sub`.
- : `cycPartixCount_eq_necklaceDivCount_of_not_twoVal`,
  `cycPartixCount_eq_necklaceDivCount_of_twoVal_lt`,
  `cycPartixCount_eq_necklaceDivCount_two_mul_of_twoVal_eq`,
  `cycPartixCount_eq_necklaceDivCount_gcd_div_two_of_twoVal_le`,
  `cycPartixCount_eq_necklaceDivCount_cases`, and
  `cycPartixCount_eq_necklaceDivCount_padicValNat`.
-  & :
  `sum_cycPartixCount_zero_eq_card_necklace_of_odd`,
  `sum_cycPartixCount_zero_eq_card_necklace_filtered`, `sum_cycPartixCount_eight_zero`,
  `card_necklace_bool_eight_excluded`, and the $t = 0, \dots, 8$ row counts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1906_00366

/-! ### Private 2-adic valuation and divisibility helpers -/

private lemma two_pow_dvd_iff_le_emultiplicity (k a : ℕ) :
    2 ^ k ∣ a ↔ ((k : ℕ) : ℕ∞) ≤ emultiplicity 2 a :=
  pow_dvd_iff_le_emultiplicity

private lemma emultiplicity_two_eq_coe_padicValNat {a : ℕ} (ha : a ≠ 0) :
    emultiplicity 2 a = (padicValNat 2 a : ℕ∞) := by
  have hfin : FiniteMultiplicity 2 a :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero ha⟩
  rw [Nat.padicValNat_def, hfin.emultiplicity_eq_multiplicity]

private lemma padicValNat_two_eq_zero_of_odd {a : ℕ} (ha : Odd a) : padicValNat 2 a = 0 := by
  have hnot : ¬ 2 ∣ a := fun h2 ↦ by
    rcases ha with ⟨k, rfl⟩
    omega
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hnot

private lemma two_pow_padicValNat_dvd (a : ℕ) : 2 ^ padicValNat 2 a ∣ a := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 a

private lemma int_natAbs_two : (2 : ℤ).natAbs = 2 := rfl

private lemma emultiplicity_two_eq_zero_of_odd {a : ℕ} (ha : Odd a) : emultiplicity 2 a = 0 := by
  have ha0 : a ≠ 0 := by rcases ha with ⟨k, rfl⟩; omega
  rw [emultiplicity_two_eq_coe_padicValNat ha0, padicValNat_two_eq_zero_of_odd ha, Nat.cast_zero]

private lemma odd_of_not_two_dvd {a : ℕ} (h : ¬ 2 ∣ a) : Odd a :=
  Nat.odd_iff.mpr (by omega)

private lemma odd_div_two_pow_padicValNat {a : ℕ} (ha : a ≠ 0) :
    Odd (a / 2 ^ padicValNat 2 a) := by
  have hnot : ¬ 2 ∣ a / 2 ^ padicValNat 2 a := by
    intro h2
    have hpow : 2 ^ padicValNat 2 a ∣ a := two_pow_padicValNat_dvd a
    have hsucc : 2 ^ (padicValNat 2 a + 1) ∣ a := by
      calc 2 ^ (padicValNat 2 a + 1) = 2 ^ padicValNat 2 a * 2 := by rw [pow_succ]
        _ ∣ 2 ^ padicValNat 2 a * (a / 2 ^ padicValNat 2 a) := mul_dvd_mul_left _ h2
        _ = a := Nat.mul_div_cancel' hpow
    have hle := (two_pow_dvd_iff_le_emultiplicity (padicValNat 2 a + 1) a).mp hsucc
    rw [emultiplicity_two_eq_coe_padicValNat ha, Nat.cast_le] at hle
    omega
  exact odd_of_not_two_dvd hnot

private lemma two_pow_padicValNat_dvd_int (n : ℤ) :
    (2 : ℤ) ^ padicValNat 2 n.natAbs ∣ n := by
  rw [← Int.natAbs_dvd_natAbs]
  have h1 : ((2 : ℤ) ^ padicValNat 2 n.natAbs).natAbs = 2 ^ padicValNat 2 n.natAbs := by
    rw [Int.natAbs_pow, int_natAbs_two]
  rw [h1]
  exact two_pow_padicValNat_dvd n.natAbs

private lemma gcd_two_pow_of_emultiplicity_eq {v a : ℕ}
    (ha : emultiplicity 2 a = ((v - 1 : ℕ) : ℕ∞)) :
    Nat.gcd a (2 ^ v) = 2 ^ (v - 1) := by
  have hdvd1 : 2 ^ (v - 1) ∣ a := (two_pow_dvd_iff_le_emultiplicity (v - 1) a).mpr ha.ge
  have hdvd2 : 2 ^ (v - 1) ∣ 2 ^ v := Nat.pow_dvd_pow 2 (Nat.sub_le v 1)
  have hle : 2 ^ (v - 1) ∣ Nat.gcd a (2 ^ v) := Nat.dvd_gcd hdvd1 hdvd2
  have hdiv : Nat.gcd a (2 ^ v) ∣ 2 ^ v := Nat.gcd_dvd_right a (2 ^ v)
  obtain ⟨k, hkv, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hka : 2 ^ k ∣ a := hk ▸ Nat.gcd_dvd_left a (2 ^ v)
  have hk_le : k ≤ v - 1 := by
    have h := (two_pow_dvd_iff_le_emultiplicity k a).mp hka
    rw [ha, Nat.cast_le] at h
    exact h
  have hge : v - 1 ≤ k := by
    rw [hk] at hle
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hle
  rw [hk, Nat.le_antisymm hk_le hge]

private lemma two_pow_totient {v : ℕ} (hv : 1 ≤ v) : (2 ^ v).totient = 2 ^ (v - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two hv]
  simp

private lemma dvd_mul_odd_of_not_two_pow_dvd {v u T : ℕ} (hv : 1 ≤ v) (hu0 : 0 < u)
    (_hT : Odd T) (hdvd : u ∣ 2 ^ v * T) (hnot : ¬ 2 ^ v ∣ u) :
    u ∣ 2 ^ (v - 1) * T := by
  set k := padicValNat 2 u
  have hk_dvd : 2 ^ k ∣ u := two_pow_padicValNat_dvd u
  have hk_lt : k < v := by
    by_contra hge
    exact hnot ((Nat.pow_dvd_pow 2 (Nat.le_of_not_lt hge)).trans hk_dvd)
  have hk_le : k ≤ v - 1 := by omega
  set q := u / 2 ^ k
  have hq_odd : Odd q := odd_div_two_pow_padicValNat hu0.ne'
  have hu_eq : u = 2 ^ k * q := (Nat.mul_div_cancel' hk_dvd).symm
  have hq_dvd_mul : q ∣ 2 ^ v * T := (hu_eq ▸ dvd_mul_left q (2 ^ k)).trans hdvd
  have hcop : Nat.Coprime q (2 ^ v) :=
    (Nat.Coprime.pow_right v (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h ↦ by rcases hq_odd with ⟨r, hr⟩; obtain ⟨s, hs⟩ := h; omega)).symm)
  have hq_dvd_T : q ∣ T := hcop.dvd_of_dvd_mul_left hq_dvd_mul
  rw [hu_eq]
  exact mul_dvd_mul (Nat.pow_dvd_pow 2 hk_le) hq_dvd_T

private lemma neg_one_pow_of_even_nat {k : ℕ} (hk : Even k) : (-1 : ℚ) ^ (k : ℤ) = 1 := by
  rw [zpow_natCast]
  exact hk.neg_one_pow

private lemma neg_one_pow_of_odd_nat {k : ℕ} (hk : Odd k) : (-1 : ℚ) ^ (k : ℤ) = -1 := by
  rw [zpow_natCast]
  exact hk.neg_one_pow

private lemma even_mul_succ_div_of_not_twoVal {m t d : ℕ} (hm : 0 < m)
    (hnot : ¬ (1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m))
    (hd : d ∣ Nat.gcd m t) :
    Even (t * (d + 1) / d) := by
  have hdm : d ∣ m := hd.trans (Nat.gcd_dvd_left m t)
  have hdt : d ∣ t := hd.trans (Nat.gcd_dvd_right m t)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
  have hdiv : t * (d + 1) / d = (t / d) * (d + 1) := by
    obtain ⟨q, rfl⟩ := hdt
    have h1 : d * q * (d + 1) = d * (q * (d + 1)) := by ring
    rw [h1, Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos]
  rw [hdiv]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · by_cases h1 : 1 ≤ emultiplicity 2 t
    · have hlt : emultiplicity 2 m < emultiplicity 2 t := lt_of_not_ge (fun hle ↦ hnot ⟨h1, hle⟩)
      rw [emultiplicity_two_eq_coe_padicValNat hm.ne',
        emultiplicity_two_eq_coe_padicValNat ht0, Nat.cast_lt] at hlt
      have hd_le : padicValNat 2 d ≤ padicValNat 2 m := by
        have h := emultiplicity_le_emultiplicity_of_dvd_right (a := 2) hdm
        rwa [emultiplicity_two_eq_coe_padicValNat hd_pos.ne',
          emultiplicity_two_eq_coe_padicValNat hm.ne', Nat.cast_le] at h
      have h2_dvd : 2 ∣ t / d := by
        have hmul : emultiplicity 2 t = emultiplicity 2 d + emultiplicity 2 (t / d) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hdt]
          exact emultiplicity_mul Nat.prime_two.prime
        have htd_ne : t / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdt)
          hd_pos).ne'
        rw [emultiplicity_two_eq_coe_padicValNat ht0,
          emultiplicity_two_eq_coe_padicValNat hd_pos.ne',
          emultiplicity_two_eq_coe_padicValNat htd_ne, ← Nat.cast_add, Nat.cast_inj] at hmul
        have hpos : 1 ≤ padicValNat 2 (t / d) := by omega
        exact (pow_one 2) ▸ (two_pow_dvd_iff_le_emultiplicity 1 (t / d)).mpr (by
          rw [emultiplicity_two_eq_coe_padicValNat htd_ne]; exact_mod_cast hpos)
      exact Even.mul_right (even_iff_two_dvd.mpr h2_dvd) _
    · have ht_odd : Odd t := by
        refine odd_of_not_two_dvd fun h2 ↦ h1 ?_
        exact (two_pow_dvd_iff_le_emultiplicity 1 t).mp (by simpa using h2)
      have hd_odd : Odd d := ht_odd.of_dvd_nat hdt
      exact Even.mul_left (hd_odd.add_odd odd_one) _

/-! ### Section 4.2: Odd part of an integer and $2$-power Ramanujan sums -/

/-- The odd part $N = n / 2^{v_2(n)}$ of an integer $n \in \mathbb{Z}$, returning `0` when
$n = 0$. -/
@[expose] def oddPartInt (n : ℤ) : ℤ :=
  if n = 0 then 0 else n / (2 : ℤ) ^ padicValNat 2 n.natAbs

/-- Definitional unfolding of `oddPartInt`. -/
theorem oddPartInt_def (n : ℤ) :
    oddPartInt n = if n = 0 then 0 else n / (2 : ℤ) ^ padicValNat 2 n.natAbs :=
  rfl

/-- The odd part of `0` is `0`. -/
@[simp, grind =]
theorem oddPartInt_zero : oddPartInt 0 = 0 := rfl

/-- Factorization identity $2^{v_2(n)} \cdot \mathrm{oddPartInt}(n) = n$ for all
$n \in \mathbb{Z}$. -/
theorem pow_two_mul_oddPartInt (n : ℤ) :
    (2 : ℤ) ^ padicValNat 2 n.natAbs * oddPartInt n = n := by
  by_cases hn : n = 0
  · subst hn; simp [oddPartInt_zero]
  · rw [oddPartInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact Int.mul_ediv_cancel' (two_pow_padicValNat_dvd_int n)

/-- For any nonzero $n \in \mathbb{Z}$, the absolute value of `oddPartInt n` is odd. -/
theorem odd_oddPartInt_natAbs {n : ℤ} (hn : n ≠ 0) : Odd (oddPartInt n).natAbs := by
  have hfac := congrArg Int.natAbs (pow_two_mul_oddPartInt n)
  rw [Int.natAbs_mul, Int.natAbs_pow, int_natAbs_two] at hfac
  have hpos : 0 < 2 ^ padicValNat 2 n.natAbs := pow_pos (by decide) _
  have heq : (oddPartInt n).natAbs = n.natAbs / 2 ^ padicValNat 2 n.natAbs :=
    Nat.eq_div_of_mul_eq_right hpos.ne' hfac
  rw [heq]
  exact odd_div_two_pow_padicValNat (Int.natAbs_ne_zero.mpr hn)

/-- For every odd $d \in \mathbb{N}$ and every $n \in \mathbb{Z}$,
$c_d(\mathrm{oddPartInt}(n)) = c_d(n)$. -/
theorem intRamanujanSum_oddPartInt {d : ℕ} (hd : Odd d) (n : ℤ) :
    ZMod.intRamanujanSum d (oddPartInt n) = ZMod.intRamanujanSum d n := by
  rw [ZMod.intRamanujanSum_def, ZMod.intRamanujanSum_def]
  have hgcd : Int.gcd (oddPartInt n) d = Int.gcd n d := by
    have hfac := congrArg Int.natAbs (pow_two_mul_oddPartInt n)
    rw [Int.natAbs_mul, Int.natAbs_pow, int_natAbs_two] at hfac
    have hcop : Nat.Coprime (2 ^ padicValNat 2 n.natAbs) d :=
      Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h ↦ by rcases hd with ⟨r, hr⟩; obtain ⟨s, hs⟩ := h; omega))
    simp only [Int.gcd_def, Int.natAbs_natCast]
    rw [← hfac, hcop.gcd_mul_left_cancel]
  rw [hgcd]

/-- Standard evaluation of $c_{2^v}(n)$ when $v_2(n) < v - 1$: $c_{2^v}(n) = 0$. -/
theorem intRamanujanSum_two_pow_of_lt {v : ℕ} (hv : 1 ≤ v) {n : ℤ}
    (hn : emultiplicity 2 n.natAbs < ((v - 1 : ℕ) : ℕ∞)) :
    ZMod.intRamanujanSum (2 ^ v) n = 0 := by
  have : NeZero (2 ^ v) := ⟨(pow_pos (by decide : 0 < 2) v).ne'⟩
  rw [ZMod.intRamanujanSum_eq_holder, Int.gcd_def, Int.natAbs_natCast]
  have hdiv : Nat.gcd n.natAbs (2 ^ v) ∣ 2 ^ v := Nat.gcd_dvd_right n.natAbs (2 ^ v)
  obtain ⟨k, hkv, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hka : 2 ^ k ∣ n.natAbs := hk ▸ Nat.gcd_dvd_left n.natAbs (2 ^ v)
  have hk_le : ((k : ℕ) : ℕ∞) ≤ emultiplicity 2 n.natAbs :=
    (two_pow_dvd_iff_le_emultiplicity k n.natAbs).mp hka
  have hk_lt : k < v - 1 := Nat.cast_lt.mp (lt_of_le_of_lt hk_le hn)
  have hquot : 2 ^ v / Nat.gcd n.natAbs (2 ^ v) = 2 ^ (v - k) := by
    rw [hk, Nat.pow_div hkv (by decide : 0 < 2)]
  have h2le : 2 ≤ v - k := by omega
  rw [hquot, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by omega)]
  have hne1 : v - k ≠ 1 := by omega
  simp [hne1]

/-- Standard evaluation of $c_{2^v}(n)$ when $v_2(n) = v - 1$ ($v \ge 1$):
$c_{2^v}(n) = -2^{v - 1}$. -/
theorem intRamanujanSum_two_pow_of_eq {v : ℕ} (hv : 1 ≤ v) {n : ℤ}
    (hn : emultiplicity 2 n.natAbs = ((v - 1 : ℕ) : ℕ∞)) :
    ZMod.intRamanujanSum (2 ^ v) n = -((2 ^ (v - 1) : ℕ) : ℤ) := by
  have : NeZero (2 ^ v) := ⟨(pow_pos (by decide : 0 < 2) v).ne'⟩
  rw [ZMod.intRamanujanSum_eq_holder, Int.gcd_def, Int.natAbs_natCast]
  have hgcd : Nat.gcd n.natAbs (2 ^ v) = 2 ^ (v - 1) := gcd_two_pow_of_emultiplicity_eq hn
  have hquot : 2 ^ v / Nat.gcd n.natAbs (2 ^ v) = 2 := by
    rw [hgcd, Nat.pow_div (Nat.sub_le v 1) (by decide : 0 < 2)]
    have : v - (v - 1) = 1 := by omega
    rw [this, pow_one]
  rw [hquot, ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_two, Nat.div_one,
    two_pow_totient hv]
  ring

/-- Standard evaluation of $c_{2^v}(n)$ when $v_2(n) \ge v$ ($v \ge 1$, including $n = 0$):
$c_{2^v}(n) = 2^{v - 1}$. -/
theorem intRamanujanSum_two_pow_of_le {v : ℕ} (hv : 1 ≤ v) {n : ℤ}
    (hn : ((v : ℕ) : ℕ∞) ≤ emultiplicity 2 n.natAbs) :
    ZMod.intRamanujanSum (2 ^ v) n = ((2 ^ (v - 1) : ℕ) : ℤ) := by
  have hdvd : ((2 ^ v : ℕ) : ℤ) ∣ n := by
    rw [Int.ofNat_dvd_left]
    exact (two_pow_dvd_iff_le_emultiplicity v n.natAbs).mpr hn
  rw [← ZMod.intRamanujanSum_emod, Int.emod_eq_zero_of_dvd hdvd, ZMod.intRamanujanSum_zero_right,
    two_pow_totient hv]

/-! ### Cutting equivalence for $2^v \langle N \rangle$ and Section 4.2 subtraction identity -/

private lemma card_necklace_weight_freq_dvd_congr {a b : ℕ} [NeZero a] [NeZero b]
    (h : a = b) (T : ℕ) (N : ℤ) :
    Fintype.card {y : Necklace Bool a // y.weight = T ∧ (y.freq : ℤ) ∣ N} =
      Fintype.card {y : Necklace Bool b // y.weight = T ∧ (y.freq : ℤ) ∣ N} := by
  subst h
  convert rfl

/-- Cutting equivalence for the scaled divisor set $2^v \langle N \rangle$: when $m = 2^v M$ and
$t = 2^v T$ ($M > 0$), binary necklaces of length $m$, weight $t$, and frequency $2^v u$ with
$u \mid N$ are in bijection with binary necklaces of length $M$, weight $T$, and frequency
dividing $N$. -/
theorem card_necklace_weight_freq_two_pow_mul {v M T m t : ℕ} [NeZero M] [NeZero m]
    (hm : m = 2 ^ v * M) (ht : t = 2 ^ v * T) (N : ℤ) :
    Fintype.card {x : Necklace Bool m //
        x.weight = t ∧ 2 ^ v ∣ x.freq ∧ ((x.freq / 2 ^ v : ℕ) : ℤ) ∣ N} =
      necklaceDivCount M T N := by
  subst hm; subst ht
  set d := 2 ^ v
  have hd_pos : 0 < d := pow_pos (by decide : 0 < 2) v
  have hd_dvd : d ∣ d * M := dvd_mul_right d M
  have hmd : d * M / d = M := Nat.mul_div_cancel_left M hd_pos
  have : NeZero (d * M / d) := Necklace.neZero_div_of_dvd hd_dvd
  have hcast_eq :
      Fintype.card {y : Necklace Bool (d * M / d) //
          y.weight = T ∧ (y.freq : ℤ) ∣ N} =
        necklaceDivCount M T N := by
    rw [necklaceDivCount_def]
    exact card_necklace_weight_freq_dvd_congr hmd T N
  rw [← hcast_eq]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨x, hwt, hdx, huN⟩ ↦
        let y := Necklace.cutEquiv Bool hd_dvd ⟨x, hdx⟩
        ⟨y,
          by
            have hw := Necklace.weight_cutEquiv_mul hd_dvd ⟨x, hdx⟩
            dsimp only [y]
            rw [hwt] at hw
            exact Nat.mul_right_cancel hd_pos (hw.trans (mul_comm d T)),
          by
            have hf := Necklace.freq_cutEquiv hd_dvd ⟨x, hdx⟩
            dsimp only [y]
            have hy_eq :
                @Necklace.freq Bool (d * M / d) (Necklace.neZero_div_of_dvd hd_dvd) y =
                  x.freq / d :=
              Nat.eq_div_of_mul_eq_left hd_pos.ne' hf
            rw [hy_eq]
            exact huN⟩
      invFun := fun ⟨y, hwt, hyN⟩ ↦
        let p := (Necklace.cutEquiv Bool hd_dvd).symm y
        have hback : Necklace.cutEquiv Bool hd_dvd p = y :=
          (Necklace.cutEquiv Bool hd_dvd).apply_symm_apply y
        have hfp : p.1.freq = d * y.freq := by
          have hf := Necklace.freq_cutEquiv hd_dvd p
          rw [hback, mul_comm] at hf
          exact hf.symm
        ⟨p.1,
          by
            have hw := Necklace.weight_cutEquiv_mul hd_dvd p
            rw [hback, hwt, mul_comm] at hw
            exact hw.symm,
          ⟨y.freq, hfp⟩,
          by
            have hdiv : p.1.freq / d = y.freq := by
              rw [hfp, Nat.mul_div_cancel_left _ hd_pos]
            rw [hdiv]
            exact hyN⟩
      left_inv := fun ⟨x, _, hdx, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val ((Necklace.cutEquiv Bool hd_dvd).symm_apply_apply ⟨x, hdx⟩)
      right_inv := fun ⟨y, _, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        exact (Necklace.cutEquiv Bool hd_dvd).apply_symm_apply y }

/-- Subtraction identity relating $Q_{m, t}(n)$ and periodic binary necklaces when
$m = 2^v M$ ($M > 0$) and $t = 2^v T$ with $v \ge 1$ and $T$ odd, for every $n \in \mathbb{Z}$:
$$Q_{m, t}(n) = |\mathcal{N}_{m, t, \langle n \rangle}|
  - \frac{c_{2^v}(n)}{2^{v - 1}} |\mathcal{N}_{M, T, \langle \mathrm{oddPartInt}(n) \rangle}|.$$ -/
theorem cycPartixCount_eq_necklaceDivCount_sub {v M T m t : ℕ} [NeZero M] [NeZero m]
    (hv : 1 ≤ v) (hT : Odd T) (hm : m = 2 ^ v * M) (ht : t = 2 ^ v * T) (n : ℤ) :
    (cycPartixCount m t (n : ZMod m) : ℚ) =
      (necklaceDivCount m t n : ℚ) -
        ((ZMod.intRamanujanSum (2 ^ v) n : ℚ) / ((2 ^ (v - 1) : ℕ) : ℚ)) *
          (necklaceDivCount M T (oddPartInt n) : ℚ) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hM_pos : 0 < M := NeZero.pos M
  have h2v_pos : 0 < 2 ^ v := pow_pos (by decide : 0 < 2) v
  have hgcd_int : Int.gcd m (t : ℤ) = Nat.gcd m t := Int.gcd_natCast_natCast m t
  have hgcd_eq : Nat.gcd m t = 2 ^ v * Nat.gcd M T := by rw [hm, ht, Nat.gcd_mul_left]
  rw [cycPartixCount_int_eq_ramanujanSum hm_pos (t : ℤ) n, necklaceDivCount_eq_ramanujanSum n,
    necklaceDivCount_eq_ramanujanSum (oddPartInt n), hgcd_int]
  have hsub :
      (1 / (m : ℚ)) * ∑ d ∈ (Nat.gcd m t).divisors,
          ((m / d).choose (t / d) : ℚ) * (ZMod.intRamanujanSum d n : ℚ) -
        (1 / (m : ℚ)) * ∑ d ∈ (Nat.gcd m t).divisors,
          (-1 : ℚ) ^ ((t : ℤ) * ((d : ℤ) + 1) / (d : ℤ)) *
            (intChoose (m / d) ((t : ℤ) / (d : ℤ)) : ℚ) * (ZMod.intRamanujanSum d n : ℚ) =
      (1 / (m : ℚ)) * ∑ d ∈ (Nat.gcd m t).divisors,
        (if 2 ^ v ∣ d then 2 else 0) * ((m / d).choose (t / d) : ℚ) *
          (ZMod.intRamanujanSum d n : ℚ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdg : d ∣ Nat.gcd m t := Nat.dvd_of_mem_divisors hd
    have hdm : d ∣ m := hdg.trans (Nat.gcd_dvd_left m t)
    have hdt : d ∣ t := hdg.trans (Nat.gcd_dvd_right m t)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm_pos
    have hchoose : (intChoose (m / d) ((t : ℤ) / (d : ℤ)) : ℚ) = ((m / d).choose (t / d) : ℚ) := by
      rw [← Int.natCast_ediv, intChoose_ofNat]
    have hexp_cast : (t : ℤ) * ((d : ℤ) + 1) / (d : ℤ) = (((t / d) * (d + 1) : ℕ) : ℤ) := by
      obtain ⟨q, hq⟩ := hdt
      have h1 : (t : ℤ) * ((d : ℤ) + 1) = (d : ℤ) * ((q * (d + 1) : ℕ) : ℤ) := by
        rw [hq]; push_cast; ring
      rw [h1, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hd_pos.ne'), hq,
        Nat.mul_div_cancel_left _ hd_pos]
    rw [hchoose, hexp_cast]
    by_cases h2vd : 2 ^ v ∣ d
    · simp only [h2vd, ↓reduceIte]
      have hd_even : Even d := even_iff_two_dvd.mpr ((pow_one 2 ▸ Nat.pow_dvd_pow 2 hv).trans h2vd)
      obtain ⟨d', hd'⟩ := h2vd
      have hd'_dvd_T : d' ∣ T := by
        have h : 2 ^ v * d' ∣ 2 ^ v * T := hd' ▸ ht ▸ hdt
        exact (Nat.mul_dvd_mul_iff_left h2v_pos).mp h
      have htd_eq : t / d = T / d' := by
        rw [ht, hd', Nat.mul_div_mul_left T d' h2v_pos]
      have htd_odd : Odd (t / d) := by
        rw [htd_eq]
        exact hT.of_dvd_nat (Nat.div_dvd_of_dvd hd'_dvd_T)
      have hprod_odd : Odd ((t / d) * (d + 1)) := htd_odd.mul (hd_even.add_odd odd_one)
      rw [neg_one_pow_of_odd_nat hprod_odd]
      ring
    · simp only [h2vd, ↓reduceIte]
      have htd_even : Even (t / d) := by
        have ht_ne : t ≠ 0 := by
          rcases hT with ⟨r, rfl⟩
          rw [ht]
          exact Nat.mul_ne_zero h2v_pos.ne' (by omega)
        have hmul : emultiplicity 2 t = emultiplicity 2 d + emultiplicity 2 (t / d) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hdt]
          exact emultiplicity_mul Nat.prime_two.prime
        have htd_ne : t / d ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht_ne) hdt) hd_pos).ne'
        have hvt : emultiplicity 2 t = (v : ℕ∞) := by
          rw [ht, emultiplicity_mul Nat.prime_two.prime, emultiplicity_pow Nat.prime_two.prime,
            (Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩).emultiplicity_self,
            mul_one, emultiplicity_two_eq_zero_of_odd hT, add_zero]
        have hvd_lt : padicValNat 2 d < v := by
          by_contra hge
          exact h2vd ((Nat.pow_dvd_pow 2 (Nat.le_of_not_lt hge)).trans (two_pow_padicValNat_dvd _))
        rw [hvt, emultiplicity_two_eq_coe_padicValNat hd_pos.ne',
          emultiplicity_two_eq_coe_padicValNat htd_ne, ← Nat.cast_add, Nat.cast_inj] at hmul
        have h1 : 1 ≤ padicValNat 2 (t / d) := by omega
        exact even_iff_two_dvd.mpr ((pow_one 2) ▸ (two_pow_dvd_iff_le_emultiplicity 1 (t / d)).mpr
          (by rw [emultiplicity_two_eq_coe_padicValNat htd_ne]; exact_mod_cast h1))
      rw [neg_one_pow_of_even_nat (htd_even.mul_right _)]
      ring
  have hbij :
      ∑ d ∈ (Nat.gcd m t).divisors,
          (if 2 ^ v ∣ d then 2 else 0) * ((m / d).choose (t / d) : ℚ) *
            (ZMod.intRamanujanSum d n : ℚ) =
        2 * (ZMod.intRamanujanSum (2 ^ v) n : ℚ) *
          ∑ d' ∈ (Nat.gcd M T).divisors,
            ((M / d').choose (T / d') : ℚ) * (ZMod.intRamanujanSum d' (oddPartInt n) : ℚ) := by
    have hfilt :
        ∑ d ∈ (Nat.gcd m t).divisors,
            (if 2 ^ v ∣ d then 2 else 0) * ((m / d).choose (t / d) : ℚ) *
              (ZMod.intRamanujanSum d n : ℚ) =
          ∑ d ∈ (Nat.gcd m t).divisors.filter (fun d ↦ 2 ^ v ∣ d),
            2 * ((m / d).choose (t / d) : ℚ) * (ZMod.intRamanujanSum d n : ℚ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> ring
    rw [hfilt, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun d' _ ↦ 2 ^ v * d') ?_ ?_ ?_ ?_
    · intro d' hd'
      rw [Finset.mem_filter, Nat.mem_divisors]
      rw [Nat.mem_divisors] at hd'
      exact ⟨⟨hgcd_eq ▸ mul_dvd_mul_left (2 ^ v) hd'.1,
        (Nat.gcd_pos_of_pos_left t hm_pos).ne'⟩, dvd_mul_right _ _⟩
    · intro d₁ _ d₂ _ h
      exact Nat.mul_left_cancel h2v_pos h
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨d', rfl⟩ := hd.2
      refine ⟨d', Nat.mem_divisors.mpr ⟨?_, (Nat.gcd_pos_of_pos_left T hM_pos).ne'⟩, rfl⟩
      rw [hgcd_eq] at hd
      exact (Nat.mul_dvd_mul_iff_left h2v_pos).mp hd.1.1
    · intro d' hd'
      have hd'_dvd_T : d' ∣ T := (Nat.dvd_of_mem_divisors hd').trans (Nat.gcd_dvd_right M T)
      have hd'_odd : Odd d' := hT.of_dvd_nat hd'_dvd_T
      have hcop : Nat.Coprime (2 ^ v) d' :=
        Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h ↦ by rcases hd'_odd with ⟨r, hr⟩; obtain ⟨s, hs⟩ := h; omega))
      rw [hm, ht, Nat.mul_div_mul_left M d' h2v_pos, Nat.mul_div_mul_left T d' h2v_pos,
        ZMod.intRamanujanSum_mul_of_coprime hcop n, ← intRamanujanSum_oddPartInt hd'_odd n,
        Int.cast_mul]
      ring
  have hcoeff :
      (1 / (m : ℚ)) * (2 * (ZMod.intRamanujanSum (2 ^ v) n : ℚ)) =
        ((ZMod.intRamanujanSum (2 ^ v) n : ℚ) / ((2 ^ (v - 1) : ℕ) : ℚ)) * (1 / (M : ℚ)) := by
    have h2v : (2 ^ v : ℕ) = 2 * 2 ^ (v - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hv, pow_succ, mul_comm]
    have hm_cast : (m : ℚ) = 2 * ((2 ^ (v - 1) : ℕ) : ℚ) * (M : ℚ) := by
      rw [hm, h2v]
      push_cast
      ring
    have h2v1_ne : ((2 ^ (v - 1) : ℕ) : ℚ) ≠ 0 := by positivity
    have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    rw [hm_cast]
    field_simp [h2v1_ne, hM_ne]
  have heq :
      (1 / (m : ℚ)) * ∑ d ∈ (Nat.gcd m t).divisors,
          ((m / d).choose (t / d) : ℚ) * (ZMod.intRamanujanSum d n : ℚ) -
        (1 / (m : ℚ)) * ∑ d ∈ (Nat.gcd m t).divisors,
          (-1 : ℚ) ^ ((t : ℤ) * ((d : ℤ) + 1) / (d : ℤ)) *
            (intChoose (m / d) ((t : ℤ) / (d : ℤ)) : ℚ) * (ZMod.intRamanujanSum d n : ℚ) =
      ((ZMod.intRamanujanSum (2 ^ v) n : ℚ) / ((2 ^ (v - 1) : ℕ) : ℚ)) *
        ((1 / (M : ℚ)) * ∑ d' ∈ (Nat.gcd M T).divisors,
          ((M / d').choose (T / d') : ℚ) * (ZMod.intRamanujanSum d' (oddPartInt n) : ℚ)) := by
    rw [hsub, hbij, ← mul_assoc, hcoeff, mul_assoc]
  linarith

/-! ### Theorem 3: Correspondence between $Q_{m,t}(n)$ and periodic binary necklaces -/

/-- First necklace correspondence case: whenever $m > 0$ (`[NeZero m]`) and
$1 \le v_2(t) \le v_2(m)$ fails (including $m$ odd, $t$ odd, $t = 0$, or $v_2(m) < v_2(t)$),
$$Q_{m, t}(n) = |\mathcal{N}_{m, t, \langle n \rangle}|.$$ -/
theorem cycPartixCount_eq_necklaceDivCount_of_not_twoVal {m t : ℕ} [NeZero m]
    (h : ¬ (1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m)) (n : ℤ) :
    cycPartixCount m t (n : ZMod m) = necklaceDivCount m t n := by
  have hm_pos : 0 < m := NeZero.pos m
  have hQ : (cycPartixCount m t (n : ZMod m) : ℚ) = (necklaceDivCount m t n : ℚ) := by
    rw [cycPartixCount_int_eq_ramanujanSum hm_pos (t : ℤ) n, necklaceDivCount_eq_ramanujanSum n,
      Int.gcd_natCast_natCast]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdg : d ∣ Nat.gcd m t := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (hdg.trans (Nat.gcd_dvd_left m t)) hm_pos
    have hchoose : (intChoose (m / d) ((t : ℤ) / (d : ℤ)) : ℚ) = ((m / d).choose (t / d) : ℚ) := by
      rw [← Int.natCast_ediv, intChoose_ofNat]
    have hexp : (t : ℤ) * ((d : ℤ) + 1) / (d : ℤ) = ((t * (d + 1) / d : ℕ) : ℤ) := by
      rw [Int.natCast_ediv]
      push_cast
      rfl
    rw [hchoose, hexp, neg_one_pow_of_even_nat (even_mul_succ_div_of_not_twoVal hm_pos h hdg),
      one_mul]
  exact Nat.cast_injective hQ

private lemma decompose_twoVal {m t : ℕ} [NeZero m]
    (h : 1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m) :
    ∃ v M T : ℕ, 1 ≤ v ∧ 0 < M ∧ Odd T ∧ m = 2 ^ v * M ∧ t = 2 ^ v * T ∧
      emultiplicity 2 t = (v : ℕ∞) := by
  have hm_pos : 0 < m := NeZero.pos m
  have ht_ne : t ≠ 0 := by
    intro ht0
    subst ht0
    have hle := h.2
    rw [emultiplicity_zero_right, emultiplicity_two_eq_coe_padicValNat hm_pos.ne'] at hle
    simp at hle
  set v := padicValNat 2 t
  have hvt : emultiplicity 2 t = (v : ℕ∞) := emultiplicity_two_eq_coe_padicValNat ht_ne
  have hv1 : 1 ≤ v := by
    have h1 := h.1
    rw [hvt] at h1
    exact_mod_cast h1
  have hdvdt : 2 ^ v ∣ t := two_pow_padicValNat_dvd _
  have hdvdm : 2 ^ v ∣ m :=
    (two_pow_dvd_iff_le_emultiplicity v m).mpr (hvt ▸ h.2)
  refine ⟨v, m / 2 ^ v, t / 2 ^ v, hv1,
    Nat.div_pos (Nat.le_of_dvd hm_pos hdvdm) (pow_pos (by decide : 0 < 2) v),
    odd_div_two_pow_padicValNat ht_ne,
    (Nat.mul_div_cancel' hdvdm).symm, (Nat.mul_div_cancel' hdvdt).symm, hvt⟩

/-- Second necklace correspondence case: when $1 \le v_2(t) \le v_2(m)$ and
$v_2(n) + 1 < v_2(t)$,
$$Q_{m, t}(n) = |\mathcal{N}_{m, t, \langle n \rangle}|.$$ -/
theorem cycPartixCount_eq_necklaceDivCount_of_twoVal_lt {m t : ℕ} [NeZero m]
    (h : 1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m) {n : ℤ}
    (hn : emultiplicity 2 n.natAbs + 1 < emultiplicity 2 t) :
    cycPartixCount m t (n : ZMod m) = necklaceDivCount m t n := by
  obtain ⟨v, M, T, hv1, hM_pos, hT, hm, ht, hvt⟩ := decompose_twoVal h
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hn_lt : emultiplicity 2 n.natAbs < ((v - 1 : ℕ) : ℕ∞) := by
    rw [hvt] at hn
    cases hvn : emultiplicity 2 n.natAbs with
    | top => simp [hvn] at hn
    | coe k =>
      rw [hvn] at hn
      have hk : k + 1 < v := by exact_mod_cast hn
      exact_mod_cast (by omega : k < v - 1)
  have hQ := cycPartixCount_eq_necklaceDivCount_sub hv1 hT hm ht n
  rw [intRamanujanSum_two_pow_of_lt hv1 hn_lt, Int.cast_zero, zero_div, zero_mul, sub_zero] at hQ
  exact Nat.cast_injective hQ

/-- Third necklace correspondence case: when $1 \le v_2(t) \le v_2(m)$ and
$v_2(n) + 1 = v_2(t)$,
$$Q_{m, t}(n) = |\mathcal{N}_{m, t, \langle 2n \rangle}|.$$ -/
theorem cycPartixCount_eq_necklaceDivCount_two_mul_of_twoVal_eq {m t : ℕ} [NeZero m]
    (h : 1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m) {n : ℤ}
    (hn : emultiplicity 2 n.natAbs + 1 = emultiplicity 2 t) :
    cycPartixCount m t (n : ZMod m) = necklaceDivCount m t (2 * n) := by
  obtain ⟨v, M, T, hv1, hM_pos, hT, hm, ht, hvt⟩ := decompose_twoVal h
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hn_eq : emultiplicity 2 n.natAbs = ((v - 1 : ℕ) : ℕ∞) := by
    rw [hvt] at hn
    cases hvn : emultiplicity 2 n.natAbs with
    | top => simp [hvn] at hn
    | coe k =>
      rw [hvn] at hn
      have hk : k + 1 = v := by exact_mod_cast hn
      exact_mod_cast (by omega : k = v - 1)
  have hn_ne : n ≠ 0 := by
    intro hn0
    subst hn0
    rw [Int.natAbs_zero, emultiplicity_zero_right] at hn_eq
    exact WithTop.top_ne_coe hn_eq
  have hval_n : padicValNat 2 n.natAbs = v - 1 := by
    have h1 := emultiplicity_two_eq_coe_padicValNat (Int.natAbs_ne_zero.mpr hn_ne)
    rw [hn_eq] at h1
    exact (Nat.cast_inj.mp h1).symm
  have h2n_eq : 2 * n = (2 : ℤ) ^ v * oddPartInt n := by
    have hfac := pow_two_mul_oddPartInt n
    rw [hval_n] at hfac
    calc 2 * n = 2 * ((2 : ℤ) ^ (v - 1) * oddPartInt n) := by rw [hfac]
      _ = (2 : ℤ) ^ v * oddPartInt n := by
        rw [← mul_assoc]
        congr 1
        conv_rhs => rw [← Nat.sub_add_cancel hv1, pow_succ, mul_comm]
  have hQ := cycPartixCount_eq_necklaceDivCount_sub hv1 hT hm ht n
  have h2v1_ne : ((2 ^ (v - 1) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [intRamanujanSum_two_pow_of_eq hv1 hn_eq, Int.cast_neg, Int.cast_natCast, neg_div,
    div_self h2v1_ne, neg_one_mul, sub_neg_eq_add] at hQ
  have hnat : cycPartixCount m t (n : ZMod m) =
      necklaceDivCount m t n + necklaceDivCount M T (oddPartInt n) := by
    exact_mod_cast hQ
  rw [hnat, ← card_necklace_weight_freq_two_pow_mul hm ht (oddPartInt n), necklaceDivCount_def,
    necklaceDivCount_def]
  let P₁ : Necklace Bool m → Prop := fun x ↦ x.weight = t ∧ (x.freq : ℤ) ∣ n
  let P₂ : Necklace Bool m → Prop :=
    fun x ↦ x.weight = t ∧ 2 ^ v ∣ x.freq ∧ ((x.freq / 2 ^ v : ℕ) : ℤ) ∣ oddPartInt n
  let Q : Necklace Bool m → Prop := fun x ↦ x.weight = t ∧ (x.freq : ℤ) ∣ 2 * n
  have hdisj : ∀ x, ¬ (P₁ x ∧ P₂ x) := by
    rintro x ⟨⟨_, hxn⟩, ⟨_, h2vx, _⟩⟩
    have h2v_dvd : 2 ^ v ∣ n.natAbs := h2vx.trans (Int.ofNat_dvd_left.mp hxn)
    have hle := (two_pow_dvd_iff_le_emultiplicity v n.natAbs).mp h2v_dvd
    rw [hn_eq, Nat.cast_le] at hle
    omega
  have hor : ∀ x, Q x ↔ P₁ x ∨ P₂ x := fun x ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨hwt, hx2n⟩
      by_cases h2vx : 2 ^ v ∣ x.freq
      · right
        obtain ⟨u, hu⟩ := h2vx
        have hdiv : x.freq / 2 ^ v = u := by
          rw [hu, Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 2) v)]
        refine ⟨hwt, ⟨u, hu⟩, ?_⟩
        rw [hdiv]
        rw [hu, h2n_eq] at hx2n
        push_cast at hx2n
        exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ v ≠ 0)).mp hx2n
      · left
        refine ⟨hwt, ?_⟩
        rw [Int.ofNat_dvd_left]
        have hx2n_nat : x.freq ∣ 2 ^ v * (oddPartInt n).natAbs := by
          have h1 := Int.ofNat_dvd_left.mp hx2n
          rw [h2n_eq, Int.natAbs_mul, Int.natAbs_pow, int_natAbs_two] at h1
          exact h1
        have hsub := dvd_mul_odd_of_not_two_pow_dvd hv1 x.freq_pos
          (odd_oddPartInt_natAbs hn_ne) hx2n_nat h2vx
        have hfac := congrArg Int.natAbs (pow_two_mul_oddPartInt n)
        rw [hval_n, Int.natAbs_mul, Int.natAbs_pow, int_natAbs_two] at hfac
        rwa [← hfac]
    · rintro (⟨hwt, hxn⟩ | ⟨hwt, h2vx, huN⟩)
      · exact ⟨hwt, hxn.trans (dvd_mul_left n 2)⟩
      · refine ⟨hwt, ?_⟩
        obtain ⟨u, hu⟩ := h2vx
        have hdiv : x.freq / 2 ^ v = u := by
          rw [hu, Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 2) v)]
        rw [hdiv] at huN
        rw [hu, h2n_eq]
        push_cast
        exact mul_dvd_mul_left _ huN
  classical
  calc Fintype.card {x // P₁ x} + Fintype.card {x // P₂ x}
      = Fintype.card ({x // P₁ x} ⊕ {x // P₂ x}) := Fintype.card_sum.symm
    _ = Fintype.card {x // Q x} := by
        refine Fintype.card_congr
          { toFun := fun s ↦ s.elim
              (fun a ↦ ⟨a.1, (hor a.1).mpr (Or.inl a.2)⟩)
              (fun b ↦ ⟨b.1, (hor b.1).mpr (Or.inr b.2)⟩)
            invFun := fun c ↦
              if h1 : P₁ c.1 then Sum.inl ⟨c.1, h1⟩
              else Sum.inr ⟨c.1, ((hor c.1).mp c.2).resolve_left h1⟩
            left_inv := fun s ↦ by
              rcases s with ⟨x, h1⟩ | ⟨x, h2⟩
              · dsimp only
                split_ifs with h1'
                · rfl
                · exact absurd h1 h1'
              · have hnot1 : ¬ P₁ x := fun h1 ↦ hdisj x ⟨h1, h2⟩
                dsimp only
                split_ifs with h1'
                · exact absurd h1' hnot1
                · rfl
            right_inv := fun c ↦ by
              dsimp only
              split_ifs <;> exact Subtype.ext rfl }

/-- Fourth necklace correspondence case: when $1 \le v_2(t) \le v_2(m)$ and
$v_2(t) \le v_2(n)$ (including $n = 0$),
$$Q_{m, t}(n) = |\mathcal{N}_{m, t, \langle \gcd(t, n) / 2 \rangle}|.$$ -/
theorem cycPartixCount_eq_necklaceDivCount_gcd_div_two_of_twoVal_le {m t : ℕ} [NeZero m]
    (h : 1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m) {n : ℤ}
    (hn : emultiplicity 2 t ≤ emultiplicity 2 n.natAbs) :
    cycPartixCount m t (n : ZMod m) = necklaceDivCount m t (Int.gcd (t : ℤ) n / 2) := by
  obtain ⟨v, M, T, hv1, hM_pos, hT, hm, ht, hvt⟩ := decompose_twoVal h
  have : NeZero M := ⟨hM_pos.ne'⟩
  have h2v_pos : 0 < 2 ^ v := pow_pos (by decide : 0 < 2) v
  have hn_le : ((v : ℕ) : ℕ∞) ≤ emultiplicity 2 n.natAbs := hvt ▸ hn
  have h2v_dvd_n : 2 ^ v ∣ n.natAbs := (two_pow_dvd_iff_le_emultiplicity v n.natAbs).mpr hn_le
  have hQ := cycPartixCount_eq_necklaceDivCount_sub hv1 hT hm ht n
  have h2v1_ne : ((2 ^ (v - 1) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [intRamanujanSum_two_pow_of_le hv1 hn_le, Int.cast_natCast, div_self h2v1_ne, one_mul] at hQ
  have hnat : cycPartixCount m t (n : ZMod m) + necklaceDivCount M T (oddPartInt n) =
      necklaceDivCount m t n := by
    have hQ' : (cycPartixCount m t (n : ZMod m) : ℚ) +
        (necklaceDivCount M T (oddPartInt n) : ℚ) = (necklaceDivCount m t n : ℚ) := by linarith
    exact_mod_cast hQ'
  set g := Nat.gcd t n.natAbs
  have hg_eq : Int.gcd (t : ℤ) n = g := by simp [g, Int.gcd_def]
  have h2v_dvd_g : 2 ^ v ∣ g := Nat.dvd_gcd (ht ▸ dvd_mul_right _ _) h2v_dvd_n
  set g' := g / 2 ^ v
  have hg_fac : g = 2 ^ v * g' := (Nat.mul_div_cancel' h2v_dvd_g).symm
  have hg'_odd : Odd g' := by
    have hg'_dvd_T : g' ∣ T := by
      have h1 : 2 ^ v * g' ∣ 2 ^ v * T := hg_fac ▸ ht ▸ Nat.gcd_dvd_left t n.natAbs
      exact (Nat.mul_dvd_mul_iff_left h2v_pos).mp h1
    exact hT.of_dvd_nat hg'_dvd_T
  have hg_half : g / 2 = 2 ^ (v - 1) * g' := by
    rw [hg_fac]
    have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hv1, pow_succ, mul_comm]
    rw [h2v, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hcast_half : ((Int.gcd (t : ℤ) n : ℤ) / 2) = ((g / 2 : ℕ) : ℤ) := by
    rw [hg_eq, Int.natCast_ediv]; rfl
  let A : Necklace Bool m → Prop := fun x ↦ x.weight = t ∧ (x.freq : ℤ) ∣ n
  let B : Necklace Bool m → Prop :=
    fun x ↦ x.weight = t ∧ 2 ^ v ∣ x.freq ∧ ((x.freq / 2 ^ v : ℕ) : ℤ) ∣ oddPartInt n
  let C : Necklace Bool m → Prop := fun x ↦ x.weight = t ∧ x.freq ∣ g / 2
  have hdisj : ∀ x, ¬ (C x ∧ B x) := by
    rintro x ⟨⟨_, hxc⟩, ⟨_, h2vx, _⟩⟩
    have h2v_dvd_half : 2 ^ v ∣ 2 ^ (v - 1) * g' :=
      hg_half ▸ h2vx.trans hxc
    have hcop : Nat.Coprime (2 ^ v) g' :=
      Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h ↦ by rcases hg'_odd with ⟨r, hr⟩; obtain ⟨s, hs⟩ := h; omega))
    have h2v_le : 2 ^ v ∣ 2 ^ (v - 1) := hcop.dvd_of_dvd_mul_right h2v_dvd_half
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2v_le
    omega
  have hor : ∀ x, A x ↔ C x ∨ B x := fun x ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨hwt, hxn⟩
      have hxt : x.freq ∣ t := hwt ▸ Necklace.dvd_weight_of_dvd_freq x.freq_dvd dvd_rfl
      have hxg : x.freq ∣ g := Nat.dvd_gcd hxt (Int.ofNat_dvd_left.mp hxn)
      by_cases h2vx : 2 ^ v ∣ x.freq
      · right
        obtain ⟨u, hu⟩ := h2vx
        have hdiv : x.freq / 2 ^ v = u := by
          rw [hu, Nat.mul_div_cancel_left _ h2v_pos]
        refine ⟨hwt, ⟨u, hu⟩, ?_⟩
        rw [hdiv]
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hu_dvd_T : u ∣ T :=
            (Nat.mul_dvd_mul_iff_left h2v_pos).mp (hu ▸ ht ▸ hxt)
          have hu_odd : Odd u := hT.of_dvd_nat hu_dvd_T
          have hu_dvd_n : u ∣ n.natAbs :=
            (hu ▸ dvd_mul_left u (2 ^ v)).trans (Int.ofNat_dvd_left.mp hxn)
          have hfac := congrArg Int.natAbs (pow_two_mul_oddPartInt n)
          rw [Int.natAbs_mul, Int.natAbs_pow, int_natAbs_two] at hfac
          rw [← hfac] at hu_dvd_n
          have hcop : Nat.Coprime u (2 ^ padicValNat 2 n.natAbs) :=
            Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr
              (fun h ↦ by rcases hu_odd with ⟨r, hr⟩; obtain ⟨s, hs⟩ := h; omega)).symm
          exact Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left hu_dvd_n)
      · left
        refine ⟨hwt, ?_⟩
        rw [hg_half]
        exact dvd_mul_odd_of_not_two_pow_dvd hv1 x.freq_pos hg'_odd (hg_fac ▸ hxg) h2vx
    · rintro (⟨hwt, hxc⟩ | ⟨hwt, h2vx, huN⟩)
      · refine ⟨hwt, Int.ofNat_dvd_left.mpr ?_⟩
        have hhalf_dvd : g / 2 ∣ g := by
          rw [hg_half, hg_fac]
          exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 (Nat.sub_le v 1)) g'
        exact (hxc.trans hhalf_dvd).trans (Nat.gcd_dvd_right t n.natAbs)
      · refine ⟨hwt, ?_⟩
        obtain ⟨u, hu⟩ := h2vx
        have hdiv : x.freq / 2 ^ v = u := by
          rw [hu, Nat.mul_div_cancel_left _ h2v_pos]
        rw [hdiv] at huN
        by_cases hn0 : n = 0
        · subst hn0; exact dvd_zero _
        · have hv_le : v ≤ padicValNat 2 n.natAbs := by
            rw [emultiplicity_two_eq_coe_padicValNat (Int.natAbs_ne_zero.mpr hn0),
              Nat.cast_le] at hn_le
            exact hn_le
          have h2v_dvd_pow : (2 : ℤ) ^ v ∣ (2 : ℤ) ^ padicValNat 2 n.natAbs :=
            pow_dvd_pow (2 : ℤ) hv_le
          rw [hu, ← pow_two_mul_oddPartInt n]
          push_cast
          exact mul_dvd_mul h2v_dvd_pow huN
  have hsum_card :
      necklaceDivCount m t (Int.gcd (t : ℤ) n / 2) + necklaceDivCount M T (oddPartInt n) =
        necklaceDivCount m t n := by
    rw [hcast_half, necklaceDivCount_natCast,
      ← card_necklace_weight_freq_two_pow_mul hm ht (oddPartInt n), necklaceDivCount_def]
    classical
    calc Fintype.card {x // C x} + Fintype.card {x // B x}
        = Fintype.card ({x // C x} ⊕ {x // B x}) := Fintype.card_sum.symm
      _ = Fintype.card {x // A x} := by
          refine Fintype.card_congr
            { toFun := fun s ↦ s.elim
                (fun a ↦ ⟨a.1, (hor a.1).mpr (Or.inl a.2)⟩)
                (fun b ↦ ⟨b.1, (hor b.1).mpr (Or.inr b.2)⟩)
              invFun := fun c ↦
                if h1 : C c.1 then Sum.inl ⟨c.1, h1⟩
                else Sum.inr ⟨c.1, ((hor c.1).mp c.2).resolve_left h1⟩
              left_inv := fun s ↦ by
                rcases s with ⟨x, h1⟩ | ⟨x, h2⟩
                · dsimp only
                  split_ifs with h1'
                  · rfl
                  · exact absurd h1 h1'
                · have hnot1 : ¬ C x := fun h1 ↦ hdisj x ⟨h1, h2⟩
                  dsimp only
                  split_ifs with h1'
                  · exact absurd h1' hnot1
                  · rfl
              right_inv := fun c ↦ by
                dsimp only
                split_ifs <;> exact Subtype.ext rfl }
  omega

/-- Combined four-case classification of $Q_{m, t}(n)$ in terms of divisor-filtered periodic
binary necklaces for all $m > 0$ (`[NeZero m]`), $t \in \mathbb{N}$, and $n \in \mathbb{Z}$. -/
theorem cycPartixCount_eq_necklaceDivCount_cases (m t : ℕ) [NeZero m] (n : ℤ) :
    (¬ (1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m) →
      cycPartixCount m t (n : ZMod m) = necklaceDivCount m t n) ∧
    (1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m →
      emultiplicity 2 n.natAbs + 1 < emultiplicity 2 t →
      cycPartixCount m t (n : ZMod m) = necklaceDivCount m t n) ∧
    (1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m →
      emultiplicity 2 n.natAbs + 1 = emultiplicity 2 t →
      cycPartixCount m t (n : ZMod m) = necklaceDivCount m t (2 * n)) ∧
    (1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m →
      emultiplicity 2 t ≤ emultiplicity 2 n.natAbs →
      cycPartixCount m t (n : ZMod m) = necklaceDivCount m t (Int.gcd (t : ℤ) n / 2)) :=
  ⟨fun h ↦ cycPartixCount_eq_necklaceDivCount_of_not_twoVal h n,
   fun h hn ↦ cycPartixCount_eq_necklaceDivCount_of_twoVal_lt h hn,
   fun h hn ↦ cycPartixCount_eq_necklaceDivCount_two_mul_of_twoVal_eq h hn,
   fun h hn ↦ cycPartixCount_eq_necklaceDivCount_gcd_div_two_of_twoVal_le h hn⟩

/-- Four-case necklace correspondence expressed directly in terms of `padicValNat 2` for
positive $m, t$ (`[NeZero m]`, $0 < t$) and nonzero $n \in \mathbb{Z}$. -/
theorem cycPartixCount_eq_necklaceDivCount_padicValNat {m t : ℕ} [NeZero m] (ht : 0 < t)
    {n : ℤ} (hn : n ≠ 0) :
    (¬ (1 ≤ padicValNat 2 t ∧ padicValNat 2 t ≤ padicValNat 2 m) →
      cycPartixCount m t (n : ZMod m) = necklaceDivCount m t n) ∧
    (1 ≤ padicValNat 2 t ∧ padicValNat 2 t ≤ padicValNat 2 m →
      padicValNat 2 n.natAbs < padicValNat 2 t - 1 →
      cycPartixCount m t (n : ZMod m) = necklaceDivCount m t n) ∧
    (1 ≤ padicValNat 2 t ∧ padicValNat 2 t ≤ padicValNat 2 m →
      padicValNat 2 n.natAbs = padicValNat 2 t - 1 →
      cycPartixCount m t (n : ZMod m) = necklaceDivCount m t (2 * n)) ∧
    (1 ≤ padicValNat 2 t ∧ padicValNat 2 t ≤ padicValNat 2 m →
      padicValNat 2 t ≤ padicValNat 2 n.natAbs →
      cycPartixCount m t (n : ZMod m) = necklaceDivCount m t (Int.gcd (t : ℤ) n / 2)) := by
  have hm_ne : m ≠ 0 := NeZero.ne m
  have hn_ne : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hvm := emultiplicity_two_eq_coe_padicValNat hm_ne
  have hvt := emultiplicity_two_eq_coe_padicValNat ht.ne'
  have hvn := emultiplicity_two_eq_coe_padicValNat hn_ne
  have hcond :
      (1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m) ↔
        (1 ≤ padicValNat 2 t ∧ padicValNat 2 t ≤ padicValNat 2 m) := by
    rw [hvt, hvm]
    exact_mod_cast Iff.rfl
  refine ⟨fun h ↦ cycPartixCount_eq_necklaceDivCount_of_not_twoVal (hcond.not.mpr h) n,
    fun h hlt ↦ cycPartixCount_eq_necklaceDivCount_of_twoVal_lt (hcond.mpr h) ?_,
    fun h heq ↦ cycPartixCount_eq_necklaceDivCount_two_mul_of_twoVal_eq (hcond.mpr h) ?_,
    fun h hle ↦ cycPartixCount_eq_necklaceDivCount_gcd_div_two_of_twoVal_le (hcond.mpr h) ?_⟩
  · rw [hvn, hvt]
    exact_mod_cast (by omega : padicValNat 2 n.natAbs + 1 < padicValNat 2 t)
  · rw [hvn, hvt]
    exact_mod_cast (by omega : padicValNat 2 n.natAbs + 1 = padicValNat 2 t)
  · rw [hvt, hvn]
    exact_mod_cast hle

/-! ### Section 4.3: Revisiting the partition of the identity element -/

/-- Per-weight identity-element formula when $1 \le v_2(t) \le v_2(m)$ fails:
$Q_{m, t}(0)$ equals the total number of $m$-bead binary necklaces of weight $t$. -/
theorem cycPartixCount_zero_eq_card_necklace_of_not_twoVal {m t : ℕ} [NeZero m]
    (h : ¬ (1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m)) :
    cycPartixCount m t 0 = Fintype.card {x : Necklace Bool m // x.weight = t} := by
  have h0 := cycPartixCount_eq_necklaceDivCount_of_not_twoVal h 0
  simpa [necklaceDivCount_zero] using h0

/-- Per-weight identity-element formula when $1 \le v_2(t) \le v_2(m)$ holds:
$Q_{m, t}(0)$ counts $m$-bead binary necklaces of weight $t$ whose frequency does not share the
$2$-adic valuation of $t$. -/
theorem cycPartixCount_zero_eq_card_necklace_ne_twoVal {m t : ℕ} [NeZero m]
    (h : 1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m) :
    cycPartixCount m t 0 =
      Fintype.card {x : Necklace Bool m //
        x.weight = t ∧ emultiplicity 2 x.freq ≠ emultiplicity 2 t} := by
  obtain ⟨v, M, T, hv1, _, hT, _, ht, hvt⟩ := decompose_twoVal h
  have h0 := cycPartixCount_eq_necklaceDivCount_gcd_div_two_of_twoVal_le h (n := 0) (by simp)
  have hgcd0 : ((Int.gcd (t : ℤ) (0 : ℤ) : ℤ) / 2) = ((t / 2 : ℕ) : ℤ) := by
    simp [Int.natCast_ediv]
  rw [Int.cast_zero] at h0
  rw [h0, hgcd0, necklaceDivCount_natCast]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ and_congr_right fun hwt ↦ ?_)
  have hxt : x.freq ∣ t := hwt ▸ Necklace.dvd_weight_of_dvd_freq x.freq_dvd dvd_rfl
  have ht_half : t / 2 = 2 ^ (v - 1) * T := by
    rw [ht]
    have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hv1, pow_succ, mul_comm]
    rw [h2v, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hle : emultiplicity 2 x.freq ≤ (v : ℕ∞) :=
    hvt ▸ emultiplicity_le_emultiplicity_of_dvd_right (a := 2) hxt
  rw [hvt, ht_half]
  constructor
  · intro hdvd heq
    have h2v_dvd : 2 ^ v ∣ x.freq := (two_pow_dvd_iff_le_emultiplicity v x.freq).mpr heq.ge
    have h2v_half : 2 ^ v ∣ 2 ^ (v - 1) * T := h2v_dvd.trans hdvd
    have hcop : Nat.Coprime (2 ^ v) T :=
      Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h2 ↦ by rcases hT with ⟨r, hr⟩; obtain ⟨s, hs⟩ := h2; omega))
    have hle' := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (hcop.dvd_of_dvd_mul_right h2v_half)
    omega
  · intro hne
    have hnot2v : ¬ 2 ^ v ∣ x.freq := fun h2v ↦
      hne (le_antisymm hle ((two_pow_dvd_iff_le_emultiplicity v x.freq).mp h2v))
    exact dvd_mul_odd_of_not_two_pow_dvd hv1 x.freq_pos hT (ht ▸ hxt) hnot2v

/-- Identity-element correspondence for general $m > 0$: the total number of distinct-part
partitions of $0 \in \mathbb{Z}/m\mathbb{Z}$ equals the number of $m$-bead binary
necklaces excluding those with $1 \le v_2(\mathrm{weight}) \le v_2(m)$ and
$v_2(\mathrm{freq}) = v_2(\mathrm{weight})$. -/
theorem sum_cycPartixCount_zero_eq_card_necklace_filtered (m : ℕ) [NeZero m] :
    ∑ t ∈ Finset.range (m + 1), cycPartixCount m t 0 =
      Fintype.card {x : Necklace Bool m //
        ¬ (1 ≤ emultiplicity 2 x.weight ∧ emultiplicity 2 x.weight ≤ emultiplicity 2 m ∧
          emultiplicity 2 x.freq = emultiplicity 2 x.weight)} := by
  let P : Necklace Bool m → Prop := fun x ↦
    ¬ (1 ≤ emultiplicity 2 x.weight ∧ emultiplicity 2 x.weight ≤ emultiplicity 2 m ∧
      emultiplicity 2 x.freq = emultiplicity 2 x.weight)
  let e : {x : Necklace Bool m // P x} ≃
      Σ t : Finset.range (m + 1), {x : Necklace Bool m // x.weight = t.1 ∧ P x} :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨⟨x.weight, Finset.mem_range_succ_iff.mpr x.weight_le⟩, ⟨x, rfl, hx⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨t, ht⟩, ⟨x, hwt, hx⟩⟩ ↦ by
        dsimp only at hwt
        subst t
        rfl }
  classical
  change ∑ t ∈ Finset.range (m + 1), cycPartixCount m t 0 = Fintype.card {x // P x}
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach,
    Finset.sum_attach (s := Finset.range (m + 1)) (f := fun t ↦
      Fintype.card {x : Necklace Bool m // x.weight = t ∧ P x})]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hcond : 1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m
  · rw [cycPartixCount_zero_eq_card_necklace_ne_twoVal hcond]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ and_congr_right fun hwt ↦ ?_)
    simp only [P, hwt, hcond.1, hcond.2, true_and]
  · rw [cycPartixCount_zero_eq_card_necklace_of_not_twoVal hcond]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    refine ⟨fun hwt ↦ ⟨hwt, fun ⟨h1, h2, _⟩ ↦ hcond ⟨hwt ▸ h1, hwt ▸ h2⟩⟩, fun h ↦ h.1⟩

/-- Odd-modulus identity-element correspondence: when $m > 0$ (`[NeZero m]`) is odd, the number
of distinct-part partitions of $0 \in \mathbb{Z}/m\mathbb{Z}$ equals the total number of $m$-bead
binary necklaces. -/
theorem sum_cycPartixCount_zero_eq_card_necklace_of_odd {m : ℕ} [NeZero m] (hm : Odd m) :
    ∑ t ∈ Finset.range (m + 1), cycPartixCount m t 0 = Fintype.card (Necklace Bool m) := by
  rw [card_necklace_bool_eq_sum_necklaceDivCount_zero m]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hnot : ¬ (1 ≤ emultiplicity 2 t ∧ emultiplicity 2 t ≤ emultiplicity 2 m) := by
    rintro ⟨h1, h2⟩
    rw [emultiplicity_two_eq_zero_of_odd hm] at h2
    have h10 : (1 : ℕ∞) ≤ 0 := h1.trans h2
    exact absurd h10 (by decide)
  simpa using cycPartixCount_eq_necklaceDivCount_of_not_twoVal hnot 0

/-! ### Concrete verification for $m = 8$ (`fig:Necklace8`) -/

private lemma card_necklace_four_one_isAperiodic :
    Fintype.card {x : Necklace Bool 4 // x.weight = 1 ∧ x.IsAperiodic} = 1 := by
  rw [← necklaceDivCount_one]
  have hrat := necklaceDivCount_eq_ramanujanSum (m := 4) (t := 1) 1
  have hgcd : Nat.gcd 4 1 = 1 := by decide
  have hc : ((4 / 1).choose (1 / 1) : ℚ) = 4 := by decide
  rw [hgcd, Nat.divisors_one, Finset.sum_singleton, hc, ZMod.intRamanujanSum_one_left] at hrat
  have hrhs : (1 / ((4 : ℕ) : ℚ)) * ((4 : ℚ) * ((1 : ℤ) : ℚ)) = ((1 : ℕ) : ℚ) := by norm_num
  rw [hrhs] at hrat
  exact Nat.cast_injective hrat

private lemma card_necklace_four_three_isAperiodic :
    Fintype.card {x : Necklace Bool 4 // x.weight = 3 ∧ x.IsAperiodic} = 1 := by
  rw [← necklaceDivCount_one]
  have hrat := necklaceDivCount_eq_ramanujanSum (m := 4) (t := 3) 1
  have hgcd : Nat.gcd 4 3 = 1 := by decide
  have hc : ((4 / 1).choose (3 / 1) : ℚ) = 4 := by decide
  rw [hgcd, Nat.divisors_one, Finset.sum_singleton, hc, ZMod.intRamanujanSum_one_left] at hrat
  have hrhs : (1 / ((4 : ℕ) : ℚ)) * ((4 : ℚ) * ((1 : ℤ) : ℚ)) = ((1 : ℕ) : ℚ) := by norm_num
  rw [hrhs] at hrat
  exact Nat.cast_injective hrat

private lemma card_necklace_two_one_isAperiodic :
    Fintype.card {x : Necklace Bool 2 // x.weight = 1 ∧ x.IsAperiodic} = 1 := by
  rw [← necklaceDivCount_one]
  have hrat := necklaceDivCount_eq_ramanujanSum (m := 2) (t := 1) 1
  have hgcd : Nat.gcd 2 1 = 1 := by decide
  have hc : ((2 / 1).choose (1 / 1) : ℚ) = 2 := by decide
  rw [hgcd, Nat.divisors_one, Finset.sum_singleton, hc, ZMod.intRamanujanSum_one_left] at hrat
  have hrhs : (1 / ((2 : ℕ) : ℚ)) * ((2 : ℚ) * ((1 : ℤ) : ℚ)) = ((1 : ℕ) : ℚ) := by norm_num
  rw [hrhs] at hrat
  exact Nat.cast_injective hrat

private lemma card_necklace_one_one_isAperiodic :
    Fintype.card {x : Necklace Bool 1 // x.weight = 1 ∧ x.IsAperiodic} = 1 := by
  rw [← necklaceDivCount_one]
  have hrat := necklaceDivCount_eq_ramanujanSum (m := 1) (t := 1) 1
  have hgcd : Nat.gcd 1 1 = 1 := by decide
  have hc : ((1 / 1).choose (1 / 1) : ℚ) = 1 := by decide
  rw [hgcd, Nat.divisors_one, Finset.sum_singleton, hc, ZMod.intRamanujanSum_one_left] at hrat
  have hrhs : (1 / ((1 : ℕ) : ℚ)) * ((1 : ℚ) * ((1 : ℤ) : ℚ)) = ((1 : ℕ) : ℚ) := by norm_num
  rw [hrhs] at hrat
  exact Nat.cast_injective hrat

/-- Concrete identity-element partition count at $m = 8, t = 0$: $Q_{8, 0}(0) = 1$. -/
theorem cycPartixCount_eight_zero_zero : cycPartixCount 8 0 0 = 1 := by
  rw [cycPartixCount_zero (by decide)]
  simp

/-- Weight-`0` binary necklace count at $m = 8$: $|\mathcal{N}_{8, 0, \langle 0 \rangle}| = 1$. -/
theorem necklaceDivCount_eight_zero_zero : necklaceDivCount 8 0 0 = 1 := by
  have h := cycPartixCount_eq_necklaceDivCount_of_not_twoVal (m := 8) (t := 0) (by
    rw [emultiplicity_zero_right, emultiplicity_two_eq_coe_padicValNat (by decide)]
    rintro ⟨_, h2⟩
    simp at h2) 0
  simpa [cycPartixCount_eight_zero_zero] using h.symm

/-- Concrete identity-element partition count at $m = 8, t = 1$: $Q_{8, 1}(0) = 1$. -/
theorem cycPartixCount_eight_one_zero : cycPartixCount 8 1 0 = 1 := by decide

/-- Weight-`1` binary necklace count at $m = 8$: $|\mathcal{N}_{8, 1, \langle 0 \rangle}| = 1$. -/
theorem necklaceDivCount_eight_one_zero : necklaceDivCount 8 1 0 = 1 := by
  have h := cycPartixCount_eq_necklaceDivCount_of_not_twoVal (m := 8) (t := 1) (by
    rw [emultiplicity_two_eq_zero_of_odd (by decide : Odd 1)]
    rintro ⟨h1, _⟩
    exact absurd h1 (by decide)) 0
  simpa [cycPartixCount_eight_one_zero] using h.symm

/-- Concrete identity-element partition count at $m = 8, t = 2$: $Q_{8, 2}(0) = 3$. -/
theorem cycPartixCount_eight_two_zero : cycPartixCount 8 2 0 = 3 := by decide

/-- Concrete excluded-necklace count at $m = 8, t = 2$: there is `1` binary necklace of length
`8`, weight `2`, and frequency `2`. -/
theorem card_necklace_bool_eight_two_freq_two :
    Fintype.card {x : Necklace Bool 8 // x.weight = 2 ∧ x.freq = 2} = 1 := by
  rw [Necklace.card_weight_freq_eq (by decide : 2 ∣ 8) 2]
  simpa using card_necklace_four_one_isAperiodic

/-- Weight-`2` binary necklace count at $m = 8$: $|\mathcal{N}_{8, 2, \langle 0 \rangle}| = 4$. -/
theorem necklaceDivCount_eight_two_zero : necklaceDivCount 8 2 0 = 4 := by
  have hQ := cycPartixCount_eq_necklaceDivCount_sub (v := 1) (M := 4) (T := 1) (m := 8) (t := 2)
    le_rfl (by decide) rfl rfl 0
  have hc : ZMod.intRamanujanSum (2 ^ 1) 0 = 1 := by simp
  have h410 : necklaceDivCount 4 1 0 = 1 := by
    have h1 := cycPartixCount_eq_necklaceDivCount_of_not_twoVal (m := 4) (t := 1) (by
      rw [emultiplicity_two_eq_zero_of_odd (by decide : Odd 1)]
      rintro ⟨h1, _⟩; exact absurd h1 (by decide)) 0
    have hq : cycPartixCount 4 1 0 = 1 := by decide
    simpa [hq] using h1.symm
  have hQ82 : cycPartixCount 8 ((2 : ℕ) : ℤ) 0 = 3 := cycPartixCount_eight_two_zero
  rw [hc, oddPartInt_zero, h410, Int.cast_zero, Int.cast_one, hQ82] at hQ
  have hQ' : (necklaceDivCount 8 2 0 : ℚ) = (4 : ℚ) := by linarith
  exact_mod_cast hQ'

/-- Concrete identity-element partition count at $m = 8, t = 3$: $Q_{8, 3}(0) = 7$. -/
theorem cycPartixCount_eight_three_zero : cycPartixCount 8 3 0 = 7 := by decide

/-- Weight-`3` binary necklace count at $m = 8$: $|\mathcal{N}_{8, 3, \langle 0 \rangle}| = 7$. -/
theorem necklaceDivCount_eight_three_zero : necklaceDivCount 8 3 0 = 7 := by
  have h := cycPartixCount_eq_necklaceDivCount_of_not_twoVal (m := 8) (t := 3) (by
    rw [emultiplicity_two_eq_zero_of_odd (by decide : Odd 3)]
    rintro ⟨h1, _⟩; exact absurd h1 (by decide)) 0
  simpa [cycPartixCount_eight_three_zero] using h.symm

/-- Concrete identity-element partition count at $m = 8, t = 4$: $Q_{8, 4}(0) = 9$ (complementing
`necklaceDivCount_eight_four_zero`, which gives $|\mathcal{N}_{8, 4, \langle 0 \rangle}| = 10$). -/
theorem cycPartixCount_eight_four_zero : cycPartixCount 8 4 0 = 9 := by decide

/-- Concrete excluded-necklace count at $m = 8, t = 4$: there is `1` binary necklace of length
`8`, weight `4`, and frequency `4`. -/
theorem card_necklace_bool_eight_four_freq_four :
    Fintype.card {x : Necklace Bool 8 // x.weight = 4 ∧ x.freq = 4} = 1 := by
  rw [Necklace.card_weight_freq_eq (by decide : 4 ∣ 8) 4]
  simpa using card_necklace_two_one_isAperiodic

/-- Concrete identity-element partition count at $m = 8, t = 5$: $Q_{8, 5}(0) = 7$. -/
theorem cycPartixCount_eight_five_zero : cycPartixCount 8 5 0 = 7 := by decide

/-- Weight-`5` binary necklace count at $m = 8$: $|\mathcal{N}_{8, 5, \langle 0 \rangle}| = 7$. -/
theorem necklaceDivCount_eight_five_zero : necklaceDivCount 8 5 0 = 7 := by
  have h := cycPartixCount_eq_necklaceDivCount_of_not_twoVal (m := 8) (t := 5) (by
    rw [emultiplicity_two_eq_zero_of_odd (by decide : Odd 5)]
    rintro ⟨h1, _⟩; exact absurd h1 (by decide)) 0
  simpa [cycPartixCount_eight_five_zero] using h.symm

/-- Concrete identity-element partition count at $m = 8, t = 6$: $Q_{8, 6}(0) = 3$. -/
theorem cycPartixCount_eight_six_zero : cycPartixCount 8 6 0 = 3 := by decide

/-- Concrete excluded-necklace count at $m = 8, t = 6$: there is `1` binary necklace of length
`8`, weight `6`, and frequency `2`. -/
theorem card_necklace_bool_eight_six_freq_two :
    Fintype.card {x : Necklace Bool 8 // x.weight = 6 ∧ x.freq = 2} = 1 := by
  rw [Necklace.card_weight_freq_eq (by decide : 2 ∣ 8) 6]
  simpa using card_necklace_four_three_isAperiodic

/-- Weight-`6` binary necklace count at $m = 8$: $|\mathcal{N}_{8, 6, \langle 0 \rangle}| = 4$. -/
theorem necklaceDivCount_eight_six_zero : necklaceDivCount 8 6 0 = 4 := by
  have hQ := cycPartixCount_eq_necklaceDivCount_sub (v := 1) (M := 4) (T := 3) (m := 8) (t := 6)
    le_rfl (by decide) rfl rfl 0
  have hc : ZMod.intRamanujanSum (2 ^ 1) 0 = 1 := by simp
  have h430 : necklaceDivCount 4 3 0 = 1 := by
    have h1 := cycPartixCount_eq_necklaceDivCount_of_not_twoVal (m := 4) (t := 3) (by
      rw [emultiplicity_two_eq_zero_of_odd (by decide : Odd 3)]
      rintro ⟨h1, _⟩; exact absurd h1 (by decide)) 0
    have hq : cycPartixCount 4 3 0 = 1 := by decide
    simpa [hq] using h1.symm
  have hQ86 : cycPartixCount 8 ((6 : ℕ) : ℤ) 0 = 3 := cycPartixCount_eight_six_zero
  rw [hc, oddPartInt_zero, h430, Int.cast_zero, Int.cast_one, hQ86] at hQ
  have hQ' : (necklaceDivCount 8 6 0 : ℚ) = (4 : ℚ) := by linarith
  exact_mod_cast hQ'

/-- Concrete identity-element partition count at $m = 8, t = 7$: $Q_{8, 7}(0) = 1$. -/
theorem cycPartixCount_eight_seven_zero : cycPartixCount 8 7 0 = 1 := by decide

/-- Weight-`7` binary necklace count at $m = 8$: $|\mathcal{N}_{8, 7, \langle 0 \rangle}| = 1$. -/
theorem necklaceDivCount_eight_seven_zero : necklaceDivCount 8 7 0 = 1 := by
  have h := cycPartixCount_eq_necklaceDivCount_of_not_twoVal (m := 8) (t := 7) (by
    rw [emultiplicity_two_eq_zero_of_odd (by decide : Odd 7)]
    rintro ⟨h1, _⟩; exact absurd h1 (by decide)) 0
  simpa [cycPartixCount_eight_seven_zero] using h.symm

/-- Concrete identity-element partition count at $m = 8, t = 8$: $Q_{8, 8}(0) = 0$. -/
theorem cycPartixCount_eight_eight_zero : cycPartixCount 8 8 0 = 0 := by
  change cycPartixCount 8 ((8 : ℕ) : ℤ) 0 = 0
  rw [cycPartixCount_self (by decide)]
  decide

/-- Concrete excluded-necklace count at $m = 8, t = 8$: there is `1` binary necklace of length
`8`, weight `8`, and frequency `8`. -/
theorem card_necklace_bool_eight_eight_freq_eight :
    Fintype.card {x : Necklace Bool 8 // x.weight = 8 ∧ x.freq = 8} = 1 := by
  rw [Necklace.card_weight_freq_eq (by decide : 8 ∣ 8) 8]
  simpa using card_necklace_one_one_isAperiodic

/-- Weight-`8` binary necklace count at $m = 8$: $|\mathcal{N}_{8, 8, \langle 0 \rangle}| = 1$. -/
theorem necklaceDivCount_eight_eight_zero : necklaceDivCount 8 8 0 = 1 := by
  have hQ := cycPartixCount_eq_necklaceDivCount_sub (v := 3) (M := 1) (T := 1) (m := 8) (t := 8)
    (by decide) (by decide) rfl rfl 0
  have hc : ZMod.intRamanujanSum (2 ^ 3) 0 = 4 := by
    simpa using intRamanujanSum_two_pow_of_le (v := 3) (by decide) (n := 0) (by simp)
  have h110 : necklaceDivCount 1 1 0 = 1 := by
    have h1 := cycPartixCount_eq_necklaceDivCount_of_not_twoVal (m := 1) (t := 1) (by
      rw [emultiplicity_two_eq_zero_of_odd (by decide : Odd 1)]
      rintro ⟨h1, _⟩; exact absurd h1 (by decide)) 0
    have hq : cycPartixCount 1 1 0 = 1 := by decide
    simpa [hq] using h1.symm
  have hQ88 : cycPartixCount 8 ((8 : ℕ) : ℤ) 0 = 0 := cycPartixCount_eight_eight_zero
  have h2pow : ((2 ^ (3 - 1) : ℕ) : ℚ) = 4 := by norm_num
  rw [hc, oddPartInt_zero, h110, Int.cast_zero, hQ88, h2pow] at hQ
  have hQ' : (necklaceDivCount 8 8 0 : ℚ) = (1 : ℚ) := by linarith
  exact_mod_cast hQ'

/-- Total identity-element partition count at $m = 8$: $\sum_{t = 0}^8 Q_{8, t}(0) = 32$
(compared against `36` binary necklaces of length `8`, difference `4`). -/
theorem sum_cycPartixCount_eight_zero :
    ∑ t ∈ Finset.range 9, cycPartixCount 8 t 0 = 32 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]
  rw [cycPartixCount_eight_zero_zero, cycPartixCount_eight_one_zero,
    cycPartixCount_eight_two_zero, cycPartixCount_eight_three_zero,
    cycPartixCount_eight_four_zero, cycPartixCount_eight_five_zero,
    cycPartixCount_eight_six_zero, cycPartixCount_eight_seven_zero,
    cycPartixCount_eight_eight_zero]

/-- Total excluded-necklace count at $m = 8$: exactly `4` of the `36` binary necklaces of
length `8` satisfy $1 \le v_2(\mathrm{weight}) \le v_2(8)$ and
$v_2(\mathrm{freq}) = v_2(\mathrm{weight})$, accounting for $36 - 32 = 4$. -/
theorem card_necklace_bool_eight_excluded :
    Fintype.card {x : Necklace Bool 8 //
      1 ≤ emultiplicity 2 x.weight ∧ emultiplicity 2 x.weight ≤ emultiplicity 2 8 ∧
      emultiplicity 2 x.freq = emultiplicity 2 x.weight} = 4 := by
  have htot : Fintype.card (Necklace Bool 8) = 36 := card_necklace_bool_eight
  have hcompl : Fintype.card {x : Necklace Bool 8 //
      ¬ (1 ≤ emultiplicity 2 x.weight ∧ emultiplicity 2 x.weight ≤ emultiplicity 2 8 ∧
        emultiplicity 2 x.freq = emultiplicity 2 x.weight)} = 32 := by
    rw [← sum_cycPartixCount_zero_eq_card_necklace_filtered 8, sum_cycPartixCount_eight_zero]
  classical
  have hsub := Fintype.card_subtype_compl
    (fun x : Necklace Bool 8 ↦
      1 ≤ emultiplicity 2 x.weight ∧ emultiplicity 2 x.weight ≤ emultiplicity 2 8 ∧
      emultiplicity 2 x.freq = emultiplicity 2 x.weight)
  have hcompl' :
      @Fintype.card {x : Necklace Bool 8 //
          ¬ (1 ≤ emultiplicity 2 x.weight ∧ emultiplicity 2 x.weight ≤ emultiplicity 2 8 ∧
            emultiplicity 2 x.freq = emultiplicity 2 x.weight)} _ = 32 :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).trans hcompl
  have hgoal' :
      Fintype.card {x : Necklace Bool 8 //
          1 ≤ emultiplicity 2 x.weight ∧ emultiplicity 2 x.weight ≤ emultiplicity 2 8 ∧
          emultiplicity 2 x.freq = emultiplicity 2 x.weight} =
        @Fintype.card {x : Necklace Bool 8 //
          1 ≤ emultiplicity 2 x.weight ∧ emultiplicity 2 x.weight ≤ emultiplicity 2 8 ∧
          emultiplicity 2 x.freq = emultiplicity 2 x.weight} _ :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  rw [hgoal']
  rw [hcompl', htot] at hsub
  omega

end Papers.arxiv_1906_00366
