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
public import Papers.arxiv_1906_00366.FerrersDiagram

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximizers of $Q_{m,t}(n)$ and Diagram Structure

This module formalizes Section 3.3, Theorem 2, the Section 3.2 constancy
criterion (`Q_{m,t}(n)` constant iff `\gcd(m, t) = 1`), and Figure 1 of
`stevenspoon2019partition.tex` (`arXiv:1906.00366`):
1. Exact characterization of all $n \in \mathbb{Z}/m\mathbb{Z}$ maximizing $Q_{m, t}(n)$ for
   $m > 0$ and $0 \le t \le m$ via `emultiplicity 2` (`isMax_cycPartixCount_iff`, valid including
   $t = 0$ via $v_2(0) = \infty$) and via `padicValNat 2` (`isMax_cycPartixCount_iff_padicValNat`,
   for $0 < t \le m$).
2. Characterization of constant rows: $Q_{m, t}(n)$ is independent of $n \in \mathbb{Z}/m\mathbb{Z}$
   if and only if $\gcd(m, t) = 1$ (`cycPartixCount_const_iff_coprime`).
3. Explicit verification of all rows $t = 1, \dots, 5$ for $m = 6$ matching `fig:Diagram6` and
   non-vacuity checks for all three cases of Theorem 2.

## Main declarations

- `Papers.arxiv_1906_00366.isMax_cycPartixCount_iff`,
  `Papers.arxiv_1906_00366.isMax_cycPartixCount_iff_padicValNat`,
  `Papers.arxiv_1906_00366.cycPartixCount_const_iff_coprime`.
- `Papers.arxiv_1906_00366.diagram6_row1`, `Papers.arxiv_1906_00366.diagram6_row2`,
  `Papers.arxiv_1906_00366.diagram6_row3`, `Papers.arxiv_1906_00366.diagram6_row4`,
  `Papers.arxiv_1906_00366.diagram6_row5`.

## Source correspondence

Corresponds to `stevenspoon2019partition.tex`
(`arXiv:1906.00366`):

- , :
  `Papers.arxiv_1906_00366.isMax_cycPartixCount_iff` and
  `Papers.arxiv_1906_00366.isMax_cycPartixCount_iff_padicValNat`.
-  constancy criterion:
  `Papers.arxiv_1906_00366.cycPartixCount_const_iff_coprime`.
-  (`blockdiagram6.pdf`): `diagram6_row1` through `diagram6_row5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1906_00366

/-! ### Private 2-adic valuation helpers -/

private lemma two_pow_dvd_iff_le_emult (k a : ℕ) :
    2 ^ k ∣ a ↔ ((k : ℕ) : ℕ∞) ≤ emultiplicity 2 a :=
  pow_dvd_iff_le_emultiplicity

private lemma emult_two_eq_coe_padicValNat {a : ℕ} (ha : a ≠ 0) :
    emultiplicity 2 a = (padicValNat 2 a : ℕ∞) := by
  have hfin : FiniteMultiplicity 2 a :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero ha⟩
  rw [Nat.padicValNat_def, hfin.emultiplicity_eq_multiplicity]

private lemma emult_two_eq_zero_of_odd {a : ℕ} (ha : Odd a) : emultiplicity 2 a = 0 := by
  have ha0 : a ≠ 0 := by rcases ha with ⟨k, rfl⟩; omega
  have hnot : ¬ 2 ∣ a := fun h2 ↦ by rcases ha with ⟨k, rfl⟩; omega
  rw [emult_two_eq_coe_padicValNat ha0, Nat.padicValNat_def,
    multiplicity_eq_zero_of_not_dvd hnot, Nat.cast_zero]

private lemma odd_of_not_two_dvd_nat {a : ℕ} (h : ¬ 2 ∣ a) : Odd a :=
  Nat.odd_iff.mpr (by omega)

private lemma neg_one_zpow_mul_div_eq_nat {t d : ℕ} (hd : d ∣ t) (hd_pos : 0 < d) :
    (-1 : ℚ) ^ ((t : ℤ) * ((d : ℤ) + 1) / d) = (-1 : ℚ) ^ ((t / d) * (d + 1)) := by
  obtain ⟨q, rfl⟩ := hd
  have hdiv1 : ((d * q : ℕ) : ℤ) * ((d : ℤ) + 1) / d = ((q * (d + 1) : ℕ) : ℤ) := by
    have h2 : ((d * q : ℕ) : ℤ) * ((d : ℤ) + 1) = (d : ℤ) * ((q * (d + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h2, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hd_pos.ne')]
  rw [hdiv1, Nat.mul_div_cancel_left _ hd_pos, zpow_natCast]

private lemma emult_two_dvd_lt_or_eq {d t : ℕ} (hd : d ∣ t) :
    emultiplicity 2 d ≤ emultiplicity 2 t :=
  emultiplicity_le_emultiplicity_of_dvd_right hd

private lemma even_mul_succ_div_iff {t d : ℕ} (hd : d ∣ t) (hd_pos : 0 < d) (ht0 : 0 < t) :
    Odd ((t / d) * (d + 1)) ↔
      1 ≤ emultiplicity 2 d ∧ emultiplicity 2 d = emultiplicity 2 t := by
  have htd_pos : 0 < t / d := Nat.div_pos (Nat.le_of_dvd ht0 hd) hd_pos
  have hmul : emultiplicity 2 t = emultiplicity 2 d + emultiplicity 2 (t / d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd]
    exact emultiplicity_mul Nat.prime_two.prime
  rw [emult_two_eq_coe_padicValNat ht0.ne', emult_two_eq_coe_padicValNat hd_pos.ne',
    emult_two_eq_coe_padicValNat htd_pos.ne', ← Nat.cast_add, Nat.cast_inj] at hmul
  rw [Nat.odd_mul, Nat.odd_add]
  have hnot1 : ¬ Even 1 := by decide
  simp only [hnot1, iff_false, Nat.not_odd_iff_even]
  have heven_d : Even d ↔ 1 ≤ emultiplicity 2 d := by
    conv_lhs => rw [even_iff_two_dvd, ← pow_one 2, two_pow_dvd_iff_le_emult, Nat.cast_one]
  have hodd_td : Odd (t / d) ↔ emultiplicity 2 d = emultiplicity 2 t := by
    have hnot2 : ¬ 2 ∣ t / d ↔ padicValNat 2 (t / d) = 0 := by
      constructor
      · intro h2
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd h2
      · intro h0 h2
        have h1 : 1 ≤ padicValNat 2 (t / d) := by
          have hle := (two_pow_dvd_iff_le_emult 1 (t / d)).mp (by simpa using h2)
          rw [emult_two_eq_coe_padicValNat htd_pos.ne', Nat.cast_le] at hle
          exact hle
        omega
    rw [emult_two_eq_coe_padicValNat hd_pos.ne', emult_two_eq_coe_padicValNat ht0.ne', Nat.cast_inj]
    constructor
    · intro hodd
      have hndvd : ¬ 2 ∣ t / d := fun ⟨k, hk⟩ ↦ by rcases hodd with ⟨r, hr⟩; omega
      have h0 := hnot2.mp hndvd
      omega
    · intro heq
      have h0 : padicValNat 2 (t / d) = 0 := by omega
      exact odd_of_not_two_dvd_nat (hnot2.mpr h0)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨heven_d.mp h2, hodd_td.mp h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hodd_td.mpr h2, heven_d.mpr h1⟩⟩

private lemma two_dvd_of_even_emult_eq {g t d : ℕ} (hg : Even g) (hg_pos : 0 < g)
    (ht0 : 0 < t) (hd_dvd : d ∣ g) (heq : emultiplicity 2 g = emultiplicity 2 t) :
    d ∣ g / 2 ↔ ¬ (1 ≤ emultiplicity 2 d ∧ emultiplicity 2 d = emultiplicity 2 t) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hg_pos
  have h2g : 2 ∣ g := even_iff_two_dvd.mp hg
  have hmul : 1 ≤ emultiplicity 2 g := by
    rw [← Nat.cast_one, ← two_pow_dvd_iff_le_emult, pow_one]
    exact h2g
  rw [emult_two_eq_coe_padicValNat hg_pos.ne'] at heq hmul
  rw [emult_two_eq_coe_padicValNat ht0.ne'] at heq
  have heq_val : padicValNat 2 g = padicValNat 2 t := by exact_mod_cast heq
  have h1_val : 1 ≤ padicValNat 2 g := by exact_mod_cast hmul
  have hg_half_pos : 0 < g / 2 := Nat.div_pos (Nat.le_of_dvd hg_pos h2g) (by decide)
  have hval_half : padicValNat 2 (g / 2) = padicValNat 2 g - 1 := by
    have hmul2 : emultiplicity 2 g = emultiplicity 2 2 + emultiplicity 2 (g / 2) := by
      conv_lhs => rw [← Nat.mul_div_cancel' h2g]
      exact emultiplicity_mul Nat.prime_two.prime
    have h2self : emultiplicity 2 2 = 1 :=
      (Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩).emultiplicity_self
    rw [h2self, emult_two_eq_coe_padicValNat hg_pos.ne',
      emult_two_eq_coe_padicValNat hg_half_pos.ne'] at hmul2
    have h1 : padicValNat 2 g = 1 + padicValNat 2 (g / 2) := by exact_mod_cast hmul2
    omega
  have hd_le : padicValNat 2 d ≤ padicValNat 2 g := by
    have h := emult_two_dvd_lt_or_eq hd_dvd
    rwa [emult_two_eq_coe_padicValNat hd_pos.ne', emult_two_eq_coe_padicValNat hg_pos.ne',
      Nat.cast_le] at h
  have hnot_iff : ¬ (1 ≤ emultiplicity 2 d ∧ emultiplicity 2 d = emultiplicity 2 t) ↔
      padicValNat 2 d ≤ padicValNat 2 g - 1 := by
    rw [emult_two_eq_coe_padicValNat hd_pos.ne', emult_two_eq_coe_padicValNat ht0.ne']
    constructor
    · intro hnot
      by_contra hgt
      have hdeq : padicValNat 2 d = padicValNat 2 g := by omega
      apply hnot
      refine ⟨?_, ?_⟩
      · exact_mod_cast (by omega : 1 ≤ padicValNat 2 d)
      · exact_mod_cast (hdeq.trans heq_val)
    · intro hle ⟨_, hdeq⟩
      have hv : padicValNat 2 d = padicValNat 2 t := by exact_mod_cast hdeq
      omega
  rw [hnot_iff]
  constructor
  · intro hhalf
    have h := emult_two_dvd_lt_or_eq hhalf
    rwa [emult_two_eq_coe_padicValNat hd_pos.ne', emult_two_eq_coe_padicValNat hg_half_pos.ne',
      hval_half, Nat.cast_le] at h
  · intro hle
    have h2k_d : 2 ^ padicValNat 2 d ∣ d := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 d
    set q := d / 2 ^ padicValNat 2 d
    have hq_odd : Odd q := by
      refine odd_of_not_two_dvd_nat fun h2q ↦ ?_
      have hsucc : 2 ^ (padicValNat 2 d + 1) ∣ d := by
        calc 2 ^ (padicValNat 2 d + 1) = 2 ^ padicValNat 2 d * 2 := by rw [pow_succ]
          _ ∣ 2 ^ padicValNat 2 d * (d / 2 ^ padicValNat 2 d) := mul_dvd_mul_left _ h2q
          _ = d := Nat.mul_div_cancel' h2k_d
      have hle2 := (two_pow_dvd_iff_le_emult (padicValNat 2 d + 1) d).mp hsucc
      rw [emult_two_eq_coe_padicValNat hd_pos.ne', Nat.cast_le] at hle2
      omega
    have hd_eq : d = 2 ^ padicValNat 2 d * q := (Nat.mul_div_cancel' h2k_d).symm
    have hq_dvd_g : q ∣ g := (hd_eq ▸ dvd_mul_left q _).trans hd_dvd
    have hq_cop : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun ⟨s, hs⟩ ↦ by rcases hq_odd with ⟨r, hr⟩; omega)).symm
    have hq_dvd_half : q ∣ g / 2 := by
      have h1 : q ∣ 2 * (g / 2) := by rwa [Nat.mul_div_cancel' h2g]
      exact hq_cop.dvd_of_dvd_mul_left h1
    have hpow_dvd_half : 2 ^ padicValNat 2 d ∣ g / 2 := by
      rw [two_pow_dvd_iff_le_emult, emult_two_eq_coe_padicValNat hg_half_pos.ne',
        hval_half, Nat.cast_le]
      exact hle
    have hcop_pow : Nat.Coprime (2 ^ padicValNat 2 d) q :=
      Nat.Coprime.pow_left _ hq_cop.symm
    rw [hd_eq]
    exact hcop_pow.mul_dvd_of_dvd_of_dvd hpow_dvd_half hq_dvd_half

private lemma isMax_cycPartixCount_zero {m : ℕ} [NeZero m] (n : ZMod m) :
    (∀ k : ZMod m, cycPartixCount m 0 k ≤ cycPartixCount m 0 n) ↔
      (Odd (Nat.gcd 0 m) ∧ Nat.gcd n.val (Nat.gcd 0 m) = Nat.gcd 0 m) ∨
      (Even (Nat.gcd 0 m) ∧ emultiplicity 2 (Nat.gcd 0 m) < emultiplicity 2 0 ∧
        Nat.gcd n.val (Nat.gcd 0 m) = Nat.gcd 0 m) ∨
      (Even (Nat.gcd 0 m) ∧ emultiplicity 2 (Nat.gcd 0 m) = emultiplicity 2 0 ∧
        Nat.gcd n.val (Nat.gcd 0 m) = Nat.gcd 0 m / 2) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hgcd0 : Nat.gcd 0 m = m := Nat.gcd_zero_left m
  have hmax_iff : (∀ k : ZMod m, cycPartixCount m 0 k ≤ cycPartixCount m 0 n) ↔ n = 0 := by
    simp only [cycPartixCount_zero hm_pos]
    refine ⟨fun h ↦ by_contra fun hn ↦ ?_, ?_⟩
    · have h0 := h 0
      simp [hn] at h0
    · rintro rfl k
      by_cases hk : k = 0 <;> simp [hk]
  have hn0_iff : n = 0 ↔ Nat.gcd n.val m = m := by
    refine ⟨fun h ↦ by subst h; simp, fun h ↦ ?_⟩
    have hm_dvd : m ∣ n.val := (dvd_of_eq h.symm).trans (Nat.gcd_dvd_left n.val m)
    have hval0 : n.val = 0 := Nat.eq_zero_of_dvd_of_lt hm_dvd n.val_lt
    exact (ZMod.val_eq_zero n).mp hval0
  have hemu0 : emultiplicity 2 0 = ⊤ := emultiplicity_zero_right 2
  have hmu_lt : emultiplicity 2 m < ⊤ := by
    rw [emult_two_eq_coe_padicValNat hm_pos.ne']
    exact WithTop.coe_lt_top _
  rw [hmax_iff, hn0_iff, hgcd0, hemu0]
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · have hnot_odd : ¬ Odd m := Nat.not_odd_iff_even.mpr hm_even
    simp [hm_even, hnot_odd, hmu_lt, hmu_lt.ne]
  · have hnot_even : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
    simp [hm_odd, hnot_even]

private lemma isMax_cycPartixCount_self {m : ℕ} [NeZero m] (n : ZMod m) :
    (∀ k : ZMod m, cycPartixCount m (m : ℤ) k ≤ cycPartixCount m (m : ℤ) n) ↔
      (Odd (Nat.gcd m m) ∧ Nat.gcd n.val (Nat.gcd m m) = Nat.gcd m m) ∨
      (Even (Nat.gcd m m) ∧ emultiplicity 2 (Nat.gcd m m) < emultiplicity 2 m ∧
        Nat.gcd n.val (Nat.gcd m m) = Nat.gcd m m) ∨
      (Even (Nat.gcd m m) ∧ emultiplicity 2 (Nat.gcd m m) = emultiplicity 2 m ∧
        Nat.gcd n.val (Nat.gcd m m) = Nat.gcd m m / 2) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hgcd_self : Nat.gcd m m = m := Nat.gcd_self m
  let target : ZMod m := if Odd m then 0 else ((m / 2 : ℕ) : ZMod m)
  have hmax_iff : (∀ k : ZMod m, cycPartixCount m (m : ℤ) k ≤ cycPartixCount m (m : ℤ) n) ↔
      n = target := by
    simp only [cycPartixCount_self hm_pos]
    refine ⟨fun h ↦ by_contra fun hn ↦ ?_, ?_⟩
    · have ht := h target
      simp [target, hn] at ht
    · rintro rfl k
      by_cases hk : k = target <;> simp [hk, target]
  rw [hmax_iff, hgcd_self]
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · have hnot_odd : ¬ Odd m := Nat.not_odd_iff_even.mpr hm_even
    have htarget : target = ((m / 2 : ℕ) : ZMod m) := by simp [target, hnot_odd]
    have h2m : 2 ∣ m := even_iff_two_dvd.mp hm_even
    have hhalf_lt : m / 2 < m := Nat.div_lt_self hm_pos (by decide)
    have hhalf_iff : n = ((m / 2 : ℕ) : ZMod m) ↔ Nat.gcd n.val m = m / 2 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · subst h
        rw [ZMod.val_natCast_of_lt hhalf_lt]
        exact Nat.gcd_eq_left (Nat.div_dvd_of_dvd h2m)
      · have hhalf_dvd_n : m / 2 ∣ n.val := by rw [← h]; exact Nat.gcd_dvd_left n.val m
        obtain ⟨k, hk⟩ := hhalf_dvd_n
        have hlt_2k : (m / 2) * k < (m / 2) * 2 := by
          calc (m / 2) * k = n.val := hk.symm
            _ < m := n.val_lt
            _ = (m / 2) * 2 := (Nat.div_mul_cancel h2m).symm
        have hk_lt : k < 2 := Nat.lt_of_mul_lt_mul_left hlt_2k
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · have hn0 : n.val = 0 := by simpa using hk
          rw [hn0, Nat.gcd_zero_left] at h
          omega
        · have hn_half : n.val = m / 2 := by simpa using hk
          apply ZMod.val_injective m
          rwa [ZMod.val_natCast_of_lt hhalf_lt]
    simp [hm_even, hnot_odd, htarget, hhalf_iff]
  · have hnot_even : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
    have htarget : target = 0 := by simp [target, hm_odd]
    have h0_iff : n = 0 ↔ Nat.gcd n.val m = m := by
      refine ⟨fun h ↦ by subst h; simp, fun h ↦ ?_⟩
      have hm_dvd : m ∣ n.val := (dvd_of_eq h.symm).trans (Nat.gcd_dvd_left n.val m)
      exact (ZMod.val_eq_zero n).mp (Nat.eq_zero_of_dvd_of_lt hm_dvd n.val_lt)
    simp [hm_odd, hnot_even, htarget, h0_iff]

/-! ### Section 3.3: Maximizers of $Q_{m, t}(n)$ (Theorem 2) -/

/-- Characterization of maximizers of $Q_{m, t}(n)$ across $\mathbb{Z}/m\mathbb{Z}$ for $m > 0$
(`[NeZero m]`) and $0 \le t \le m$, holding if and only if one of the following holds (with
`emultiplicity 2` capturing $v_2(0) = \infty$):
1. $\gcd(t, m)$ is odd and $\gcd(n, t, m) = \gcd(t, m)$;
2. $\gcd(t, m)$ is even, $v_2(\gcd(t, m)) < v_2(t)$, and $\gcd(n, t, m) = \gcd(t, m)$;
3. $\gcd(t, m)$ is even, $v_2(\gcd(t, m)) = v_2(t)$, and $\gcd(n, t, m) = \gcd(t, m) / 2$. -/
theorem isMax_cycPartixCount_iff {m t : ℕ} [NeZero m] (ht : t ≤ m) (n : ZMod m) :
    (∀ k : ZMod m, cycPartixCount m t k ≤ cycPartixCount m t n) ↔
      (Odd (Nat.gcd t m) ∧ Nat.gcd n.val (Nat.gcd t m) = Nat.gcd t m) ∨
      (Even (Nat.gcd t m) ∧ emultiplicity 2 (Nat.gcd t m) < emultiplicity 2 t ∧
        Nat.gcd n.val (Nat.gcd t m) = Nat.gcd t m) ∨
      (Even (Nat.gcd t m) ∧ emultiplicity 2 (Nat.gcd t m) = emultiplicity 2 t ∧
        Nat.gcd n.val (Nat.gcd t m) = Nat.gcd t m / 2) := by
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
  · simpa using isMax_cycPartixCount_zero n
  · rcases eq_or_lt_of_le ht with rfl | htm
    · simpa using isMax_cycPartixCount_self n
    · have hm_pos : 0 < m := NeZero.pos m
      set g := Nat.gcd t m
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m ht0
      have hg_dvd_t : g ∣ t := Nat.gcd_dvd_left t m
      have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right t m
      have hgcd_int : Int.gcd m (t : ℤ) = g := by
        rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
      let w : ℕ → ℚ := fun d ↦
        (-1 : ℚ) ^ ((t : ℤ) * ((d : ℤ) + 1) / d) * altAFunction (m / d) ((t : ℤ) / d)
      let goodDivs : Finset ℕ :=
        g.divisors.filter
          (fun d ↦ ¬ (1 ≤ emultiplicity 2 d ∧ emultiplicity 2 d = emultiplicity 2 t))
      have hw_pos : ∀ d ∈ goodDivs, 0 < w d := by
        intro d hd
        rw [Finset.mem_filter] at hd
        have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd.1
        have hdt : d ∣ t := hdg.trans hg_dvd_t
        have hdm : d ∣ m := hdg.trans hg_dvd_m
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg hg_pos
        have hnot_odd : ¬ Odd ((t / d) * (d + 1)) :=
          mt (even_mul_succ_div_iff hdt hd_pos ht0).mp hd.2
        have heven : Even ((t / d) * (d + 1)) := Nat.not_odd_iff_even.mp hnot_odd
        have hsign : (-1 : ℚ) ^ ((t : ℤ) * ((d : ℤ) + 1) / d) = 1 := by
          rw [neg_one_zpow_mul_div_eq_nat hdt hd_pos, heven.neg_one_pow]
        have ht_div_pos : 0 < t / d := Nat.div_pos (Nat.le_of_dvd ht0 hdt) hd_pos
        have hm_div_lt : t / d < m / d := Nat.div_lt_div_of_lt_of_dvd hdm htm
        have hA := one_le_altAFunction ht_div_pos hm_div_lt
        have hcast : ((t : ℤ) / (d : ℤ)) = ((t / d : ℕ) : ℤ) := (Int.natCast_ediv t d).symm
        dsimp only [w]
        rw [hsign, one_mul, hcast]
        linarith
      have hw_neg : ∀ d ∈ g.divisors, d ∉ goodDivs → w d < 0 := by
        intro d hd hnot
        have hd_prop : 1 ≤ emultiplicity 2 d ∧ emultiplicity 2 d = emultiplicity 2 t := by
          by_contra h
          exact hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
        have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
        have hdt : d ∣ t := hdg.trans hg_dvd_t
        have hdm : d ∣ m := hdg.trans hg_dvd_m
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg hg_pos
        have hodd : Odd ((t / d) * (d + 1)) :=
          (even_mul_succ_div_iff hdt hd_pos ht0).mpr hd_prop
        have hsign : (-1 : ℚ) ^ ((t : ℤ) * ((d : ℤ) + 1) / d) = -1 := by
          rw [neg_one_zpow_mul_div_eq_nat hdt hd_pos, hodd.neg_one_pow]
        have ht_div_pos : 0 < t / d := Nat.div_pos (Nat.le_of_dvd ht0 hdt) hd_pos
        have hm_div_lt : t / d < m / d := Nat.div_lt_div_of_lt_of_dvd hdm htm
        have hA := one_le_altAFunction ht_div_pos hm_div_lt
        have hcast : ((t : ℤ) / (d : ℤ)) = ((t / d : ℕ) : ℤ) := (Int.natCast_ediv t d).symm
        dsimp only [w]
        rw [hsign, hcast]
        linarith
      have hQ_eq : ∀ k : ZMod m,
          (cycPartixCount m t k : ℚ) = ∑ d ∈ (Nat.gcd g k.val).divisors, w d := by
        intro k
        rw [cycPartixCount_eq_sum_altAFunction (t : ℤ) k, hgcd_int]
        have hgcd_nat : Int.gcd (g : ℤ) (k.val : ℤ) = Nat.gcd g k.val := by
          rw [Int.gcd_natCast_natCast]
        rw [hgcd_nat]
      have hle_good : ∀ k : ZMod m, (cycPartixCount m t k : ℚ) ≤ ∑ d ∈ goodDivs, w d := by
        intro k
        rw [hQ_eq k]
        let S := (Nat.gcd g k.val).divisors
        have hS_sub : S ⊆ g.divisors :=
          Nat.divisors_subset_of_dvd hg_pos.ne' (Nat.gcd_dvd_left g k.val)
        have hsplit : ∑ d ∈ S, w d =
            ∑ d ∈ S.filter (fun d ↦ d ∈ goodDivs), w d +
              ∑ d ∈ S.filter (fun d ↦ d ∉ goodDivs), w d :=
          (Finset.sum_filter_add_sum_filter_not S (fun d ↦ d ∈ goodDivs) w).symm
        have hle1 : ∑ d ∈ S.filter (fun d ↦ d ∈ goodDivs), w d ≤ ∑ d ∈ goodDivs, w d :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd ↦ (Finset.mem_filter.mp hd).2) fun d hd _ ↦ (hw_pos d hd).le
        have hle2 : ∑ d ∈ S.filter (fun d ↦ d ∉ goodDivs), w d ≤ 0 :=
          Finset.sum_nonpos fun d hd ↦
            (hw_neg d (hS_sub (Finset.mem_filter.mp hd).1) (Finset.mem_filter.mp hd).2).le
        linarith
      have heq_good_iff : ∀ k : ZMod m,
          (cycPartixCount m t k : ℚ) = ∑ d ∈ goodDivs, w d ↔
            (Nat.gcd g k.val).divisors = goodDivs := by
        intro k
        refine ⟨fun hmax ↦ ?_, fun heq ↦ by rw [hQ_eq k, heq]⟩
        rw [hQ_eq k] at hmax
        let S := (Nat.gcd g k.val).divisors
        have hS_sub : S ⊆ g.divisors :=
          Nat.divisors_subset_of_dvd hg_pos.ne' (Nat.gcd_dvd_left g k.val)
        have hsplit : ∑ d ∈ S, w d =
            ∑ d ∈ S.filter (fun d ↦ d ∈ goodDivs), w d +
              ∑ d ∈ S.filter (fun d ↦ d ∉ goodDivs), w d :=
          (Finset.sum_filter_add_sum_filter_not S (fun d ↦ d ∈ goodDivs) w).symm
        have hle1 : ∑ d ∈ S.filter (fun d ↦ d ∈ goodDivs), w d ≤ ∑ d ∈ goodDivs, w d :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd ↦ (Finset.mem_filter.mp hd).2) fun d hd _ ↦ (hw_pos d hd).le
        have hle2 : ∑ d ∈ S.filter (fun d ↦ d ∉ goodDivs), w d ≤ 0 :=
          Finset.sum_nonpos fun d hd ↦
            (hw_neg d (hS_sub (Finset.mem_filter.mp hd).1) (Finset.mem_filter.mp hd).2).le
        have h1_eq : ∑ d ∈ S.filter (fun d ↦ d ∈ goodDivs), w d = ∑ d ∈ goodDivs, w d := by
          linarith
        have h2_eq : ∑ d ∈ S.filter (fun d ↦ d ∉ goodDivs), w d = 0 := by linarith
        have hno_neg : S.filter (fun d ↦ d ∉ goodDivs) = ∅ := by
          by_contra hne
          obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hsum_er : ∑ d ∈ (S.filter (fun d ↦ d ∉ goodDivs)).erase d₀, w d ≤ 0 :=
            Finset.sum_nonpos fun d hd ↦
              (hw_neg d (hS_sub (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).1)
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).2).le
          have hadd := Finset.add_sum_erase (S.filter (fun d ↦ d ∉ goodDivs)) w hd₀
          have hd0_neg := hw_neg d₀ (hS_sub (Finset.mem_filter.mp hd₀).1)
            (Finset.mem_filter.mp hd₀).2
          linarith
        have hsub_good : S ⊆ goodDivs := fun d hd ↦ by
          by_contra hnot
          have hmem : d ∈ S.filter (fun d ↦ d ∉ goodDivs) := Finset.mem_filter.mpr ⟨hd, hnot⟩
          rw [hno_neg] at hmem
          exact Finset.notMem_empty d hmem
        have hgood_sub : goodDivs ⊆ S := by
          intro d hd
          by_contra hnot
          have hfilt_sub : S.filter (fun x ↦ x ∈ goodDivs) ⊆ goodDivs.erase d := by
            intro x hx
            rw [Finset.mem_filter] at hx
            exact Finset.mem_erase.mpr ⟨fun hxd ↦ hnot (hxd ▸ hx.1), hx.2⟩
          have hsum_le : ∑ x ∈ S.filter (fun x ↦ x ∈ goodDivs), w x ≤
              ∑ x ∈ goodDivs.erase d, w x :=
            Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun x hx _ ↦
              (hw_pos x (Finset.mem_of_mem_erase hx)).le
          have hadd := Finset.add_sum_erase goodDivs w hd
          have hd_pos := hw_pos d hd
          linarith
        exact Finset.Subset.antisymm hsub_good hgood_sub
      have hchar : (∃ k₀ : ZMod m, (Nat.gcd g k₀.val).divisors = goodDivs) ∧
          (∀ k : ZMod m, (Nat.gcd g k.val).divisors = goodDivs ↔
            (Odd g ∧ Nat.gcd k.val g = g) ∨
            (Even g ∧ emultiplicity 2 g < emultiplicity 2 t ∧ Nat.gcd k.val g = g) ∨
            (Even g ∧ emultiplicity 2 g = emultiplicity 2 t ∧ Nat.gcd k.val g = g / 2)) := by
        have hle_emu : emultiplicity 2 g ≤ emultiplicity 2 t := emult_two_dvd_lt_or_eq hg_dvd_t
        rcases Nat.even_or_odd g with hg_even | hg_odd
        · rcases lt_or_eq_of_le hle_emu with hlt_emu | heq_emu
          · have hgood_eq : goodDivs = g.divisors := by
              rw [Finset.filter_eq_self]
              intro d hd ⟨_, heqd⟩
              have hd_le := emult_two_dvd_lt_or_eq (Nat.dvd_of_mem_divisors hd)
              rw [heqd] at hd_le
              exact absurd (hlt_emu.trans_le hd_le) (lt_irrefl _)
            refine ⟨⟨0, by simp [hgood_eq]⟩, fun k ↦ ?_⟩
            have hnot_odd : ¬ Odd g := Nat.not_odd_iff_even.mpr hg_even
            rw [hgood_eq]
            have hdiv_iff : (Nat.gcd g k.val).divisors = g.divisors ↔ Nat.gcd k.val g = g := by
              rw [Nat.gcd_comm g k.val]
              refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
              have hg_mem : g ∈ g.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hg_pos.ne'⟩
              rw [← h] at hg_mem
              exact Nat.dvd_antisymm (Nat.gcd_dvd_right k.val g) (Nat.dvd_of_mem_divisors hg_mem)
            simp [hg_even, hnot_odd, hlt_emu, hlt_emu.ne, hdiv_iff]
          · have h2g : 2 ∣ g := even_iff_two_dvd.mp hg_even
            have hg_half_pos : 0 < g / 2 := Nat.div_pos (Nat.le_of_dvd hg_pos h2g) (by decide)
            have hgood_eq : goodDivs = (g / 2).divisors := by
              ext d
              simp only [goodDivs, Finset.mem_filter, Nat.mem_divisors, hg_pos.ne',
                hg_half_pos.ne', ne_eq, not_false_eq_true, and_true]
              refine ⟨fun ⟨hd_dvd, hnot⟩ ↦ ?_, fun hd_half ↦ ?_⟩
              · exact (two_dvd_of_even_emult_eq hg_even hg_pos ht0 hd_dvd heq_emu).mpr hnot
              · have hd_dvd : d ∣ g := hd_half.trans (Nat.div_dvd_of_dvd h2g)
                exact ⟨hd_dvd,
                  (two_dvd_of_even_emult_eq hg_even hg_pos ht0 hd_dvd heq_emu).mp hd_half⟩
            have hhalf_lt_m : g / 2 < m :=
              lt_of_lt_of_le (Nat.div_lt_self hg_pos (by decide)) (Nat.le_of_dvd hm_pos hg_dvd_m)
            refine ⟨⟨((g / 2 : ℕ) : ZMod m), ?_⟩, fun k ↦ ?_⟩
            · rw [ZMod.val_natCast_of_lt hhalf_lt_m, hgood_eq,
                Nat.gcd_eq_right (Nat.div_dvd_of_dvd h2g)]
            · have hnot_odd : ¬ Odd g := Nat.not_odd_iff_even.mpr hg_even
              rw [hgood_eq]
              have hdiv_iff :
                  (Nat.gcd g k.val).divisors = (g / 2).divisors ↔ Nat.gcd k.val g = g / 2 := by
                rw [Nat.gcd_comm g k.val]
                refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
                have hg2_mem : g / 2 ∈ (g / 2).divisors :=
                  Nat.mem_divisors.mpr ⟨dvd_rfl, hg_half_pos.ne'⟩
                have hkg_mem : Nat.gcd k.val g ∈ (Nat.gcd k.val g).divisors :=
                  Nat.mem_divisors.mpr ⟨dvd_rfl, (Nat.gcd_pos_of_pos_right k.val hg_pos).ne'⟩
                rw [← h] at hg2_mem
                rw [h] at hkg_mem
                exact Nat.dvd_antisymm (Nat.dvd_of_mem_divisors hkg_mem)
                  (Nat.dvd_of_mem_divisors hg2_mem)
              simp [hg_even, hnot_odd, heq_emu, hdiv_iff]
        · have hgood_eq : goodDivs = g.divisors := by
            rw [Finset.filter_eq_self]
            intro d hd ⟨h1, _⟩
            have hd_odd : Odd d := hg_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
            rw [emult_two_eq_zero_of_odd hd_odd] at h1
            exact absurd h1 (by decide)
          refine ⟨⟨0, by simp [hgood_eq]⟩, fun k ↦ ?_⟩
          have hnot_even : ¬ Even g := Nat.not_even_iff_odd.mpr hg_odd
          rw [hgood_eq]
          have hdiv_iff : (Nat.gcd g k.val).divisors = g.divisors ↔ Nat.gcd k.val g = g := by
            rw [Nat.gcd_comm g k.val]
            refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
            have hg_mem : g ∈ g.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hg_pos.ne'⟩
            rw [← h] at hg_mem
            exact Nat.dvd_antisymm (Nat.gcd_dvd_right k.val g) (Nat.dvd_of_mem_divisors hg_mem)
          simp [hg_odd, hnot_even, hdiv_iff]
      obtain ⟨k₀, hk₀⟩ := hchar.1
      have hmax_k₀ : (cycPartixCount m t k₀ : ℚ) = ∑ d ∈ goodDivs, w d :=
        (heq_good_iff k₀).mpr hk₀
      have hmax_iff :
          (∀ k : ZMod m, cycPartixCount m t k ≤ cycPartixCount m t n) ↔
            (Nat.gcd g n.val).divisors = goodDivs := by
        rw [← heq_good_iff n]
        refine ⟨fun h ↦ le_antisymm (hle_good n) ?_, fun hn k ↦ ?_⟩
        · have hk0_le : (cycPartixCount m t k₀ : ℚ) ≤ (cycPartixCount m t n : ℚ) :=
            Nat.cast_le.mpr (h k₀)
          linarith [hmax_k₀]
        · exact Nat.cast_le.mp ((hle_good k).trans_eq hn.symm)
      exact hmax_iff.trans (hchar.2 n)

/-- Specialization to `padicValNat 2` of the maximizer characterization of $Q_{m, t}(n)$ for
$m > 0$ (`NeZero m`) and $0 < t \le m$. -/
theorem isMax_cycPartixCount_iff_padicValNat {m t : ℕ} [NeZero m] (ht0 : 0 < t) (ht : t ≤ m)
    (n : ZMod m) :
    (∀ k : ZMod m, cycPartixCount m t k ≤ cycPartixCount m t n) ↔
      (Odd (Nat.gcd t m) ∧ Nat.gcd n.val (Nat.gcd t m) = Nat.gcd t m) ∨
      (Even (Nat.gcd t m) ∧ padicValNat 2 (Nat.gcd t m) < padicValNat 2 t ∧
        Nat.gcd n.val (Nat.gcd t m) = Nat.gcd t m) ∨
      (Even (Nat.gcd t m) ∧ padicValNat 2 (Nat.gcd t m) = padicValNat 2 t ∧
        Nat.gcd n.val (Nat.gcd t m) = Nat.gcd t m / 2) := by
  have hg_pos : 0 < Nat.gcd t m := Nat.gcd_pos_of_pos_left m ht0
  have hvg := emult_two_eq_coe_padicValNat hg_pos.ne'
  have hvt := emult_two_eq_coe_padicValNat ht0.ne'
  rw [isMax_cycPartixCount_iff ht n, hvg, hvt]
  exact_mod_cast Iff.rfl

/-- Constancy criterion: for $m > 0$ (`[NeZero m]`) and $0 \le t \le m$, $Q_{m, t}(n)$ is
constant as a function of $n \in \mathbb{Z}/m\mathbb{Z}$ if and only if $\gcd(m, t) = 1$. -/
theorem cycPartixCount_const_iff_coprime {m t : ℕ} [NeZero m] (ht : t ≤ m) :
    (∀ n₁ n₂ : ZMod m, cycPartixCount m t n₁ = cycPartixCount m t n₂) ↔ Nat.Coprime m t := by
  have hm_pos : 0 < m := NeZero.pos m
  refine ⟨fun hconst ↦ ?_, fun hcop n₁ n₂ ↦ ?_⟩
  · have hmax_all : ∀ n : ZMod m, ∀ k : ZMod m, cycPartixCount m t k ≤ cycPartixCount m t n :=
      fun n k ↦ le_of_eq (hconst k n)
    have h0 := (isMax_cycPartixCount_iff ht (0 : ZMod m)).mp (hmax_all 0)
    have h1 := (isMax_cycPartixCount_iff ht (1 : ZMod m)).mp (hmax_all 1)
    by_contra hnot_cop
    set g := Nat.gcd t m
    have hg_ne1 : g ≠ 1 := fun hg1 ↦ hnot_cop (by rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm])
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right t hm_pos
    have hg_gt1 : 1 < g := by omega
    have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right t m
    rcases Nat.even_or_odd g with hg_even | hg_odd
    · have hnot_odd : ¬ Odd g := Nat.not_odd_iff_even.mpr hg_even
      have hlt_or_eq : emultiplicity 2 g < emultiplicity 2 t ∨
          emultiplicity 2 g = emultiplicity 2 t := by
        rcases eq_or_ne t 0 with rfl | ht0
        · left
          rw [emultiplicity_zero_right, emult_two_eq_coe_padicValNat hg_pos.ne']
          exact WithTop.coe_lt_top _
        · exact lt_or_eq_of_le (emult_two_dvd_lt_or_eq (Nat.gcd_dvd_left t m))
      rcases hlt_or_eq with hlt | heq
      · simp only [hnot_odd, false_and, hg_even, true_and, hlt, hlt.ne, false_or, or_false] at h1
        have h1_lt_m : 1 < m := lt_of_lt_of_le hg_gt1 (Nat.le_of_dvd hm_pos hg_dvd_m)
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1_lt_m, Nat.gcd_one_left] at h1
        exact absurd h1 hg_ne1.symm
      · simp only [hnot_odd, false_and, hg_even, true_and, heq, lt_irrefl, false_or] at h0
        rw [ZMod.val_zero, Nat.gcd_zero_left] at h0
        omega
    · have hnot_even : ¬ Even g := Nat.not_even_iff_odd.mpr hg_odd
      simp only [hg_odd, true_and, hnot_even, false_and, or_false] at h1
      have h1_lt_m : 1 < m := lt_of_lt_of_le hg_gt1 (Nat.le_of_dvd hm_pos hg_dvd_m)
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1_lt_m, Nat.gcd_one_left] at h1
      exact absurd h1 hg_ne1.symm
  · refine cycPartixCount_eq_of_gcd_eq (t : ℤ) ?_
    have hgcd1 : Int.gcd m (t : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hcop
    simp [hgcd1]

/-! ### Concrete verification for $m = 6$ (`fig:Diagram6`) and Theorem 2 checks -/

/-- Concrete values at $m = 6, t = 1$: $Q_{6, 1}(n) = 1$ for all $n \in \mathbb{Z}/6\mathbb{Z}$. -/
theorem diagram6_row1 (n : ZMod 6) : cycPartixCount 6 1 n = 1 := by
  have hall : ∀ k : ZMod 6, cycPartixCount 6 1 k = 1 := by decide
  exact hall n

/-- Concrete row $m = 6, t = 2$: values $(2, 3, 2, 3, 2, 3)$, maximized at odd $n$. -/
theorem diagram6_row2 :
    (cycPartixCount 6 2 0, cycPartixCount 6 2 1, cycPartixCount 6 2 2,
      cycPartixCount 6 2 3, cycPartixCount 6 2 4, cycPartixCount 6 2 5) =
      (2, 3, 2, 3, 2, 3) := by
  decide

/-- Concrete row $m = 6, t = 3$: values $(4, 3, 3, 4, 3, 3)$, maximized at $3 \mid n$. -/
theorem diagram6_row3 :
    (cycPartixCount 6 3 0, cycPartixCount 6 3 1, cycPartixCount 6 3 2,
      cycPartixCount 6 3 3, cycPartixCount 6 3 4, cycPartixCount 6 3 5) =
      (4, 3, 3, 4, 3, 3) := by
  decide

/-- Concrete row $m = 6, t = 4$: values $(3, 2, 3, 2, 3, 2)$, maximized at even $n$. -/
theorem diagram6_row4 :
    (cycPartixCount 6 4 0, cycPartixCount 6 4 1, cycPartixCount 6 4 2,
      cycPartixCount 6 4 3, cycPartixCount 6 4 4, cycPartixCount 6 4 5) =
      (3, 2, 3, 2, 3, 2) := by
  decide

/-- Concrete values at $m = 6, t = 5$: $Q_{6, 5}(n) = 1$ for all $n \in \mathbb{Z}/6\mathbb{Z}$. -/
theorem diagram6_row5 (n : ZMod 6) : cycPartixCount 6 5 n = 1 := by
  have hall : ∀ k : ZMod 6, cycPartixCount 6 5 k = 1 := by decide
  exact hall n

/-! ### Non-vacuity and Theorem 2 sanity examples -/

example : ∀ k : ZMod 6, cycPartixCount 6 2 k ≤ cycPartixCount 6 2 1 :=
  (isMax_cycPartixCount_iff (m := 6) (t := 2) (by decide) 1).mpr
    (Or.inr (Or.inr ⟨by decide, rfl, by decide⟩))

example : ∀ k : ZMod 6, cycPartixCount 6 3 k ≤ cycPartixCount 6 3 0 :=
  (isMax_cycPartixCount_iff (m := 6) (t := 3) (by decide) 0).mpr (Or.inl (by decide))

example : ∀ k : ZMod 6, cycPartixCount 6 4 k ≤ cycPartixCount 6 4 2 := by
  refine (isMax_cycPartixCount_iff (m := 6) (t := 4) (by decide) 2).mpr
    (Or.inr (Or.inl ⟨by decide, ?_, by decide⟩))
  have h2 : emultiplicity 2 2 = 1 :=
    (Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩).emultiplicity_self
  have h4 : emultiplicity 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, emultiplicity_pow Nat.prime_two.prime, h2, mul_one,
      Nat.cast_ofNat]
  rw [show Nat.gcd 4 6 = 2 from rfl, h2, h4]
  decide

end Papers.arxiv_1906_00366
