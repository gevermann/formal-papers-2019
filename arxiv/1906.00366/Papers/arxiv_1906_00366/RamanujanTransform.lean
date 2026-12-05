module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven S Poon, "Partition function of the cyclic group", arXiv:1906.00366,
https://arxiv.org/abs/1906.00366. Original paper copyright (c) 2019 The author. Released under
the CC BY license (International 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Papers.arxiv_1906_00366.Defs

/-!
# Möbius Inversion Variation, Ramanujan-Sum Expansion, and the Alternating Function $A(m, t)$

This module formalizes the divisor-sum transformation tools and the alternating Möbius–binomial
quantity $A(m, t)$ used to analyze the cyclic group partition function $Q_{m, t}(n)$ and its
relationship with periodic bi-color necklaces.

Specifically, we establish:
1. The definition of $A(m, t)$ (`Papers.arxiv_1906_00366.altAFunction`) for $m \in \mathbb{N}$
   and $t \in \mathbb{Z}$ together with its boundary and diagonal evaluations at $m = 0$, $t < 0$,
   $t = 0$, $t > m$, and $t = m$.
2. A sign-parity multiplication identity for $(-1)^{t(d + 1)/d}$ across divisor factorizations and
   the signed, scaled Möbius inversion equivalence (`Papers.arxiv_1906_00366.mobiusInvVar_iff`
   over positive natural arguments and `Papers.arxiv_1906_00366.mobiusInvVar_int_iff` over
   integer second arguments).
3. The divisor-pair and nested divisor-sum expansions of Ramanujan-sum weighted sums
   $\sum_{d \mid m} c_d(n)\, X(m u / d, d v)$ over commutative rings and characteristic-zero
   fields (`Papers.arxiv_1906_00366.ramanujanSumExp_ring`,
   `Papers.arxiv_1906_00366.ramanujanSumExp`, and
   `Papers.arxiv_1906_00366.ramanujanSumExp_nested`).

## Main declarations

- **Alternating Möbius–binomial function $A(m, t)$**:
  `Papers.arxiv_1906_00366.altAFunction`, `Papers.arxiv_1906_00366.altAFunction_def`,
  `Papers.arxiv_1906_00366.altAFunction_of_pos`,
  `Papers.arxiv_1906_00366.altAFunction_zero_left`,
  `Papers.arxiv_1906_00366.altAFunction_of_neg`,
  `Papers.arxiv_1906_00366.altAFunction_zero_right`,
  `Papers.arxiv_1906_00366.altAFunction_eq_zero_of_lt`,
  `Papers.arxiv_1906_00366.altAFunction_self`.
- **Sign-parity identity and Möbius inversion variation**:
  `Papers.arxiv_1906_00366.neg_one_zpow_mul_div_mul`,
  `Papers.arxiv_1906_00366.mobiusInvVar_int_forward`,
  `Papers.arxiv_1906_00366.mobiusInvVar_int_backward`,
  `Papers.arxiv_1906_00366.mobiusInvVar_int_iff`,
  `Papers.arxiv_1906_00366.mobiusInvVar_forward`,
  `Papers.arxiv_1906_00366.mobiusInvVar_backward`,
  `Papers.arxiv_1906_00366.mobiusInvVar_iff`.
- **Ramanujan-sum divisor expansions**:
  `Papers.arxiv_1906_00366.ramanujanSumExp_ring_nested`,
  `Papers.arxiv_1906_00366.ramanujanSumExp_ring`,
  `Papers.arxiv_1906_00366.ramanujanSumExp`,
  `Papers.arxiv_1906_00366.ramanujanSumExp_nested`.

## Source correspondence

Corresponds to `stevenspoon2019partition.tex`
(`arXiv:1906.00366`):

- : Section 3.2 algebraic identities and basic evaluations of $A(m, t)$.
- : `Papers.arxiv_1906_00366.altAFunction`,
  `Papers.arxiv_1906_00366.altAFunction_def`,
  `Papers.arxiv_1906_00366.altAFunction_of_pos`,
  `Papers.arxiv_1906_00366.altAFunction_zero_left`,
  `Papers.arxiv_1906_00366.altAFunction_of_neg`,
  `Papers.arxiv_1906_00366.altAFunction_zero_right`,
  `Papers.arxiv_1906_00366.altAFunction_eq_zero_of_lt`,
  `Papers.arxiv_1906_00366.altAFunction_self`.
- : `Papers.arxiv_1906_00366.neg_one_zpow_mul_div_mul`,
  `Papers.arxiv_1906_00366.mobiusInvVar_forward`,
  `Papers.arxiv_1906_00366.mobiusInvVar_backward`,
  `Papers.arxiv_1906_00366.mobiusInvVar_iff`,
  `Papers.arxiv_1906_00366.mobiusInvVar_int_forward`,
  `Papers.arxiv_1906_00366.mobiusInvVar_int_backward`,
  `Papers.arxiv_1906_00366.mobiusInvVar_int_iff`.
- : `Papers.arxiv_1906_00366.ramanujanSumExp_ring`,
  `Papers.arxiv_1906_00366.ramanujanSumExp_ring_nested`,
  `Papers.arxiv_1906_00366.ramanujanSumExp`,
  `Papers.arxiv_1906_00366.ramanujanSumExp_nested`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1906_00366

open scoped ArithmeticFunction.Moebius

/-! ### Private divisor and integer-division helpers -/

private lemma sum_divisors_moebius {R : Type*} [Ring R] (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : R) = if n = 1 then 1 else 0 := by
  have hz : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using h
  rw [← Int.cast_sum, hz]
  split_ifs <;> simp

private lemma sum_divisors_moebius_div {R : Type*} [Ring R] (n : ℕ) :
    ∑ d ∈ n.divisors, (μ (n / d) : R) = if n = 1 then 1 else 0 := by
  rw [← Nat.sum_divisorsAntidiagonal (f := fun _ y ↦ (μ y : R)),
    Nat.sum_divisorsAntidiagonal' (f := fun _ y ↦ (μ y : R)), sum_divisors_moebius]

private lemma int_gcd_pos_of_pos_left {m : ℕ} (hm : 0 < m) (t : ℤ) :
    0 < Int.gcd m t := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hdvd : ((Int.gcd m t : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_left m t
  rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
  omega

private lemma dvd_left_of_mem_divisors_int_gcd {m d : ℕ} {t : ℤ}
    (hd : d ∈ (Int.gcd m t).divisors) : d ∣ m := by
  have hdg : d ∣ Int.gcd m t := Nat.dvd_of_mem_divisors hd
  have hgm : Int.gcd m t ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left m t)
  exact hdg.trans hgm

private lemma int_dvd_right_of_mem_divisors_int_gcd {m d : ℕ} {t : ℤ}
    (hd : d ∈ (Int.gcd m t).divisors) : (d : ℤ) ∣ t := by
  have hdg : (d : ℤ) ∣ (Int.gcd m t : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hd)
  exact hdg.trans (Int.gcd_dvd_right m t)

private lemma int_gcd_div_div {m d : ℕ} {t : ℤ}
    (hd : d ∈ (Int.gcd m t).divisors) :
    Int.gcd ((m / d : ℕ) : ℤ) (t / d) = Int.gcd m t / d := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdm : d ∣ m := dvd_left_of_mem_divisors_int_gcd hd
  have hdt : (d : ℤ) ∣ t := int_dvd_right_of_mem_divisors_int_gcd hd
  have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
  have ht_eq : t = (d : ℤ) * (t / d) := (Int.mul_ediv_cancel' hdt).symm
  have hgcd : Int.gcd m t = d * Int.gcd ((m / d : ℕ) : ℤ) (t / d) := by
    rw [Int.gcd_def, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
    conv_lhs => rw [hm_eq, ht_eq]
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
  rw [hgcd, Nat.mul_div_right _ hd_pos]

private lemma mul_succ_ediv_eq_add {d : ℕ} {t : ℤ} (hd : 1 ≤ d) (hdvd : (d : ℤ) ∣ t) :
    t * ((d : ℤ) + 1) / d = t + t / d := by
  obtain ⟨q, rfl⟩ := hdvd
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hmul : (d : ℤ) * q * ((d : ℤ) + 1) = (d : ℤ) * ((d : ℤ) * q + q) := by ring
  rw [hmul, Int.mul_ediv_cancel_left _ hd_ne, Int.mul_ediv_cancel_left _ hd_ne]

private lemma ediv_ediv_of_mul_dvd {d d' : ℕ} {t : ℤ} (hd : 1 ≤ d) (hd' : 1 ≤ d')
    (hdvd : (d * d' : ℤ) ∣ t) :
    (t / d) / d' = t / ((d * d' : ℕ) : ℤ) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hd'_ne : (d' : ℤ) ≠ 0 := by omega
  have hdd'_ne : ((d * d' : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hd_ne hd'_ne
  have h1 : (d : ℤ) * (d' : ℤ) * q = (d : ℤ) * ((d' : ℤ) * q) := by ring
  have h2 : (d : ℤ) * (d' : ℤ) * q = ((d * d' : ℕ) : ℤ) * q := by push_cast; ring
  rw [h1, Int.mul_ediv_cancel_left _ hd_ne, Int.mul_ediv_cancel_left _ hd'_ne,
    ← h1, h2, Int.mul_ediv_cancel_left _ hdd'_ne]

private lemma neg_one_zpow_mul_two {K : Type*} [Field K] (t : ℤ) :
    (-1 : K) ^ (t * (1 + 1)) = 1 := by
  rw [show (1 + 1 : ℤ) = 2 from rfl, mul_comm, zpow_mul]
  norm_num

private lemma sum_divisors_div_divisors {R : Type*} [AddCommMonoid R] {g : ℕ} (hg : 0 < g)
    (F : ℕ → ℕ → R) :
    (∑ d₁ ∈ g.divisors, ∑ d₂ ∈ (g / d₁).divisors, F d₁ d₂) =
      ∑ D ∈ g.divisors, ∑ d₁ ∈ D.divisors, F d₁ (D / d₁) := by
  rw [← Finset.sum_sigma (s := g.divisors) (t := fun d₁ ↦ (g / d₁).divisors)
      (f := fun p ↦ F p.1 p.2),
    ← Finset.sum_sigma (s := g.divisors) (t := fun D ↦ D.divisors)
      (f := fun q ↦ F q.2 (q.1 / q.2))]
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.1 * p.2, p.1⟩)
    (fun q ↦ ⟨q.2, q.1 / q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
    have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hg.ne' hp.1.1)
    have hmul_dvd : d₁ * d₂ ∣ g := by
      calc d₁ * d₂ ∣ d₁ * (g / d₁) := Nat.mul_dvd_mul_left d₁ hp.2.1
        _ = g := Nat.mul_div_cancel' hp.1.1
    have hmul_ne : d₁ * d₂ ≠ 0 := ne_zero_of_dvd_ne_zero hg.ne' hmul_dvd
    exact ⟨⟨hmul_dvd, hg.ne'⟩, ⟨dvd_mul_right d₁ d₂, hmul_ne⟩⟩
  · rintro ⟨D, d₁⟩ hq
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hq ⊢
    have hd₁_dvd_g : d₁ ∣ g := hq.2.1.trans hq.1.1
    have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hg.ne' hd₁_dvd_g)
    have hdiv_dvd : D / d₁ ∣ g / d₁ := by
      obtain ⟨k, hk⟩ := hq.1.1
      refine ⟨k, ?_⟩
      have hg_eq : g = d₁ * (D / d₁ * k) := by
        calc g = D * k := hk
          _ = d₁ * (D / d₁) * k := by rw [Nat.mul_div_cancel' hq.2.1]
          _ = d₁ * (D / d₁ * k) := Nat.mul_assoc _ _ _
      rw [hg_eq, Nat.mul_div_right _ hd₁_pos]
    have hg_div_ne : g / d₁ ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hg hd₁_dvd_g) hd₁_pos).ne'
    exact ⟨⟨hd₁_dvd_g, hg.ne'⟩, ⟨hdiv_dvd, hg_div_ne⟩⟩
  · rintro ⟨d₁, d₂⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hg.ne' hp.1.1)
    ext
    · rfl
    · simp only [Nat.mul_div_right d₂ hd₁_pos, heq_eq_eq]
  · rintro ⟨D, d₁⟩ hq
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
    ext
    · exact Nat.mul_div_cancel' hq.2.1
    · rfl
  · rintro ⟨d₁, d₂⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hg.ne' hp.1.1)
    rw [Nat.mul_div_right d₂ hd₁_pos]

/-! ### Alternating Möbius–binomial function $A(m, t)$ -/

/-- Alternating Möbius–binomial quantity
$$A(m, t) = \frac{1}{m} \sum_{d \mid \gcd(m, t)} (-1)^{t(d + 1)/d}\, \mu(d)\, \binom{m / d}{t / d}$$
for $m > 0$ and $t \in \mathbb{Z}$, returning `0` when $m = 0$. -/
def altAFunction (m : ℕ) (t : ℤ) : ℚ :=
  if m = 0 then 0
  else
    (1 / (m : ℚ)) *
      ∑ d ∈ (Int.gcd m t).divisors,
        ((-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d)) *
          (ArithmeticFunction.moebius d : ℚ) * (intChoose (m / d) (t / d) : ℚ)

/-- Definitional unfolding of `altAFunction`. -/
theorem altAFunction_def (m : ℕ) (t : ℤ) :
    altAFunction m t =
      if m = 0 then 0
      else
        (1 / (m : ℚ)) *
          ∑ d ∈ (Int.gcd m t).divisors,
            ((-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d)) *
              (ArithmeticFunction.moebius d : ℚ) * (intChoose (m / d) (t / d) : ℚ) :=
  rfl

/-- Divisor-sum formula for `altAFunction m t` when $m > 0$. -/
theorem altAFunction_of_pos {m : ℕ} (hm : 0 < m) (t : ℤ) :
    altAFunction m t =
      (1 / (m : ℚ)) *
        ∑ d ∈ (Int.gcd m t).divisors,
          ((-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d)) *
            (ArithmeticFunction.moebius d : ℚ) * (intChoose (m / d) (t / d) : ℚ) := by
  rw [altAFunction_def, ite_eq_right hm.ne']

@[simp, grind =]
theorem altAFunction_zero_left (t : ℤ) : altAFunction 0 t = 0 :=
  rfl

@[simp, grind =]
theorem altAFunction_of_neg {m : ℕ} {t : ℤ} (ht : t < 0) : altAFunction m t = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rfl
  · rw [altAFunction_of_pos (Nat.pos_of_ne_zero hm), Finset.sum_eq_zero, mul_zero]
    intro d hd
    have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr (Nat.pos_of_mem_divisors hd)
    obtain ⟨q, hq⟩ := int_dvd_right_of_mem_divisors_int_gcd hd
    have hq_neg : q < 0 := by nlinarith
    have hdiv_neg : t / (d : ℤ) < 0 := by
      rw [hq, Int.mul_ediv_cancel_left _ hd_pos.ne']
      exact hq_neg
    rw [intChoose_neg _ hdiv_neg, Nat.cast_zero, mul_zero]

/-- Evaluation $A(m, 0) = [m = 1]$ for $m > 0$. -/
theorem altAFunction_zero_right {m : ℕ} (hm : 0 < m) :
    altAFunction m 0 = if m = 1 then 1 else 0 := by
  rw [altAFunction_of_pos hm]
  have hgcd : Int.gcd m (0 : ℤ) = m := by simp
  rw [hgcd]
  have hsum :
      ∑ d ∈ m.divisors,
        ((-1 : ℚ) ^ ((0 : ℤ) * ((d : ℤ) + 1) / d)) *
          (ArithmeticFunction.moebius d : ℚ) * (intChoose (m / d) ((0 : ℤ) / d) : ℚ) =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℚ) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [zero_mul, Int.zero_ediv, zpow_zero, one_mul, intChoose_zero_right, Nat.cast_one,
      mul_one]
  rw [hsum, sum_divisors_moebius]
  rcases eq_or_ne m 1 with rfl | hm1
  · norm_num
  · simp only [hm1, ↓reduceIte, mul_zero]

/-- Vanishing $A(m, t) = 0$ whenever $0 < m$ and $m < t$. -/
theorem altAFunction_eq_zero_of_lt {m : ℕ} {t : ℤ} (hm : 0 < m) (ht : (m : ℤ) < t) :
    altAFunction m t = 0 := by
  rw [altAFunction_of_pos hm, Finset.sum_eq_zero, mul_zero]
  intro d hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_zpos : (0 : ℤ) < d := Int.natCast_pos.mpr hd_pos
  have hdm : d ∣ m := dvd_left_of_mem_divisors_int_gcd hd
  obtain ⟨q, hq⟩ := int_dvd_right_of_mem_divisors_int_gcd hd
  have hm_eq : (m : ℤ) = (d : ℤ) * ((m / d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdm).symm
  have hlt_q : ((m / d : ℕ) : ℤ) < q := by nlinarith
  have hdiv_lt : ((m / d : ℕ) : ℤ) < t / (d : ℤ) := by
    rwa [hq, Int.mul_ediv_cancel_left _ hd_zpos.ne']
  rw [intChoose_eq_zero_of_lt hdiv_lt, Nat.cast_zero, mul_zero]

private lemma neg_one_pow_eq_ite_two_dvd (n : ℕ) :
    (-1 : ℚ) ^ n = if 2 ∣ n then 1 else -1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdvd : 2 ∣ k + k := ⟨k, by ring⟩
    rw [ite_eq_left hdvd, ← two_mul, pow_mul]
    norm_num
  · have hndvd : ¬ (2 ∣ 2 * k + 1) := by omega
    rw [ite_eq_right hndvd, pow_add, pow_mul]
    norm_num

private lemma filter_divisors_two_dvd_div {k : ℕ} (hk : 0 < k) :
    (2 * k).divisors.filter (fun d ↦ 2 ∣ (2 * k) / d) = k.divisors := by
  have h2k_ne : 2 * k ≠ 0 := by omega
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, h2k_ne, hk.ne', ne_eq, not_false_eq_true,
    and_true]
  refine ⟨?_, ?_⟩
  · rintro ⟨hd_dvd, h2_dvd⟩
    obtain ⟨r, hr⟩ := h2_dvd
    refine ⟨r, ?_⟩
    have hmul : 2 * k = 2 * (d * r) := by
      calc 2 * k = d * ((2 * k) / d) := (Nat.mul_div_cancel' hd_dvd).symm
        _ = d * (2 * r) := by rw [hr]
        _ = 2 * (d * r) := by ring
    omega
  · rintro ⟨r, rfl⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hk.ne')
    refine ⟨⟨2 * r, by ring⟩, r, ?_⟩
    have hmul : 2 * (d * r) = d * (2 * r) := by ring
    rw [hmul, Nat.mul_div_right _ hd_pos]

/-- Diagonal evaluation $A(m, m) = [m \in \{1, 2\}]$ for $m > 0$. -/
theorem altAFunction_self {m : ℕ} (hm : 0 < m) :
    altAFunction m m = if m = 1 ∨ m = 2 then 1 else 0 := by
  rw [altAFunction_of_pos hm]
  have hgcd : Int.gcd m (m : ℤ) = m := by simp
  rw [hgcd]
  have hsum :
      ∑ d ∈ m.divisors,
        ((-1 : ℚ) ^ ((m : ℤ) * ((d : ℤ) + 1) / d)) *
          (ArithmeticFunction.moebius d : ℚ) * (intChoose (m / d) ((m : ℤ) / d) : ℚ) =
        (-1 : ℚ) ^ m * ∑ d ∈ m.divisors, (-1 : ℚ) ^ (m / d) * (μ d : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hm_div_cast : (m : ℤ) / (d : ℤ) = ((m / d : ℕ) : ℤ) := (Int.natCast_ediv m d).symm
    have hexp : (m : ℤ) * ((d : ℤ) + 1) / d = ((m + m / d : ℕ) : ℤ) := by
      rw [mul_succ_ediv_eq_add hd_pos (Int.natCast_dvd_natCast.mpr hdm), hm_div_cast]
      push_cast
      rfl
    rw [hm_div_cast, intChoose_self, Nat.cast_one, mul_one, hexp, zpow_natCast, pow_add]
    ring
  rw [hsum]
  have hsplit :
      ∑ d ∈ m.divisors, (-1 : ℚ) ^ (m / d) * (μ d : ℚ) =
        -(∑ d ∈ m.divisors, (μ d : ℚ)) +
          2 * ∑ d ∈ m.divisors.filter (fun d ↦ 2 ∣ m / d), (μ d : ℚ) := by
    have hterm : ∀ d ∈ m.divisors, (-1 : ℚ) ^ (m / d) * (μ d : ℚ) =
        -(μ d : ℚ) + 2 * (if 2 ∣ m / d then (μ d : ℚ) else 0) := by
      intro d _
      rw [neg_one_pow_eq_ite_two_dvd]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_filter]
  rw [hsplit, sum_divisors_moebius]
  by_cases h2 : 2 ∣ m
  · obtain ⟨k, rfl⟩ := h2
    have hk : 0 < k := by omega
    have hm1 : 2 * k ≠ 1 := by omega
    rw [ite_eq_right hm1, filter_divisors_two_dvd_div hk, sum_divisors_moebius, pow_mul]
    rcases eq_or_ne k 1 with rfl | hk1
    · norm_num
    · have hnot : ¬ (2 * k = 1 ∨ 2 * k = 2) := by omega
      simp only [hk1, hnot, ↓reduceIte, neg_zero, mul_zero, add_zero]
  · have hfilt : m.divisors.filter (fun d ↦ 2 ∣ m / d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hdvd2
      apply h2
      exact hdvd2.trans ⟨d, by rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]⟩
    rw [hfilt, Finset.sum_empty, mul_zero, add_zero]
    rcases eq_or_ne m 1 with rfl | hm1
    · norm_num
    · have hm2 : m ≠ 2 := by omega
      simp only [hm1, hm2, or_self, ↓reduceIte, neg_zero, mul_zero]

/-! ### Sign-parity lemma and Möbius inversion variation -/

/-- Sign-parity multiplication identity: whenever $d, d' \ge 1$ and $d d' \mid t$ in $\mathbb{Z}$,
$$(-1)^{t(d + 1)/d} \cdot (-1)^{(t / d)(d' + 1)/d'} = (-1)^{t(d d' + 1)/(d d')}.$$ -/
theorem neg_one_zpow_mul_div_mul {K : Type*} [Field K] {d d' : ℕ} {t : ℤ}
    (hd : 1 ≤ d) (hd' : 1 ≤ d') (hdvd : (d * d' : ℤ) ∣ t) :
    (-1 : K) ^ (t * ((d : ℤ) + 1) / d) * (-1 : K) ^ ((t / d) * ((d' : ℤ) + 1) / d') =
      (-1 : K) ^ (t * (((d * d' : ℕ) : ℤ) + 1) / (d * d')) := by
  have hd_dvd : (d : ℤ) ∣ t := (dvd_mul_right (d : ℤ) (d' : ℤ)).trans hdvd
  have hd'_dvd : (d' : ℤ) ∣ t / d := by
    obtain ⟨q, rfl⟩ := hdvd
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    refine ⟨q, ?_⟩
    have hmul : (d : ℤ) * (d' : ℤ) * q = (d : ℤ) * ((d' : ℤ) * q) := by ring
    rw [hmul, Int.mul_ediv_cancel_left _ hd_ne]
  have hdd'_dvd : ((d * d' : ℕ) : ℤ) ∣ t := by rwa [Nat.cast_mul]
  have hdd'_pos : 1 ≤ d * d' := Nat.mul_pos hd hd'
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  conv_rhs => rw [← Nat.cast_mul d d']
  rw [mul_succ_ediv_eq_add hd hd_dvd, mul_succ_ediv_eq_add hd' hd'_dvd,
    mul_succ_ediv_eq_add hdd'_pos hdd'_dvd, ediv_ediv_of_mul_dvd hd hd' hdvd,
    zpow_add₀ hne, zpow_add₀ hne, zpow_add₀ hne]
  have hsq : (-1 : K) ^ (t / (d : ℤ)) * (-1 : K) ^ (t / (d : ℤ)) = 1 := by
    rw [← mul_zpow]
    norm_num
  calc
    (-1 : K) ^ t * (-1 : K) ^ (t / (d : ℤ)) *
        ((-1 : K) ^ (t / (d : ℤ)) * (-1 : K) ^ (t / ((d * d' : ℕ) : ℤ)))
      = (-1 : K) ^ t * ((-1 : K) ^ (t / (d : ℤ)) * (-1 : K) ^ (t / (d : ℤ))) *
          (-1 : K) ^ (t / ((d * d' : ℕ) : ℤ)) := by ring
    _ = (-1 : K) ^ t * (-1 : K) ^ (t / ((d * d' : ℕ) : ℤ)) := by rw [hsq, mul_one]

/-- Forward direction of the signed, scaled Möbius inversion variation for integer second
argument $t \in \mathbb{Z}$ and positive $m \in \mathbb{N}$. -/
theorem mobiusInvVar_int_forward {K : Type*} [Field K] [CharZero K] {X Y : ℕ → ℤ → K}
    (hY : ∀ (m : ℕ) (t : ℤ), 0 < m →
      Y m t = ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : K) ^ (t * ((d : ℤ) + 1) / d) * ((m / d : ℕ) : K) * X (m / d) (t / d))
    {m : ℕ} (hm : 0 < m) (t : ℤ) :
    X m t = (m : K)⁻¹ * ∑ d ∈ (Int.gcd m t).divisors,
      (-1 : K) ^ (t * ((d : ℤ) + 1) / d) * (ArithmeticFunction.moebius d : K) *
        Y (m / d) (t / d) := by
  have hg_pos : 0 < Int.gcd m t := int_gcd_pos_of_pos_left hm t
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  symm
  rw [inv_mul_eq_iff_eq_mul₀ hm_ne]
  have hexpand :
      ∑ d₁ ∈ (Int.gcd m t).divisors,
        (-1 : K) ^ (t * ((d₁ : ℤ) + 1) / d₁) * (μ d₁ : K) * Y (m / d₁) (t / d₁) =
      ∑ d₁ ∈ (Int.gcd m t).divisors, ∑ d₂ ∈ (Int.gcd m t / d₁).divisors,
        (μ d₁ : K) * ((-1 : K) ^ (t * (((d₁ * d₂ : ℕ) : ℤ) + 1) / ((d₁ * d₂ : ℕ) : ℤ)) *
          ((m / (d₁ * d₂) : ℕ) : K) * X (m / (d₁ * d₂)) (t / (d₁ * d₂ : ℕ))) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
    have hd₁_dvd_m : d₁ ∣ m := dvd_left_of_mem_divisors_int_gcd hd₁
    have hm_div_pos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd hm hd₁_dvd_m) hd₁_pos
    rw [hY (m / d₁) (t / d₁) hm_div_pos, int_gcd_div_div hd₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hd₂_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
    have hd12_dvd_g : d₁ * d₂ ∣ Int.gcd m t := by
      calc d₁ * d₂ ∣ d₁ * (Int.gcd m t / d₁) :=
            Nat.mul_dvd_mul_left d₁ (Nat.dvd_of_mem_divisors hd₂)
        _ = Int.gcd m t := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
    have hd12_dvd_t : (d₁ * d₂ : ℤ) ∣ t := by
      rw [← Nat.cast_mul]
      exact (Int.natCast_dvd_natCast.mpr hd12_dvd_g).trans (Int.gcd_dvd_right m t)
    have hsign := neg_one_zpow_mul_div_mul (K := K) hd₁_pos hd₂_pos hd12_dvd_t
    rw [← Nat.cast_mul d₁ d₂] at hsign
    rw [Nat.div_div_eq_div_mul, ediv_ediv_of_mul_dvd hd₁_pos hd₂_pos hd12_dvd_t]
    calc
      (-1 : K) ^ (t * ((d₁ : ℤ) + 1) / d₁) * (μ d₁ : K) *
          ((-1 : K) ^ ((t / d₁) * ((d₂ : ℤ) + 1) / d₂) *
            ((m / (d₁ * d₂) : ℕ) : K) * X (m / (d₁ * d₂)) (t / (d₁ * d₂ : ℕ)))
        = (μ d₁ : K) * (((-1 : K) ^ (t * ((d₁ : ℤ) + 1) / d₁) *
            (-1 : K) ^ ((t / d₁) * ((d₂ : ℤ) + 1) / d₂)) *
            ((m / (d₁ * d₂) : ℕ) : K) * X (m / (d₁ * d₂)) (t / (d₁ * d₂ : ℕ))) := by ring
      _ = (μ d₁ : K) * ((-1 : K) ^ (t * (((d₁ * d₂ : ℕ) : ℤ) + 1) / ((d₁ * d₂ : ℕ) : ℤ)) *
            ((m / (d₁ * d₂) : ℕ) : K) * X (m / (d₁ * d₂)) (t / (d₁ * d₂ : ℕ))) := by rw [hsign]
  rw [hexpand, sum_divisors_div_divisors hg_pos]
  have hcollapse :
      ∑ D ∈ (Int.gcd m t).divisors, ∑ d₁ ∈ D.divisors,
        (μ d₁ : K) *
          ((-1 : K) ^ (t * (((d₁ * (D / d₁) : ℕ) : ℤ) + 1) / ((d₁ * (D / d₁) : ℕ) : ℤ)) *
            ((m / (d₁ * (D / d₁)) : ℕ) : K) *
              X (m / (d₁ * (D / d₁))) (t / (d₁ * (D / d₁) : ℕ))) =
      ∑ D ∈ (Int.gcd m t).divisors,
        (if D = 1 then 1 else 0) *
          ((-1 : K) ^ (t * ((D : ℤ) + 1) / D) * ((m / D : ℕ) : K) * X (m / D) (t / D)) := by
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hinner :
        ∑ d₁ ∈ D.divisors,
          (μ d₁ : K) *
            ((-1 : K) ^ (t * (((d₁ * (D / d₁) : ℕ) : ℤ) + 1) / ((d₁ * (D / d₁) : ℕ) : ℤ)) *
              ((m / (d₁ * (D / d₁)) : ℕ) : K) *
                X (m / (d₁ * (D / d₁))) (t / (d₁ * (D / d₁) : ℕ))) =
        ∑ d₁ ∈ D.divisors,
          (μ d₁ : K) * ((-1 : K) ^ (t * ((D : ℤ) + 1) / D) *
            ((m / D : ℕ) : K) * X (m / D) (t / D)) := by
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)]
    rw [hinner, ← Finset.sum_mul, sum_divisors_moebius]
  rw [hcollapse, Finset.sum_eq_single 1]
  · simp only [↓reduceIte, one_mul, Nat.div_one, Nat.cast_one, Int.ediv_one, neg_one_zpow_mul_two]
  · intro D _ hD1
    simp only [hD1, ↓reduceIte, zero_mul]
  · intro h1not
    exact absurd (Nat.mem_divisors.mpr ⟨one_dvd _, hg_pos.ne'⟩) h1not

/-- Converse direction of the signed, scaled Möbius inversion variation for integer second
argument $t \in \mathbb{Z}$ and positive $m \in \mathbb{N}$. -/
theorem mobiusInvVar_int_backward {K : Type*} [Field K] [CharZero K] {X Y : ℕ → ℤ → K}
    (hX : ∀ (m : ℕ) (t : ℤ), 0 < m →
      X m t = (m : K)⁻¹ * ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : K) ^ (t * ((d : ℤ) + 1) / d) * (ArithmeticFunction.moebius d : K) *
          Y (m / d) (t / d))
    {m : ℕ} (hm : 0 < m) (t : ℤ) :
    Y m t = ∑ d ∈ (Int.gcd m t).divisors,
      (-1 : K) ^ (t * ((d : ℤ) + 1) / d) * ((m / d : ℕ) : K) * X (m / d) (t / d) := by
  have hg_pos : 0 < Int.gcd m t := int_gcd_pos_of_pos_left hm t
  symm
  have hexpand :
      ∑ d₁ ∈ (Int.gcd m t).divisors,
        (-1 : K) ^ (t * ((d₁ : ℤ) + 1) / d₁) * ((m / d₁ : ℕ) : K) * X (m / d₁) (t / d₁) =
      ∑ d₁ ∈ (Int.gcd m t).divisors, ∑ d₂ ∈ (Int.gcd m t / d₁).divisors,
        (μ d₂ : K) * ((-1 : K) ^ (t * (((d₁ * d₂ : ℕ) : ℤ) + 1) / ((d₁ * d₂ : ℕ) : ℤ)) *
          Y (m / (d₁ * d₂)) (t / (d₁ * d₂ : ℕ))) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
    have hd₁_dvd_m : d₁ ∣ m := dvd_left_of_mem_divisors_int_gcd hd₁
    have hm_div_pos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd hm hd₁_dvd_m) hd₁_pos
    have hm_div_ne : ((m / d₁ : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_div_pos.ne'
    rw [hX (m / d₁) (t / d₁) hm_div_pos, int_gcd_div_div hd₁, mul_assoc,
      mul_inv_cancel_left₀ hm_div_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hd₂_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
    have hd12_dvd_g : d₁ * d₂ ∣ Int.gcd m t := by
      calc d₁ * d₂ ∣ d₁ * (Int.gcd m t / d₁) :=
            Nat.mul_dvd_mul_left d₁ (Nat.dvd_of_mem_divisors hd₂)
        _ = Int.gcd m t := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
    have hd12_dvd_t : (d₁ * d₂ : ℤ) ∣ t := by
      rw [← Nat.cast_mul]
      exact (Int.natCast_dvd_natCast.mpr hd12_dvd_g).trans (Int.gcd_dvd_right m t)
    have hsign := neg_one_zpow_mul_div_mul (K := K) hd₁_pos hd₂_pos hd12_dvd_t
    rw [← Nat.cast_mul d₁ d₂] at hsign
    rw [Nat.div_div_eq_div_mul, ediv_ediv_of_mul_dvd hd₁_pos hd₂_pos hd12_dvd_t]
    calc
      (-1 : K) ^ (t * ((d₁ : ℤ) + 1) / d₁) *
          ((-1 : K) ^ ((t / d₁) * ((d₂ : ℤ) + 1) / d₂) * (μ d₂ : K) *
            Y (m / (d₁ * d₂)) (t / (d₁ * d₂ : ℕ)))
        = (μ d₂ : K) * (((-1 : K) ^ (t * ((d₁ : ℤ) + 1) / d₁) *
            (-1 : K) ^ ((t / d₁) * ((d₂ : ℤ) + 1) / d₂)) *
            Y (m / (d₁ * d₂)) (t / (d₁ * d₂ : ℕ))) := by ring
      _ = (μ d₂ : K) * ((-1 : K) ^ (t * (((d₁ * d₂ : ℕ) : ℤ) + 1) / ((d₁ * d₂ : ℕ) : ℤ)) *
            Y (m / (d₁ * d₂)) (t / (d₁ * d₂ : ℕ))) := by rw [hsign]
  rw [hexpand, sum_divisors_div_divisors hg_pos]
  have hcollapse :
      ∑ D ∈ (Int.gcd m t).divisors, ∑ d₁ ∈ D.divisors,
        (μ (D / d₁) : K) *
          ((-1 : K) ^ (t * (((d₁ * (D / d₁) : ℕ) : ℤ) + 1) / ((d₁ * (D / d₁) : ℕ) : ℤ)) *
            Y (m / (d₁ * (D / d₁))) (t / (d₁ * (D / d₁) : ℕ))) =
      ∑ D ∈ (Int.gcd m t).divisors,
        (if D = 1 then 1 else 0) * ((-1 : K) ^ (t * ((D : ℤ) + 1) / D) * Y (m / D) (t / D)) := by
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hinner :
        ∑ d₁ ∈ D.divisors,
          (μ (D / d₁) : K) *
            ((-1 : K) ^ (t * (((d₁ * (D / d₁) : ℕ) : ℤ) + 1) / ((d₁ * (D / d₁) : ℕ) : ℤ)) *
              Y (m / (d₁ * (D / d₁))) (t / (d₁ * (D / d₁) : ℕ))) =
        ∑ d₁ ∈ D.divisors,
          (μ (D / d₁) : K) * ((-1 : K) ^ (t * ((D : ℤ) + 1) / D) * Y (m / D) (t / D)) := by
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)]
    rw [hinner, ← Finset.sum_mul, sum_divisors_moebius_div]
  rw [hcollapse, Finset.sum_eq_single 1]
  · simp only [↓reduceIte, one_mul, Nat.div_one, Nat.cast_one, Int.ediv_one, neg_one_zpow_mul_two]
  · intro D _ hD1
    simp only [hD1, ↓reduceIte, zero_mul]
  · intro h1not
    exact absurd (Nat.mem_divisors.mpr ⟨one_dvd _, hg_pos.ne'⟩) h1not

/-- Generalized integer-indexed signed, scaled Möbius inversion equivalence over any
characteristic-zero field $K$, for functions $X, Y : \mathbb{N} \to \mathbb{Z} \to K$ across all
$m > 0$ and $t \in \mathbb{Z}$. -/
theorem mobiusInvVar_int_iff {K : Type*} [Field K] [CharZero K] (X Y : ℕ → ℤ → K) :
    (∀ (m : ℕ) (t : ℤ), 0 < m →
      Y m t = ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : K) ^ (t * ((d : ℤ) + 1) / d) * ((m / d : ℕ) : K) * X (m / d) (t / d)) ↔
    (∀ (m : ℕ) (t : ℤ), 0 < m →
      X m t = (m : K)⁻¹ * ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : K) ^ (t * ((d : ℤ) + 1) / d) * (ArithmeticFunction.moebius d : K) *
          Y (m / d) (t / d)) :=
  ⟨fun hY m t hm ↦ mobiusInvVar_int_forward (m := m) hY hm t,
   fun hX m t hm ↦ mobiusInvVar_int_backward (m := m) hX hm t⟩

private lemma nat_cast_mul_succ_div (t d : ℕ) :
    (t : ℤ) * ((d : ℤ) + 1) / (d : ℤ) = ((t * (d + 1) / d : ℕ) : ℤ) := by
  rw [Int.natCast_ediv]
  push_cast
  rfl

private lemma ediv_nonpos_of_nonpos {m d : ℕ} {t : ℤ} (ht : t ≤ 0)
    (hd : d ∈ (Int.gcd m t).divisors) :
    t / (d : ℤ) ≤ 0 := by
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr (Nat.pos_of_mem_divisors hd)
  obtain ⟨q, rfl⟩ := int_dvd_right_of_mem_divisors_int_gcd hd
  have hq : q ≤ 0 := by nlinarith
  rwa [Int.mul_ediv_cancel_left _ hd_pos.ne']

/-- Forward direction of the signed, scaled Möbius inversion variation over positive natural
numbers $m, t > 0$: if
$$Y(m, t) = \sum_{d \mid \gcd(m, t)} (-1)^{t(d + 1)/d}\, \frac{m}{d}\, X\!\left(\frac{m}{d},
\frac{t}{d}\right)$$
holds for all $m, t > 0$, then
$$X(m, t) = \frac{1}{m} \sum_{d \mid \gcd(m, t)} (-1)^{t(d + 1)/d}\, \mu(d)\,
Y\!\left(\frac{m}{d}, \frac{t}{d}\right)$$
holds for all $m, t > 0$. -/
theorem mobiusInvVar_forward {K : Type*} [Field K] [CharZero K] {X Y : ℕ → ℕ → K}
    (hY : ∀ m t : ℕ, 0 < m → 0 < t →
      Y m t = ∑ d ∈ (Nat.gcd m t).divisors,
        (-1 : K) ^ (t * (d + 1) / d) * ((m / d : ℕ) : K) * X (m / d) (t / d))
    {m t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    X m t = (m : K)⁻¹ * ∑ d ∈ (Nat.gcd m t).divisors,
      (-1 : K) ^ (t * (d + 1) / d) * (ArithmeticFunction.moebius d : K) * Y (m / d) (t / d) := by
  let X' : ℕ → ℤ → K := fun a b ↦ if 0 < b then X a b.toNat else 0
  let Y' : ℕ → ℤ → K := fun a b ↦ if 0 < b then Y a b.toNat else 0
  have hY' : ∀ (a : ℕ) (b : ℤ), 0 < a →
      Y' a b = ∑ d ∈ (Int.gcd a b).divisors,
        (-1 : K) ^ (b * ((d : ℤ) + 1) / d) * ((a / d : ℕ) : K) * X' (a / d) (b / d) := by
    intro a b ha
    by_cases hb : 0 < b
    · obtain ⟨b₀, rfl⟩ : ∃ b₀ : ℕ, b = b₀ := ⟨b.toNat, by omega⟩
      have hb₀ : 0 < b₀ := by omega
      simp only [Y', hb, ↓reduceIte, Int.toNat_natCast, Int.gcd_natCast_natCast,
        hY a b₀ ha hb₀]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_dvd_b : d ∣ b₀ := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right a b₀)
      have hb_div_pos : (0 : ℤ) < ((b₀ / d : ℕ) : ℤ) :=
        Int.natCast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hb₀ hd_dvd_b) hd_pos)
      rw [nat_cast_mul_succ_div, zpow_natCast, ← Int.natCast_ediv]
      simp only [X', hb_div_pos, ↓reduceIte, Int.toNat_natCast]
    · have hb_le : b ≤ 0 := not_lt.mp hb
      simp only [Y', hb, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hdiv_np : ¬ (0 < b / (d : ℤ)) := not_lt.mpr (ediv_nonpos_of_nonpos hb_le hd)
      simp only [X', hdiv_np, ↓reduceIte, mul_zero]
  have hres := mobiusInvVar_int_forward (X := X') (Y := Y') hY' hm (t : ℤ)
  have ht_z : (0 : ℤ) < t := Int.natCast_pos.mpr ht
  simp only [X', ht_z, ↓reduceIte, Int.toNat_natCast, Int.gcd_natCast_natCast] at hres
  rw [hres]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_dvd_t : d ∣ t := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right m t)
  have ht_div_pos : (0 : ℤ) < ((t / d : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (Nat.div_pos (Nat.le_of_dvd ht hd_dvd_t) hd_pos)
  rw [nat_cast_mul_succ_div, zpow_natCast, ← Int.natCast_ediv]
  simp only [Y', ht_div_pos, ↓reduceIte, Int.toNat_natCast]

/-- Converse direction of the signed, scaled Möbius inversion variation over positive natural
numbers $m, t > 0$: if
$$X(m, t) = \frac{1}{m} \sum_{d \mid \gcd(m, t)} (-1)^{t(d + 1)/d}\, \mu(d)\,
Y\!\left(\frac{m}{d}, \frac{t}{d}\right)$$
holds for all $m, t > 0$, then
$$Y(m, t) = \sum_{d \mid \gcd(m, t)} (-1)^{t(d + 1)/d}\, \frac{m}{d}\, X\!\left(\frac{m}{d},
\frac{t}{d}\right)$$
holds for all $m, t > 0$. -/
theorem mobiusInvVar_backward {K : Type*} [Field K] [CharZero K] {X Y : ℕ → ℕ → K}
    (hX : ∀ m t : ℕ, 0 < m → 0 < t →
      X m t = (m : K)⁻¹ * ∑ d ∈ (Nat.gcd m t).divisors,
        (-1 : K) ^ (t * (d + 1) / d) * (ArithmeticFunction.moebius d : K) * Y (m / d) (t / d))
    {m t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    Y m t = ∑ d ∈ (Nat.gcd m t).divisors,
      (-1 : K) ^ (t * (d + 1) / d) * ((m / d : ℕ) : K) * X (m / d) (t / d) := by
  let X' : ℕ → ℤ → K := fun a b ↦ if 0 < b then X a b.toNat else 0
  let Y' : ℕ → ℤ → K := fun a b ↦ if 0 < b then Y a b.toNat else 0
  have hX' : ∀ (a : ℕ) (b : ℤ), 0 < a →
      X' a b = (a : K)⁻¹ * ∑ d ∈ (Int.gcd a b).divisors,
        (-1 : K) ^ (b * ((d : ℤ) + 1) / d) * (ArithmeticFunction.moebius d : K) *
          Y' (a / d) (b / d) := by
    intro a b ha
    by_cases hb : 0 < b
    · obtain ⟨b₀, rfl⟩ : ∃ b₀ : ℕ, b = b₀ := ⟨b.toNat, by omega⟩
      have hb₀ : 0 < b₀ := by omega
      simp only [X', hb, ↓reduceIte, Int.toNat_natCast, Int.gcd_natCast_natCast,
        hX a b₀ ha hb₀]
      congr 1
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_dvd_b : d ∣ b₀ := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right a b₀)
      have hb_div_pos : (0 : ℤ) < ((b₀ / d : ℕ) : ℤ) :=
        Int.natCast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hb₀ hd_dvd_b) hd_pos)
      rw [nat_cast_mul_succ_div, zpow_natCast, ← Int.natCast_ediv]
      simp only [Y', hb_div_pos, ↓reduceIte, Int.toNat_natCast]
    · have hb_le : b ≤ 0 := not_lt.mp hb
      simp only [X', hb, ↓reduceIte]
      symm
      rw [Finset.sum_eq_zero, mul_zero]
      intro d hd
      have hdiv_np : ¬ (0 < b / (d : ℤ)) := not_lt.mpr (ediv_nonpos_of_nonpos hb_le hd)
      simp only [Y', hdiv_np, ↓reduceIte, mul_zero]
  have hres := mobiusInvVar_int_backward (X := X') (Y := Y') hX' hm (t : ℤ)
  have ht_z : (0 : ℤ) < t := Int.natCast_pos.mpr ht
  simp only [Y', ht_z, ↓reduceIte, Int.toNat_natCast, Int.gcd_natCast_natCast] at hres
  rw [hres]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_dvd_t : d ∣ t := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right m t)
  have ht_div_pos : (0 : ℤ) < ((t / d : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (Nat.div_pos (Nat.le_of_dvd ht hd_dvd_t) hd_pos)
  rw [nat_cast_mul_succ_div, zpow_natCast, ← Int.natCast_ediv]
  simp only [X', ht_div_pos, ↓reduceIte, Int.toNat_natCast]

/-- Signed, scaled Möbius inversion equivalence over any characteristic-zero field $K$, relating
$Y(m, t) = \sum_{d \mid \gcd(m, t)} (-1)^{t(d + 1)/d} (m / d) X(m / d, t / d)$ and
$X(m, t) = m^{-1} \sum_{d \mid \gcd(m, t)} (-1)^{t(d + 1)/d} \mu(d) Y(m / d, t / d)$ for all
positive natural numbers $m, t > 0$. -/
theorem mobiusInvVar_iff {K : Type*} [Field K] [CharZero K] (X Y : ℕ → ℕ → K) :
    (∀ m t : ℕ, 0 < m → 0 < t →
      Y m t = ∑ d ∈ (Nat.gcd m t).divisors,
        (-1 : K) ^ (t * (d + 1) / d) * ((m / d : ℕ) : K) * X (m / d) (t / d)) ↔
    (∀ m t : ℕ, 0 < m → 0 < t →
      X m t = (m : K)⁻¹ * ∑ d ∈ (Nat.gcd m t).divisors,
        (-1 : K) ^ (t * (d + 1) / d) * (ArithmeticFunction.moebius d : K) * Y (m / d) (t / d)) :=
  ⟨fun hY m t hm ht ↦ mobiusInvVar_forward (m := m) (t := t) hY hm ht,
   fun hX m t hm ht ↦ mobiusInvVar_backward (m := m) (t := t) hX hm ht⟩

/-! ### Ramanujan-sum divisor expansions -/

private lemma filter_divisors_int_dvd_left (d : ℕ) (hd : d ≠ 0) (n : ℤ) :
    (Int.gcd n d).divisors = d.divisors.filter (fun d₁ : ℕ ↦ (d₁ : ℤ) ∣ n) := by
  have hgcd_ne : n.natAbs.gcd d ≠ 0 := Nat.gcd_ne_zero_right hd
  ext d₁
  simp only [Finset.mem_filter, Nat.mem_divisors, Int.gcd_def, Int.natAbs_natCast,
    Nat.dvd_gcd_iff, Int.ofNat_dvd_left, hd, hgcd_ne, ne_eq, not_false_eq_true, and_true]
  tauto

/-- Nested divisor-sum expansion of a Ramanujan-sum weighted sum over any commutative ring $R$:
for $m > 0$, $u, v \in \mathbb{N}$, and $n \in \mathbb{Z}$,
$$\sum_{d \mid m} c_d^{\mathbb{Z}}(n)\, X\!\left(\frac{m u}{d}, d v\right)
  = \sum_{d_1 \mid m} [d_1 \mid n]\, d_1 \sum_{d_2 \mid (m / d_1)} \mu(d_2)\,
    X\!\left(\frac{m u}{d_1 d_2}, d_1 d_2 v\right).$$ -/
theorem ramanujanSumExp_ring_nested {R : Type*} [CommRing R] (X : ℕ → ℕ → R)
    {m : ℕ} (hm : 0 < m) (u v : ℕ) (n : ℤ) :
    ∑ d ∈ m.divisors, (ZMod.intRamanujanSum d n : R) * X (m * u / d) (d * v) =
      ∑ d₁ ∈ m.divisors,
        if (d₁ : ℤ) ∣ n then
          (d₁ : R) * ∑ d₂ ∈ (m / d₁).divisors,
            (ArithmeticFunction.moebius d₂ : R) * X (m * u / (d₁ * d₂)) (d₁ * d₂ * v)
        else 0 := by
  have hlhs :
      ∑ d ∈ m.divisors, (ZMod.intRamanujanSum d n : R) * X (m * u / d) (d * v) =
      ∑ d ∈ m.divisors, ∑ d₁ ∈ d.divisors,
        if (d₁ : ℤ) ∣ n then
          (d₁ : R) * (μ (d / d₁) : R) * X (m * u / d) (d * v)
        else 0 := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_ne : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    rw [ZMod.intRamanujanSum_def, filter_divisors_int_dvd_left d hd_ne n, Int.cast_sum,
      Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    by_cases h : (d₁ : ℤ) ∣ n
    · simp only [h, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
    · simp only [h, ↓reduceIte, zero_mul]
  have hrhs :
      ∑ d₁ ∈ m.divisors,
        (if (d₁ : ℤ) ∣ n then
          (d₁ : R) * ∑ d₂ ∈ (m / d₁).divisors,
            (μ d₂ : R) * X (m * u / (d₁ * d₂)) (d₁ * d₂ * v)
        else 0) =
      ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ (m / d₁).divisors,
        if (d₁ : ℤ) ∣ n then
          (d₁ : R) * (μ d₂ : R) * X (m * u / (d₁ * d₂)) (d₁ * d₂ * v)
        else 0 := by
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    by_cases h : (d₁ : ℤ) ∣ n
    · simp only [h, ↓reduceIte, Finset.mul_sum, mul_assoc]
    · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  rw [hlhs, hrhs, sum_divisors_div_divisors hm]
  refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)]

/-- Divisor-pair expansion of a Ramanujan-sum weighted sum over any commutative ring $R$:
for $m > 0$, $u, v \in \mathbb{N}$, and $n \in \mathbb{Z}$,
$$\sum_{d \mid m} c_d^{\mathbb{Z}}(n)\, X\!\left(\frac{m u}{d}, d v\right)
  = \sum_{d_1 d_2 \mid m} [d_1 \mid n]\, d_1\, \mu(d_2)\,
    X\!\left(\frac{m u}{d_1 d_2}, d_1 d_2 v\right).$$ -/
theorem ramanujanSumExp_ring {R : Type*} [CommRing R] (X : ℕ → ℕ → R)
    {m : ℕ} (hm : 0 < m) (u v : ℕ) (n : ℤ) :
    ∑ d ∈ m.divisors, (ZMod.intRamanujanSum d n : R) * X (m * u / d) (d * v) =
      ∑ p ∈ (m.divisors ×ˢ m.divisors).filter (fun p ↦ p.1 * p.2 ∣ m),
        if (p.1 : ℤ) ∣ n then
          (p.1 : R) * (ArithmeticFunction.moebius p.2 : R) *
            X (m * u / (p.1 * p.2)) (p.1 * p.2 * v)
        else 0 := by
  rw [ramanujanSumExp_ring_nested X hm u v n]
  have hpush :
      ∑ d₁ ∈ m.divisors,
        (if (d₁ : ℤ) ∣ n then
          (d₁ : R) * ∑ d₂ ∈ (m / d₁).divisors,
            (μ d₂ : R) * X (m * u / (d₁ * d₂)) (d₁ * d₂ * v)
        else 0) =
      ∑ q ∈ m.divisors.sigma (fun d₁ ↦ (m / d₁).divisors),
        if (q.1 : ℤ) ∣ n then
          (q.1 : R) * (μ q.2 : R) * X (m * u / (q.1 * q.2)) (q.1 * q.2 * v)
        else 0 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    by_cases h : (d₁ : ℤ) ∣ n
    · simp only [h, ↓reduceIte, Finset.mul_sum, mul_assoc]
    · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  rw [hpush]
  refine Finset.sum_nbij'
    (fun q ↦ (q.1, q.2))
    (fun p ↦ ⟨p.1, p.2⟩)
    ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨d₁, d₂⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hq ⊢
    have hmul_dvd : d₁ * d₂ ∣ m := by
      calc d₁ * d₂ ∣ d₁ * (m / d₁) := Nat.mul_dvd_mul_left d₁ hq.2.1
        _ = m := Nat.mul_div_cancel' hq.1.1
    exact ⟨⟨hq.1, ⟨(dvd_mul_left d₂ d₁).trans hmul_dvd, hm.ne'⟩⟩, hmul_dvd⟩
  · rintro ⟨d₁, d₂⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp ⊢
    have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm.ne' hp.1.1.1)
    have hdiv_dvd : d₂ ∣ m / d₁ := by
      obtain ⟨k, hk⟩ := hp.2
      refine ⟨k, ?_⟩
      have hm_eq : m = d₁ * (d₂ * k) := by rw [hk, Nat.mul_assoc]
      rw [hm_eq, Nat.mul_div_right _ hd₁_pos]
    have hm_div_ne : m / d₁ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hp.1.1.1) hd₁_pos).ne'
    exact ⟨hp.1.1, hdiv_dvd, hm_div_ne⟩

/-- Normalized Ramanujan-sum divisor-pair expansion over any characteristic-zero field $K$:
for positive integers $m, u, v > 0$ and $n \in \mathbb{Z}$,
$$\frac{1}{m u v} \sum_{d \mid m} c_d^{\mathbb{Z}}(n)\, X\!\left(\frac{m u}{d}, d v\right)
  = \sum_{d_1 d_2 \mid m} [d_1 \mid n]\, \frac{d_1}{m u v}\, \mu(d_2)\,
    X\!\left(\frac{m u}{d_1 d_2}, d_1 d_2 v\right).$$ -/
theorem ramanujanSumExp {K : Type*} [Field K] [CharZero K] (X : ℕ → ℕ → K)
    {m u v : ℕ} (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) (n : ℤ) :
    ((m * u * v : ℕ) : K)⁻¹ *
        ∑ d ∈ m.divisors, (ZMod.intRamanujanSum d n : K) * X (m * u / d) (d * v) =
      ∑ p ∈ (m.divisors ×ˢ m.divisors).filter (fun p ↦ p.1 * p.2 ∣ m),
        if (p.1 : ℤ) ∣ n then
          ((p.1 : K) / ((m * u * v : ℕ) : K)) * (ArithmeticFunction.moebius p.2 : K) *
            X (m * u / (p.1 * p.2)) (p.1 * p.2 * v)
        else 0 := by
  have hmuv_ne : ((m * u * v : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos hm hu) hv).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hmuv_ne, ramanujanSumExp_ring X hm u v n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : (p.1 : ℤ) ∣ n
  · simp only [h, ↓reduceIte]
    rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hmuv_ne]
  · simp only [h, ↓reduceIte, mul_zero]

/-- Normalized nested divisor-sum expansion of a Ramanujan-sum weighted sum over any
characteristic-zero field $K$ for positive integers $m, u, v > 0$ and $n \in \mathbb{Z}$. -/
theorem ramanujanSumExp_nested {K : Type*} [Field K] [CharZero K] (X : ℕ → ℕ → K)
    {m u v : ℕ} (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) (n : ℤ) :
    ((m * u * v : ℕ) : K)⁻¹ *
        ∑ d ∈ m.divisors, (ZMod.intRamanujanSum d n : K) * X (m * u / d) (d * v) =
      ∑ d₁ ∈ m.divisors,
        if (d₁ : ℤ) ∣ n then
          ((d₁ : K) / ((m * u * v : ℕ) : K)) * ∑ d₂ ∈ (m / d₁).divisors,
            (ArithmeticFunction.moebius d₂ : K) * X (m * u / (d₁ * d₂)) (d₁ * d₂ * v)
        else 0 := by
  have hmuv_ne : ((m * u * v : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos hm hu) hv).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hmuv_ne, ramanujanSumExp_ring_nested X hm u v n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  by_cases h : (d₁ : ℤ) ∣ n
  · simp only [h, ↓reduceIte]
    rw [← mul_assoc, mul_div_cancel₀ _ hmuv_ne]
  · simp only [h, ↓reduceIte, mul_zero]

/-! ### Non-vacuity sanity checks -/

private lemma altAFunction_prime_gcd_eval {m p : ℕ} {t : ℤ} (hm : 0 < m) (hp : p.Prime)
    (hgcd : Int.gcd m t = p) :
    altAFunction m t =
      (1 / (m : ℚ)) * ((intChoose m t : ℚ) -
        (-1 : ℚ) ^ (t * ((p : ℤ) + 1) / p) * (intChoose (m / p) (t / p) : ℚ)) := by
  rw [altAFunction_of_pos hm, hgcd, hp.divisors, Finset.sum_pair hp.one_lt.ne,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
  simp only [Nat.cast_one, Int.cast_one, Int.cast_neg, Nat.div_one, Int.ediv_one,
    neg_one_zpow_mul_two, one_mul]
  ring

example : altAFunction 6 2 = 3 := by
  rw [altAFunction_prime_gcd_eval (by decide : 0 < 6) Nat.prime_two (by decide)]
  have hc1 : intChoose 6 2 = 15 := by decide
  have hc2 : intChoose (6 / 2) ((2 : ℤ) / (2 : ℕ)) = 3 := by decide
  rw [hc1, hc2]
  norm_num

example : altAFunction 6 4 = 2 := by
  rw [altAFunction_prime_gcd_eval (by decide : 0 < 6) Nat.prime_two (by decide)]
  have hc1 : intChoose 6 4 = 15 := by decide
  have hc2 : intChoose (6 / 2) ((4 : ℤ) / (2 : ℕ)) = 3 := by decide
  rw [hc1, hc2]
  norm_num

example : altAFunction 6 3 = 3 := by
  rw [altAFunction_prime_gcd_eval (by decide : 0 < 6) Nat.prime_three (by decide)]
  have hc1 : intChoose 6 3 = 20 := by decide
  have hc2 : intChoose (6 / 3) ((3 : ℤ) / (3 : ℕ)) = 2 := by decide
  rw [hc1, hc2]
  norm_num

example : altAFunction 6 6 = 0 := by
  simpa using altAFunction_self (by decide : 0 < 6)

example : altAFunction 2 2 = 1 := by
  simpa using altAFunction_self (by decide : 0 < 2)

example :
    ∑ d ∈ (6 : ℕ).divisors, (ZMod.intRamanujanSum d 2 : ℤ) * ((6 / d + d : ℕ) : ℤ) =
      ∑ p ∈ ((6 : ℕ).divisors ×ˢ (6 : ℕ).divisors).filter (fun p ↦ p.1 * p.2 ∣ 6),
        if (p.1 : ℤ) ∣ 2 then
          (p.1 : ℤ) * μ p.2 * ((6 / (p.1 * p.2) + p.1 * p.2 : ℕ) : ℤ)
        else 0 := by
  simpa using ramanujanSumExp_ring (fun a b ↦ ((a + b : ℕ) : ℤ)) (by decide : 0 < 6) 1 1 2

example (m : ℕ) (hm : 0 < m) (t : ℤ) :
    (intChoose m t : ℚ) =
      ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * ((m / d : ℕ) : ℚ) *
          altAFunction (m / d) (t / d) := by
  refine mobiusInvVar_int_backward (X := altAFunction) (Y := fun a b ↦ (intChoose a b : ℚ))
    (fun a b ha ↦ ?_) hm t
  rw [altAFunction_of_pos ha b, one_div]

end Papers.arxiv_1906_00366
