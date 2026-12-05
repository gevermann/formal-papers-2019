module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven S Poon, "Partition function of the cyclic group", arXiv:1906.00366,
https://arxiv.org/abs/1906.00366. Original paper copyright (c) 2019 The author. Released under
the CC BY license (International 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Words.NecklacePeriod
public import Papers.arxiv_1906_00366.RamanujanTransform

/-!
# Periodic Binary Necklace Counts and Ramanujan-Sum Formula

This module formalizes the enumeration of fixed-weight binary necklaces restricted by rotational
frequency, connecting the cutting-and-stitching decomposition of periodic necklaces to Ramanujan's
sum.

Specifically, we establish:
1. **Frequency-restricted binary necklace sets and counts**:
   `Papers.arxiv_1906_00366.necklaceFreqSet` for the set $\mathcal{N}_{m, t, U}$ of $m$-bead
   binary necklaces of Hamming weight $t$ whose rotational frequency lies in $U$,
   `Papers.arxiv_1906_00366.necklaceFreqCount` for its finite-set cardinality, and
   `Papers.arxiv_1906_00366.necklaceDivCount` for the divisor-filtered count
   $|\mathcal{N}_{m, t, \langle n \rangle}|$ across all $n \in \mathbb{Z}$, together with
   disjoint-union decomposition and specializations at $n = 1$ (aperiodic necklaces) and $n = 0$
   (all fixed-weight necklaces).
2. **Aperiodic cutting decomposition**:
   `Papers.arxiv_1906_00366.necklaceDivCount_eq_sum_aperiodic_nat` and
   `Papers.arxiv_1906_00366.necklaceDivCount_eq_sum_aperiodic` expressing
   $|\mathcal{N}_{m, t, \langle n \rangle}|$ as $\sum_{d \mid \gcd(m, t, n)}
   |\mathcal{N}_{m/d, t/d, \langle 1 \rangle}|$.
3. **Ramanujan-sum representation**:
   `Papers.arxiv_1906_00366.necklaceDivCount_eq_ramanujanSum` and
   `Papers.arxiv_1906_00366.necklaceDivCount_eq_ramanujanSum_sum_divisors` proving
   $$|\mathcal{N}_{m, t, \langle n \rangle}|
     = \frac{1}{m} \sum_{d \mid \gcd(m, t)} \binom{m / d}{t / d} c_d(n)$$
   by combining the Ramanujan-sum divisor expansion with the Moreau–Meštrović formula for
   aperiodic fixed-weight necklaces.
4. **Total binary necklace weight decomposition and concrete benchmarks**:
   `Papers.arxiv_1906_00366.card_necklace_bool_eq_sum_necklaceDivCount_zero` and explicit
   evaluations at $m = 4$ and $m = 8$ (confirming $|\mathrm{Necklace}\;\mathrm{Bool}\;8| = 36$).

## Main declarations

- **Frequency-restricted necklace sets and counts**:
  `Papers.arxiv_1906_00366.necklaceFreqSet`,
  `Papers.arxiv_1906_00366.necklaceFreqSet_def`,
  `Papers.arxiv_1906_00366.mem_necklaceFreqSet_iff`,
  `Papers.arxiv_1906_00366.necklaceFreqCount`,
  `Papers.arxiv_1906_00366.necklaceFreqCount_def`,
  `Papers.arxiv_1906_00366.necklaceFreqCount_empty`,
  `Papers.arxiv_1906_00366.necklaceFreqCount_singleton`,
  `Papers.arxiv_1906_00366.necklaceFreqCount_eq_sum`,
  `Papers.arxiv_1906_00366.necklaceFreqCount_union_of_disjoint`,
  `Papers.arxiv_1906_00366.necklaceDivCount`,
  `Papers.arxiv_1906_00366.necklaceDivCount_def`,
  `Papers.arxiv_1906_00366.necklaceDivCount_natCast`,
  `Papers.arxiv_1906_00366.necklaceDivCount_natCast_eq_necklaceFreqCount_divisors`,
  `Papers.arxiv_1906_00366.necklaceDivCount_one`,
  `Papers.arxiv_1906_00366.necklaceDivCount_zero`,
  `Papers.arxiv_1906_00366.necklaceDivCount_neg`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_natCast_natAbs`.
- **Aperiodic cutting decomposition**:
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_sum_aperiodic_nat`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_sum_aperiodic`,
  `Papers.arxiv_1906_00366.necklaceDivCount_natCast_eq_sum_aperiodic`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_sum_aperiodic_attach`.
- **Ramanujan-sum formula**:
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_ramanujanSum`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_ramanujanSum_sum_divisors`.
- **Weight decomposition and concrete witnesses**:
  `Papers.arxiv_1906_00366.card_necklace_bool_eq_sum_necklaceDivCount_zero`,
  `Papers.arxiv_1906_00366.card_necklace_bool_four`,
  `Papers.arxiv_1906_00366.necklaceDivCount_four_two_one`,
  `Papers.arxiv_1906_00366.necklaceDivCount_four_two_two`,
  `Papers.arxiv_1906_00366.card_necklace_bool_eight`,
  `Papers.arxiv_1906_00366.sum_necklaceDivCount_eight_zero`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eight_four_one`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eight_four_two`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eight_four_zero`.

## Source correspondence

Corresponds to `stevenspoon2019partition.tex`
(`arXiv:1906.00366`):

- : Section 4.1 periodic binary necklace enumeration.
- : `Papers.arxiv_1906_00366.necklaceFreqSet`,
  `Papers.arxiv_1906_00366.necklaceFreqCount`, `Papers.arxiv_1906_00366.necklaceDivCount`,
  and their basic identities.
- :
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_sum_aperiodic_nat`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_sum_aperiodic`,
  `Papers.arxiv_1906_00366.necklaceDivCount_natCast_eq_sum_aperiodic`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_sum_aperiodic_attach`.
- :
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_ramanujanSum`,
  `Papers.arxiv_1906_00366.necklaceDivCount_eq_ramanujanSum_sum_divisors`.
- : Section 4.3 total binary necklace decomposition by weight
  (`Papers.arxiv_1906_00366.card_necklace_bool_eq_sum_necklaceDivCount_zero`) and the $m = 8$
  necklace count benchmark (`Papers.arxiv_1906_00366.card_necklace_bool_eight`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1906_00366

open scoped ArithmeticFunction.Moebius

/-! ### Private divisibility and greatest-common-divisor helpers -/

private lemma int_gcd_gcd_eq_nat_gcd (m t : ℕ) (n : ℤ) :
    Int.gcd (Int.gcd m t) n = Nat.gcd (Nat.gcd m t) n.natAbs := by
  rw [Int.gcd_natCast_natCast, Int.gcd_def, Int.natAbs_natCast]

private lemma gcd_div_div {m t d : ℕ} [NeZero m] (hd : d ∣ Nat.gcd m t) :
    Nat.gcd (m / d) (t / d) = Nat.gcd m t / d := by
  have hdm : d ∣ m := hd.trans (Nat.gcd_dvd_left m t)
  have hdt : d ∣ t := hd.trans (Nat.gcd_dvd_right m t)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (NeZero.pos m)
  have hgcd : Nat.gcd m t = d * Nat.gcd (m / d) (t / d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hdm, ← Nat.mul_div_cancel' hdt]
    exact Nat.gcd_mul_left d (m / d) (t / d)
  rw [hgcd, Nat.mul_div_right _ hd_pos]

/-! ### Frequency-restricted binary necklace sets and counts -/

/-- The set $\mathcal{N}_{m, t, U}$ of $m$-bead binary necklaces ($m \ne 0$) with Hamming weight
$t$ whose rotational frequency lies in $U \subseteq \mathbb{N}$. -/
def necklaceFreqSet (m t : ℕ) [NeZero m] (U : Set ℕ) : Set (Necklace Bool m) :=
  {x : Necklace Bool m | x.weight = t ∧ x.freq ∈ U}

/-- Definitional unfolding of `necklaceFreqSet`. -/
theorem necklaceFreqSet_def (m t : ℕ) [NeZero m] (U : Set ℕ) :
    necklaceFreqSet m t U = {x : Necklace Bool m | x.weight = t ∧ x.freq ∈ U} :=
  rfl

/-- Membership characterization for `necklaceFreqSet`. -/
@[simp, grind =]
theorem mem_necklaceFreqSet_iff {m t : ℕ} [NeZero m] {U : Set ℕ} {x : Necklace Bool m} :
    x ∈ necklaceFreqSet m t U ↔ x.weight = t ∧ x.freq ∈ U :=
  Iff.rfl

/-- The number $|\mathcal{N}_{m, t, U}|$ of $m$-bead binary necklaces ($m \ne 0$) with Hamming
weight $t$ and rotational frequency in a finite set $U$. -/
noncomputable def necklaceFreqCount (m t : ℕ) [NeZero m] (U : Finset ℕ) : ℕ :=
  Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.freq ∈ U}

/-- Definitional unfolding of `necklaceFreqCount`. -/
theorem necklaceFreqCount_def (m t : ℕ) [NeZero m] (U : Finset ℕ) :
    necklaceFreqCount m t U =
      Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.freq ∈ U} :=
  rfl

/-- There are no necklaces with frequency in the empty set. -/
@[simp]
theorem necklaceFreqCount_empty (m t : ℕ) [NeZero m] :
    necklaceFreqCount m t ∅ = 0 := by
  simp [necklaceFreqCount_def]

/-- Singleton frequency count $|\mathcal{N}_{m, t, \{u\}}|$. -/
theorem necklaceFreqCount_singleton (m t u : ℕ) [NeZero m] :
    necklaceFreqCount m t {u} =
      Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.freq = u} := by
  simp only [necklaceFreqCount_def, Finset.mem_singleton]

/-- Decomposition of $|\mathcal{N}_{m, t, U}|$ into the sum of single-frequency counts
$\sum_{u \in U} |\mathcal{N}_{m, t, \{u\}}|$. -/
theorem necklaceFreqCount_eq_sum (m t : ℕ) [NeZero m] (U : Finset ℕ) :
    necklaceFreqCount m t U = ∑ u ∈ U, necklaceFreqCount m t {u} := by
  let e : {x : Necklace Bool m // x.weight = t ∧ x.freq ∈ U} ≃
      Σ u : U, {x : Necklace Bool m // x.weight = t ∧ x.freq = u.1} :=
    { toFun := fun x ↦ ⟨⟨x.1.freq, x.2.2⟩, ⟨x.1, x.2.1, rfl⟩⟩
      invFun := fun ⟨u, x⟩ ↦ ⟨x.1, ⟨x.2.1, by rw [x.2.2]; exact u.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨u, hu⟩, ⟨x, hwt, hfreq⟩⟩ ↦ by
        dsimp only at hfreq
        subst u
        rfl }
  rw [necklaceFreqCount_def, Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach,
    Finset.sum_attach (s := U) (f := fun u ↦
      Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.freq = u})]
  simp_rw [← necklaceFreqCount_singleton]

/-- Additivity of `necklaceFreqCount` over disjoint finite sets of frequencies. -/
theorem necklaceFreqCount_union_of_disjoint (m t : ℕ) [NeZero m] {U₁ U₂ : Finset ℕ}
    (hdisj : Disjoint U₁ U₂) :
    necklaceFreqCount m t (U₁ ∪ U₂) = necklaceFreqCount m t U₁ + necklaceFreqCount m t U₂ := by
  rw [necklaceFreqCount_eq_sum, Finset.sum_union hdisj,
    ← necklaceFreqCount_eq_sum, ← necklaceFreqCount_eq_sum]

/-- The divisor-restricted binary necklace count $|\mathcal{N}_{m, t, \langle n \rangle}|$ for
$m \ne 0$, $t \in \mathbb{N}$, and $n \in \mathbb{Z}$, counting $m$-bead binary necklaces of
Hamming weight $t$ whose rotational frequency divides $n$ in $\mathbb{Z}$. -/
noncomputable def necklaceDivCount (m t : ℕ) [NeZero m] (n : ℤ) : ℕ :=
  Fintype.card {x : Necklace Bool m // x.weight = t ∧ (x.freq : ℤ) ∣ n}

/-- Definitional unfolding of `necklaceDivCount`. -/
theorem necklaceDivCount_def (m t : ℕ) [NeZero m] (n : ℤ) :
    necklaceDivCount m t n =
      Fintype.card {x : Necklace Bool m // x.weight = t ∧ (x.freq : ℤ) ∣ n} :=
  rfl

/-- Evaluation of `necklaceDivCount` on a natural number argument `n : ℕ`. -/
theorem necklaceDivCount_natCast (m t n : ℕ) [NeZero m] :
    necklaceDivCount m t (n : ℤ) =
      Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.freq ∣ n} := by
  rw [necklaceDivCount_def]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  simp only [Int.natCast_dvd_natCast]

/-- For a positive natural number `n > 0`, `necklaceDivCount m t n` coincides with
`necklaceFreqCount m t n.divisors`. -/
theorem necklaceDivCount_natCast_eq_necklaceFreqCount_divisors (m t : ℕ) [NeZero m]
    {n : ℕ} (hn : 0 < n) :
    necklaceDivCount m t (n : ℤ) = necklaceFreqCount m t n.divisors := by
  rw [necklaceDivCount_natCast, necklaceFreqCount_def]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  simp only [Nat.mem_divisors, hn.ne', ne_eq, not_false_eq_true, and_true]

/-- At $n = 1$, `necklaceDivCount m t 1` counts aperiodic $m$-bead binary necklaces of Hamming
weight $t$. -/
theorem necklaceDivCount_one (m t : ℕ) [NeZero m] :
    necklaceDivCount m t 1 =
      Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.IsAperiodic} := by
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
  rw [h1, necklaceDivCount_natCast]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  simp only [Nat.dvd_one, Necklace.isAperiodic_iff]

/-- At $n = 0$, `necklaceDivCount m t 0` counts all $m$-bead binary necklaces of Hamming weight
$t$. -/
theorem necklaceDivCount_zero (m t : ℕ) [NeZero m] :
    necklaceDivCount m t 0 = Fintype.card {x : Necklace Bool m // x.weight = t} := by
  rw [necklaceDivCount_def]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  simp only [dvd_zero, and_true]

/-- Negating the divisor parameter leaves `necklaceDivCount` unchanged. -/
@[simp]
theorem necklaceDivCount_neg (m t : ℕ) [NeZero m] (n : ℤ) :
    necklaceDivCount m t (-n) = necklaceDivCount m t n := by
  rw [necklaceDivCount_def, necklaceDivCount_def]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  simp only [dvd_neg]

/-- Reduction of `necklaceDivCount m t n` for an arbitrary integer `n : ℤ` to `n.natAbs : ℕ`. -/
theorem necklaceDivCount_eq_natCast_natAbs (m t : ℕ) [NeZero m] (n : ℤ) :
    necklaceDivCount m t n = necklaceDivCount m t (n.natAbs : ℤ) := by
  rw [necklaceDivCount_def, necklaceDivCount_natCast]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  simp only [Int.ofNat_dvd_left]

/-! ### Aperiodic cutting decomposition -/

/-- Cutting decomposition of $|\mathcal{N}_{m, t, \langle n \rangle}|$ over $\mathbb{N}$:
for any $m, t \in \mathbb{N}$ ($m \ne 0$) and $n \in \mathbb{Z}$,
$$|\mathcal{N}_{m, t, \langle n \rangle}|
  = \sum_{d \mid \gcd(m, t, n)} |\mathcal{N}_{m/d, t/d, \langle 1 \rangle}|.$$ -/
theorem necklaceDivCount_eq_sum_aperiodic_nat {m t : ℕ} [NeZero m] (n : ℤ) :
    necklaceDivCount m t n =
      ∑ d ∈ (Int.gcd (Int.gcd m t) n).divisors,
        if h : 0 < m / d then
          @necklaceDivCount (m / d) (t / d) ⟨h.ne'⟩ 1
        else 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    set g := Nat.gcd m t
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t (NeZero.pos m)
    have hcard_eq :
        Fintype.card {x : Necklace Bool m // x.weight = t} =
          Fintype.card {x : Necklace Bool m // x.weight = t ∧ x.freq ∣ g} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
      refine ⟨fun hwt ↦ ⟨hwt, Nat.dvd_gcd x.freq_dvd ?_⟩, fun h ↦ h.1⟩
      have hdvd := Necklace.dvd_weight_of_dvd_freq x.freq_dvd dvd_rfl
      rwa [hwt] at hdvd
    have hgcd_eq : Nat.gcd m (Nat.gcd t g) = Int.gcd (Int.gcd m t) (0 : ℤ) := by
      have htg : Nat.gcd t g = g := Nat.gcd_eq_right (Nat.gcd_dvd_right m t)
      have hmg : Nat.gcd m g = g := Nat.gcd_eq_right (Nat.gcd_dvd_left m t)
      rw [htg, hmg, int_gcd_gcd_eq_nat_gcd, Int.natAbs_zero, Nat.gcd_zero_right]
    rw [necklaceDivCount_zero, hcard_eq, Necklace.card_weight_freq_dvd t hg_pos, hgcd_eq]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with h
    · have : NeZero (m / d) := ⟨h.ne'⟩
      rw [necklaceDivCount_one]
    · rfl
  · have hnat_pos : 0 < n.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn0)
    have hgcd_eq : Nat.gcd m (Nat.gcd t n.natAbs) = Int.gcd (Int.gcd m t) n := by
      rw [int_gcd_gcd_eq_nat_gcd, Nat.gcd_assoc]
    rw [necklaceDivCount_eq_natCast_natAbs, necklaceDivCount_natCast,
      Necklace.card_weight_freq_dvd t hnat_pos, hgcd_eq]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with h
    · have : NeZero (m / d) := ⟨h.ne'⟩
      rw [necklaceDivCount_one]
    · rfl

/-- Cutting decomposition of $|\mathcal{N}_{m, t, \langle n \rangle}|$ over $\mathbb{Q}$. -/
theorem necklaceDivCount_eq_sum_aperiodic {m t : ℕ} [NeZero m] (n : ℤ) :
    (necklaceDivCount m t n : ℚ) =
      ∑ d ∈ (Int.gcd (Int.gcd m t) n).divisors,
        if h : 0 < m / d then
          (@necklaceDivCount (m / d) (t / d) ⟨h.ne'⟩ 1 : ℚ)
        else 0 := by
  have hcast := congrArg (Nat.cast (R := ℚ))
    (necklaceDivCount_eq_sum_aperiodic_nat (m := m) (t := t) n)
  push_cast at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp

/-- Specialization of `necklaceDivCount_eq_sum_aperiodic_nat` to a positive natural number
`n > 0`. -/
theorem necklaceDivCount_natCast_eq_sum_aperiodic {m t n : ℕ} [NeZero m] (hn : 0 < n) :
    necklaceDivCount m t (n : ℤ) =
      ∑ d ∈ (Nat.gcd (Nat.gcd m t) n).divisors,
        if h : 0 < m / d then
          @necklaceDivCount (m / d) (t / d) ⟨h.ne'⟩ 1
        else 0 := by
  rw [necklaceDivCount_natCast, Necklace.card_weight_freq_dvd t hn, Nat.gcd_assoc]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with h
  · have : NeZero (m / d) := ⟨h.ne'⟩
    rw [necklaceDivCount_one]
  · rfl

/-- Branch-free attached-divisor form of `necklaceDivCount_eq_sum_aperiodic_nat`: since every
divisor `d` of `Int.gcd (Int.gcd m t) n` divides `m ≠ 0`, `NeZero (m / d)` holds automatically. -/
theorem necklaceDivCount_eq_sum_aperiodic_attach {m t : ℕ} [NeZero m] (n : ℤ) :
    necklaceDivCount m t n =
      ∑ d ∈ (Int.gcd (Int.gcd m t) n).divisors.attach,
        have : NeZero (m / d.1) :=
          Necklace.neZero_div_of_dvd
            (Int.natCast_dvd_natCast.mp
              (((Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors d.2)).trans
                (Int.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left _ _)))
        necklaceDivCount (m / d.1) (t / d.1) 1 := by
  rw [necklaceDivCount_eq_sum_aperiodic_nat, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd_dvd_m : d.1 ∣ m :=
    Int.natCast_dvd_natCast.mp
      (((Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors d.2)).trans
        (Int.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left _ _))
  have hne : NeZero (m / d.1) := Necklace.neZero_div_of_dvd hd_dvd_m
  rw [dite_eq_left hne.pos]

/-! ### Ramanujan-sum representation -/

/-- **Ramanujan-sum formula for periodic binary necklaces**: for $m, t \in \mathbb{N}$ with
$m \ne 0$ and any $n \in \mathbb{Z}$,
$$|\mathcal{N}_{m, t, \langle n \rangle}|
  = \frac{1}{m} \sum_{d \mid \gcd(m, t)} \binom{m / d}{t / d} c_d(n).$$ -/
theorem necklaceDivCount_eq_ramanujanSum {m t : ℕ} [NeZero m] (n : ℤ) :
    (necklaceDivCount m t n : ℚ) =
      (1 / (m : ℚ)) *
        ∑ d ∈ (Nat.gcd m t).divisors,
          ((m / d).choose (t / d) : ℚ) * (ZMod.intRamanujanSum d n : ℚ) := by
  set g := Nat.gcd m t
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t (NeZero.pos m)
  set u := m / g
  have hgu : g * u = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m t)
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_left m t)) hg_pos
  let X : ℕ → ℕ → ℚ := fun a b ↦ (intChoose a ((t : ℤ) / (b : ℤ)) : ℚ)
  have hexp := ramanujanSumExp_nested (K := ℚ) X hg_pos hu_pos zero_lt_one n
  have hgu1 : g * u * 1 = m := by rw [mul_one, hgu]
  have hlhs :
      ((g * u * 1 : ℕ) : ℚ)⁻¹ *
          ∑ d ∈ g.divisors, (ZMod.intRamanujanSum d n : ℚ) * X (g * u / d) (d * 1) =
        (1 / (m : ℚ)) *
          ∑ d ∈ g.divisors, ((m / d).choose (t / d) : ℚ) * (ZMod.intRamanujanSum d n : ℚ) := by
    rw [hgu1, one_div]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [X]
    rw [hgu, mul_one, ← Int.natCast_ediv, intChoose_ofNat, mul_comm]
  have hrhs :
      ∑ d₁ ∈ g.divisors,
        (if (d₁ : ℤ) ∣ n then
          ((d₁ : ℚ) / ((g * u * 1 : ℕ) : ℚ)) * ∑ d₂ ∈ (g / d₁).divisors,
            (ArithmeticFunction.moebius d₂ : ℚ) * X (g * u / (d₁ * d₂)) (d₁ * d₂ * 1)
        else 0) =
      ∑ d₁ ∈ (Int.gcd (Int.gcd m t) n).divisors,
        if h : 0 < m / d₁ then
          (@necklaceDivCount (m / d₁) (t / d₁) ⟨h.ne'⟩ 1 : ℚ)
        else 0 := by
    have hdiv_filter :
        (Int.gcd (Int.gcd m t) n).divisors = g.divisors.filter (fun d₁ : ℕ ↦ (d₁ : ℤ) ∣ n) := by
      have hg_nat_ne : (m.gcd t).gcd n.natAbs ≠ 0 := Nat.gcd_ne_zero_left hg_pos.ne'
      ext d₁
      simp only [Finset.mem_filter, Nat.mem_divisors, int_gcd_gcd_eq_nat_gcd,
        Int.ofNat_dvd_left, hg_pos.ne', hg_nat_ne, ne_eq, not_false_eq_true, and_true]
      exact Nat.dvd_gcd_iff
    rw [hdiv_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    by_cases hdn : (d₁ : ℤ) ∣ n
    · simp only [hdn, ↓reduceIte]
      have hd₁_dvd_g : d₁ ∣ g := Nat.dvd_of_mem_divisors hd₁
      have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
      have hd₁_dvd_m : d₁ ∣ m := hd₁_dvd_g.trans (Nat.gcd_dvd_left m t)
      have hm₁_pos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hd₁_dvd_m) hd₁_pos
      have hd₁_ne : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
      have hm_factor : (m : ℚ) = (d₁ : ℚ) * ((m / d₁ : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd₁_dvd_m).symm
      have hcoeff : ((d₁ : ℚ) / ((g * u * 1 : ℕ) : ℚ)) = 1 / ((m / d₁ : ℕ) : ℚ) := by
        rw [hgu1, hm_factor, div_mul_eq_div_div, div_self hd₁_ne]
      have hinner :
          ∑ d₂ ∈ (g / d₁).divisors,
            (ArithmeticFunction.moebius d₂ : ℚ) * X (g * u / (d₁ * d₂)) (d₁ * d₂ * 1) =
          ∑ d₂ ∈ (Nat.gcd (m / d₁) (t / d₁)).divisors,
            (ArithmeticFunction.moebius d₂ : ℚ) *
              (((m / d₁) / d₂).choose ((t / d₁) / d₂) : ℚ) := by
        rw [gcd_div_div hd₁_dvd_g]
        refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        dsimp only [X]
        rw [hgu, mul_one, ← Int.natCast_ediv, intChoose_ofNat,
          Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      have hne_m₁ : NeZero (m / d₁) := ⟨hm₁_pos.ne'⟩
      rw [hcoeff, hinner, ← Necklace.card_weight_isAperiodic_rat (m / d₁) (t / d₁),
        dite_eq_left hm₁_pos, ← necklaceDivCount_one]
    · simp only [hdn, ↓reduceIte]
  rw [necklaceDivCount_eq_sum_aperiodic, ← hrhs, ← hexp, hlhs]

/-- Sum-over-all-divisors-of-`m` version of `necklaceDivCount_eq_ramanujanSum`, valid for all
$m, t \in \mathbb{N}$ ($m \ne 0$) and $n \in \mathbb{Z}$. -/
theorem necklaceDivCount_eq_ramanujanSum_sum_divisors {m t : ℕ} [NeZero m] (n : ℤ) :
    (necklaceDivCount m t n : ℚ) =
      (1 / (m : ℚ)) *
        ∑ d ∈ m.divisors,
          if (d : ℤ) ∣ (t : ℤ) then
            (intChoose (m / d) ((t : ℤ) / (d : ℤ)) : ℚ) * (ZMod.intRamanujanSum d n : ℚ)
          else 0 := by
  have hgcd_filter :
      (Nat.gcd m t).divisors = m.divisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ (t : ℤ)) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, Int.natCast_dvd_natCast,
      (Nat.gcd_pos_of_pos_left t (NeZero.pos m)).ne', (NeZero.pos m).ne', ne_eq,
      not_false_eq_true, and_true]
  by_cases ht : t ≤ m
  · rw [necklaceDivCount_eq_ramanujanSum n, hgcd_filter, Finset.sum_filter]
    refine congrArg ((1 / (m : ℚ)) * ·) (Finset.sum_congr rfl fun d _ ↦ ?_)
    by_cases hdt : (d : ℤ) ∣ (t : ℤ)
    · simp only [hdt, ↓reduceIte, ← Int.natCast_ediv, intChoose_ofNat]
    · simp only [hdt, ↓reduceIte]
  · have hlt : m < t := Nat.lt_of_not_ge ht
    have hzero : necklaceDivCount m t n = 0 := by
      rw [necklaceDivCount_def]
      refine @Fintype.card_eq_zero _ _ ⟨fun x ↦ ?_⟩
      exact absurd x.2.1 (Nat.ne_of_lt (Nat.lt_of_le_of_lt x.1.weight_le hlt))
    rw [hzero, Nat.cast_zero, eq_comm, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hdt : (d : ℤ) ∣ (t : ℤ)
    · simp only [hdt, ↓reduceIte]
      have hdt_nat : d ∣ t := Int.natCast_dvd_natCast.mp hdt
      have hdiv_lt : ((m / d : ℕ) : ℤ) < (t : ℤ) / (d : ℤ) := by
        rw [← Int.natCast_ediv, Int.ofNat_lt]
        exact Nat.div_lt_div_of_lt_of_dvd hdt_nat hlt
      rw [intChoose_eq_zero_of_lt hdiv_lt, Nat.cast_zero, zero_mul]
    · simp only [hdt, ↓reduceIte]

/-! ### Total binary necklace decomposition by weight and concrete witnesses -/

/-- Partitioning $m$-bead binary necklaces ($m \ne 0$) by their Hamming weight
$t \in \{0, \dots, m\}$ decomposes `Fintype.card (Necklace Bool m)` as
$\sum_{t = 0}^m |\mathcal{N}_{m, t, \langle 0 \rangle}|$. -/
theorem card_necklace_bool_eq_sum_necklaceDivCount_zero (m : ℕ) [NeZero m] :
    Fintype.card (Necklace Bool m) =
      ∑ t ∈ Finset.range (m + 1), necklaceDivCount m t 0 := by
  let e : Necklace Bool m ≃
      Σ t : Finset.range (m + 1), {x : Necklace Bool m // x.weight = t.1} :=
    { toFun := fun x ↦ ⟨⟨x.weight, Finset.mem_range_succ_iff.mpr x.weight_le⟩, ⟨x, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨t, ht⟩, ⟨x, hwt⟩⟩ ↦ by
        dsimp only at hwt
        subst t
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach,
    Finset.sum_attach (s := Finset.range (m + 1)) (f := fun t ↦
      Fintype.card {x : Necklace Bool m // x.weight = t})]
  simp_rw [← necklaceDivCount_zero]

/-- Concrete witness at $m = 4$: there are `6` binary necklaces of length `4`. -/
theorem card_necklace_bool_four : Fintype.card (Necklace Bool 4) = 6 := by
  rw [card_necklace_eq_nat (by decide), Fintype.card_bool]
  decide

/-- Concrete witness at $m = 4, t = 2, n = 1$: there is `1` aperiodic binary necklace of length
`4` and weight `2`. -/
theorem necklaceDivCount_four_two_one : necklaceDivCount 4 2 1 = 1 := by
  rw [necklaceDivCount_one]
  exact Necklace.card_bool_four_two_isAperiodic

/-- Concrete witness at $m = 4, t = 2, n = 2$: there are `2` binary necklaces of length `4`,
weight `2`, and frequency dividing `2` (`0011` of frequency `1` and `0101` of frequency `2`). -/
theorem necklaceDivCount_four_two_two : necklaceDivCount 4 2 2 = 2 := by
  have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
  rw [h2, necklaceDivCount_natCast_eq_necklaceFreqCount_divisors 4 2 (by decide),
    necklaceFreqCount_eq_sum, Nat.prime_two.divisors,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    necklaceFreqCount_singleton, necklaceFreqCount_singleton]
  have h1 : Fintype.card {x : Necklace Bool 4 // x.weight = 2 ∧ x.freq = 1} = 1 := by
    simpa only [Necklace.isAperiodic_iff] using Necklace.card_bool_four_two_isAperiodic
  rw [h1, Necklace.card_bool_four_two_freq_two]

/-- Concrete witness at $m = 8$: there are `36` binary necklaces of length `8`. -/
theorem card_necklace_bool_eight : Fintype.card (Necklace Bool 8) = 36 := by
  rw [card_necklace_eq_nat (by decide), Fintype.card_bool]
  decide

/-- Weight-sum witness at $m = 8$: $\sum_{t = 0}^8 |\mathcal{N}_{8, t, \langle 0 \rangle}| = 36$. -/
theorem sum_necklaceDivCount_eight_zero :
    ∑ t ∈ Finset.range 9, necklaceDivCount 8 t 0 = 36 := by
  rw [← card_necklace_bool_eq_sum_necklaceDivCount_zero 8, card_necklace_bool_eight]

private lemma intRamanujanSum_two_one : ZMod.intRamanujanSum 2 1 = -1 := by
  rw [ZMod.intRamanujanSum_def]
  have hgcd : Int.gcd (1 : ℤ) ((2 : ℕ) : ℤ) = 1 := by decide
  rw [hgcd, Nat.divisors_one, Finset.sum_singleton, Nat.div_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

private lemma intRamanujanSum_four_one : ZMod.intRamanujanSum 4 1 = 0 := by
  rw [ZMod.intRamanujanSum_def]
  have hgcd : Int.gcd (1 : ℤ) ((4 : ℕ) : ℤ) = 1 := by decide
  have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [hgcd, Nat.divisors_one, Finset.sum_singleton, Nat.div_one, ← h22,
    ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide)]
  norm_num

/-- Concrete witness at $m = 8, t = 4, n = 1$: there are `8` aperiodic binary necklaces of length
`8` and weight `4`. -/
theorem necklaceDivCount_eight_four_one : necklaceDivCount 8 4 1 = 8 := by
  have hrat := necklaceDivCount_eq_ramanujanSum (m := 8) (t := 4) 1
  have hgcd : Nat.gcd 8 4 = 4 := by decide
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hgcd, hdiv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hrat
  have hc1 : ((8 / 1).choose (4 / 1) : ℚ) = 70 := by decide
  have hc2 : ((8 / 2).choose (4 / 2) : ℚ) = 6 := by decide
  have hc4 : ((8 / 4).choose (4 / 4) : ℚ) = 2 := by decide
  rw [hc1, hc2, hc4, ZMod.intRamanujanSum_one_left, intRamanujanSum_two_one,
    intRamanujanSum_four_one] at hrat
  have hrhs : (1 / ((8 : ℕ) : ℚ)) * ((70 : ℚ) * ((1 : ℤ) : ℚ) +
      ((6 : ℚ) * ((-1 : ℤ) : ℚ) + (2 : ℚ) * ((0 : ℤ) : ℚ))) = ((8 : ℕ) : ℚ) := by norm_num
  rw [hrhs] at hrat
  exact Nat.cast_injective hrat

/-- Concrete witness at $m = 8, t = 4, n = 2$: there are `9` binary necklaces of length `8`,
weight `4`, and frequency dividing `2`. -/
theorem necklaceDivCount_eight_four_two : necklaceDivCount 8 4 2 = 9 := by
  have h := necklaceDivCount_eq_sum_aperiodic_nat (m := 8) (t := 4) 2
  have hgcd : Int.gcd ((Int.gcd (8 : ℕ) (4 : ℕ) : ℕ) : ℤ) (2 : ℤ) = 2 := by decide
  rw [hgcd, Nat.prime_two.divisors,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at h
  simp only [Nat.div_one, Nat.reduceDiv, Nat.zero_lt_succ, ↓reduceDIte] at h
  rw [necklaceDivCount_eight_four_one, necklaceDivCount_four_two_one] at h
  exact h

/-- Concrete witness at $m = 8, t = 4, n = 0$: there are `10` binary necklaces of length `8` and
weight `4`. -/
theorem necklaceDivCount_eight_four_zero : necklaceDivCount 8 4 0 = 10 := by
  have h := necklaceDivCount_eq_sum_aperiodic_nat (m := 8) (t := 4) 0
  have hgcd : Int.gcd ((Int.gcd (8 : ℕ) (4 : ℕ) : ℕ) : ℤ) (0 : ℤ) = 4 := by decide
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hgcd, hdiv, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp only [Nat.div_one, Nat.reduceDiv, Nat.zero_lt_succ, ↓reduceDIte] at h
  have h211 : necklaceDivCount 2 1 1 = 1 := by
    have hr := necklaceDivCount_eq_ramanujanSum (m := 2) (t := 1) 1
    have hg21 : Nat.gcd 2 1 = 1 := by decide
    have hc21 : ((2 / 1).choose (1 / 1) : ℚ) = 2 := by decide
    rw [hg21, Nat.divisors_one, Finset.sum_singleton, hc21, ZMod.intRamanujanSum_one_left] at hr
    have hrhs : (1 / ((2 : ℕ) : ℚ)) * ((2 : ℚ) * ((1 : ℤ) : ℚ)) = ((1 : ℕ) : ℚ) := by norm_num
    rw [hrhs] at hr
    exact Nat.cast_injective hr
  rw [necklaceDivCount_eight_four_one, necklaceDivCount_four_two_one, h211] at h
  exact h

end Papers.arxiv_1906_00366
