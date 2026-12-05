module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven S Poon, "Partition function of the cyclic group", arXiv:1906.00366,
https://arxiv.org/abs/1906.00366. Original paper copyright (c) 2019 The author. Released under
the CC BY license (International 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_1906_00366.RamanujanTransform
public import Papers.arxiv_1906_00366.MainFormula

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Polynomial Expansion and Ferrers Row Formula for $Q_{m,t}(n)$

This module formalizes Section 3.2 (, ,
and the properties of $A(m, t)$) of `stevenspoon2019partition.tex` (`arXiv:1906.00366`):
1. The cyclotomic polynomial expansion of $\prod_{j=0}^{m-1} (X - \lambda_m^j)$ in terms of
   $Q_{m, m - t}(n)$, vanishing of $\sum_{n \in \mathbb{Z}/m\mathbb{Z}} Q_{m, t}(n)\lambda_m^n$
   for $0 < t < m$, and geometric vanishing along proper divisors $d \mid m$.
2. Both identities of  for $\binom{m}{t}$ and $Q_{m,t}(n)$ in
   terms of $A(m / d, t / d)$, the Ferrers-row coefficients `ferrersRowCoeff`, and proper-divisor
   expansions for $0 < t < m$.
3. The Section 3.2 proposition on $A(m, t)$ ($Q_{m, t}(1) = A(m, t) \ge 0$, boundary values at
   $t = 0, m$ and $t > m$, strict positivity $A(m, t) \ge 1$ for $0 < t < m$), GCD invariance,
   and left-right symmetry $Q_{m, t}(-n) = Q_{m, t}(n)$.

## Main declarations

- `Papers.arxiv_1906_00366.prod_X_sub_rootOfUnity_eq_pow_sub_one`,
  `Papers.arxiv_1906_00366.prod_X_sub_rootOfUnity_eq_sum_cycPartixCount`,
  `Papers.arxiv_1906_00366.sum_cycPartixCount_mul_rootOfUnity`,
  `Papers.arxiv_1906_00366.sum_rootOfUnity_pow_dvd_eq_zero`.
- `Papers.arxiv_1906_00366.intChoose_eq_sum_altAFunction`,
  `Papers.arxiv_1906_00366.cycPartixCount_int_eq_sum_altAFunction`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_sum_altAFunction`,
  `Papers.arxiv_1906_00366.ferrersRowCoeff`,
  `Papers.arxiv_1906_00366.ferrersRowCoeff_def`,
  `Papers.arxiv_1906_00366.ferrersRowCoeff_self_of_lt`,
  `Papers.arxiv_1906_00366.properDivisors_ferrersRowCoeff`.
- `Papers.arxiv_1906_00366.cycPartixCount_one_eq_altAFunction`,
  `Papers.arxiv_1906_00366.altAFunction_nonneg`,
  `Papers.arxiv_1906_00366.altAFunction_props`,
  `Papers.arxiv_1906_00366.one_le_cycPartixCount_one`,
  `Papers.arxiv_1906_00366.one_le_altAFunction`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_of_gcd_eq`,
  `Papers.arxiv_1906_00366.cycPartixCount_neg`.
- `Papers.arxiv_1906_00366.modPartixFuncNewForm_proof_display_ne` (counterexample to the
  Section 3.2 proof display inner index).

## Source correspondence

Corresponds to `stevenspoon2019partition.tex`
(`arXiv:1906.00366`):

- : Section 3.2 polynomial identities, Ferrers-row formula, $A(m, t)$
  properties, GCD invariance, and symmetry $Q_{m, t}(-n) = Q_{m, t}(n)$.
- :
  `Papers.arxiv_1906_00366.intChoose_eq_sum_altAFunction`,
  `Papers.arxiv_1906_00366.cycPartixCount_int_eq_sum_altAFunction`, and
  `Papers.arxiv_1906_00366.cycPartixCount_eq_sum_altAFunction`.

## Formalization Notes

- Section 3.2 ( proof): the displayed intermediate inner sum
  indexes $d_2 \mid (m / d_1, t)$ rather than $d_2 \mid (m / d_1, t / d_1) = (m, t) / d_1$ (which
  otherwise introduces non-integral $t / (d_1 d_2)$ such as $m = 4, t = 2, d_1 = 2, d_2 = 2$;
  witnessed by `Papers.arxiv_1906_00366.modPartixFuncNewForm_proof_display_ne`).
- Minor presentation typos without mathematical effect: Section 3.2 displays $Q_{t,m}(n)$ for
  $Q_{m,t}(n)$ and $Q_{m,1}(1)$ for $Q_{m,t}(1)$, and sets $A^*_{m, t, m} = 0$ which holds for
  $0 < t < m$.
-/

public section

namespace Papers.arxiv_1906_00366

open scoped ArithmeticFunction.Moebius

private lemma int_gcd_dvd_left_nat (m d : ℕ) (t : ℤ) (hd : d ∈ (Int.gcd m t).divisors) :
    d ∣ m :=
  Int.natCast_dvd_natCast.mp
    ((Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hd)).trans (Int.gcd_dvd_left m t))

private lemma int_gcd_dvd_right_int (m d : ℕ) (t : ℤ) (hd : d ∈ (Int.gcd m t).divisors) :
    (d : ℤ) ∣ t :=
  (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hd)).trans (Int.gcd_dvd_right m t)

private lemma int_gcd_div_div_self {m d : ℕ} {t : ℤ}
    (hd : d ∈ (Int.gcd m t).divisors) :
    Int.gcd ((m / d : ℕ) : ℤ) (t / d) = Int.gcd m t / d := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdm : d ∣ m := int_gcd_dvd_left_nat m d t hd
  have hdt : (d : ℤ) ∣ t := int_gcd_dvd_right_int m d t hd
  have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
  have ht_eq : t = (d : ℤ) * (t / d) := (Int.mul_ediv_cancel' hdt).symm
  have hgcd : Int.gcd m t = d * Int.gcd ((m / d : ℕ) : ℤ) (t / d) := by
    rw [Int.gcd_def, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
    conv_lhs => rw [hm_eq, ht_eq]
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
  rw [hgcd, Nat.mul_div_right _ hd_pos]

private lemma ediv_ediv_mul {d d' : ℕ} {t : ℤ} (hd : 1 ≤ d) (hd' : 1 ≤ d')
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

private lemma int_gcd_gcd_eq_nat_gcd_three (m : ℕ) (t n : ℤ) :
    Int.gcd (Int.gcd m t) n = Nat.gcd (Int.gcd m t) n.natAbs := by
  rw [Int.gcd_def, Int.natAbs_natCast]

/-! ### Section 3.2: Polynomial Identities and Ferrers Row Decomposition -/

/-- Factoring $X^m - 1 = \prod_{j=0}^{m-1} (X - \lambda_m^j)$ over $\mathbb{C}[X]$. -/
theorem prod_X_sub_rootOfUnity_eq_pow_sub_one (m : ℕ) [NeZero m] :
    ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (rootOfUnity m ^ j)) =
      Polynomial.X ^ m - 1 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hη : IsPrimitiveRoot (rootOfUnity m) m := isPrimitiveRoot_rootOfUnity m
  have hmonicL :
      (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (rootOfUnity m ^ j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hmonicR : (Polynomial.X ^ m - 1 : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hm_pos.ne'
  have hdegL :
      (∏ j ∈ Finset.range m,
        (Polynomial.X - Polynomial.C (rootOfUnity m ^ j))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hdegR : (Polynomial.X ^ m - 1 : Polynomial ℂ).natDegree = m := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hdvd :
      (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (rootOfUnity m ^ j))) ∣
        (Polynomial.X ^ m - 1 : Polynomial ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ ?_
    · intro j₁ hj₁ j₂ hj₂ hne
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
      rw [isUnit_iff_ne_zero, sub_ne_zero]
      exact fun heq ↦ hne (hη.pow_inj (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) heq)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm j m,
        pow_mul, hη.pow_eq_one, one_pow, sub_self]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonicL hmonicR hdvd
    (by omega)).symm

/-- Cyclotomic polynomial expansion in terms of $Q_{m, m - t}(n)$:
$$\prod_{j=0}^{m-1} (X - \lambda_m^j)
  = \sum_{t=0}^m \left(\sum_{n \in \mathbb{Z}/m\mathbb{Z}}
    (-1)^{m-t} Q_{m, m - t}(n)\, \lambda_m^n\right) X^t.$$ -/
theorem prod_X_sub_rootOfUnity_eq_sum_cycPartixCount (m : ℕ) [NeZero m] :
    ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (rootOfUnity m ^ j)) =
      ∑ t ∈ Finset.range (m + 1),
        Polynomial.C (∑ n : ZMod m, (-1 : ℂ) ^ (m - t) *
          (cycPartixCount m (m - t : ℕ) n : ℂ) * rootOfUnity m ^ n.val) *
          Polynomial.X ^ t := by
  have hadd :
      ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (rootOfUnity m ^ j)) =
        ∏ a : ZMod m, (Polynomial.X + (-Polynomial.C (ZMod.stdAddChar a))) := by
    refine Finset.prod_bij (fun j _ ↦ (j : ZMod m)) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at hv)
      (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩)
      (fun j _ ↦ by
        have hpow : rootOfUnity m ^ j = ZMod.stdAddChar (j : ZMod m) := by
          rw [rootOfUnity_def, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
        rw [hpow, sub_eq_add_neg])
  rw [hadd, Finset.prod_add]
  have hcompl :
      ∑ S ∈ (Finset.univ : Finset (ZMod m)).powerset,
          (∏ _a ∈ S, (Polynomial.X : Polynomial ℂ)) *
            (∏ a ∈ Finset.univ \ S, (-Polynomial.C (ZMod.stdAddChar a))) =
        ∑ T ∈ (Finset.univ : Finset (ZMod m)).powerset,
          Polynomial.C ((-1 : ℂ) ^ T.card * rootOfUnity m ^ (T.sum id).val) *
            Polynomial.X ^ (m - T.card) := by
    refine Finset.sum_bij (fun S _ ↦ Finset.univ \ S)
      (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun S₁ _ S₂ _ heq ↦ by
        have := congrArg (fun U ↦ Finset.univ \ U) heq
        simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this)
      (fun T _ ↦ ⟨Finset.univ \ T, Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩)
      (fun S _ ↦ ?_)
    have hcard : S.card = m - (Finset.univ \ S).card := by
      have hcard_sdiff := Finset.card_sdiff_of_subset (Finset.subset_univ S)
      rw [Finset.card_univ, ZMod.card] at hcard_sdiff
      have hle : S.card ≤ m := (Finset.card_le_univ S).trans_eq (ZMod.card m)
      omega
    have hprod_std :
        (∏ a ∈ Finset.univ \ S, (-Polynomial.C (ZMod.stdAddChar a))) =
          Polynomial.C ((-1 : ℂ) ^ (Finset.univ \ S).card *
            rootOfUnity m ^ ((Finset.univ \ S).sum id).val) := by
      have h1 :
          (∏ a ∈ Finset.univ \ S, (-Polynomial.C (ZMod.stdAddChar a))) =
            (-1 : Polynomial ℂ) ^ (Finset.univ \ S).card *
              Polynomial.C (∏ a ∈ Finset.univ \ S, ZMod.stdAddChar a) := by
        have hfac : ∀ a ∈ Finset.univ \ S,
            (-Polynomial.C (ZMod.stdAddChar a)) =
              (-1 : Polynomial ℂ) * Polynomial.C (ZMod.stdAddChar a) :=
          fun _ _ ↦ by ring
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, map_prod]
      have hchar :
          (∏ a ∈ Finset.univ \ S, ZMod.stdAddChar a) =
            rootOfUnity m ^ ((Finset.univ \ S).sum id).val := by
        have hprod : ∀ U : Finset (ZMod m),
            (∏ a ∈ U, ZMod.stdAddChar a) = ZMod.stdAddChar (∑ a ∈ U, a) := by
          intro U
          induction U using Finset.cons_induction with
          | empty => simp
          | cons a U _ ih =>
            rw [Finset.prod_cons, Finset.sum_cons, ih, AddChar.map_add_eq_mul]
        rw [hprod]
        have heq : (∑ a ∈ Finset.univ \ S, a) =
            (((Finset.univ \ S).sum id).val : ZMod m) := by
          simp [id_eq]
        rw [heq, rootOfUnity_def, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
      rw [h1, hchar, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_mul]
    rw [Finset.prod_const, hcard, hprod_std, mul_comm]
  rw [hcompl]
  have hfiber :
      ∑ T ∈ (Finset.univ : Finset (ZMod m)).powerset,
          Polynomial.C ((-1 : ℂ) ^ T.card * rootOfUnity m ^ (T.sum id).val) *
            Polynomial.X ^ (m - T.card) =
        ∑ k ∈ Finset.range (m + 1),
          ∑ T ∈ (Finset.univ : Finset (ZMod m)).powersetCard k,
            Polynomial.C ((-1 : ℂ) ^ k * rootOfUnity m ^ (T.sum id).val) *
              Polynomial.X ^ (m - k) := by
    have hmem :
        ∀ T ∈ (Finset.univ : Finset (ZMod m)).powerset, T.card ∈ Finset.range (m + 1) := by
      intro T _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Finset.card_le_univ T).trans_eq (ZMod.card m)
    have hsplit := Finset.sum_fiberwise_of_maps_to hmem fun T ↦
      Polynomial.C ((-1 : ℂ) ^ T.card * rootOfUnity m ^ (T.sum id).val) *
        Polynomial.X ^ (m - T.card)
    rw [← hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (Finset.univ : Finset (ZMod m)).powerset.filter (fun T ↦ T.card = k) =
        (Finset.univ : Finset (ZMod m)).powersetCard k := by
      ext T
      simp [Finset.mem_powersetCard]
    rw [hfilt]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [hfiber]
  have hrev :
      (∑ k ∈ Finset.range (m + 1),
          ∑ T ∈ (Finset.univ : Finset (ZMod m)).powersetCard k,
            Polynomial.C ((-1 : ℂ) ^ k * rootOfUnity m ^ (T.sum id).val) *
              Polynomial.X ^ (m - k)) =
        ∑ t ∈ Finset.range (m + 1),
          ∑ T ∈ (Finset.univ : Finset (ZMod m)).powersetCard (m - t),
            Polynomial.C ((-1 : ℂ) ^ (m - t) * rootOfUnity m ^ (T.sum id).val) *
              Polynomial.X ^ t := by
    refine Finset.sum_bij (fun k _ ↦ m - k)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
      (fun t ht ↦ ⟨m - t, Finset.mem_range.mpr (by rw [Finset.mem_range] at ht; omega),
        by rw [Finset.mem_range] at ht; omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk
        have hkk : m - (m - k) = k := by omega
        rw [hkk])
  rw [hrev]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hfib_n :
      (∑ T ∈ (Finset.univ : Finset (ZMod m)).powersetCard (m - t),
          Polynomial.C ((-1 : ℂ) ^ (m - t) * rootOfUnity m ^ (T.sum id).val) *
            Polynomial.X ^ t) =
        ∑ n : ZMod m,
          ∑ _T ∈ ((Finset.univ : Finset (ZMod m)).powersetCard (m - t)).filter
              (fun T ↦ T.sum id = n),
            Polynomial.C ((-1 : ℂ) ^ (m - t) * rootOfUnity m ^ n.val) * Polynomial.X ^ t := by
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (ZMod m)).powersetCard (m - t))
      (g := fun T ↦ T.sum id) (f := fun T ↦
        Polynomial.C ((-1 : ℂ) ^ (m - t) * rootOfUnity m ^ (T.sum id).val) *
          Polynomial.X ^ t)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [(Finset.mem_filter.mp hT).2]
  rw [hfib_n]
  simp only [Finset.sum_const, nsmul_eq_mul, cycPartixCount_nat]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← map_natCast Polynomial.C, ← mul_assoc, ← map_mul]
  congr 2
  ring

/-- Vanishing of the root-of-unity weighted sum for $0 < t < m$:
$$\sum_{n \in \mathbb{Z}/m\mathbb{Z}} Q_{m, t}(n)\, \lambda_m^n = 0.$$ -/
theorem sum_cycPartixCount_mul_rootOfUnity {m t : ℕ} [NeZero m] (ht0 : 0 < t) (htm : t < m) :
    ∑ n : ZMod m, (cycPartixCount m t n : ℂ) * rootOfUnity m ^ n.val = 0 := by
  have hpoly := prod_X_sub_rootOfUnity_eq_pow_sub_one m
  rw [prod_X_sub_rootOfUnity_eq_sum_cycPartixCount] at hpoly
  have hcoeff := congrArg (fun P : Polynomial ℂ ↦ P.coeff (m - t)) hpoly
  have hmt_lt : m - t < m := by omega
  have hmt_pos : 0 < m - t := by omega
  have hrhs : (Polynomial.X ^ m - 1 : Polynomial ℂ).coeff (m - t) = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    simp [hmt_lt.ne, hmt_pos.ne']
  have hlhs :
      (∑ k ∈ Finset.range (m + 1),
          Polynomial.C (∑ n : ZMod m, (-1 : ℂ) ^ (m - k) *
            (cycPartixCount m (m - k : ℕ) n : ℂ) * rootOfUnity m ^ n.val) *
            Polynomial.X ^ k).coeff (m - t) =
        (-1 : ℂ) ^ t * ∑ n : ZMod m, (cycPartixCount m t n : ℂ) * rootOfUnity m ^ n.val := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (m - t)]
    · have hmt_sub : m - (m - t) = t := by omega
      simp [hmt_sub, Finset.mul_sum, mul_assoc]
    · intro k _ hk
      simp [hk.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hlhs, hrhs] at hcoeff
  have hsign : (-1 : ℂ) ^ t ≠ 0 := pow_ne_zero t (neg_ne_zero.mpr one_ne_zero)
  exact (mul_eq_zero.mp hcoeff).resolve_left hsign

/-- Geometric vanishing $1 + \lambda_m^d + \dots + \lambda_m^{(m/d - 1)d} = 0$ for every proper
divisor $d \mid m$ ($d \ne m$). -/
theorem sum_rootOfUnity_pow_dvd_eq_zero {m d : ℕ} [NeZero m] (hd : d ∣ m) (hdm : d ≠ m) :
    ∑ j ∈ Finset.range (m / d), (rootOfUnity m ^ d) ^ j = 0 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm_pos
  have hη : IsPrimitiveRoot (rootOfUnity m) m := isPrimitiveRoot_rootOfUnity m
  have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm_pos hd) hdm
  have hquot_gt : 1 < m / d := by
    obtain ⟨k, hk⟩ := hd
    have hk_gt : 1 < k := by nlinarith
    rw [hk, Nat.mul_div_cancel_left _ hd_pos]
    exact hk_gt
  have hpow_ne : rootOfUnity m ^ d ≠ 1 := fun h1 ↦ by
    have hm_dvd := hη.dvd_of_pow_eq_one d h1
    exact absurd (Nat.le_of_dvd hd_pos hm_dvd) (not_le_of_gt hd_lt)
  have hpow_eq : (rootOfUnity m ^ d) ^ (m / d) = 1 := by
    rw [← pow_mul, Nat.mul_div_cancel' hd, hη.pow_eq_one]
  have hmul :
      (rootOfUnity m ^ d - 1) * ∑ j ∈ Finset.range (m / d), (rootOfUnity m ^ d) ^ j = 0 := by
    rw [mul_geom_sum, hpow_eq, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hpow_ne)

/-- Ferrers-weight expansion of $\binom{m}{t}$ for $m > 0$ and $t \in \mathbb{Z}$:
$$\binom{m}{t} = \sum_{d \mid \gcd(m, t)} (-1)^{t(d + 1)/d}\, \frac{m}{d}\,
A\!\left(\frac{m}{d}, \frac{t}{d}\right).$$ -/
theorem intChoose_eq_sum_altAFunction {m : ℕ} (hm : 0 < m) (t : ℤ) :
    (intChoose m t : ℚ) =
      ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * ((m / d : ℕ) : ℚ) *
          altAFunction (m / d) (t / d) := by
  refine mobiusInvVar_int_backward (X := altAFunction) (Y := fun a b ↦ (intChoose a b : ℚ))
    (fun a b ha ↦ ?_) hm t
  rw [altAFunction_of_pos ha b, one_div]

/-- Ferrers-row decomposition for $Q_{m, t}(n \bmod m)$ with $m > 0$ and $t, n \in \mathbb{Z}$:
$$Q_{m, t}(n \bmod m)
  = \sum_{d \mid \gcd(m, t, n)} (-1)^{t(d + 1)/d}\, A\!\left(\frac{m}{d}, \frac{t}{d}\right).$$ -/
theorem cycPartixCount_int_eq_sum_altAFunction {m : ℕ} (hm : 0 < m) (t n : ℤ) :
    (cycPartixCount m t (n : ZMod m) : ℚ) =
      ∑ d ∈ (Int.gcd (Int.gcd m t) n).divisors,
        (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * altAFunction (m / d) (t / d) := by
  set g := Int.gcd m t
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hdvd : ((Int.gcd m t : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_left m t
    rw [show Int.gcd m t = g from rfl, h0, Nat.cast_zero, zero_dvd_iff] at hdvd
    omega
  set u := m / g
  have hgm : g ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left m t)
  have hgu : g * u = m := Nat.mul_div_cancel' hgm
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hm hgm) hg_pos
  let X : ℕ → ℕ → ℚ := fun a b ↦
    (-1 : ℚ) ^ (t * ((b : ℤ) + 1) / b) * (intChoose a (t / (b : ℤ)) : ℚ)
  have hexp := ramanujanSumExp_nested (K := ℚ) X hg_pos hu_pos zero_lt_one n
  have hgu1 : g * u * 1 = m := by rw [mul_one, hgu]
  have hlhs :
      ((g * u * 1 : ℕ) : ℚ)⁻¹ *
          ∑ d ∈ g.divisors, (ZMod.intRamanujanSum d n : ℚ) * X (g * u / d) (d * 1) =
        (cycPartixCount m t (n : ZMod m) : ℚ) := by
    rw [cycPartixCount_int_eq_ramanujanSum hm t n, hgu1, one_div]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [X]
    rw [hgu, mul_one]
    ring
  have hdiv_filter :
      (Int.gcd g n).divisors = g.divisors.filter (fun d₁ : ℕ ↦ (d₁ : ℤ) ∣ n) := by
    have hg_nat_ne : g.gcd n.natAbs ≠ 0 := Nat.gcd_ne_zero_left hg_pos.ne'
    ext d₁
    simp only [Finset.mem_filter, Nat.mem_divisors, Int.gcd_def, Int.natAbs_natCast,
      Int.ofNat_dvd_left, hg_pos.ne', hg_nat_ne, ne_eq, not_false_eq_true, and_true]
    exact Nat.dvd_gcd_iff
  have hrhs :
      (∑ d₁ ∈ g.divisors,
        if (d₁ : ℤ) ∣ n then
          ((d₁ : ℚ) / ((g * u * 1 : ℕ) : ℚ)) * ∑ d₂ ∈ (g / d₁).divisors,
            (μ d₂ : ℚ) * X (g * u / (d₁ * d₂)) (d₁ * d₂ * 1)
        else 0) =
      ∑ d₁ ∈ (Int.gcd g n).divisors,
        (-1 : ℚ) ^ (t * ((d₁ : ℤ) + 1) / d₁) * altAFunction (m / d₁) (t / d₁) := by
    rw [hdiv_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    by_cases hdn : (d₁ : ℤ) ∣ n
    · simp only [hdn, ↓reduceIte]
      have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
      have hd₁_dvd_m : d₁ ∣ m := int_gcd_dvd_left_nat m d₁ t hd₁
      have hm₁_pos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd hm hd₁_dvd_m) hd₁_pos
      have hd₁_ne : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
      have hm_factor : (m : ℚ) = (d₁ : ℚ) * ((m / d₁ : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd₁_dvd_m).symm
      have hcoeff : ((d₁ : ℚ) / ((g * u * 1 : ℕ) : ℚ)) = 1 / ((m / d₁ : ℕ) : ℚ) := by
        rw [hgu1, hm_factor, div_mul_eq_div_div, div_self hd₁_ne]
      have hgcd_div : g / d₁ = Int.gcd ((m / d₁ : ℕ) : ℤ) (t / d₁) :=
        (int_gcd_div_div_self hd₁).symm
      have hinner :
          ∑ d₂ ∈ (g / d₁).divisors,
            (μ d₂ : ℚ) * X (g * u / (d₁ * d₂)) (d₁ * d₂ * 1) =
          (-1 : ℚ) ^ (t * ((d₁ : ℤ) + 1) / d₁) *
            ∑ d₂ ∈ (Int.gcd ((m / d₁ : ℕ) : ℤ) (t / d₁)).divisors,
              (-1 : ℚ) ^ ((t / d₁) * ((d₂ : ℤ) + 1) / d₂) * (μ d₂ : ℚ) *
                (intChoose ((m / d₁) / d₂) ((t / d₁) / d₂) : ℚ) := by
        rw [hgcd_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
        have hd₂_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
        have hd12_dvd_g : d₁ * d₂ ∣ g := by
          calc d₁ * d₂ ∣ d₁ * (Int.gcd ((m / d₁ : ℕ) : ℤ) (t / d₁)) :=
                Nat.mul_dvd_mul_left d₁ (Nat.dvd_of_mem_divisors hd₂)
            _ = d₁ * (g / d₁) := by rw [← hgcd_div]
            _ = g := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
        have hd12_dvd_t : (d₁ * d₂ : ℤ) ∣ t := by
          rw [← Nat.cast_mul]
          exact (Int.natCast_dvd_natCast.mpr hd12_dvd_g).trans (Int.gcd_dvd_right m t)
        have hsign := neg_one_zpow_mul_div_mul (K := ℚ) hd₁_pos hd₂_pos hd12_dvd_t
        rw [Nat.cast_mul] at hsign
        dsimp only [X]
        rw [hgu, mul_one, Nat.cast_mul, ← hsign, ediv_ediv_mul hd₁_pos hd₂_pos hd12_dvd_t,
          Nat.cast_mul, Nat.div_div_eq_div_mul]
        ring
      rw [hcoeff, hinner, altAFunction_of_pos hm₁_pos]
      ring
    · simp only [hdn, ↓reduceIte]
  rw [← hlhs, hexp, hrhs]

/-- Ferrers-row decomposition for $Q_{m, t}(n)$ with $m > 0$ (`[NeZero m]`), $t \in \mathbb{Z}$,
and $n \in \mathbb{Z}/m\mathbb{Z}$:
$$Q_{m, t}(n) = \sum_{d \mid \gcd(m, t, n)} (-1)^{t(d + 1)/d}\,
A\!\left(\frac{m}{d}, \frac{t}{d}\right).$$ -/
theorem cycPartixCount_eq_sum_altAFunction {m : ℕ} [NeZero m] (t : ℤ) (n : ZMod m) :
    (cycPartixCount m t n : ℚ) =
      ∑ d ∈ (Int.gcd (Int.gcd m t) n.val).divisors,
        (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * altAFunction (m / d) (t / d) := by
  have hn : ((n.val : ℤ) : ZMod m) = n := by simp
  have h := cycPartixCount_int_eq_sum_altAFunction (NeZero.pos m) t n.val
  rwa [hn] at h

/-- Ferrers-row coefficient
$A^*_{m, t, d} = [d \mid m \land d \mid t]\, (-1)^{t(d+1)/d}\, A(m/d, t/d)$. -/
@[expose] def ferrersRowCoeff (m : ℕ) (t : ℤ) (d : ℕ) : ℚ :=
  if d ∣ m ∧ (d : ℤ) ∣ t then (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * altAFunction (m / d) (t / d)
  else 0

/-- Definitional unfolding of `ferrersRowCoeff`. -/
theorem ferrersRowCoeff_def (m : ℕ) (t : ℤ) (d : ℕ) :
    ferrersRowCoeff m t d =
      if d ∣ m ∧ (d : ℤ) ∣ t then
        (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * altAFunction (m / d) (t / d)
      else 0 := rfl

/-- In the range $0 < t < m$, the top coefficient $A^*_{m, t, m}$ vanishes. -/
theorem ferrersRowCoeff_self_of_lt {m : ℕ} {t : ℤ} (ht0 : 0 < t) (htm : t < m) :
    ferrersRowCoeff m t m = 0 := by
  have hnot : ¬ ((m : ℤ) ∣ t) := fun ⟨k, hk⟩ ↦ by
    have hk0 : k ≤ 0 := by nlinarith
    have hk1 : 1 ≤ k := by nlinarith
    omega
  simp [ferrersRowCoeff, hnot]

/-- Proper-divisor Ferrers-row expansions for $0 < t < m$:
$\binom{m}{t} = \sum_{d \mid m,\, d \ne m} \frac{m}{d} A^*_{m, t, d}$ and
$Q_{m, t}(n) = \sum_{d \mid m,\, d \ne m} [d \mid n]\, A^*_{m, t, d}$. -/
theorem properDivisors_ferrersRowCoeff {m : ℕ} [NeZero m] {t : ℤ} (ht0 : 0 < t) (htm : t < m)
    (n : ZMod m) :
    ((intChoose m t : ℚ) =
        ∑ d ∈ m.properDivisors, ((m / d : ℕ) : ℚ) * ferrersRowCoeff m t d) ∧
      ((cycPartixCount m t n : ℚ) =
        ∑ d ∈ m.properDivisors, if d ∣ n.val then ferrersRowCoeff m t d else 0) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hm_ne_t : ¬ (m ∣ Int.gcd m t) := fun h ↦ by
    have hm_dvd : (m : ℤ) ∣ t := (Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_right m t)
    obtain ⟨k, hk⟩ := hm_dvd
    have : 0 < k := by nlinarith
    nlinarith
  have hg_pos : 0 < Int.gcd m t := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hdvd : ((Int.gcd m t : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_left m t
    rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
    omega
  have hsub1 : (Int.gcd m t).divisors =
      m.properDivisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ t) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_properDivisors, hg_pos.ne', ne_eq,
      not_false_eq_true, and_true]
    refine ⟨fun hd ↦ ?_, fun ⟨⟨hdm, hlt⟩, hdt⟩ ↦ ?_⟩
    · have hdm : d ∣ m := Int.natCast_dvd_natCast.mp
        ((Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left m t))
      have hne : d ≠ m := fun h ↦ hm_ne_t (h ▸ hd)
      have hlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm_pos hdm) hne
      have hdt : (d : ℤ) ∣ t :=
        (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_right m t)
      exact ⟨⟨hdm, hlt⟩, hdt⟩
    · exact Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hdm) hdt
  have h1 : (intChoose m t : ℚ) =
      ∑ d ∈ m.properDivisors, ((m / d : ℕ) : ℚ) * ferrersRowCoeff m t d := by
    rw [intChoose_eq_sum_altAFunction hm_pos t, hsub1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdm : d ∣ m := (Nat.mem_properDivisors.mp hd).1
    by_cases hdt : (d : ℤ) ∣ t
    · simp [ferrersRowCoeff, hdm, hdt]
      ring
    · simp [ferrersRowCoeff, hdm, hdt]
  have h2 : (cycPartixCount m t n : ℚ) =
      ∑ d ∈ m.properDivisors, if d ∣ n.val then ferrersRowCoeff m t d else 0 := by
    have hg2_pos : 0 < Int.gcd (Int.gcd m t) (n.val : ℤ) := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have hdvd : ((Int.gcd (Int.gcd m t) (n.val : ℤ) : ℕ) : ℤ) ∣ ((Int.gcd m t : ℕ) : ℤ) :=
        Int.gcd_dvd_left _ _
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      omega
    have hsub2 :
        (Int.gcd (Int.gcd m t) (n.val : ℤ)).divisors =
          m.properDivisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ t ∧ d ∣ n.val) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_properDivisors, hg2_pos.ne', ne_eq,
        not_false_eq_true, and_true]
      refine ⟨fun hd ↦ ?_, fun ⟨⟨hdm, _⟩, hdt, hdn⟩ ↦ ?_⟩
      · have hdg : d ∣ Int.gcd m t :=
          Int.natCast_dvd_natCast.mp
            ((Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left _ _))
        have hdm : d ∣ m :=
          Int.natCast_dvd_natCast.mp
            ((Int.natCast_dvd_natCast.mpr hdg).trans (Int.gcd_dvd_left m t))
        have hne : d ≠ m := fun h ↦ hm_ne_t (h ▸ hdg)
        have hlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm_pos hdm) hne
        have hdt : (d : ℤ) ∣ t :=
          (Int.natCast_dvd_natCast.mpr hdg).trans (Int.gcd_dvd_right m t)
        have hdn : d ∣ n.val := Int.natCast_dvd_natCast.mp
          ((Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_right _ _))
        exact ⟨⟨hdm, hlt⟩, hdt, hdn⟩
      · exact Int.dvd_gcd
          (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hdm) hdt))
          (Int.natCast_dvd_natCast.mpr hdn)
    rw [cycPartixCount_eq_sum_altAFunction t n, hsub2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdm : d ∣ m := (Nat.mem_properDivisors.mp hd).1
    by_cases hdt : (d : ℤ) ∣ t <;> by_cases hdn : d ∣ n.val <;>
      simp [ferrersRowCoeff, hdm, hdt, hdn]
  exact ⟨h1, h2⟩

/-- Unit-residue identity $Q_{m, t}(1 \bmod m) = A(m, t)$ for all $m > 0$ and $t \in \mathbb{Z}$,
showing that $A(m, t)$ is always a non-negative integer. -/
theorem cycPartixCount_one_eq_altAFunction {m : ℕ} (hm : 0 < m) (t : ℤ) :
    (cycPartixCount m t (1 : ZMod m) : ℚ) = altAFunction m t := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := cycPartixCount_int_eq_sum_altAFunction hm t 1
  have hgcd : Int.gcd (Int.gcd m t) (1 : ℤ) = 1 := by simp
  have h1cast : ((1 : ℤ) : ZMod m) = (1 : ZMod m) := by simp
  rw [hgcd, h1cast, Nat.divisors_one, Finset.sum_singleton] at h
  have hexp : (-1 : ℚ) ^ (t * 2) = 1 := by
    rw [mul_comm t 2, zpow_mul]
    norm_num
  simpa [hexp] using h

/-- Non-negativity $A(m, t) \ge 0$ for all $m \in \mathbb{N}$ and $t \in \mathbb{Z}$. -/
theorem altAFunction_nonneg (m : ℕ) (t : ℤ) : 0 ≤ altAFunction m t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [altAFunction_zero_left]
  · rw [← cycPartixCount_one_eq_altAFunction hm t]
    exact Nat.cast_nonneg _

/-- Basic properties of $A(m, t)$ for $m > 0$:
1. $A(m, t) \ge 0$ for all $t \in \mathbb{Z}$;
2. $A(m, 0) = [m = 1]$;
3. $A(m, m) = [m \in \{1, 2\}]$;
4. $A(m, t) = 0$ whenever $t > m$. -/
theorem altAFunction_props {m : ℕ} (hm : 0 < m) :
    (∀ t : ℤ, 0 ≤ altAFunction m t) ∧
      (altAFunction m 0 = if m = 1 then 1 else 0) ∧
      (altAFunction m m = if m = 1 ∨ m = 2 then 1 else 0) ∧
      (∀ t : ℤ, (m : ℤ) < t → altAFunction m t = 0) :=
  ⟨fun t ↦ altAFunction_nonneg m t,
   altAFunction_zero_right hm,
   altAFunction_self hm,
   fun _ ht ↦ altAFunction_eq_zero_of_lt hm ht⟩

/-- Strict positivity $Q_{m, t}(1 \bmod m) \ge 1$ for all $0 < t < m$: constructively exhibits a
$t$-element subset of $\mathbb{Z}/m\mathbb{Z}$ summing to $1$. -/
theorem one_le_cycPartixCount_one {m t : ℕ} (ht0 : 0 < t) (htm : t < m) :
    1 ≤ cycPartixCount m t (1 : ZMod m) := by
  have hm : 0 < m := ht0.trans htm
  have : NeZero m := ⟨hm.ne'⟩
  rw [cycPartixCount_nat, Finset.one_le_card]
  let S₀ : Finset (ZMod m) := (Finset.range t).image (Nat.cast : ℕ → ZMod m)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod m) (Finset.range t : Set ℕ) := by
    intro a ha b hb heq
    have ha_lt : a < m := (Finset.mem_range.mp ha).trans htm
    have hb_lt : b < m := (Finset.mem_range.mp hb).trans htm
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
  have hS₀_card : S₀.card = t := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  let r : ℕ := ((1 : ZMod m) - S₀.sum id).val
  have hr_lt : r < m := ZMod.val_lt _
  have hr_mod : (r : ZMod m) = 1 - S₀.sum id := ZMod.natCast_zmod_val _
  rcases eq_or_ne r 0 with hr0 | hr_ne0
  · refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      hS₀_card⟩, ?_⟩⟩
    have hz : (1 : ZMod m) - S₀.sum id = 0 := by rw [← hr_mod, hr0, Nat.cast_zero]
    exact (sub_eq_zero.mp hz).symm
  · by_cases hle : r ≤ m - t
    · let y : ZMod m := ((t - 1 : ℕ) : ZMod m)
      let b : ZMod m := ((t - 1 + r : ℕ) : ZMod m)
      have hy_mem : y ∈ S₀ := by
        simp only [S₀, Finset.mem_image, Finset.mem_range]
        exact ⟨t - 1, by omega, rfl⟩
      have hb_not : b ∉ S₀ := by
        intro hmem
        simp only [S₀, Finset.mem_image, Finset.mem_range] at hmem
        rcases hmem with ⟨a, ha, heq⟩
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (ha.trans htm), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      have hb_not_erase : b ∉ S₀.erase y := fun h ↦ hb_not (Finset.erase_subset y S₀ h)
      let S := insert b (S₀.erase y)
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩⟩
      · rw [Finset.card_insert_of_notMem hb_not_erase, Finset.card_erase_of_mem hy_mem,
          hS₀_card, Nat.sub_add_cancel ht0]
      · rw [Finset.sum_insert hb_not_erase, Finset.sum_erase_eq_sub hy_mem]
        simp only [id_eq]
        have hb_eq : b = y + (r : ZMod m) := by simp [y, b, Nat.cast_add]
        rw [hb_eq, hr_mod, show S₀.sum id = ∑ x ∈ S₀, x from rfl]
        ring
    · let y : ZMod m := ((m - 1 - r : ℕ) : ZMod m)
      let b : ZMod m := ((m - 1 : ℕ) : ZMod m)
      have hy_lt_t : m - 1 - r < t := by omega
      have hy_mem : y ∈ S₀ := by
        simp only [S₀, Finset.mem_image, Finset.mem_range]
        exact ⟨m - 1 - r, hy_lt_t, rfl⟩
      have hb_not : b ∉ S₀ := by
        intro hmem
        simp only [S₀, Finset.mem_image, Finset.mem_range] at hmem
        rcases hmem with ⟨a, ha, heq⟩
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (ha.trans htm), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      have hb_not_erase : b ∉ S₀.erase y := fun h ↦ hb_not (Finset.erase_subset y S₀ h)
      let S := insert b (S₀.erase y)
      refine ⟨S, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩⟩
      · rw [Finset.card_insert_of_notMem hb_not_erase, Finset.card_erase_of_mem hy_mem,
          hS₀_card, Nat.sub_add_cancel ht0]
      · rw [Finset.sum_insert hb_not_erase, Finset.sum_erase_eq_sub hy_mem]
        simp only [id_eq]
        have hsum_cast : (m - 1 - r) + r = m - 1 := by omega
        have hb_eq : b = y + (r : ZMod m) := by
          dsimp only [y, b]
          rw [← Nat.cast_add, hsum_cast]
        rw [hb_eq, hr_mod, show S₀.sum id = ∑ x ∈ S₀, x from rfl]
        ring

/-- Strict positivity $A(m, t) \ge 1$ whenever $0 < t < m$. -/
theorem one_le_altAFunction {m t : ℕ} (ht0 : 0 < t) (htm : t < m) :
    1 ≤ altAFunction m t := by
  rw [← cycPartixCount_one_eq_altAFunction (ht0.trans htm) (t : ℤ)]
  exact_mod_cast one_le_cycPartixCount_one ht0 htm

/-- Equality $Q_{m, t}(n_1) = Q_{m, t}(n_2)$ whenever $\gcd(m, t, n_1) = \gcd(m, t, n_2)$. -/
theorem cycPartixCount_eq_of_gcd_eq {m : ℕ} [NeZero m] (t : ℤ) {n₁ n₂ : ZMod m}
    (h : Nat.gcd (Int.gcd m t) n₁.val = Nat.gcd (Int.gcd m t) n₂.val) :
    cycPartixCount m t n₁ = cycPartixCount m t n₂ := by
  have hQ : (cycPartixCount m t n₁ : ℚ) = (cycPartixCount m t n₂ : ℚ) := by
    rw [cycPartixCount_eq_sum_altAFunction t n₁, cycPartixCount_eq_sum_altAFunction t n₂]
    have hgcd_eq : Int.gcd (Int.gcd m t) (n₁.val : ℤ) = Int.gcd (Int.gcd m t) (n₂.val : ℤ) := by
      rw [int_gcd_gcd_eq_nat_gcd_three, int_gcd_gcd_eq_nat_gcd_three, Int.natAbs_natCast,
        Int.natAbs_natCast, h]
    rw [hgcd_eq]
  exact Nat.cast_injective hQ

/-- Left-right symmetry $Q_{m, t}(-n) = Q_{m, t}(n)$ for all $m \in \mathbb{N}$, $t \in \mathbb{Z}$,
and $n \in \mathbb{Z}/m\mathbb{Z}$. -/
theorem cycPartixCount_neg (m : ℕ) (t : ℤ) (n : ZMod m) :
    cycPartixCount m t (-n) = cycPartixCount m t n := by
  cases m with
  | zero => simp
  | succ k =>
    by_cases ht : 0 ≤ t
    · rw [cycPartixCount_def, cycPartixCount_def]
      simp only [ht, ↓reduceIte]
      refine Finset.card_bij (fun S _ ↦ S.image (-·)) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective S neg_injective, hS.1.2]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]
          have : (∑ x ∈ S, id (-x)) = -(S.sum id) := by
            simp only [id_eq]
            rw [Finset.sum_neg_distrib]
          rw [this, hS.2, neg_neg]
      · intro S₁ _ S₂ _ heq
        exact Finset.image_injective neg_injective heq
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        refine ⟨T.image (-·), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective T neg_injective, hT.1.2]⟩,
          ?_⟩, ?_⟩
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]
          have : (∑ x ∈ T, id (-x)) = -(T.sum id) := by
            simp only [id_eq]
            rw [Finset.sum_neg_distrib]
          rw [this, hT.2]
        · ext x
          simp only [Finset.mem_image, exists_exists_and_eq_and, neg_neg]
          exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    · have htneg : t < 0 := not_le.mp ht
      simp [htneg]

/-- Counterexample at $m = 4, t = 2, n = 0$ showing that replacing the inner divisor range
$d_2 \mid (m / d_1, t / d_1)$ by $d_2 \mid (m / d_1, t)$ admits $d_1 = 2, d_2 = 2$ with
$4 \nmid 2$ and yields $1/2 \ne 1 = Q_{4, 2}(0)$. -/
theorem modPartixFuncNewForm_proof_display_ne :
    (2 ∈ (Int.gcd 4 2).divisors ∧ 2 ∈ (Int.gcd (4 / 2) 2).divisors ∧ ¬ ((2 * 2 : ℤ) ∣ (2 : ℤ))) ∧
      (cycPartixCount 4 2 (0 : ZMod 4) : ℚ) ≠
        ∑ d₁ ∈ (Int.gcd 4 2).divisors,
          if (d₁ : ℤ) ∣ 0 then
            ((d₁ : ℚ) / 4) * ∑ d₂ ∈ (Int.gcd (4 / d₁) 2).divisors,
              (μ d₂ : ℚ) * (-1 : ℚ) ^ ((2 : ℤ) * (((d₁ * d₂ : ℕ) : ℤ) + 1) / (d₁ * d₂)) *
                (intChoose (4 / (d₁ * d₂)) (2 / ((d₁ * d₂ : ℕ) : ℤ)) : ℚ)
          else 0 := by
  have h1 : 2 ∈ (Int.gcd 4 2).divisors := by decide
  have h2 : 2 ∈ (Int.gcd (4 / 2) 2).divisors := by decide
  have h3 : ¬ ((2 * 2 : ℤ) ∣ (2 : ℤ)) := by decide
  have hlhs : cycPartixCount 4 2 (0 : ZMod 4) = 1 := by decide
  have hdiv : (Int.gcd 4 2).divisors = {1, 2} := by decide
  have hdiv1 : (Int.gcd (4 / ((1 : ℕ) : ℤ)) 2).divisors = {1, 2} := by decide
  have hdiv2 : (Int.gcd (4 / ((2 : ℕ) : ℤ)) 2).divisors = {1, 2} := by decide
  have hmu1 : μ 1 = 1 := by simp
  have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hc42 : intChoose (4 / (1 * 1)) (2 / ((1 * 1 : ℕ) : ℤ)) = 6 := by decide
  have hc21 : intChoose (4 / (1 * 2)) (2 / ((1 * 2 : ℕ) : ℤ)) = 2 := by decide
  have hc10 : intChoose (4 / (2 * 2)) (2 / ((2 * 2 : ℕ) : ℤ)) = 1 := by decide
  refine ⟨⟨h1, h2, h3⟩, ?_⟩
  rw [hlhs, hdiv, Finset.sum_pair (by decide)]
  simp only [dvd_zero, ↓reduceIte]
  rw [hdiv1, hdiv2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hmu1, hmu2, hc42, hc21, hc10]
  norm_num

end Papers.arxiv_1906_00366
