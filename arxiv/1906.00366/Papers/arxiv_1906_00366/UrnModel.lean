module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven S Poon, "Partition function of the cyclic group", arXiv:1906.00366,
https://arxiv.org/abs/1906.00366. Original paper copyright (c) 2019 The author. Released under
the CC BY license (International 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_1906_00366.MainFormula

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Urn Probability Model for Cyclic Group Partitions

This module formalizes Section 3.1 of `stevenspoon2019partition.tex` (`arXiv:1906.00366`):
drawing $t$ numbered balls without replacement from $\{0, \dots, m - 1\}$ yields probability
$Q_{m,t}(n) / \binom{m}{t}$ for the modular sum residue $n \in \mathbb{Z}/m\mathbb{Z}$,
formalized both as exact finset ratios and via Mathlib's `PMF`
(`Papers.arxiv_1906_00366.urnSumPMF`), including the derivation of
$\sum_{n \in \mathbb{Z}/m\mathbb{Z}} Q_{m,t}(n) = \binom{m}{t}$ from Theorem 1 and
$\sum_{n \in \mathbb{Z}/d\mathbb{Z}} c_d(n) = [d = 1]$.

## Main declarations

- `Papers.arxiv_1906_00366.urnDraws`, `Papers.arxiv_1906_00366.urnDraws_def`,
  `Papers.arxiv_1906_00366.mem_urnDraws_iff`, `Papers.arxiv_1906_00366.card_urnDraws`,
  `Papers.arxiv_1906_00366.urnDraws_nonempty`.
- `Papers.arxiv_1906_00366.card_urnDraws_filter_sum_eq`,
  `Papers.arxiv_1906_00366.card_urnDraws_filter_zmod_sum_eq_add`,
  `Papers.arxiv_1906_00366.card_urnDraws_filter_zmod_sum_eq`.
- `Papers.arxiv_1906_00366.sum_zmod_intRamanujanSum_of_dvd`,
  `Papers.arxiv_1906_00366.sum_cycPartixCount_eq_choose_of_ramanujanSum`.
- `Papers.arxiv_1906_00366.urnDrawPMF`, `Papers.arxiv_1906_00366.urnDrawPMF_apply`,
  `Papers.arxiv_1906_00366.urnSumPMF`, `Papers.arxiv_1906_00366.urnSumPMF_def`,
  `Papers.arxiv_1906_00366.urnSumPMF_apply`, `Papers.arxiv_1906_00366.urnSumPMF_toReal`,
  `Papers.arxiv_1906_00366.urnDraw_prob_rat`.

## Source correspondence

Corresponds to `stevenspoon2019partition.tex`
(`arXiv:1906.00366`):

- , , :
  Section 3.1 urn model, modular residue count, Ramanujan-sum normalization, and `PMF`
  distribution.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1906_00366

open scoped ENNReal

private lemma int_gcd_dvd_left_nat (m d : ℕ) (t : ℤ) (hd : d ∈ (Int.gcd m t).divisors) :
    d ∣ m :=
  Int.natCast_dvd_natCast.mp
    ((Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hd)).trans (Int.gcd_dvd_left m t))

/-! ### Section 3.1: Urn Model and Probability Distribution -/

/-- Sample space of uniform $t$-ball draws without replacement: all $t$-element subsets of
$\{0, 1, \dots, m - 1\}$. -/
@[expose] def urnDraws (m t : ℕ) : Finset (Finset ℕ) :=
  (Finset.range m).powersetCard t

/-- Definitional unfolding of `urnDraws`. -/
theorem urnDraws_def (m t : ℕ) :
    urnDraws m t = (Finset.range m).powersetCard t := rfl

@[simp, grind =]
theorem mem_urnDraws_iff {m t : ℕ} {S : Finset ℕ} :
    S ∈ urnDraws m t ↔ S ⊆ Finset.range m ∧ S.card = t :=
  Finset.mem_powersetCard

/-- The number of $t$-ball draws from an $m$-ball urn is $\binom{m}{t}$. -/
@[simp]
theorem card_urnDraws (m t : ℕ) : (urnDraws m t).card = m.choose t := by
  simp [urnDraws]

/-- Whenever $t \le m$, the urn sample space `urnDraws m t` is nonempty. -/
theorem urnDraws_nonempty {m t : ℕ} (ht : t ≤ m) : (urnDraws m t).Nonempty := by
  rw [← Finset.card_pos, card_urnDraws]
  exact Nat.choose_pos ht

/-- Exact partition count of urn draws with integer sum `k`: for $m > 0$, draws without `0` are
counted by $q_{m-1, t}(k)$ and draws containing `0` by $q_{m-1, t-1}(k)$. -/
theorem card_urnDraws_filter_sum_eq {m : ℕ} (hm : 0 < m) (t k : ℕ) :
    ((urnDraws m t).filter (fun S ↦ S.sum id = k)).card =
      intPartixCount ((m : ℤ) - 1) t k + intPartixCount ((m : ℤ) - 1) (t - 1) k := by
  have hm1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
  have hsub0 : ((urnDraws m t).filter (fun S ↦ S.sum id = k)) =
      ((urnDraws m t).filter (fun S ↦ S.sum id = k)).filter (fun S ↦ 0 ∉ S) ∪
      ((urnDraws m t).filter (fun S ↦ S.sum id = k)).filter (fun S ↦ 0 ∈ S) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint
      (((urnDraws m t).filter (fun S ↦ S.sum id = k)).filter (fun S ↦ 0 ∉ S))
      (((urnDraws m t).filter (fun S ↦ S.sum id = k)).filter (fun S ↦ 0 ∈ S)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hnot0 :
      (((urnDraws m t).filter (fun S ↦ S.sum id = k)).filter (fun S ↦ 0 ∉ S)).card =
        intPartixCount ((m : ℤ) - 1) t k := by
    rw [hm1, intPartixCount_nat_eq_card_powersetCard]
    congr 1
    ext S
    simp only [urnDraws, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      Finset.mem_range, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨hsub, hcard⟩, hsum⟩, h0⟩
      refine ⟨⟨fun x hx ↦ ?_, hcard⟩, hsum⟩
      have hxm := hsub hx
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      omega
    · rintro ⟨⟨hsub, hcard⟩, hsum⟩
      refine ⟨⟨⟨fun x hx ↦ by have := hsub hx; omega, hcard⟩, hsum⟩, ?_⟩
      intro h0
      have := hsub h0
      omega
  have hmem0 :
      (((urnDraws m t).filter (fun S ↦ S.sum id = k)).filter (fun S ↦ 0 ∈ S)).card =
        intPartixCount ((m : ℤ) - 1) (t - 1) k := by
    rcases t with _ | t'
    · rw [Nat.cast_zero, zero_sub, intPartixCount_of_mid_neg _ (by omega : (-1 : ℤ) < 0),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS
      rw [Finset.mem_filter, urnDraws_def, Finset.powersetCard_zero, Finset.mem_singleton] at hS
      rw [hS.1]
      exact Finset.notMem_empty 0
    · have ht1 : ((t' + 1 : ℕ) : ℤ) - 1 = (t' : ℤ) := by push_cast; ring
      rw [hm1, ht1, intPartixCount_nat_eq_card_powersetCard]
      refine Finset.card_bij (fun S _ ↦ S.erase 0) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_filter, mem_urnDraws_iff] at hS
        have hsub : S.erase 0 ⊆ Finset.Icc 1 (m - 1) := fun x hx ↦ by
          rcases Finset.mem_erase.mp hx with ⟨hx0, hxS⟩
          have hxm := Finset.mem_range.mp (hS.1.1.1 hxS)
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx0, by omega⟩
        have hcard : (S.erase 0).card = t' := by
          rw [Finset.card_erase_of_mem hS.2, hS.1.1.2, Nat.add_sub_cancel]
        have hsum : (S.erase 0).sum id = k := by
          have hser := Finset.add_sum_erase S id hS.2
          simp only [id_eq, zero_add] at hser
          exact hser.trans hS.1.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hsum⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (Finset.mem_filter.mp hS₁).2
        have h2 := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        have h0not : 0 ∉ T := fun h0 ↦ by
          have := (Finset.mem_Icc.mp (hT.1.1 h0)).1
          omega
        refine ⟨insert 0 T, ?_, Finset.erase_insert h0not⟩
        have hsub : insert 0 T ⊆ Finset.range m := Finset.insert_subset_iff.mpr
          ⟨Finset.mem_range.mpr hm, fun x hx ↦
            Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp (hT.1.1 hx)).2; omega)⟩
        have hcard : (insert 0 T).card = t' + 1 := by
          rw [Finset.card_insert_of_notMem h0not, hT.1.2]
        have hsum : (insert 0 T).sum id = k := by
          rw [Finset.sum_insert h0not, id_eq, zero_add]
          exact hT.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_urnDraws_iff.mpr ⟨hsub, hcard⟩, hsum⟩, Finset.mem_insert_self 0 T⟩
  rw [hsub0, Finset.card_union_of_disjoint hdisj, hnot0, hmem0]

/-- Convolution count for urn draws with residue $n \in \mathbb{Z}/m\mathbb{Z}$:
$$|\{S \in \binom{\{0, \dots, m - 1\}}{t} : \sum S \equiv n \pmod m\}|
  = Q^*_{m, t}(n) + Q^*_{m, t - 1}(n).$$ -/
theorem card_urnDraws_filter_zmod_sum_eq_add {m : ℕ} [NeZero m] (t : ℕ) (n : ZMod m) :
    ((urnDraws m t).filter (fun S ↦ ((S.sum id : ℕ) : ZMod m) = n)).card =
      modPartixStarCount m t n + modPartixStarCount m (t - 1) n := by
  have hm_pos : 0 < m := NeZero.pos m
  have hpart :
      ((urnDraws m t).filter (fun S ↦ ((S.sum id : ℕ) : ZMod m) = n)) =
        (Finset.range m).biUnion
          (fun j ↦ (urnDraws m t).filter (fun S ↦ S.sum id = m * j + n.val)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hS, hmod⟩
      have hSsub := (mem_urnDraws_iff.mp hS).1
      have hsum_lt : S.sum id < m * m := by
        calc S.sum id ≤ (Finset.range m).sum id := Finset.sum_le_sum_of_subset hSsub
          _ = m * (m - 1) / 2 := by simpa [id_eq] using Finset.sum_range_id m
          _ < m * m := by
            rcases m with _ | m'
            · exact absurd rfl (NeZero.ne 0)
            · have h1 : (m' + 1) * m' < 2 * ((m' + 1) * (m' + 1)) := by nlinarith
              rw [Nat.add_sub_cancel]
              omega
      have hval : S.sum id % m = n.val := by
        have h1 := congrArg ZMod.val hmod
        rwa [ZMod.val_natCast] at h1
      refine ⟨S.sum id / m, ?_, hS, by rw [← hval, Nat.div_add_mod]⟩
      exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_div_le (S.sum id) m).trans_lt hsum_lt)
    · rintro ⟨j, _, hS, hsum⟩
      refine ⟨hS, ?_⟩
      apply ZMod.val_injective m
      rw [ZMod.val_natCast, hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt n.val_lt]
  have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint
      (fun j ↦ (urnDraws m t).filter (fun S ↦ S.sum id = m * j + n.val)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S h1 h2
    have heq : m * j₁ + n.val = m * j₂ + n.val :=
      (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    exact hne (Nat.mul_left_cancel hm_pos (Nat.add_right_cancel heq))
  rw [hpart, Finset.card_biUnion hdisj]
  simp_rw [card_urnDraws_filter_sum_eq hm_pos, Finset.sum_add_distrib, modPartixStarCount_def,
    ite_eq_right hm_pos.ne']
  congr 1

/-- Total count of $t$-element urn draws from $\{0, \dots, m - 1\}$ with sum congruent to
$n \pmod m$: equals $Q_{m, t}(n)$. -/
theorem card_urnDraws_filter_zmod_sum_eq {m : ℕ} [NeZero m] (t : ℕ) (n : ZMod m) :
    ((urnDraws m t).filter (fun S ↦ ((S.sum id : ℕ) : ZMod m) = n)).card =
      cycPartixCount m t n := by
  rw [card_urnDraws_filter_zmod_sum_eq_add, add_comm,
    cycPartixCount_eq_add_modPartixStarCount (NeZero.pos m)]

/-- Sum of Ramanujan sums over $\mathbb{Z}/m\mathbb{Z}$ for $d \mid m$:
$$\sum_{n \in \mathbb{Z}/m\mathbb{Z}} c_d(n) = [d = 1]\, m.$$ -/
theorem sum_zmod_intRamanujanSum_of_dvd {m d : ℕ} [NeZero m] (hd : d ∣ m) :
    ∑ n : ZMod m, ZMod.intRamanujanSum d n.val = if d = 1 then (m : ℤ) else 0 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hrange :
      ∑ n : ZMod m, ZMod.intRamanujanSum d n.val =
        ∑ j ∈ Finset.range m, ZMod.intRamanujanSum d j :=
    Finset.sum_bij (fun n _ ↦ n.val) (fun n _ ↦ Finset.mem_range.mpr n.val_lt)
      (fun _ _ _ _ h ↦ ZMod.val_injective m h)
      (fun j hj ↦ ⟨(j : ZMod m), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
      (fun _ _ ↦ rfl)
  have hprod :
      ∑ j ∈ Finset.range m, ZMod.intRamanujanSum d j =
        ((m / d : ℕ) : ℤ) * ∑ r ∈ Finset.range d, ZMod.intRamanujanSum d r := by
    conv_lhs => rw [← Nat.div_mul_cancel hd]
    have hbij :
        ∑ j ∈ Finset.range (m / d * d), ZMod.intRamanujanSum d j =
          ∑ p ∈ Finset.range (m / d) ×ˢ Finset.range d,
            ZMod.intRamanujanSum d ((p.1 * d + p.2 : ℕ) : ℤ) := by
      symm
      refine Finset.sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * d + p.2)
        (fun p hp ↦ by
          rcases Finset.mem_product.mp hp with ⟨hq, hr⟩
          rw [Finset.mem_range] at hq hr ⊢
          nlinarith)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          rcases Finset.mem_product.mp hp₁ with ⟨_, hr₁⟩
          rcases Finset.mem_product.mp hp₂ with ⟨_, hr₂⟩
          rw [Finset.mem_range] at hr₁ hr₂
          have hq : p₁.1 = p₂.1 := by
            have h1 := congrArg (· / d) heq
            rw [Nat.mul_comm p₁.1 d, Nat.mul_comm p₂.1 d, Nat.mul_add_div hd_pos,
              Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂] at h1
            omega
          have hr : p₁.2 = p₂.2 := by
            have h2 := congrArg (· % d) heq
            rw [Nat.mul_comm p₁.1 d, Nat.mul_comm p₂.1 d, Nat.mul_add_mod, Nat.mul_add_mod,
              Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h2
            exact h2
          exact Prod.ext hq hr)
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          refine ⟨(j / d, j % d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt j hd_pos)⟩, ?_⟩
          · exact Nat.div_lt_of_lt_mul (by linarith)
          · rw [mul_comm, Nat.div_add_mod])
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_product]
    have hinner : ∀ q : ℕ,
        ∑ r ∈ Finset.range d, ZMod.intRamanujanSum d ((q * d + r : ℕ) : ℤ) =
          ∑ r ∈ Finset.range d, ZMod.intRamanujanSum d r := by
      intro q
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have harg : ((q * d + r : ℕ) : ℤ) = (r : ℤ) + (q : ℤ) * (d : ℤ) := by
        push_cast; ring
      rw [harg, ZMod.intRamanujanSum_add_mul_right]
    simp_rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_d : ∑ r ∈ Finset.range d, ZMod.intRamanujanSum d r = if d = 1 then 1 else 0 := by
    have hC : ((∑ r ∈ Finset.range d, ZMod.intRamanujanSum d r : ℤ) : ℂ) =
        ((if d = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) := by
      push_cast
      have h1 :
          ∑ r ∈ Finset.range d, (ZMod.intRamanujanSum d r : ℂ) =
            ∑ r : ZMod d, ZMod.ramanujanSum d r := by
        refine Finset.sum_bij (fun r _ ↦ (r : ZMod d)) (fun _ _ ↦ Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ heq ↦ by
            have hval := congrArg ZMod.val heq
            rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
              ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] at hval)
          (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩)
          (fun r _ ↦ (ZMod.ramanujanSum_natCast_eq_intRamanujanSum d r).symm)
      rw [h1, ZMod.sum_ramanujanSum]
    exact Int.cast_injective hC
  rw [hrange, hprod, hsum_d]
  split_ifs with hd1
  · subst hd1
    simp
  · simp

/-- Normalization identity $\sum_{n \in \mathbb{Z}/m\mathbb{Z}} Q_{m, t}(n) = \binom{m}{t}$
derived via `sum_zmod_intRamanujanSum_of_dvd`. -/
theorem sum_cycPartixCount_eq_choose_of_ramanujanSum (m : ℕ) [NeZero m] (t : ℤ) :
    ∑ n : ZMod m, cycPartixCount m t n = intChoose m t := by
  have hm_pos : 0 < m := NeZero.pos m
  have hg_pos : 0 < Int.gcd m t := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hdvd : ((Int.gcd m t : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_left m t
    rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
    omega
  have hQ : (∑ n : ZMod m, (cycPartixCount m t n : ℚ)) = (intChoose m t : ℚ) := by
    simp_rw [cycPartixCount_eq_ramanujanSum hm_pos t]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner :
        ∑ d ∈ (Int.gcd m t).divisors, ∑ n : ZMod m,
          (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * (intChoose (m / d) (t / d) : ℚ) *
            (ZMod.intRamanujanSum d n.val : ℚ) =
          (-1 : ℚ) ^ (t * (1 + 1) / 1) * (intChoose m t : ℚ) * (m : ℚ) := by
      have hterm : ∀ d ∈ (Int.gcd m t).divisors,
          (∑ n : ZMod m, (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) *
            (intChoose (m / d) (t / d) : ℚ) * (ZMod.intRamanujanSum d n.val : ℚ)) =
            if d = 1 then (-1 : ℚ) ^ (t * (1 + 1) / 1) * (intChoose m t : ℚ) * (m : ℚ)
            else 0 := by
        intro d hd
        have hdm : d ∣ m := int_gcd_dvd_left_nat m d t hd
        rw [← Finset.mul_sum, ← Int.cast_sum, sum_zmod_intRamanujanSum_of_dvd hdm]
        split_ifs with hd1
        · subst hd1
          simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have h1 : (1 : ℕ) ∈ (Int.gcd m t).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hg_pos.ne'⟩
      simp [h1]
    rw [hinner]
    have hpow : (-1 : ℚ) ^ (t * (1 + 1) / 1) = 1 := by
      rw [Int.ediv_one, show (1 + 1 : ℤ) = 2 from rfl, mul_comm, zpow_mul]
      norm_num
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [hpow, one_mul]
    field_simp [hm_ne]
  exact_mod_cast hQ

/-- Uniform probability distribution over the $t$-ball urn sample space `urnDraws m t` for
$t \le m$. -/
@[expose] noncomputable def urnDrawPMF (m t : ℕ) (ht : t ≤ m) : PMF (Finset ℕ) :=
  PMF.ofFinset (fun S ↦ if S ∈ urnDraws m t then ((m.choose t : ℝ≥0∞))⁻¹ else 0)
    (urnDraws m t)
    (by
      have hcard_ne : (m.choose t : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
      have hcard_top : (m.choose t : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      calc ∑ S ∈ urnDraws m t, (if S ∈ urnDraws m t then ((m.choose t : ℝ≥0∞))⁻¹ else 0)
          = ∑ _S ∈ urnDraws m t, ((m.choose t : ℝ≥0∞))⁻¹ :=
            Finset.sum_congr rfl fun S hS ↦ by simp [hS]
        _ = (m.choose t : ℝ≥0∞) * ((m.choose t : ℝ≥0∞))⁻¹ := by
            rw [Finset.sum_const, card_urnDraws, nsmul_eq_mul]
        _ = 1 := ENNReal.mul_inv_cancel hcard_ne hcard_top)
    (fun S hS ↦ by simp [hS])

/-- Definitional evaluation of `urnDrawPMF`. -/
@[simp]
theorem urnDrawPMF_apply (m t : ℕ) (ht : t ≤ m) (S : Finset ℕ) :
    urnDrawPMF m t ht S = if S ∈ urnDraws m t then ((m.choose t : ℝ≥0∞))⁻¹ else 0 := by
  simp [urnDrawPMF]

/-- Pushforward `PMF` of the modular urn sum $N' = (\sum_{a \in S} a) \bmod m$ on
$\mathbb{Z}/m\mathbb{Z}$ for $t \le m$. -/
@[expose] noncomputable def urnSumPMF (m t : ℕ) (ht : t ≤ m) : PMF (ZMod m) :=
  (urnDrawPMF m t ht).map (fun S ↦ ((S.sum id : ℕ) : ZMod m))

/-- Definitional unfolding of `urnSumPMF`. -/
theorem urnSumPMF_def (m t : ℕ) (ht : t ≤ m) :
    urnSumPMF m t ht = (urnDrawPMF m t ht).map (fun S ↦ ((S.sum id : ℕ) : ZMod m)) := rfl

/-- Probability mass of $n \in \mathbb{Z}/m\mathbb{Z}$ under `urnSumPMF m t ht`: equals
$Q_{m, t}(n) / \binom{m}{t}$ in `ℝ≥0∞`. -/
theorem urnSumPMF_apply (m t : ℕ) [NeZero m] (ht : t ≤ m) (n : ZMod m) :
    urnSumPMF m t ht n = (cycPartixCount m t n : ℝ≥0∞) / (m.choose t : ℝ≥0∞) := by
  rw [urnSumPMF_def, PMF.map_apply]
  have htsum :
      (∑' a : Finset ℕ,
          if n = ((a.sum id : ℕ) : ZMod m) then urnDrawPMF m t ht a else 0) =
        ∑ S ∈ urnDraws m t,
          if n = ((S.sum id : ℕ) : ZMod m) then ((m.choose t : ℝ≥0∞))⁻¹ else 0 := by
    rw [tsum_eq_sum (s := urnDraws m t)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      simp [hS]
    · intro S hS
      simp [hS]
  trans ∑ S ∈ urnDraws m t,
      if n = ((S.sum id : ℕ) : ZMod m) then ((m.choose t : ℝ≥0∞))⁻¹ else 0
  · convert htsum
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hfilt :
        (urnDraws m t).filter (fun S ↦ n = ((S.sum id : ℕ) : ZMod m)) =
          (urnDraws m t).filter (fun S ↦ ((S.sum id : ℕ) : ZMod m) = n) := by
      ext S
      simp only [Finset.mem_filter, eq_comm]
    rw [hfilt, card_urnDraws_filter_zmod_sum_eq]

/-- Real-valued urn probability $\mathbb{P}(N' = n) = Q_{m, t}(n) / \binom{m}{t}$ in
$\mathbb{R}$. -/
theorem urnSumPMF_toReal (m t : ℕ) [NeZero m] (ht : t ≤ m) (n : ZMod m) :
    (urnSumPMF m t ht n).toReal = (cycPartixCount m t n : ℝ) / (m.choose t : ℝ) := by
  rw [urnSumPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Elementary rational-ratio urn probability over `urnDraws m t`, with explicit
denominator-positivity guard $0 < |\{S\}|$. -/
theorem urnDraw_prob_rat (m t : ℕ) [NeZero m] (ht : t ≤ m) (n : ZMod m) :
    0 < (urnDraws m t).card ∧
      (((urnDraws m t).filter (fun S ↦ ((S.sum id : ℕ) : ZMod m) = n)).card : ℚ) /
          ((urnDraws m t).card : ℚ) =
        (cycPartixCount m t n : ℚ) / (m.choose t : ℚ) := by
  refine ⟨?_, ?_⟩
  · rw [card_urnDraws]
    exact Nat.choose_pos ht
  · rw [card_urnDraws_filter_zmod_sum_eq, card_urnDraws]

/-! ### Non-vacuity check -/

example :
    (((urnDraws 6 2).filter (fun S ↦ ((S.sum id : ℕ) : ZMod 6) = 1)).card : ℚ) /
        ((urnDraws 6 2).card : ℚ) = 3 / 15 := by
  rw [(urnDraw_prob_rat 6 2 (by decide) 1).2]
  have hq : cycPartixCount 6 ((2 : ℕ) : ℤ) 1 = 3 := by decide
  have hc : (6 : ℕ).choose 2 = 15 := by decide
  rw [hq, hc]
  norm_num

end Papers.arxiv_1906_00366
