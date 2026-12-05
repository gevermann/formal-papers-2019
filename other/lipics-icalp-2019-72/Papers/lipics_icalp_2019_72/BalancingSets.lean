module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Hrubeš, Sivaramakrishnan Natarajan
   Ramamoorthy, Anup Rao, and Amir Yehudayoff, "Lower Bounds on Balancing Sets and Depth-2
   Threshold Circuits", lipics-icalp-2019-72, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.72.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2019_72.PolynomialDegree
public import Papers.lipics_icalp_2019_72.PrimeGaps
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing Set Families: Exact and General Bounds

This module formalizes Section 4 of Hrubeš, Natarajan Ramamoorthy, Rao, and Yehudayoff
(ICALP 2019), establishing upper and lower bounds for balancing set families (`IsBalancingFamily`,
`balancingNum` = $\mathrm{B}(n)$):

- Lemma 16 (`lemma16_upper_bound_div_four`, `lemma16_upper_bound_even`)
- Theorem 3 (`theorem3_balancingNum_two_mul_prime`): $\mathrm{B}(2p) = p$ for prime $p$.
- Lemma 17 (`lemma17_general_degree_lower_bound`): general polynomial-degree lower bound
  using the largest prime $\mu(n/2) \le n/2$.
- Probabilistic alteration lemma (`exists_subset_avoiding_large_intersections`),
  Claim 18 (`claim18_exists_avoiding_set_exact`), and Theorem 4
  (`theorem4_balancingNum_exact`, `theorem4_balancingNum_asymptotic`).
-/

public section

namespace Papers.lipics_icalp_2019_72

open MvPolynomial Finset Filter

section BalancingDefinitions

/-- **Definition 2** (`paper.md:60`):
A family `S : Fin k → Finset (Fin n)` of proper nonempty subsets of `Fin n` is *balancing* if
for every subset `X ⊆ Fin n` of size `n / 2` (encoded as `2 * X.card = n`), there exists `i`
with `|S i ∩ X| = |S i| / 2` (encoded as `2 * (S i ∩ X).card = (S i).card`). -/
@[expose] def IsBalancingFamily (n : ℕ) {k : ℕ} (S : Fin k → Finset (Fin n)) : Prop :=
  (∀ i, (S i).Nonempty ∧ S i ≠ Finset.univ) ∧
    ∀ X : Finset (Fin n), 2 * X.card = n → ∃ i : Fin k, 2 * (S i ∩ X).card = (S i).card

/-- `B(n)`: the minimum size `k` of a balancing set family on `Fin n`. -/
@[expose] noncomputable def balancingNum (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Fin k → Finset (Fin n), IsBalancingFamily n S}

/-- Replacing each set in a balancing family by its complement preserves the balancing property. -/
private lemma isBalancingFamily_compl_half {n k : ℕ} {S : Fin k → Finset (Fin n)}
    (hS : IsBalancingFamily n S) :
    ∃ S' : Fin k → Finset (Fin n),
      IsBalancingFamily n S' ∧ ∀ i, (S' i).card ≤ n / 2 := by
  let S' : Fin k → Finset (Fin n) := fun i =>
    if (S i).card ≤ n / 2 then S i else Finset.univ \ S i
  refine ⟨S', ⟨fun i => ?_, fun X hX => ?_⟩, fun i => ?_⟩
  · dsimp only [S']
    split_ifs with h
    · exact hS.1 i
    · have hne : S i ≠ Finset.univ := (hS.1 i).2
      have hne' : (Finset.univ \ S i).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hne (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
      have hne_univ : Finset.univ \ S i ≠ Finset.univ := by
        rcases (hS.1 i).1 with ⟨a, ha⟩
        intro heq
        have : a ∈ Finset.univ \ S i := heq.symm ▸ Finset.mem_univ a
        exact (Finset.mem_sdiff.mp this).2 ha
      exact ⟨hne', hne_univ⟩
  · obtain ⟨i, hi⟩ := hS.2 X hX
    refine ⟨i, ?_⟩
    dsimp only [S']
    split_ifs with h
    · exact hi
    · have hcard_sdiff : (Finset.univ \ S i).card = n - (S i).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hinter_sdiff : ((Finset.univ \ S i) ∩ X).card = X.card - (S i ∩ X).card := by
        have heq : (Finset.univ \ S i) ∩ X = X \ (S i ∩ X) := by
          ext a; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        rw [heq, Finset.card_sdiff_of_subset Finset.inter_subset_right]
      have hSle : (S i).card ≤ n := by simpa using Finset.card_le_univ (S i)
      have hXle : (S i ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
      rw [hcard_sdiff, hinter_sdiff]
      omega
  · dsimp only [S']
    split_ifs with h
    · exact h
    · have hcard_sdiff : (Finset.univ \ S i).card = n - (S i).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hSle : (S i).card ≤ n := by simpa using Finset.card_le_univ (S i)
      rw [hcard_sdiff]
      omega

end BalancingDefinitions

section Lemma16AndTheorem3

/-- Explicit balancing family of size `n / 2` for every even `n ≥ 4`. -/
theorem exists_balancingFamily_half {n : ℕ} (heven : 2 ∣ n) (hn : 4 ≤ n) :
    ∃ S : Fin (n / 2) → Finset (Fin n), IsBalancingFamily n S := by
  let k := n / 2
  have hk_eq : 2 * k = n := by omega
  let e0 : Fin n := ⟨0, by omega⟩
  let S : Fin k → Finset (Fin n) := fun i =>
    {e0, ⟨i.val + 1, by omega⟩}
  refine ⟨S, fun i => ?_, fun X hX => ?_⟩
  · have hne : e0 ≠ (⟨i.val + 1, by omega⟩ : Fin n) := by
      intro h; have := congrArg Fin.val h; dsimp [e0] at this; omega
    have hcard2 : (S i).card = 2 := by
      simp [S, Finset.card_pair hne]
    refine ⟨Finset.card_pos.mp (by omega), fun hu => ?_⟩
    have : (S i).card = n := by rw [hu, Finset.card_univ, Fintype.card_fin]
    omega
  · have hcard_S : ∀ i : Fin k, (S i).card = 2 := fun i => by
      have hne : e0 ≠ (⟨i.val + 1, by omega⟩ : Fin n) := by
        intro h; have := congrArg Fin.val h; dsimp [e0] at this; omega
      simp [S, Finset.card_pair hne]
    let A : Finset (Fin n) := Finset.univ.image (fun i : Fin k => (⟨i.val + 1, by omega⟩ : Fin n))
    have hA_card : A.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        ext
        have := congrArg Fin.val hij
        dsimp at this
        omega
    have he0_notA : e0 ∉ A := by
      simp only [A, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congrArg Fin.val hi
      dsimp [e0] at this
      omega
    by_cases h0 : e0 ∈ X
    · -- There is some `i` with `⟨i + 1, _⟩ ∉ X`, since `|X \ {e0}| = k - 1 < k = |A|`.
      have hlt : (X.erase e0).card < A.card := by
        rw [Finset.card_erase_of_mem h0, hA_card]; omega
      have hnot_sub : ¬ A ⊆ X.erase e0 := fun hsub =>
        not_lt.mpr (Finset.card_le_card hsub) hlt
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨a, haA, ha_not⟩
      rw [Finset.mem_image] at haA
      rcases haA with ⟨i, _, rfl⟩
      have hnotX : (⟨i.val + 1, by omega⟩ : Fin n) ∉ X := by
        intro hmem
        apply ha_not
        rw [Finset.mem_erase]
        refine ⟨?_, hmem⟩
        intro h; have := congrArg Fin.val h; dsimp [e0] at this; omega
      refine ⟨i, ?_⟩
      have hinter : S i ∩ X = {e0} := by
        ext u
        simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, huX⟩
          · rfl
          · exact (hnotX huX).elim
        · rintro rfl
          exact ⟨Or.inl rfl, h0⟩
      rw [hinter, Finset.card_singleton, hcard_S i]
    · -- `e0 ∉ X`, so `X ⊆ Finset.univ.erase e0` of size `n - 1`, while `|X| + |A| = n > n - 1`.
      have hsubX : X ⊆ Finset.univ.erase e0 := by
        intro u hu
        rw [Finset.mem_erase]
        exact ⟨fun h => h0 (h ▸ hu), Finset.mem_univ u⟩
      have hsubA : A ⊆ Finset.univ.erase e0 := by
        intro u hu
        rw [Finset.mem_erase]
        exact ⟨fun h => he0_notA (h ▸ hu), Finset.mem_univ u⟩
      have hinter_ne : (A ∩ X).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint A X := Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hcard_u : (A ∪ X).card = A.card + X.card := Finset.card_union_of_disjoint hdisj
        have hle_u : (A ∪ X).card ≤ (Finset.univ.erase e0).card :=
          Finset.card_le_card (Finset.union_subset hsubA hsubX)
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin] at hle_u
        omega
      rcases hinter_ne with ⟨a, ha⟩
      rw [Finset.mem_inter] at ha
      rcases Finset.mem_image.mp ha.1 with ⟨i, _, rfl⟩
      refine ⟨i, ?_⟩
      have hinter : S i ∩ X = {⟨i.val + 1, by omega⟩} := by
        ext u
        simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, huX⟩
          · exact (h0 huX).elim
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, ha.2⟩
      rw [hinter, Finset.card_singleton, hcard_S i]

/-- **Lemma 16, Part 2** (`paper.md:258`):
If `n` is even and `4 ≤ n` (i.e., `n ≠ 0, 2`), then `B(n) ≤ n / 2`. -/
theorem lemma16_upper_bound_even {n : ℕ} (heven : 2 ∣ n) (hn : 4 ≤ n) :
    balancingNum n ≤ n / 2 :=
  Nat.sInf_le (exists_balancingFamily_half heven hn)

/-- **Lemma 16, Part 1** (`paper.md:257`):
If `4 ∣ n` and `8 ≤ n` (i.e., `n ≠ 0, 4`), then `B(n) ≤ n / 2 - 1`. -/
theorem lemma16_upper_bound_div_four {n : ℕ} (h4 : 4 ∣ n) (hn : 8 ≤ n) :
    balancingNum n ≤ n / 2 - 1 := by
  let k := n / 2 - 1
  have hk_odd : Odd k := by
    rcases h4 with ⟨m, rfl⟩
    refine ⟨m - 1, ?_⟩
    omega
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let P : Fin k → Finset (Fin n) := fun i =>
    {⟨2 * i.val + 2, by omega⟩, ⟨2 * i.val + 3, by omega⟩}
  let S : Fin k → Finset (Fin n) := fun i =>
    {e0, e1} ∪ P i
  have hP_card : ∀ i : Fin k, (P i).card = 2 := fun i => by
    apply Finset.card_pair
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hP_disj_base : ∀ i : Fin k, Disjoint ({e0, e1} : Finset (Fin n)) (P i) := fun i => by
    rw [Finset.disjoint_left]
    intro a ha haP
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at haP
    rcases ha with rfl | rfl <;> rcases haP with h | h <;>
      (have := congrArg Fin.val h; dsimp [e0, e1] at this; omega)
  have hS_card : ∀ i : Fin k, (S i).card = 4 := fun i => by
    have h01 : e0 ≠ e1 := by
      intro h; have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
    rw [Finset.card_union_of_disjoint (hP_disj_base i), Finset.card_pair h01, hP_card i]
  have hP_pw : Pairwise (fun i j : Fin k => Disjoint (P i) (P j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro a hai haj
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hai haj
    apply hij
    ext
    rcases hai with rfl | rfl <;> rcases haj with h | h <;>
      (have := congrArg Fin.val h; dsimp at this; omega)
  have hP_biUnion : (Finset.univ : Finset (Fin k)).biUnion P = Finset.univ \ {e0, e1} := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
      rintro (rfl | rfl) <;> rcases hi with h | h <;>
        (have := congrArg Fin.val h; dsimp [e0, e1] at this; omega)
    · intro hne
      have ha2 : 2 ≤ a.val := by
        by_contra hlt
        have : a.val = 0 ∨ a.val = 1 := by omega
        rcases this with h | h
        · exact hne (Or.inl (Fin.ext h))
        · exact hne (Or.inr (Fin.ext h))
      let idx : Fin k := ⟨(a.val - 2) / 2, by omega⟩
      refine ⟨idx, ?_⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton]
      by_cases hev : (a.val - 2) % 2 = 0
      · left; ext; dsimp [idx]; omega
      · right; ext; dsimp [idx]; omega
  have hS : IsBalancingFamily n S := by
    refine ⟨fun i => ?_, fun X hX => ?_⟩
    · refine ⟨Finset.card_pos.mp (by rw [hS_card i]; omega), fun hu => ?_⟩
      have := hS_card i
      rw [hu, Finset.card_univ, Fintype.card_fin] at this
      omega
    · let r := (({e0, e1} : Finset (Fin n)) ∩ X).card
      have hr_le : r ≤ 2 := by
        have h01 : e0 ≠ e1 := by
          intro h; have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
        calc r ≤ ({e0, e1} : Finset (Fin n)).card := Finset.card_le_card Finset.inter_subset_left
          _ = 2 := Finset.card_pair h01
      have hsum : ∑ i : Fin k, (P i ∩ X).card = X.card - r := by
        have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) (fun i => P i ∩ X) := by
          intro i _ j _ hij
          exact (hP_pw hij).mono Finset.inter_subset_left Finset.inter_subset_left
        rw [← Finset.card_biUnion hdisj]
        have heq : (Finset.univ : Finset (Fin k)).biUnion (fun i => P i ∩ X) =
            X \ ({e0, e1} ∩ X) := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
            Finset.mem_sdiff]
          constructor
          · rintro ⟨i, haP, haX⟩
            refine ⟨haX, ?_⟩
            rintro ⟨ha01, _⟩
            exact Finset.disjoint_left.mp (hP_disj_base i) ha01 haP
          · rintro ⟨haX, hnot⟩
            have ha_not01 : a ∉ ({e0, e1} : Finset (Fin n)) := fun h => hnot ⟨h, haX⟩
            have ha_sdiff : a ∈ Finset.univ \ ({e0, e1} : Finset (Fin n)) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_not01⟩
            rw [← hP_biUnion, Finset.mem_biUnion] at ha_sdiff
            rcases ha_sdiff with ⟨i, _, haP⟩
            exact ⟨i, haP, haX⟩
        rw [heq, Finset.card_sdiff_of_subset Finset.inter_subset_right]
      have hSi_inter : ∀ i : Fin k, (S i ∩ X).card = r + (P i ∩ X).card := fun i => by
        rw [show S i ∩ X = ({e0, e1} ∩ X) ∪ (P i ∩ X) by
          simp only [S, Finset.union_inter_distrib_right]]
        exact Finset.card_union_of_disjoint
          ((hP_disj_base i).mono Finset.inter_subset_left Finset.inter_subset_left)
      have hP_le2 : ∀ i : Fin k, (P i ∩ X).card ≤ 2 := fun i =>
        (Finset.card_le_card Finset.inter_subset_left).trans (hP_card i).le
      have hex : ∃ i : Fin k, (P i ∩ X).card = 2 - r := by
        by_contra hno
        push Not at hno
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_cases with hr0 | hr1 | hr2
        · have hle1 : ∀ i : Fin k, (P i ∩ X).card ≤ 1 := fun i => by
            have := hP_le2 i; have := hno i; omega
          have hsum_le : ∑ i : Fin k, (P i ∩ X).card ≤ k := by
            calc ∑ i : Fin k, (P i ∩ X).card
                ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hle1 i
              _ = k := by simp
          omega
        · have heven_each : ∀ i : Fin k, Even (P i ∩ X).card := fun i => by
            have := hP_le2 i; have := hno i
            have : (P i ∩ X).card = 0 ∨ (P i ∩ X).card = 2 := by omega
            rcases this with h0 | h2
            · rw [h0]; exact ⟨0, rfl⟩
            · rw [h2]; exact ⟨1, rfl⟩
          have heven_sum : Even (∑ i : Fin k, (P i ∩ X).card) := by
            have : ∀ s : Finset (Fin k), Even (∑ i ∈ s, (P i ∩ X).card) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha]
                exact (heven_each a).add ih
            exact this Finset.univ
          rw [hsum] at heven_sum
          have heq_k : X.card - r = k := by omega
          rw [heq_k] at heven_sum
          exact Nat.not_even_iff_odd.mpr hk_odd heven_sum
        · have hge1 : ∀ i : Fin k, 1 ≤ (P i ∩ X).card := fun i => by
            have := hno i; omega
          have hsum_ge : k ≤ ∑ i : Fin k, (P i ∩ X).card := by
            calc k = ∑ _i : Fin k, 1 := by simp
              _ ≤ ∑ i : Fin k, (P i ∩ X).card := Finset.sum_le_sum fun i _ => hge1 i
          omega
      rcases hex with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [hS_card i, hSi_inter i, hi]
      omega
  exact Nat.sInf_le ⟨S, hS⟩

/-- **Theorem 3** (`paper.md:64`):
If `n = 2 * p` for a prime `p`, then `B(n) = p`. -/
theorem theorem3_balancingNum_two_mul_prime {p : ℕ} (hp : p.Prime) :
    balancingNum (2 * p) = p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hub : balancingNum (2 * p) ≤ p := by
    simpa [Nat.mul_div_cancel_left p (by omega : 0 < 2)] using
      lemma16_upper_bound_even (n := 2 * p) ⟨p, rfl⟩ (by omega)
  have hlb : p ≤ balancingNum (2 * p) := by
    refine le_csInf ⟨2 * p / 2, exists_balancingFamily_half (n := 2 * p) ⟨p, rfl⟩ (by omega)⟩ ?_
    · rintro k ⟨S, hS⟩
      have : Fact p.Prime := ⟨hp⟩
      let I : Finset (Fin k) := Finset.univ.filter (fun i => Even (S i).card)
      let f : MvPolynomial (Fin (2 * p)) (ZMod p) :=
        ∏ i ∈ I, (C (((S i).card / 2 : ℕ) : ZMod p) - ∑ j ∈ S i, X j)
      have hdeg_f : f.totalDegree ≤ k := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc ∑ i ∈ I, (C (((S i).card / 2 : ℕ) : ZMod p) - ∑ j ∈ S i, X j).totalDegree
            ≤ ∑ _i ∈ I, 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
              · rw [totalDegree_C]; exact Nat.zero_le 1
              · refine (totalDegree_finsetSum _ _).trans ?_
                exact Finset.sup_le fun j _ => (totalDegree_X (R := ZMod p) j).le
          _ = I.card := by simp
          _ ≤ k := by simpa using Finset.card_le_univ I
      have hf0 : eval 0 f ≠ 0 := by
        simp only [f, map_prod, map_sub, eval_C, map_sum, eval_X, Pi.zero_apply,
          Finset.sum_const_zero, sub_zero]
        rw [Finset.prod_ne_zero_iff]
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases hi.2 with ⟨m, hm⟩
        have hpos : 0 < (S i).card := (hS.1 i).1.card_pos
        have hlt : (S i).card < 2 * p := by
          have hle : (S i).card ≤ 2 * p := by simpa using Finset.card_le_univ (S i)
          have hne : (S i).card ≠ 2 * p := fun h =>
            (hS.1 i).2 (Finset.eq_univ_of_card _ (by simpa using h))
          omega
        have hhalf_pos : 1 ≤ (S i).card / 2 := by omega
        have hhalf_lt : (S i).card / 2 < p := by omega
        intro hz
        have hdvd : p ∣ (S i).card / 2 := (ZMod.natCast_eq_zero_iff _ p).mp hz
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hf_van : ∀ X : Finset (Fin (2 * p)), X.card = p →
          eval (indicatorVec (R := ZMod p) X) f = 0 := by
        intro X hX
        obtain ⟨i, hi⟩ := hS.2 X (by omega)
        have hiI : i ∈ I := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ i, ⟨(S i ∩ X).card, by omega⟩⟩
        simp only [f, map_prod]
        refine Finset.prod_eq_zero hiI ?_
        simp only [map_sub, eval_C, map_sum, eval_X, indicatorVec_apply, Finset.sum_boole]
        have hcard_eq : (S i).card / 2 = (S i ∩ X).card := by omega
        have hfilt : (S i).filter (fun j => j ∈ X) = S i ∩ X := by
          ext j; simp
        rw [hfilt, hcard_eq, sub_self]
      exact (lemma1_degree_lower_bound hp f hf0 hf_van).trans hdeg_f
  exact le_antisymm hub hlb

end Lemma16AndTheorem3

section Lemma17

/-- **Lemma 17** (`paper.md:282`):
Let `n ≥ 4` be even and `p = μ(n / 2)`. Given `S : Fin k → Finset (Fin n)`,
`T : Fin k → Finset ℕ` with every `t ∈ T i` satisfying `1 ≤ t < p`, and a set `R ⊆ Fin n` of
size `n - 2 * p` such that `|S i ∩ R| < t` for all `i` and `t ∈ T i`, and every `X ⊆ Fin n`
of size `n / 2` satisfies `|X ∩ S i| ∈ T i` for some `i`, we have `p ≤ ∑ i, (T i).card`. -/
theorem lemma17_general_degree_lower_bound {n k : ℕ} (heven : Even n) (hn4 : 4 ≤ n)
    (S : Fin k → Finset (Fin n)) (T : Fin k → Finset ℕ)
    (hT : ∀ i : Fin k, ∀ t ∈ T i, 1 ≤ t ∧ t < largestPrimeLe (n / 2))
    (R : Finset (Fin n)) (hR : R.card = n - 2 * largestPrimeLe (n / 2))
    (hSR : ∀ i : Fin k, ∀ t ∈ T i, (S i ∩ R).card < t)
    (hcov : ∀ X : Finset (Fin n), X.card = n / 2 → ∃ i : Fin k, (X ∩ S i).card ∈ T i) :
    largestPrimeLe (n / 2) ≤ ∑ i : Fin k, (T i).card := by
  let p := largestPrimeLe (n / 2)
  have hp : p.Prime := largestPrimeLe_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have h2p_le : 2 * p ≤ n := by
    have := largestPrimeLe_le (n / 2)
    omega
  have hr_le : (n - 2 * p) / 2 ≤ R.card := by omega
  obtain ⟨R₁, hR₁_sub, hR₁_card⟩ := Finset.exists_subset_card_eq hr_le
  let U : Finset (Fin n) := Finset.univ \ R
  have hU_card : U.card = 2 * p := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hR]
    omega
  let e : Fin (2 * p) ≃ {u : Fin n // u ∈ U} :=
    Fintype.equivOfCardEq (by simp [hU_card])
  let S_rest : Fin k → Finset (Fin (2 * p)) := fun i =>
    Finset.univ.filter (fun j => (e j).val ∈ S i)
  let f : MvPolynomial (Fin (2 * p)) (ZMod p) :=
    ∏ i : Fin k, ∏ t ∈ T i,
      (C ((t - (S i ∩ R₁).card : ℕ) : ZMod p) - ∑ j ∈ S_rest i, X j)
  have hdeg_f : f.totalDegree ≤ ∑ i : Fin k, (T i).card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ t ∈ T i,
          (C ((t - (S i ∩ R₁).card : ℕ) : ZMod p) - ∑ j ∈ S_rest i, X j).totalDegree
        ≤ ∑ _t ∈ T i, 1 := by
          refine Finset.sum_le_sum fun t _ => ?_
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_C]; exact Nat.zero_le 1
          · refine (totalDegree_finsetSum _ _).trans ?_
            exact Finset.sup_le fun j _ => (totalDegree_X (R := ZMod p) j).le
      _ = (T i).card := by simp
  have hf0 : eval 0 f ≠ 0 := by
    simp only [f, map_prod, map_sub, eval_C, map_sum, eval_X, Pi.zero_apply,
      Finset.sum_const_zero, sub_zero]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have hlt_t : (S i ∩ R₁).card < t :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_left hR₁_sub)) (hSR i t ht)
    have ht_lt_p : t < p := (hT i t ht).2
    intro hz
    have hdvd : p ∣ (t - (S i ∩ R₁).card) := (ZMod.natCast_eq_zero_iff _ p).mp hz
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hf_van : ∀ Y : Finset (Fin (2 * p)), Y.card = p →
      eval (indicatorVec (R := ZMod p) Y) f = 0 := by
    intro Y hY
    let Y_img : Finset (Fin n) := Y.image (fun j => (e j).val)
    have hdisj_YR : Disjoint Y_img R₁ := by
      rw [Finset.disjoint_left]
      intro a ha haR₁
      rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
      have hUmem : (e j).val ∈ U := (e j).property
      exact (Finset.mem_sdiff.mp hUmem).2 (hR₁_sub haR₁)
    have hY_img_card : Y_img.card = p := by
      rw [Finset.card_image_of_injective]
      · exact hY
      · intro j₁ j₂ hjeq
        exact e.injective (Subtype.ext hjeq)
    let X : Finset (Fin n) := Y_img ∪ R₁
    have hX_card : X.card = n / 2 := by
      rw [Finset.card_union_of_disjoint hdisj_YR, hY_img_card, hR₁_card]
      rcases heven with ⟨m, rfl⟩
      omega
    obtain ⟨i, hiT⟩ := hcov X hX_card
    simp only [f, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero hiT ?_
    simp only [map_sub, eval_C, map_sum, eval_X, indicatorVec_apply, Finset.sum_boole]
    have hsplit : (X ∩ S i).card =
        ((S_rest i).filter (fun j => j ∈ Y)).card + (S i ∩ R₁).card := by
      have heq1 : X ∩ S i = (Y_img ∩ S i) ∪ (S i ∩ R₁) := by
        ext a; simp only [X, Finset.mem_inter, Finset.mem_union]; tauto
      have hdisj1 : Disjoint (Y_img ∩ S i) (S i ∩ R₁) :=
        hdisj_YR.mono Finset.inter_subset_left Finset.inter_subset_right
      rw [heq1, Finset.card_union_of_disjoint hdisj1]
      congr 1
      have hbij :
          ((S_rest i).filter (fun j => j ∈ Y)).image (fun j => (e j).val) = Y_img ∩ S i := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, S_rest, Finset.mem_univ, true_and,
          Finset.mem_inter, Y_img]
        constructor
        · rintro ⟨j, ⟨hjS, hjY⟩, rfl⟩
          exact ⟨⟨j, hjY, rfl⟩, hjS⟩
        · rintro ⟨⟨j, hjY, rfl⟩, haS⟩
          exact ⟨j, ⟨haS, hjY⟩, rfl⟩
      rw [← hbij, Finset.card_image_of_injective]
      intro j₁ j₂ hjeq
      exact e.injective (Subtype.ext hjeq)
    have hsub_eq :
        (X ∩ S i).card - (S i ∩ R₁).card = ((S_rest i).filter (fun j => j ∈ Y)).card := by
      omega
    rw [hsub_eq, sub_self]
  exact (lemma1_degree_lower_bound hp f hf0 hf_van).trans hdeg_f

end Lemma17

section ProbabilisticAlteration

private lemma sum_powerset_weight {α : Type*} (V : Finset α) (q : ℝ) :
    ∑ S ∈ V.powerset, q ^ S.card * (1 - q) ^ (V.card - S.card) = 1 := by
  classical
  induction V using Finset.induction_on with
  | empty => simp [Finset.powerset_empty]
  | insert a V ha ih =>
    have hdisj : Disjoint V.powerset (V.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
    rw [Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image (by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
        have h2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a) heq)]
    have h1 : ∑ S ∈ V.powerset, q ^ S.card * (1 - q) ^ ((insert a V).card - S.card) =
        (1 - q) * ∑ S ∈ V.powerset, q ^ S.card * (1 - q) ^ (V.card - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSle : S.card ≤ V.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [Finset.card_insert_of_notMem ha,
        show V.card + 1 - S.card = (V.card - S.card) + 1 by omega,
        pow_succ]
      ring
    have h2 : ∑ S ∈ V.powerset,
        q ^ (insert a S).card * (1 - q) ^ ((insert a V).card - (insert a S).card) =
        q * ∑ S ∈ V.powerset, q ^ S.card * (1 - q) ^ (V.card - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS,
        Nat.add_sub_add_right, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

private lemma sum_powerset_weight_subset {α : Type*} [DecidableEq α]
    (V B : Finset α) (hBV : B ⊆ V) (q : ℝ) :
    ∑ S ∈ V.powerset with B ⊆ S, q ^ S.card * (1 - q) ^ (V.card - S.card) = q ^ B.card := by
  have hbij : (V.powerset.filter (fun S => B ⊆ S)) = (V \ B).powerset.image (fun T => B ∪ T) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hSV, hBS⟩
      refine ⟨S \ B, Finset.sdiff_subset_sdiff hSV subset_rfl, Finset.union_sdiff_of_subset hBS⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨Finset.union_subset hBV (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [hbij, Finset.sum_image]
  · calc ∑ T ∈ (V \ B).powerset,
          q ^ (B ∪ T).card * (1 - q) ^ (V.card - (B ∪ T).card)
        = q ^ B.card * ∑ T ∈ (V \ B).powerset,
            q ^ T.card * (1 - q) ^ ((V \ B).card - T.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTsub : T ⊆ V \ B := Finset.mem_powerset.mp hT
          have hdisj : Disjoint B T :=
            Finset.disjoint_sdiff.mono_right hTsub
          rw [Finset.card_union_of_disjoint hdisj, pow_add,
            Finset.card_sdiff_of_subset hBV,
            show V.card - B.card - T.card = V.card - (B.card + T.card) by omega]
          ring
      _ = q ^ B.card * 1 := by rw [sum_powerset_weight]
      _ = q ^ B.card := mul_one _
  · intro T₁ hT₁ T₂ hT₂ heq
    have hd1 : Disjoint B T₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT₁)
    have hd2 : Disjoint B T₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT₂)
    have h1 : (B ∪ T₁) \ B = T₁ := Finset.union_sdiff_cancel_left hd1
    have h2 : (B ∪ T₂) \ B = T₂ := Finset.union_sdiff_cancel_left hd2
    dsimp only at heq; rw [← h1, ← h2, heq]

/-- **Probabilistic alteration lemma** (pure finite weighted-average form):
Given a ground set `V₀`, an indexed family of subsets `A i` with thresholds `1 ≤ d i`, and any
`q ∈ [0, 1]`, there exists a subset `R' ⊆ V₀` with `|A i ∩ R'| < d i` for all `i ∈ I` and
`|R'| ≥ q * |V₀| - ∑ i ∈ I, choose(|A i ∩ V₀|, d i) * q ^ (d i)`. -/
theorem exists_subset_avoiding_large_intersections {α ι : Type*} [DecidableEq α]
    (V₀ : Finset α) (I : Finset ι) (A : ι → Finset α) (d : ι → ℕ)
    (hd : ∀ i ∈ I, 1 ≤ d i) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ R' : Finset α, R' ⊆ V₀ ∧ (∀ i ∈ I, (A i ∩ R').card < d i) ∧
      q * (V₀.card : ℝ) - ∑ i ∈ I, (((A i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) ≤
        (R'.card : ℝ) := by
  let w : Finset α → ℝ := fun S => q ^ S.card * (1 - q) ^ (V₀.card - S.card)
  let score : Finset α → ℝ := fun S =>
    (S.card : ℝ) - ∑ i ∈ I, (((A i ∩ S).powersetCard (d i)).card : ℝ)
  have hw_nn : ∀ S ∈ V₀.powerset, 0 ≤ w S := fun S _ => by
    dsimp only [w]
    have h1q : 0 ≤ 1 - q := by linarith
    positivity
  have hw_sum : ∑ S ∈ V₀.powerset, w S = 1 := sum_powerset_weight V₀ q
  have hE_card : ∑ S ∈ V₀.powerset, w S * (S.card : ℝ) = q * (V₀.card : ℝ) := by
    calc ∑ S ∈ V₀.powerset, w S * (S.card : ℝ)
        = ∑ S ∈ V₀.powerset, ∑ v ∈ V₀, if v ∈ S then w S else 0 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS), Finset.sum_const, nsmul_eq_mul,
            mul_comm]
      _ = ∑ v ∈ V₀, ∑ S ∈ V₀.powerset, if v ∈ S then w S else 0 := Finset.sum_comm
      _ = ∑ v ∈ V₀, ∑ S ∈ V₀.powerset with {v} ⊆ S, w S := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext S; simp [Finset.singleton_subset_iff]
      _ = ∑ v ∈ V₀, q ^ ({v} : Finset α).card := by
          refine Finset.sum_congr rfl fun v hv => ?_
          exact sum_powerset_weight_subset V₀ {v} (Finset.singleton_subset_iff.mpr hv) q
      _ = q * (V₀.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hE_bad : ∀ i ∈ I,
      ∑ S ∈ V₀.powerset, w S * (((A i ∩ S).powersetCard (d i)).card : ℝ) =
        (((A i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) := by
    intro i _
    calc ∑ S ∈ V₀.powerset, w S * (((A i ∩ S).powersetCard (d i)).card : ℝ)
        = ∑ S ∈ V₀.powerset, ∑ B ∈ (A i ∩ V₀).powersetCard (d i), if B ⊆ S then w S else 0 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSV : S ⊆ V₀ := Finset.mem_powerset.mp hS
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 3
          ext B
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
          tauto
      _ = ∑ B ∈ (A i ∩ V₀).powersetCard (d i), ∑ S ∈ V₀.powerset, if B ⊆ S then w S else 0 :=
          Finset.sum_comm
      _ = ∑ B ∈ (A i ∩ V₀).powersetCard (d i), ∑ S ∈ V₀.powerset with B ⊆ S, w S := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← Finset.sum_filter]
      _ = ∑ B ∈ (A i ∩ V₀).powersetCard (d i), q ^ (d i) := by
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [Finset.mem_powersetCard] at hB
          rw [sum_powerset_weight_subset V₀ B (hB.1.trans Finset.inter_subset_right) q, hB.2]
      _ = (((A i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hE_score :
      ∑ S ∈ V₀.powerset, w S * score S =
        q * (V₀.card : ℝ) - ∑ i ∈ I, (((A i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) := by
    simp only [score, mul_sub, Finset.sum_sub_distrib, hE_card]
    congr 1
    calc ∑ S ∈ V₀.powerset, w S * ∑ i ∈ I, (((A i ∩ S).powersetCard (d i)).card : ℝ)
        = ∑ S ∈ V₀.powerset, ∑ i ∈ I, w S * (((A i ∩ S).powersetCard (d i)).card : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
      _ = ∑ i ∈ I, ∑ S ∈ V₀.powerset, w S * (((A i ∩ S).powersetCard (d i)).card : ℝ) :=
          Finset.sum_comm
      _ = ∑ i ∈ I, (((A i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) :=
          Finset.sum_congr rfl hE_bad
  have hex_S : ∃ S ∈ V₀.powerset,
      q * (V₀.card : ℝ) - ∑ i ∈ I, (((A i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) ≤
        score S := by
    by_contra hno
    push Not at hno
    have hlt : ∑ S ∈ V₀.powerset, w S * score S <
        ∑ S ∈ V₀.powerset, w S * (q * (V₀.card : ℝ) -
          ∑ i ∈ I, (((A i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i)) := by
      have hne : ∃ S ∈ V₀.powerset, 0 < w S := by
        by_contra h0
        push Not at h0
        have hzero : ∑ S ∈ V₀.powerset, w S = 0 :=
          Finset.sum_eq_zero fun S hS => le_antisymm (h0 S hS) (hw_nn S hS)
        linarith
      rcases hne with ⟨S₀, hS₀, hwS₀⟩
      refine Finset.sum_lt_sum (fun S hS => ?_) ⟨S₀, hS₀, mul_lt_mul_of_pos_left (hno S₀ hS₀) hwS₀⟩
      exact mul_le_mul_of_nonneg_left (hno S hS).le (hw_nn S hS)
    rw [← Finset.sum_mul, hw_sum, one_mul, hE_score] at hlt
    exact lt_irrefl _ hlt
  rcases hex_S with ⟨S, hSV, hscore⟩
  let del : Finset α :=
    I.biUnion (fun i => ((A i ∩ S).powersetCard (d i)).biUnion
      (fun B => if hB : B.Nonempty then {hB.choose} else ∅))
  let R' : Finset α := S \ del
  refine ⟨R', Finset.sdiff_subset.trans (Finset.mem_powerset.mp hSV), ?_, ?_⟩
  · intro i hi
    by_contra hge
    push Not at hge
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hge
    have hB_mem : B ∈ (A i ∩ S).powersetCard (d i) := by
      rw [Finset.mem_powersetCard]
      exact ⟨hB_sub.trans (Finset.inter_subset_inter_left Finset.sdiff_subset), hB_card⟩
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by have := hd i hi; omega)
    have hch_mem : hB_ne.choose ∈ B := hB_ne.choose_spec
    have hch_R' : hB_ne.choose ∈ R' := (Finset.inter_subset_right (hB_sub hch_mem))
    have hch_del : hB_ne.choose ∈ del := by
      refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨B, hB_mem, ?_⟩⟩
      simp [hB_ne]
    exact (Finset.mem_sdiff.mp hch_R').2 hch_del
  · have hdel_card : del.card ≤ ∑ i ∈ I, ((A i ∩ S).powersetCard (d i)).card := by
      refine Finset.card_biUnion_le.trans ?_
      refine Finset.sum_le_sum fun i _ => ?_
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ B ∈ (A i ∩ S).powersetCard (d i),
            (if hB : B.Nonempty then ({hB.choose} : Finset α) else ∅).card
          ≤ ∑ _B ∈ (A i ∩ S).powersetCard (d i), 1 := by
            refine Finset.sum_le_sum fun B _ => ?_
            split_ifs <;> simp
        _ = ((A i ∩ S).powersetCard (d i)).card := by simp
    have hR'_card : (S.card : ℝ) - (del.card : ℝ) ≤ (R'.card : ℝ) := by
      have h1 : S.card ≤ (S \ del).card + del.card := by
        calc S.card ≤ (S \ del ∪ del).card := Finset.card_le_card (by
              intro x hx; by_cases h : x ∈ del <;> simp [hx, h])
          _ ≤ (S \ del).card + del.card := Finset.card_union_le _ _
      have h1R : (S.card : ℝ) ≤ (R'.card : ℝ) + (del.card : ℝ) := by exact_mod_cast h1
      linarith
    have hdelR : (del.card : ℝ) ≤ ∑ i ∈ I, (((A i ∩ S).powersetCard (d i)).card : ℝ) := by
      exact_mod_cast hdel_card
    dsimp only [score] at hscore
    linarith

end ProbabilisticAlteration

section Theorem4AndClaim18

/-- **Claim 18 (exact quantitative form)** (`paper.md:303`):
For any family `S : Fin k → Finset (Fin n)` of nonempty subsets with `1 ≤ k`, `2 * k < n`, and
`32 * n * m ≤ (n - 2 * k) ^ 2`, there exists `R ⊆ Fin n` of size `m` such that
`2 * |S i ∩ R| < |S i|` for every `i : Fin k`. -/
theorem claim18_exists_avoiding_set_exact {n k m : ℕ}
    (S : Fin k → Finset (Fin n)) (hne : ∀ i, (S i).Nonempty)
    (hk1 : 1 ≤ k) (h2k : 2 * k < n) (hm : 32 * n * m ≤ (n - 2 * k) ^ 2) :
    ∃ R : Finset (Fin n), R.card = m ∧ ∀ i : Fin k, 2 * (S i ∩ R).card < (S i).card := by
  let I_small : Finset (Fin k) := Finset.univ.filter (fun i => (S i).card ≤ 2)
  let I_big : Finset (Fin k) := Finset.univ.filter (fun i => 3 ≤ (S i).card)
  let V₀ : Finset (Fin n) := Finset.univ \ I_small.biUnion S
  have hU_card : (I_small.biUnion S).card ≤ 2 * k := by
    calc (I_small.biUnion S).card
        ≤ ∑ i ∈ I_small, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I_small, 2 := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ = 2 * I_small.card := by simp [mul_comm]
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 (by simpa using Finset.card_le_univ I_small)
  have hV₀_ge : n - 2 * k ≤ V₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hV₀_le : V₀.card ≤ n := by simpa using Finset.card_le_univ V₀
  let d : Fin k → ℕ := fun i => ((S i).card + 1) / 2
  have hd_ge2 : ∀ i ∈ I_big, 2 ≤ d i := fun i hi => by
    have := (Finset.mem_filter.mp hi).2; dsimp [d]; omega
  let q : ℝ := min (1 / 4 : ℝ) ((V₀.card : ℝ) / (32 * (k : ℝ)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hq0 : 0 ≤ q := le_min (by norm_num) (by positivity)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨R', hR'_sub, hR'_avoid, hR'_card⟩ :=
    exists_subset_avoiding_large_intersections V₀ I_big S d
      (fun i hi => le_trans (by omega) (hd_ge2 i hi)) hq0 hq1
  have hchoose_le : ∀ i ∈ I_big,
      (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) ≤ 16 * q ^ 2 := by
    intro i hi
    have hdi2 : 2 ≤ d i := hd_ge2 i hi
    have hSle : (S i ∩ V₀).card ≤ 2 * d i := by
      have h1 : (S i ∩ V₀).card ≤ (S i).card := Finset.card_le_card Finset.inter_subset_left
      dsimp [d]; omega
    have hch : (S i ∩ V₀).card.choose (d i) ≤ 4 ^ (d i) := by
      calc (S i ∩ V₀).card.choose (d i)
          ≤ (2 * d i).choose (d i) := Nat.choose_le_choose (d i) hSle
        _ ≤ 2 ^ (2 * d i) := Nat.choose_le_two_pow _ _
        _ = (2 ^ 2) ^ (d i) := by rw [pow_mul]
        _ = 4 ^ (d i) := by norm_num
    have hchR : (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) ≤ (4 : ℝ) ^ (d i) := by
      exact_mod_cast hch
    have h4q_le1 : 4 * q ≤ 1 := by
      have hq4 : q ≤ 1 / 4 := min_le_left _ _
      linarith
    have h4q_nn : 0 ≤ 4 * q := by positivity
    calc (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i)
        ≤ (4 : ℝ) ^ (d i) * q ^ (d i) :=
          mul_le_mul_of_nonneg_right hchR (pow_nonneg hq0 _)
      _ = (4 * q) ^ (d i) := (mul_pow 4 q (d i)).symm
      _ ≤ (4 * q) ^ 2 := pow_le_pow_of_le_one h4q_nn h4q_le1 hdi2
      _ = 16 * q ^ 2 := by ring
  have hsum_le : ∑ i ∈ I_big, (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i) ≤
      16 * (k : ℝ) * q ^ 2 := by
    calc ∑ i ∈ I_big, (((S i ∩ V₀).card.choose (d i) : ℕ) : ℝ) * q ^ (d i)
        ≤ ∑ _i ∈ I_big, (16 * q ^ 2) := Finset.sum_le_sum hchoose_le
      _ = (I_big.card : ℝ) * (16 * q ^ 2) := by simp
      _ ≤ (k : ℝ) * (16 * q ^ 2) := by
          have : (I_big.card : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (by simpa using Finset.card_le_univ I_big)
          nlinarith [sq_nonneg q]
      _ = 16 * (k : ℝ) * q ^ 2 := by ring
  have hdiff_ge : (((n - 2 * k : ℕ) : ℝ) ^ 2) / (32 * (n : ℝ)) ≤
      q * (V₀.card : ℝ) - 16 * (k : ℝ) * q ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hV₀_geR : ((n - 2 * k : ℕ) : ℝ) ≤ (V₀.card : ℝ) := by exact_mod_cast hV₀_ge
    have hV₀_leR : (V₀.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV₀_le
    have hk_leR : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    by_cases hmin : (V₀.card : ℝ) / (32 * (k : ℝ)) ≤ 1 / 4
    · have hq_eq : q = (V₀.card : ℝ) / (32 * (k : ℝ)) := min_eq_right hmin
      rw [hq_eq]
      have hsimp : (V₀.card : ℝ) / (32 * (k : ℝ)) * (V₀.card : ℝ) -
          16 * (k : ℝ) * ((V₀.card : ℝ) / (32 * (k : ℝ))) ^ 2 =
          (V₀.card : ℝ) ^ 2 / (64 * (k : ℝ)) := by
        field_simp [hk_pos.ne']
        ring
      rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ((n - 2 * k : ℕ) : ℝ) ^ 2 ≤ (V₀.card : ℝ) ^ 2 := by nlinarith
      nlinarith
    · push Not at hmin
      have hq_eq : q = 1 / 4 := min_eq_left hmin.le
      rw [hq_eq]
      have h8k_lt : 8 * (k : ℝ) < (V₀.card : ℝ) := by
        rw [lt_div_iff₀ (by positivity)] at hmin
        linarith
      have hge_v8 : (V₀.card : ℝ) / 8 ≤ 1 / 4 * (V₀.card : ℝ) - 16 * (k : ℝ) * (1 / 4) ^ 2 := by
        linarith
      have hnum_le : ((n - 2 * k : ℕ) : ℝ) ^ 2 / (32 * (n : ℝ)) ≤ (V₀.card : ℝ) / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : (0 : ℝ) ≤ ((n - 2 * k : ℕ) : ℝ) := by positivity
        nlinarith
      linarith
  have hm_le_R' : m ≤ R'.card := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmR : (m : ℝ) ≤ ((n - 2 * k : ℕ) : ℝ) ^ 2 / (32 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (32 * (n : ℝ)) * (m : ℝ) ≤ ((n - 2 * k : ℕ) : ℝ) ^ 2 := by exact_mod_cast hm
      linarith
    have hR'R : (m : ℝ) ≤ (R'.card : ℝ) := by linarith
    exact_mod_cast hR'R
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hm_le_R'
  refine ⟨R, hR_card, fun i => ?_⟩
  by_cases hi : (S i).card ≤ 2
  · have hdisj : Disjoint (S i) R := by
      rw [Finset.disjoint_left]
      intro a ha haR
      have haV₀ : a ∈ V₀ := hR'_sub (hR_sub haR)
      have haU : a ∈ I_small.biUnion S :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, ha⟩
      exact (Finset.mem_sdiff.mp haV₀).2 haU
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    have := (hne i).card_pos
    omega
  · have hi_big : i ∈ I_big := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    have hlt := hR'_avoid i hi_big
    have hle : (S i ∩ R).card ≤ (S i ∩ R').card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hR_sub)
    dsimp [d] at hlt
    omega

/-- **Theorem 4 (exact $\mu(n / 2)$ form)** (`paper.md:68`):
For every even `n ≥ 4`,
`n / 2 - 2 * √(2 * n * (n - 2 * μ(n / 2))) ≤ B(n)`. -/
theorem theorem4_balancingNum_exact {n : ℕ} (heven : Even n) (hn4 : 4 ≤ n) :
    (n : ℝ) / 2 - 2 * Real.sqrt (2 * (n : ℝ) * ((n - 2 * largestPrimeLe (n / 2) : ℕ) : ℝ)) ≤
      (balancingNum n : ℝ) := by
  let p := largestPrimeLe (n / 2)
  have h2_dvd : 2 ∣ n := by rcases heven with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  have hnonempty : {k : ℕ | ∃ S : Fin k → Finset (Fin n), IsBalancingFamily n S}.Nonempty := by
    have hub := lemma16_upper_bound_even h2_dvd hn4
    -- Nonemptiness from the `n / 2` balancing family construction:
    -- Actually, we can extract a balancing family directly from `n / 2`!
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    -- Wait: if empty, `sInf ∅ = 0`, which wouldn't contradict `hub`! So build the `n / 2` witness!
    let k := n / 2
    let e0 : Fin n := ⟨0, by omega⟩
    let S : Fin k → Finset (Fin n) := fun i => {e0, ⟨i.val + 1, by omega⟩}
    have hS : IsBalancingFamily n S := by
      refine ⟨fun i => ?_, fun X hX => ?_⟩
      · have hne : e0 ≠ (⟨i.val + 1, by omega⟩ : Fin n) := by
          intro h; have := congrArg Fin.val h; dsimp [e0] at this; omega
        have hcard2 : (S i).card = 2 := by simp [S, Finset.card_pair hne]
        refine ⟨Finset.card_pos.mp (by omega), fun hu => ?_⟩
        have : (S i).card = n := by rw [hu, Finset.card_univ, Fintype.card_fin]
        omega
      · have hcard_S : ∀ i : Fin k, (S i).card = 2 := fun i => by
          have hne : e0 ≠ (⟨i.val + 1, by omega⟩ : Fin n) := by
            intro h; have := congrArg Fin.val h; dsimp [e0] at this; omega
          simp [S, Finset.card_pair hne]
        let A : Finset (Fin n) :=
          Finset.univ.image (fun i : Fin k => (⟨i.val + 1, by omega⟩ : Fin n))
        have hA_card : A.card = k := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro i j hij; ext; have := congrArg Fin.val hij; dsimp at this; omega
        have he0_notA : e0 ∉ A := by
          simp only [A, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro i hi; have := congrArg Fin.val hi; dsimp [e0] at this; omega
        by_cases h0 : e0 ∈ X
        · have hlt : (X.erase e0).card < A.card := by
            rw [Finset.card_erase_of_mem h0, hA_card]; omega
          have hnot_sub : ¬ A ⊆ X.erase e0 := fun hsub =>
            not_lt.mpr (Finset.card_le_card hsub) hlt
          rw [Finset.not_subset] at hnot_sub
          rcases hnot_sub with ⟨a, haA, ha_not⟩
          rcases Finset.mem_image.mp haA with ⟨i, _, rfl⟩
          have hnotX : (⟨i.val + 1, by omega⟩ : Fin n) ∉ X := by
            intro hmem; apply ha_not; rw [Finset.mem_erase]
            refine ⟨?_, hmem⟩
            intro h; have := congrArg Fin.val h; dsimp [e0] at this; omega
          refine ⟨i, ?_⟩
          have hinter : S i ∩ X = {e0} := by
            ext u; simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, huX⟩
              · rfl
              · exact (hnotX huX).elim
            · rintro rfl; exact ⟨Or.inl rfl, h0⟩
          rw [hinter, Finset.card_singleton, hcard_S i]
        · have hsubX : X ⊆ Finset.univ.erase e0 := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ hu), Finset.mem_univ u⟩
          have hsubA : A ⊆ Finset.univ.erase e0 := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => he0_notA (h ▸ hu), Finset.mem_univ u⟩
          have hinter_ne : (A ∩ X).Nonempty := by
            by_contra hemp2
            rw [Finset.not_nonempty_iff_eq_empty] at hemp2
            have hdisj : Disjoint A X := Finset.disjoint_iff_inter_eq_empty.mpr hemp2
            have hcard_u : (A ∪ X).card = A.card + X.card := Finset.card_union_of_disjoint hdisj
            have hle_u : (A ∪ X).card ≤ (Finset.univ.erase e0).card :=
              Finset.card_le_card (Finset.union_subset hsubA hsubX)
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin] at hle_u
            omega
          rcases hinter_ne with ⟨a, ha⟩
          rw [Finset.mem_inter] at ha
          rcases Finset.mem_image.mp ha.1 with ⟨i, _, rfl⟩
          refine ⟨i, ?_⟩
          have hinter : S i ∩ X = {⟨i.val + 1, by omega⟩} := by
            ext u; simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, huX⟩
              · exact (h0 huX).elim
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, ha.2⟩
          rw [hinter, Finset.card_singleton, hcard_S i]
    have hmem : k ∈ {k : ℕ | ∃ S : Fin k → Finset (Fin n), IsBalancingFamily n S} := ⟨S, hS⟩
    rw [hemp] at hmem
    exact hmem
  have hB_mem := Nat.sInf_mem hnonempty
  rcases hB_mem with ⟨S₀, hS₀⟩
  set k := balancingNum n
  obtain ⟨S, hS, hS_half⟩ := isBalancingFamily_compl_half hS₀
  by_contra hlt
  push Not at hlt
  have h2p_le : 2 * p ≤ n := by have := largestPrimeLe_le (n / 2); omega
  let g := n - 2 * p
  have h2k_lt : 2 * k < n := by
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * (n : ℝ) * (g : ℝ)) := Real.sqrt_nonneg _
    have hk_lt : (k : ℝ) < (n : ℝ) / 2 := by linarith
    have : (2 * k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hgap_sq : 32 * n * g ≤ (n - 2 * k) ^ 2 := by
    have hsqrt_lt : 2 * Real.sqrt (2 * (n : ℝ) * (g : ℝ)) < (n : ℝ) / 2 - (k : ℝ) := by linarith
    have h4sqrt_lt : 4 * Real.sqrt (2 * (n : ℝ) * (g : ℝ)) < ((n - 2 * k : ℕ) : ℝ) := by
      have hcast : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
        rw [Nat.cast_sub h2k_lt.le]; push_cast; ring
      linarith
    have hsq_lt : (4 * Real.sqrt (2 * (n : ℝ) * (g : ℝ))) ^ 2 ≤ ((n - 2 * k : ℕ) : ℝ) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * (n : ℝ) * (g : ℝ))]
    have hmul_sq : (4 * Real.sqrt (2 * (n : ℝ) * (g : ℝ))) ^ 2 = 32 * (n : ℝ) * (g : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hmul_sq] at hsq_lt
    exact_mod_cast hsq_lt
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    obtain ⟨X, _, hX⟩ := Finset.exists_subset_card_eq
      (show n / 2 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
    rcases heven with ⟨m, rfl⟩
    obtain ⟨i, _⟩ := hS.2 X (by omega)
    exact (Fin.elim0 (hk_eq ▸ i))
  obtain ⟨R, hR_card, hSR⟩ :=
    claim18_exists_avoiding_set_exact S (fun i => (hS.1 i).1) hk1 h2k_lt hgap_sq
  let T : Fin k → Finset ℕ := fun i => if Even (S i).card then {(S i).card / 2} else ∅
  have hp_gt : n / 4 < p := by
    have := div_two_lt_largestPrimeLe (n := n / 2) (by omega)
    dsimp [p]
    omega
  have hT_range : ∀ i : Fin k, ∀ t ∈ T i, 1 ≤ t ∧ t < p := by
    intro i t ht
    dsimp [T] at ht
    split_ifs at ht with hev
    · rw [Finset.mem_singleton] at ht
      subst ht
      rcases hev with ⟨m, hm⟩
      have hpos : 0 < (S i).card := (hS.1 i).1.card_pos
      have hle := hS_half i
      omega
    · simp at ht
  have hSR_T : ∀ i : Fin k, ∀ t ∈ T i, (S i ∩ R).card < t := by
    intro i t ht
    dsimp [T] at ht
    split_ifs at ht with hev
    · rw [Finset.mem_singleton] at ht
      subst ht
      have := hSR i
      rcases hev with ⟨m, hm⟩
      omega
    · simp at ht
  have hcov_T : ∀ X : Finset (Fin n), X.card = n / 2 → ∃ i : Fin k, (X ∩ S i).card ∈ T i := by
    intro X hX
    rcases heven with ⟨m, rfl⟩
    obtain ⟨i, hi⟩ := hS.2 X (by omega)
    refine ⟨i, ?_⟩
    have hev : Even (S i).card := ⟨(S i ∩ X).card, by omega⟩
    dsimp [T]
    simp only [hev, ↓reduceIte, Finset.mem_singleton]
    rw [Finset.inter_comm]; omega
  have hp_le := lemma17_general_degree_lower_bound heven hn4 S T hT_range R hR_card hSR_T hcov_T
  have hsum_le : ∑ i : Fin k, (T i).card ≤ k := by
    calc ∑ i : Fin k, (T i).card
        ≤ ∑ _i : Fin k, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp [T]; split_ifs <;> simp
      _ = k := by simp
  have hp_le_k : p ≤ k := hp_le.trans hsum_le
  -- Contradiction: `p = n / 2 - g / 2 ≥ n / 2 - 2 * √(2 * n * g) > k`.
  have hg_le_n : g ≤ n := by omega
  have hhalf_g : (g : ℝ) / 2 ≤ 2 * Real.sqrt (2 * (n : ℝ) * (g : ℝ)) := by
    have hsq : ((g : ℝ) / 2) ^ 2 ≤ (2 * Real.sqrt (2 * (n : ℝ) * (g : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hgR : (g : ℝ) ≤ (n : ℝ) := by exact_mod_cast hg_le_n
      nlinarith
    nlinarith [Real.sqrt_nonneg (2 * (n : ℝ) * (g : ℝ))]
  have hp_eq : (p : ℝ) = (n : ℝ) / 2 - (g : ℝ) / 2 := by
    have : (g : ℝ) = (n : ℝ) - 2 * (p : ℝ) := by
      rw [Nat.cast_sub h2p_le]; push_cast; ring
    linarith
  have hp_le_kR : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp_le_k
  linarith

/-- **Theorem 4 (asymptotic $n / 2 - o(n)$ form)**
(`paper.md:23, 68, 142`):
For every `ε > 0`, eventually for all even `n`, `(1 / 2 - ε) * n ≤ B(n)`. -/
theorem theorem4_balancingNum_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → (1 / 2 - ε) * (n : ℝ) ≤ (balancingNum n : ℝ) := by
  have hδ : 0 < ε ^ 2 / 8 := by positivity
  obtain ⟨M, hM⟩ := eventually_largestPrimeLe_ge hδ
  refine ⟨max 4 (2 * M), fun n hn heven => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hM_half : M ≤ n / 2 := by
    have := le_trans (le_max_right _ _) hn
    omega
  have hp_ge := hM (n / 2) hM_half
  have h2p_le : 2 * largestPrimeLe (n / 2) ≤ n := by
    have := largestPrimeLe_le (n / 2); omega
  have hcast_half : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    rcases heven with ⟨m, rfl⟩
    push_cast
    have : (m + m) / 2 = m := by omega
    rw [this]; ring
  have hg_le : ((n - 2 * largestPrimeLe (n / 2) : ℕ) : ℝ) ≤ (ε ^ 2 / 8) * (n : ℝ) := by
    rw [Nat.cast_sub h2p_le]
    push_cast
    rw [hcast_half] at hp_ge
    linarith
  have hsqrt_le : 2 * Real.sqrt (2 * (n : ℝ) * ((n - 2 * largestPrimeLe (n / 2) : ℕ) : ℝ)) ≤
      ε * (n : ℝ) := by
    have hprod : 2 * (n : ℝ) * ((n - 2 * largestPrimeLe (n / 2) : ℕ) : ℝ) ≤
        (ε * (n : ℝ) / 2) ^ 2 := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      calc 2 * (n : ℝ) * ((n - 2 * largestPrimeLe (n / 2) : ℕ) : ℝ)
          ≤ 2 * (n : ℝ) * ((ε ^ 2 / 8) * (n : ℝ)) := by nlinarith
        _ = (ε * (n : ℝ) / 2) ^ 2 := by ring
    have hsq := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  have hexact := theorem4_balancingNum_exact heven hn4
  linarith

end Theorem4AndClaim18

end Papers.lipics_icalp_2019_72
