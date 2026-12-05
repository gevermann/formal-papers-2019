module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ganesa Moorthy, "Novel Approach to
   Infinite Products Using Multiplicative Modulus Function", arXiv:1912.03410 (v1),
   https://arxiv.org/abs/1912.03410v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_1912_03410.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Rearrangements and Subproducts of Infinite Products

This module formalizes Section 3 of C. Ganesa Moorthy, *Novel Approach to Infinite Products Using
Multiplicative Modulus Function* (`arXiv:1912.03410v1`):

- Rearrangements of sequences of positive real numbers (`IsRearrangement`).
- Multiplicative counterpart of Riemann's rearrangement theorem for conditionally convergent
  positive infinite products (`exists_rearrangement_liminf_limsup`, Theorem 3.1) and its
  converse observation (`mAbsMultipliable_of_forall_rearrangement_seqMultipliable`, Remark 3.2).
- Unconditional convergence of every rearrangement of an `m`-absolutely convergent product to the
  same product (`MAbsMultipliable.rearrangement_hasSeqProd`, Theorem 3.3).
- Subproducts (`IsSubproduct`), their `m`-absolute convergence
  (`MAbsMultipliable.subproduct_mAbsMultipliable`), uniform Cauchy convergence of bounded-exponent
  powers (`MAbsMultipliable.uniform_rpow_cauchy`, Theorem 3.5), and uniform Cauchy convergence of
  all subproducts (`MAbsMultipliable.uniform_subproduct_cauchy`, Corollary 3.6).

## Main declarations

- `Papers.arxiv_1912_03410.IsRearrangement`: bijection-induced rearrangement relation on `ℕ → ℝ`.
- `Papers.arxiv_1912_03410.exists_rearrangement_liminf_limsup`: multiplicative Riemann
  rearrangement theorem achieving prescribed `liminf` and `limsup` in `[0, ∞]`.
- `Papers.arxiv_1912_03410.mAbsMultipliable_of_forall_rearrangement_seqMultipliable`: `m`-absolute
  convergence from convergence of all rearrangements.
- `Papers.arxiv_1912_03410.MAbsMultipliable.rearrangement_hasSeqProd`: invariance of convergence
  and product value under arbitrary rearrangements for `m`-absolutely convergent products.
- `Papers.arxiv_1912_03410.IsSubproduct`: infinite subproduct predicate (`b k = a k` or `1` with
  infinitely many indices `b k = a k`).
- `Papers.arxiv_1912_03410.MAbsMultipliable.subproduct_mAbsMultipliable`: `m`-absolute convergence
  of every subproduct of an `m`-absolutely convergent product.
- `Papers.arxiv_1912_03410.MAbsMultipliable.uniform_rpow_cauchy`: uniform Cauchy convergence of
  `∏ a_k^{c_k}` over all exponent sequences `c_k ∈ [-1, 1]`.
- `Papers.arxiv_1912_03410.MAbsMultipliable.uniform_subproduct_cauchy`: uniform Cauchy convergence
  over all subproducts of an `m`-absolutely convergent product.

## Source correspondence

- `main.tex`, Section 3 (Theorem 3.1, Remark 3.2, Theorem 3.3,
  Definition 3.4, Theorem 3.5, Corollary 3.6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1912_03410

open Filter Finset
open scoped ENNReal Topology

/-! ### Rearrangement Relation -/

/-- A sequence `a' : ℕ → ℝ` is a rearrangement of `a : ℕ → ℝ` if there is a permutation
`σ : ℕ ≃ ℕ` such that `a' n = a (σ n)` for all `n`. -/
@[expose] def IsRearrangement (a a' : ℕ → ℝ) : Prop :=
  ∃ σ : ℕ ≃ ℕ, ∀ n, a' n = a (σ n)

lemma isRearrangement_def (a a' : ℕ → ℝ) :
    IsRearrangement a a' ↔ ∃ σ : ℕ ≃ ℕ, ∀ n, a' n = a (σ n) := Iff.rfl

@[simp] lemma isRearrangement_iff (a a' : ℕ → ℝ) :
    IsRearrangement a a' ↔ ∃ σ : ℕ ≃ ℕ, ∀ n, a' n = a (σ n) := Iff.rfl

lemma isRearrangement_refl (a : ℕ → ℝ) : IsRearrangement a a := ⟨Equiv.refl ℕ, fun _ ↦ rfl⟩

lemma isRearrangement_symm {a a' : ℕ → ℝ} (h : IsRearrangement a a') : IsRearrangement a' a := by
  obtain ⟨σ, hσ⟩ := h; exact ⟨σ.symm, fun n ↦ by rw [hσ, Equiv.apply_symm_apply]⟩

lemma isRearrangement_trans {a b c : ℕ → ℝ} (hab : IsRearrangement a b)
    (hbc : IsRearrangement b c) : IsRearrangement a c := by
  obtain ⟨σ₁, hσ₁⟩ := hab; obtain ⟨σ₂, hσ₂⟩ := hbc
  exact ⟨σ₂.trans σ₁, fun n ↦ by simp [hσ₂, hσ₁]⟩

/-! ### Finite Product Helpers -/

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using finset_prod_le_prod_nonneg s (fun _ _ ↦ zero_le_one) hf

private lemma finset_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    {f : ι → ℝ} (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    finset_one_le_prod _ fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).1
  have h2 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi ↦ le_trans zero_le_one (hf i (hst hi))
  exact le_mul_of_one_le_left h2 h1

/-! ### Theorem 3.1 and Remark 3.2: Multiplicative Riemann Rearrangement -/

private lemma monotone_tendsto_atTop_of_not_seqMultipliable {f : ℕ → ℝ}
    (hf : ∀ n, 1 ≤ f n) (hnot : ¬ SeqMultipliable f) :
    Tendsto (partialProd f) atTop atTop := by
  have hmono : Monotone (partialProd f) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [partialProd_succ]
    exact le_mul_of_one_le_right
      (partialProd_pos (fun k ↦ lt_of_lt_of_le zero_lt_one (hf k)) n).le (hf (n + 1))
  have hnot_bdd : ¬ BddAbove (Set.range (partialProd f)) := by
    rintro ⟨M, hM⟩
    exact hnot (seqMultipliable_of_monotone_bddAbove hf ⟨M, fun n ↦ hM ⟨n, rfl⟩⟩)
  exact hmono.tendsto_atTop_atTop fun M ↦ by
    by_contra h
    push Not at h
    exact hnot_bdd ⟨M, Set.forall_mem_range.mpr fun n ↦ (h n).le⟩

private lemma tendsto_partialProd_mulPosPart_and_mulNegPart {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hconv : SeqMultipliable a) (hnot_mabs : ¬ MAbsMultipliable a) :
    Tendsto (partialProd (fun n ↦ mulPosPart (a n))) atTop atTop ∧
      Tendsto (partialProd (fun n ↦ mulNegPart (a n))) atTop atTop := by
  have hp_not : ¬ SeqMultipliable (fun n ↦ mulPosPart (a n)) := by
    intro hp
    have hq_eq : (fun n ↦ mulNegPart (a n)) = fun n ↦ mulPosPart (a n) / a n := by
      ext n
      calc mulNegPart (a n)
          = mulPosPart (a n) / (mulPosPart (a n) / mulNegPart (a n)) := by
            field_simp [(mulPosPart_pos (ha n)).ne', (mulNegPart_pos (ha n)).ne']
        _ = mulPosPart (a n) / a n := by rw [mulPosPart_div_mulNegPart (ha n)]
    have hq : SeqMultipliable (fun n ↦ mulNegPart (a n)) := by
      rw [hq_eq]
      exact (hp.hasSeqProd.div hconv.hasSeqProd).seqMultipliable
    have hm_eq : (fun n ↦ mulModulus (a n)) = fun n ↦ mulPosPart (a n) * mulNegPart (a n) := by
      ext n
      exact (mulPosPart_mul_mulNegPart (ha n)).symm
    have hm : SeqMultipliable (fun n ↦ mulModulus (a n)) := by
      rw [hm_eq]
      exact (hp.hasSeqProd.mul hq.hasSeqProd).seqMultipliable
    exact hnot_mabs ⟨ha, hm⟩
  have hq_not : ¬ SeqMultipliable (fun n ↦ mulNegPart (a n)) := by
    intro hq
    have hp_eq : (fun n ↦ mulPosPart (a n)) = fun n ↦ a n * mulNegPart (a n) := by
      ext n
      calc mulPosPart (a n)
          = (mulPosPart (a n) / mulNegPart (a n)) * mulNegPart (a n) := by
            field_simp [(mulNegPart_pos (ha n)).ne']
        _ = a n * mulNegPart (a n) := by rw [mulPosPart_div_mulNegPart (ha n)]
    have hp : SeqMultipliable (fun n ↦ mulPosPart (a n)) := by
      rw [hp_eq]
      exact (hconv.hasSeqProd.mul hq.hasSeqProd).seqMultipliable
    have hm_eq : (fun n ↦ mulModulus (a n)) = fun n ↦ mulPosPart (a n) * mulNegPart (a n) := by
      ext n
      exact (mulPosPart_mul_mulNegPart (ha n)).symm
    have hm : SeqMultipliable (fun n ↦ mulModulus (a n)) := by
      rw [hm_eq]
      exact (hp.hasSeqProd.mul hq.hasSeqProd).seqMultipliable
    exact hnot_mabs ⟨ha, hm⟩
  exact ⟨monotone_tendsto_atTop_of_not_seqMultipliable
      (fun n ↦ one_le_mulPosPart (ha n)) hp_not,
    monotone_tendsto_atTop_of_not_seqMultipliable
      (fun n ↦ one_le_mulNegPart (ha n)) hq_not⟩

private lemma mulPosPart_eq_one_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    mulPosPart x = 1 := by
  rw [mulPosPart_def, mulModulus_eq_of_le_one hx0 hx1.le, inv_mul_cancel₀ hx0.ne',
    Real.one_rpow]

private lemma mulPosPart_eq_self_of_one_le {x : ℝ} (hx1 : 1 ≤ x) : mulPosPart x = x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [mulPosPart_def, mulModulus_eq_of_one_le hx1, ← sq, ← Real.rpow_natCast,
    ← Real.rpow_mul hx0.le]; norm_num

private lemma mulNegPart_eq_one_of_one_le {x : ℝ} (hx1 : 1 ≤ x) : mulNegPart x = 1 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [mulNegPart_def, mulModulus_eq_of_one_le hx1, div_self hx0.ne', Real.one_rpow]

private lemma mulNegPart_eq_inv_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    mulNegPart x = x⁻¹ := by
  rw [mulNegPart_def, mulModulus_eq_of_le_one hx0 hx1.le, div_eq_mul_inv,
    ← sq, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hx0.le)]; norm_num

private lemma infinite_pos_and_neg_factors {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hp_lim : Tendsto (partialProd (fun n ↦ mulPosPart (a n))) atTop atTop)
    (hq_lim : Tendsto (partialProd (fun n ↦ mulNegPart (a n))) atTop atTop) :
    (Set.ofPred (fun n ↦ 1 ≤ a n)).Infinite ∧ (Set.ofPred (fun n ↦ a n < 1)).Infinite := by
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨N, _, hN⟩ := BddAbove.exists_ge hfin.bddAbove 0
    have hconst : ∀ n, N ≤ n →
        partialProd (fun k ↦ mulPosPart (a k)) n = partialProd (fun k ↦ mulPosPart (a k)) N := by
      intro n hn; induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hk_not : ¬ (1 ≤ a (k + 1)) := fun hge ↦ by
          have := hN (k + 1) (Set.mem_ofPred.mpr hge); omega
        push Not at hk_not
        rw [partialProd_succ, mulPosPart_eq_one_of_lt_one (ha (k + 1)) hk_not, mul_one, ih]
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
      (hp_lim.eventually_gt_atTop (partialProd (fun k ↦ mulPosPart (a k)) N))
    have h1 := hn (max n N) (le_max_left _ _)
    rw [hconst (max n N) (le_max_right _ _)] at h1; exact lt_irrefl _ h1
  · obtain ⟨N, _, hN⟩ := BddAbove.exists_ge hfin.bddAbove 0
    have hconst : ∀ n, N ≤ n →
        partialProd (fun k ↦ mulNegPart (a k)) n = partialProd (fun k ↦ mulNegPart (a k)) N := by
      intro n hn; induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hk_not : ¬ (a (k + 1) < 1) := fun hlt ↦ by
          have := hN (k + 1) (Set.mem_ofPred.mpr hlt); omega
        push Not at hk_not
        rw [partialProd_succ, mulNegPart_eq_one_of_one_le hk_not, mul_one, ih]
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
      (hq_lim.eventually_gt_atTop (partialProd (fun k ↦ mulNegPart (a k)) N))
    have h1 := hn (max n N) (le_max_left _ _)
    rw [hconst (max n N) (le_max_right _ _)] at h1; exact lt_irrefl _ h1

private lemma filter_range_nth_succ_eq_image {p : ℕ → Prop} [DecidablePred p]
    (hp : (Set.ofPred p).Infinite) (m : ℕ) :
    {n ∈ Finset.range (Nat.nth p m + 1) | p n} = (Finset.range (m + 1)).image (Nat.nth p) := by
  induction m with
  | zero =>
    have hsub : {n ∈ Finset.range (Nat.nth p 0) | p n} = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hpn
      have hle : Nat.nth p 0 ≤ n := by
        rw [Nat.nth_zero]
        exact Nat.sInf_le (Set.mem_ofPred.mpr hpn)
      have hlt : n < Nat.nth p 0 := Finset.mem_range.mp hn
      omega
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [Nat.nth_mem_of_infinite hp 0, ↓reduceIte, hsub]
    ext x; simp
  | succ m ih =>
    have hstep : {n ∈ Finset.range (Nat.nth p (m + 1) + 1) | p n} =
        insert (Nat.nth p (m + 1)) {n ∈ Finset.range (Nat.nth p (m + 1)) | p n} := by
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [Nat.nth_mem_of_infinite hp (m + 1), ↓reduceIte]
    rw [hstep, Nat.filter_range_nth_eq_insert_of_infinite hp m]
    have hprev : {n ∈ Finset.range (Nat.nth p m + 1) | p n} =
        insert (Nat.nth p m) {n ∈ Finset.range (Nat.nth p m) | p n} := by
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [Nat.nth_mem_of_infinite hp m, ↓reduceIte]
    rw [← hprev, ih]
    conv_rhs => rw [Finset.range_add_one, Finset.image_insert]

private lemma prod_nth_eq_partialProd {p : ℕ → Prop}
    (hp : (Set.ofPred p).Infinite) (f : ℕ → ℝ) (hf1 : ∀ n, ¬ p n → f n = 1) (m : ℕ) :
    ∏ i ∈ Finset.range (m + 1), f (Nat.nth p i) = partialProd f (Nat.nth p m) := by
  classical
  rw [partialProd_def, ← Finset.prod_filter_mul_prod_filter_not (Finset.range (Nat.nth p m + 1)) p]
  have h1 : ∏ n ∈ Finset.range (Nat.nth p m + 1) with ¬ p n, f n = 1 :=
    Finset.prod_eq_one fun n hn ↦ hf1 n (Finset.mem_filter.mp hn).2
  rw [h1, mul_one, filter_range_nth_succ_eq_image hp m,
    Finset.prod_image (Nat.nth_injective hp).injOn]

private lemma exists_target_seqs (α β : ℝ≥0∞) (hαβ : α ≤ β) :
    ∃ αSeq βSeq : ℕ → ℝ,
      (∀ n, 0 < αSeq n) ∧ (∀ n, 0 < βSeq n) ∧ (∀ n, αSeq n < βSeq n) ∧
      1 ≤ βSeq 0 ∧ (∀ n, αSeq n ≤ βSeq (n + 1)) ∧
      Tendsto (fun n ↦ ENNReal.ofReal (αSeq n)) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ ENNReal.ofReal (βSeq n)) atTop (𝓝 β) := by
  by_cases hβ : β = ⊤
  · subst hβ
    by_cases hα : α = ⊤
    · subst hα
      refine ⟨fun n ↦ (n : ℝ) + 1, fun n ↦ (n : ℝ) + 2,
        fun n ↦ by positivity, fun n ↦ by positivity,
        fun n ↦ by dsimp only; linarith, by norm_num,
        fun n ↦ by dsimp only; push_cast; linarith, ?_, ?_⟩
      · refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun x ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (x : ℝ)
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        rw [ENNReal.coe_lt_ofReal]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      · refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun x ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (x : ℝ)
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        rw [ENNReal.coe_lt_ofReal]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
    · let r : ℝ := α.toReal
      have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
      have hr_eq : ENNReal.ofReal r = α := ENNReal.ofReal_toReal hα
      refine ⟨fun n ↦ r + 1 / ((n : ℝ) + 2), fun n ↦ r + (n : ℝ) + 2,
        fun n ↦ by positivity, fun n ↦ by positivity,
        fun n ↦ ?_, by dsimp only; linarith, fun n ↦ ?_, ?_, ?_⟩
      · dsimp only
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      · dsimp only
        push_cast
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      · have hshift : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
            fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
          ext n; push_cast; ring
        have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          rw [hshift]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have hlim : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 2)) atTop (𝓝 (r + 0)) :=
          tendsto_const_nhds.add h1
        rw [add_zero] at hlim
        have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
        rwa [hr_eq] at hcomp
      · refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun x ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (x : ℝ)
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        rw [ENNReal.coe_lt_ofReal]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
  · have hα : α ≠ ⊤ := ne_top_of_le_ne_top hβ hαβ
    let a₀ : ℝ := α.toReal
    let b₀ : ℝ := β.toReal
    have ha₀_nonneg : 0 ≤ a₀ := ENNReal.toReal_nonneg
    have hab : a₀ ≤ b₀ := (ENNReal.toReal_le_toReal hα hβ).mpr hαβ
    have ha₀_eq : ENNReal.ofReal a₀ = α := ENNReal.ofReal_toReal hα
    have hb₀_eq : ENNReal.ofReal b₀ = β := ENNReal.ofReal_toReal hβ
    refine ⟨fun n ↦ a₀ + (1 / 2 : ℝ) ^ (n + 2),
      fun n ↦ if n = 0 then max 1 (b₀ + 1) else b₀ + (1 / 2 : ℝ) ^ (n + 1),
      fun n ↦ by positivity, fun n ↦ ?_, fun n ↦ ?_, ?_, fun n ↦ ?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      · positivity
    · dsimp only
      split_ifs with hn0
      · subst hn0
        have hpow : (1 / 2 : ℝ) ^ (0 + 2) < 1 := by norm_num
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · have hpow : (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ (n + 1) :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
        linarith
    · simp
    · dsimp only
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have heq : n + 1 + 1 = n + 2 := by omega
      rw [heq]
      linarith
    · have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 2)
      have hlim : Tendsto (fun n : ℕ ↦ a₀ + (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 (a₀ + 0)) :=
        tendsto_const_nhds.add hpow
      rw [add_zero] at hlim
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
      rwa [ha₀_eq] at hcomp
    · have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      have hlim1 : Tendsto (fun n : ℕ ↦ b₀ + (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 (b₀ + 0)) :=
        tendsto_const_nhds.add hpow
      rw [add_zero] at hlim1
      have hlim2 : Tendsto (fun n : ℕ ↦ if n = 0 then max 1 (b₀ + 1)
          else b₀ + (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 b₀) := by
        refine hlim1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
        have hn0 : n ≠ 0 := by omega
        simp [hn0]
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim2
      rwa [hb₀_eq] at hcomp

private noncomputable def greedyStage (P Q αSeq βSeq : ℕ → ℝ)
    (hex_m : ∀ n m k, ∃ d, βSeq n < P (m + d + 1) * Q k)
    (hex_k : ∀ n m k, ∃ e, P m * Q (k + e + 1) < αSeq n) : ℕ → ℕ × ℕ := by
  classical
  exact Nat.rec (0, 0) fun n mk ↦
    let d := Nat.find (hex_m n mk.1 mk.2)
    let m' := mk.1 + d + 1
    let e := Nat.find (hex_k n m' mk.2)
    (m', mk.2 + e + 1)

private lemma greedyStage_spec {P Q αSeq βSeq : ℕ → ℝ}
    (hex_m : ∀ n m k, ∃ d, βSeq n < P (m + d + 1) * Q k)
    (hex_k : ∀ n m k, ∃ e, P m * Q (k + e + 1) < αSeq n)
    (hαβ_seq : ∀ n, αSeq n < βSeq n) (hβ0 : 1 ≤ βSeq 0) (hα_le_β_succ : ∀ n, αSeq n ≤ βSeq (n + 1))
    (hP0 : P 0 = 1) (hQ0 : Q 0 = 1) :
    let mSeq : ℕ → ℕ := fun n ↦ (greedyStage P Q αSeq βSeq hex_m hex_k n).1
    let kSeq : ℕ → ℕ := fun n ↦ (greedyStage P Q αSeq βSeq hex_m hex_k n).2
    mSeq 0 = 0 ∧ kSeq 0 = 0 ∧
      (∀ n, mSeq n < mSeq (n + 1)) ∧ (∀ n, kSeq n < kSeq (n + 1)) ∧
      (∀ n, βSeq n < P (mSeq (n + 1)) * Q (kSeq n)) ∧
      (∀ n, P (mSeq (n + 1)) * Q (kSeq (n + 1)) < αSeq n) ∧
      (∀ n, P (mSeq (n + 1) - 1) * Q (kSeq n) ≤ βSeq n) ∧
      (∀ n, αSeq n ≤ P (mSeq (n + 1)) * Q (kSeq (n + 1) - 1)) := by
  classical
  intro mSeq kSeq
  have hm0 : mSeq 0 = 0 := rfl
  have hk0 : kSeq 0 = 0 := rfl
  have hstep_m : ∀ n, mSeq (n + 1) = mSeq n + Nat.find (hex_m n (mSeq n) (kSeq n)) + 1 :=
    fun _ ↦ rfl
  have hstep_k : ∀ n, kSeq (n + 1) = kSeq n + Nat.find (hex_k n (mSeq (n + 1)) (kSeq n)) + 1 :=
    fun _ ↦ rfl
  have hm_lt : ∀ n, mSeq n < mSeq (n + 1) := fun n ↦ by rw [hstep_m n]; omega
  have hk_lt : ∀ n, kSeq n < kSeq (n + 1) := fun n ↦ by rw [hstep_k n]; omega
  have hx_gt : ∀ n, βSeq n < P (mSeq (n + 1)) * Q (kSeq n) := fun n ↦ by
    rw [hstep_m n]; exact Nat.find_spec (hex_m n (mSeq n) (kSeq n))
  have hy_lt : ∀ n, P (mSeq (n + 1)) * Q (kSeq (n + 1)) < αSeq n := fun n ↦ by
    rw [hstep_k n]; exact Nat.find_spec (hex_k n (mSeq (n + 1)) (kSeq n))
  have hy_le_β : ∀ n, P (mSeq n) * Q (kSeq n) ≤ βSeq n := by
    intro n
    cases n with
    | zero => rw [hm0, hk0, hP0, hQ0, mul_one]; exact hβ0
    | succ n => exact le_trans (hy_lt n).le (hα_le_β_succ n)
  have hx_prev_le : ∀ n, P (mSeq (n + 1) - 1) * Q (kSeq n) ≤ βSeq n := by
    intro n
    have hm_def := hstep_m n
    have hmin : ∀ m', m' < Nat.find (hex_m n (mSeq n) (kSeq n)) →
        ¬ (βSeq n < P (mSeq n + m' + 1) * Q (kSeq n)) :=
      fun _ hm' ↦ Nat.find_min (hex_m n (mSeq n) (kSeq n)) hm'
    generalize Nat.find (hex_m n (mSeq n) (kSeq n)) = d at hm_def hmin
    cases d with
    | zero =>
      have hm_eq : mSeq (n + 1) - 1 = mSeq n := by omega
      rw [hm_eq]; exact hy_le_β n
    | succ d' =>
      have hm_eq : mSeq (n + 1) - 1 = mSeq n + d' + 1 := by omega
      rw [hm_eq]; exact not_lt.mp (hmin d' (Nat.lt_succ_self d'))
  have hy_prev_ge : ∀ n, αSeq n ≤ P (mSeq (n + 1)) * Q (kSeq (n + 1) - 1) := by
    intro n
    have hk_def := hstep_k n
    have hmin : ∀ e', e' < Nat.find (hex_k n (mSeq (n + 1)) (kSeq n)) →
        ¬ (P (mSeq (n + 1)) * Q (kSeq n + e' + 1) < αSeq n) :=
      fun _ he' ↦ Nat.find_min (hex_k n (mSeq (n + 1)) (kSeq n)) he'
    generalize Nat.find (hex_k n (mSeq (n + 1)) (kSeq n)) = e at hk_def hmin
    cases e with
    | zero =>
      have hk_eq : kSeq (n + 1) - 1 = kSeq n := by omega
      rw [hk_eq]; exact le_trans (hαβ_seq n).le (hx_gt n).le
    | succ e' =>
      have hk_eq : kSeq (n + 1) - 1 = kSeq n + e' + 1 := by omega
      rw [hk_eq]; exact not_lt.mp (hmin e' (Nat.lt_succ_self e'))
  exact ⟨hm0, hk0, hm_lt, hk_lt, hx_gt, hy_lt, hx_prev_le, hy_prev_ge⟩

private lemma exists_interval_of_strictMono {s : ℕ → ℕ} (hs0 : s 0 = 0)
    (hs_lt : ∀ n, s n < s (n + 1)) (x : ℕ) :
    ∃ n, s n ≤ x ∧ x < s (n + 1) := by
  classical
  have hs_sm : StrictMono s := strictMono_nat_of_lt_succ hs_lt
  have hex : ∃ k, x < s k := ⟨x + 1, by
    have hid : x + 1 ≤ s (x + 1) := hs_sm.id_le (x + 1)
    omega⟩
  have hk_pos : Nat.find hex ≠ 0 := fun h0 ↦ by
    have := Nat.find_spec hex; rw [h0, hs0] at this; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos
  refine ⟨n, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
  have hlt := Nat.find_spec hex
  rwa [hn] at hlt

private lemma unique_interval_of_strictMono {s : ℕ → ℕ} (hs_lt : ∀ n, s n < s (n + 1))
    {n₁ n₂ x : ℕ} (h1 : s n₁ ≤ x) (h2 : x < s (n₁ + 1)) (h3 : s n₂ ≤ x) (h4 : x < s (n₂ + 1)) :
    n₁ = n₂ := by
  have hs_sm : StrictMono s := strictMono_nat_of_lt_succ hs_lt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : s (n₁ + 1) ≤ s n₂ := hs_sm.monotone (Nat.succ_le_of_lt hlt); omega
  · have : s (n₂ + 1) ≤ s n₁ := hs_sm.monotone (Nat.succ_le_of_lt hgt); omega

private noncomputable def blockEquiv (a : ℕ → ℝ)
    (hpos_inf : (Set.ofPred (fun n ↦ 1 ≤ a n)).Infinite)
    (hneg_inf : (Set.ofPred (fun n ↦ a n < 1)).Infinite) (mSeq kSeq : ℕ → ℕ)
    (hm0 : mSeq 0 = 0) (hk0 : kSeq 0 = 0)
    (hm_lt : ∀ n, mSeq n < mSeq (n + 1)) (hk_lt : ∀ n, kSeq n < kSeq (n + 1)) : ℕ ≃ ℕ := by
  classical
  let idxPos : ℕ → ℕ := Nat.nth (fun n ↦ 1 ≤ a n)
  let idxNeg : ℕ → ℕ := Nat.nth (fun n ↦ a n < 1)
  let T : ℕ → ℕ := fun n ↦ mSeq n + kSeq n
  have hT0 : T 0 = 0 := by dsimp [T]; omega
  have hT_lt : ∀ n, T n < T (n + 1) := fun n ↦ by have := hm_lt n; have := hk_lt n; dsimp [T]; omega
  let stageOfT : ℕ → ℕ := fun N ↦ Nat.find (exists_interval_of_strictMono hT0 hT_lt N)
  have hstT_spec : ∀ N, T (stageOfT N) ≤ N ∧ N < T (stageOfT N + 1) :=
    fun N ↦ Nat.find_spec (exists_interval_of_strictMono hT0 hT_lt N)
  have hstT_eq : ∀ {N n}, T n ≤ N → N < T (n + 1) → stageOfT N = n := fun h1 h2 ↦
    unique_interval_of_strictMono hT_lt (hstT_spec _).1 (hstT_spec _).2 h1 h2
  let stageOfM : ℕ → ℕ := fun i ↦ Nat.find (exists_interval_of_strictMono hm0 hm_lt i)
  have hstM_spec : ∀ i, mSeq (stageOfM i) ≤ i ∧ i < mSeq (stageOfM i + 1) :=
    fun i ↦ Nat.find_spec (exists_interval_of_strictMono hm0 hm_lt i)
  have hstM_eq : ∀ {i n}, mSeq n ≤ i → i < mSeq (n + 1) → stageOfM i = n := fun h1 h2 ↦
    unique_interval_of_strictMono hm_lt (hstM_spec _).1 (hstM_spec _).2 h1 h2
  let stageOfK : ℕ → ℕ := fun j ↦ Nat.find (exists_interval_of_strictMono hk0 hk_lt j)
  have hstK_spec : ∀ j, kSeq (stageOfK j) ≤ j ∧ j < kSeq (stageOfK j + 1) :=
    fun j ↦ Nat.find_spec (exists_interval_of_strictMono hk0 hk_lt j)
  have hstK_eq : ∀ {j n}, kSeq n ≤ j → j < kSeq (n + 1) → stageOfK j = n := fun h1 h2 ↦
    unique_interval_of_strictMono hk_lt (hstK_spec _).1 (hstK_spec _).2 h1 h2
  exact
    { toFun := fun N ↦
        let n := stageOfT N
        let off := N - T n
        if off < mSeq (n + 1) - mSeq n then
          idxPos (mSeq n + off)
        else
          idxNeg (kSeq n + (off - (mSeq (n + 1) - mSeq n)))
      invFun := fun x ↦
        if 1 ≤ a x then
          let i := Nat.count (fun r ↦ 1 ≤ a r) x
          let n := stageOfM i
          T n + (i - mSeq n)
        else
          let j := Nat.count (fun r ↦ a r < 1) x
          let n := stageOfK j
          T n + (mSeq (n + 1) - mSeq n) + (j - kSeq n)
      left_inv := fun N ↦ by
        dsimp only
        obtain ⟨n, hn⟩ : ∃ n, stageOfT N = n := ⟨_, rfl⟩
        have hTn : T n ≤ N := by rw [← hn]; exact (hstT_spec N).1
        have hTn1 : N < T (n + 1) := by rw [← hn]; exact (hstT_spec N).2
        simp only [hn]
        dsimp only [T] at hTn hTn1 ⊢
        split_ifs with hoff h1 h2
        · rw [Nat.count_nth_of_infinite hpos_inf,
            hstM_eq (by omega : mSeq n ≤ mSeq n + (N - (mSeq n + kSeq n)))
              (by omega : mSeq n + (N - (mSeq n + kSeq n)) < mSeq (n + 1))]
          omega
        · exact absurd (Nat.nth_mem_of_infinite hpos_inf _) h1
        · have hlt := Nat.nth_mem_of_infinite hneg_inf
            (kSeq n + (N - (mSeq n + kSeq n) - (mSeq (n + 1) - mSeq n)))
          linarith
        · rw [Nat.count_nth_of_infinite hneg_inf]
          have hk1 : kSeq n ≤ kSeq n + (N - (mSeq n + kSeq n) - (mSeq (n + 1) - mSeq n)) := by omega
          have hk2 : kSeq n + (N - (mSeq n + kSeq n) - (mSeq (n + 1) - mSeq n)) < kSeq (n + 1) := by
            omega
          rw [hstK_eq hk1 hk2]; omega
      right_inv := fun x ↦ by
        dsimp only
        by_cases hx : 1 ≤ a x
        · simp only [hx, ↓reduceIte]
          obtain ⟨i, hi⟩ : ∃ i, Nat.count (fun r ↦ 1 ≤ a r) x = i := ⟨_, rfl⟩
          obtain ⟨n, hn⟩ : ∃ n, stageOfM i = n := ⟨_, rfl⟩
          have hm1 : mSeq n ≤ i := by rw [← hn]; exact (hstM_spec i).1
          have hm2 : i < mSeq (n + 1) := by rw [← hn]; exact (hstM_spec i).2
          simp only [hi, hn]
          have h1 : T n ≤ T n + (i - mSeq n) := by omega
          have h2 : T n + (i - mSeq n) < T (n + 1) := by have := hk_lt n; dsimp [T]; omega
          rw [hstT_eq h1 h2]
          dsimp only [T]
          split_ifs with hoff
          · have hi_eq : mSeq n + (mSeq n + kSeq n + (i - mSeq n) - (mSeq n + kSeq n)) = i := by
              omega
            rw [hi_eq, ← hi]; exact Nat.nth_count hx
          · omega
        · simp only [hx, ↓reduceIte]
          have hx_lt : a x < 1 := not_le.mp hx
          obtain ⟨j, hj⟩ : ∃ j, Nat.count (fun r ↦ a r < 1) x = j := ⟨_, rfl⟩
          obtain ⟨n, hn⟩ : ∃ n, stageOfK j = n := ⟨_, rfl⟩
          have hk1 : kSeq n ≤ j := by rw [← hn]; exact (hstK_spec j).1
          have hk2 : j < kSeq (n + 1) := by rw [← hn]; exact (hstK_spec j).2
          simp only [hj, hn]
          have h1 : T n ≤ T n + (mSeq (n + 1) - mSeq n) + (j - kSeq n) := by omega
          have h2 : T n + (mSeq (n + 1) - mSeq n) + (j - kSeq n) < T (n + 1) := by
            have := hm_lt n; dsimp [T]; omega
          rw [hstT_eq h1 h2]
          dsimp only [T]
          split_ifs with hoff
          · omega
          · have hj_eq : kSeq n +
                (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) + (j - kSeq n) -
                  (mSeq n + kSeq n) - (mSeq (n + 1) - mSeq n)) = j := by omega
            rw [hj_eq, ← hj]; exact Nat.nth_count hx_lt }

private lemma blockEquiv_apply_pos {a : ℕ → ℝ}
    {hpos_inf : (Set.ofPred (fun n ↦ 1 ≤ a n)).Infinite}
    {hneg_inf : (Set.ofPred (fun n ↦ a n < 1)).Infinite} {mSeq kSeq : ℕ → ℕ}
    {hm0 : mSeq 0 = 0} {hk0 : kSeq 0 = 0}
    {hm_lt : ∀ n, mSeq n < mSeq (n + 1)} {hk_lt : ∀ n, kSeq n < kSeq (n + 1)}
    {n r : ℕ} (hr1 : mSeq n + kSeq n ≤ r)
    (hr2 : r < mSeq n + kSeq n + (mSeq (n + 1) - mSeq n)) :
    blockEquiv a hpos_inf hneg_inf mSeq kSeq hm0 hk0 hm_lt hk_lt r =
      Nat.nth (fun k ↦ 1 ≤ a k) (mSeq n + (r - (mSeq n + kSeq n))) := by
  have hT_lt : ∀ s, mSeq s + kSeq s < mSeq (s + 1) + kSeq (s + 1) := fun s ↦ by
    have := hm_lt s; have := hk_lt s; omega
  have hr_lt : r < mSeq (n + 1) + kSeq (n + 1) := by have := hk_lt n; omega
  have hs0 : mSeq 0 + kSeq 0 = 0 := by omega
  dsimp only [blockEquiv, Equiv.coe_fn_mk]
  have hst : Nat.find (exists_interval_of_strictMono hs0 hT_lt r) = n :=
    unique_interval_of_strictMono hT_lt
      (Nat.find_spec (exists_interval_of_strictMono hs0 hT_lt r)).1
      (Nat.find_spec (exists_interval_of_strictMono hs0 hT_lt r)).2 hr1 hr_lt
  have hoff : r - (mSeq n + kSeq n) < mSeq (n + 1) - mSeq n := by omega
  simp only [hst, hoff, ↓reduceIte]

private lemma blockEquiv_apply_neg {a : ℕ → ℝ}
    {hpos_inf : (Set.ofPred (fun n ↦ 1 ≤ a n)).Infinite}
    {hneg_inf : (Set.ofPred (fun n ↦ a n < 1)).Infinite} {mSeq kSeq : ℕ → ℕ}
    {hm0 : mSeq 0 = 0} {hk0 : kSeq 0 = 0}
    {hm_lt : ∀ n, mSeq n < mSeq (n + 1)} {hk_lt : ∀ n, kSeq n < kSeq (n + 1)}
    {n r : ℕ} (hr1 : mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) ≤ r)
    (hr2 : r < mSeq (n + 1) + kSeq (n + 1)) :
    blockEquiv a hpos_inf hneg_inf mSeq kSeq hm0 hk0 hm_lt hk_lt r =
      Nat.nth (fun k ↦ a k < 1)
        (kSeq n + (r - (mSeq n + kSeq n) - (mSeq (n + 1) - mSeq n))) := by
  have hT_lt : ∀ s, mSeq s + kSeq s < mSeq (s + 1) + kSeq (s + 1) := fun s ↦ by
    have := hm_lt s; have := hk_lt s; omega
  have hr1' : mSeq n + kSeq n ≤ r := by omega
  have hs0 : mSeq 0 + kSeq 0 = 0 := by omega
  dsimp only [blockEquiv, Equiv.coe_fn_mk]
  have hst : Nat.find (exists_interval_of_strictMono hs0 hT_lt r) = n :=
    unique_interval_of_strictMono hT_lt
      (Nat.find_spec (exists_interval_of_strictMono hs0 hT_lt r)).1
      (Nat.find_spec (exists_interval_of_strictMono hs0 hT_lt r)).2 hr1' hr2
  have hoff : ¬ (r - (mSeq n + kSeq n) < mSeq (n + 1) - mSeq n) := by omega
  simp only [hst, hoff, ↓reduceIte]

private lemma blockEquiv_image_pos_Ico {a : ℕ → ℝ}
    {hpos_inf : (Set.ofPred (fun n ↦ 1 ≤ a n)).Infinite}
    {hneg_inf : (Set.ofPred (fun n ↦ a n < 1)).Infinite} {mSeq kSeq : ℕ → ℕ}
    {hm0 : mSeq 0 = 0} {hk0 : kSeq 0 = 0}
    {hm_lt : ∀ n, mSeq n < mSeq (n + 1)} {hk_lt : ∀ n, kSeq n < kSeq (n + 1)}
    {n d : ℕ} (hd : d ≤ mSeq (n + 1) - mSeq n) :
    (Finset.Ico (mSeq n + kSeq n) (mSeq n + kSeq n + d)).image
        (blockEquiv a hpos_inf hneg_inf mSeq kSeq hm0 hk0 hm_lt hk_lt) =
      (Finset.Ico (mSeq n) (mSeq n + d)).image (Nat.nth (fun k ↦ 1 ≤ a k)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    rw [blockEquiv_apply_pos (n := n) hr1 (by omega)]
    exact ⟨mSeq n + (r - (mSeq n + kSeq n)), ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
    refine ⟨mSeq n + kSeq n + (i - mSeq n), ⟨by omega, by omega⟩, ?_⟩
    rw [blockEquiv_apply_pos (n := n) (by omega) (by omega)]
    congr 1; omega

private lemma blockEquiv_image_neg_Ico {a : ℕ → ℝ}
    {hpos_inf : (Set.ofPred (fun n ↦ 1 ≤ a n)).Infinite}
    {hneg_inf : (Set.ofPred (fun n ↦ a n < 1)).Infinite} {mSeq kSeq : ℕ → ℕ}
    {hm0 : mSeq 0 = 0} {hk0 : kSeq 0 = 0}
    {hm_lt : ∀ n, mSeq n < mSeq (n + 1)} {hk_lt : ∀ n, kSeq n < kSeq (n + 1)}
    {n e : ℕ} (he : e ≤ kSeq (n + 1) - kSeq n) :
    (Finset.Ico (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n))
        (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) + e)).image
        (blockEquiv a hpos_inf hneg_inf mSeq kSeq hm0 hk0 hm_lt hk_lt) =
      (Finset.Ico (kSeq n) (kSeq n + e)).image (Nat.nth (fun k ↦ a k < 1)) := by
  have hm_le := (hm_lt n).le
  ext x
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    rw [blockEquiv_apply_neg (n := n) hr1 (by omega)]
    exact ⟨kSeq n + (r - (mSeq n + kSeq n) - (mSeq (n + 1) - mSeq n)),
      ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    refine ⟨mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) + (j - kSeq n),
      ⟨by omega, by omega⟩, ?_⟩
    rw [blockEquiv_apply_neg (n := n) (by omega) (by omega)]
    congr 1; omega

private lemma blockEquiv_image_range_stage {a : ℕ → ℝ}
    {hpos_inf : (Set.ofPred (fun n ↦ 1 ≤ a n)).Infinite}
    {hneg_inf : (Set.ofPred (fun n ↦ a n < 1)).Infinite} {mSeq kSeq : ℕ → ℕ}
    {hm0 : mSeq 0 = 0} {hk0 : kSeq 0 = 0}
    {hm_lt : ∀ n, mSeq n < mSeq (n + 1)} {hk_lt : ∀ n, kSeq n < kSeq (n + 1)} (n : ℕ) :
    (Finset.range (mSeq n + kSeq n)).image
        (blockEquiv a hpos_inf hneg_inf mSeq kSeq hm0 hk0 hm_lt hk_lt) =
      ((Finset.range (mSeq n)).image (Nat.nth (fun k ↦ 1 ≤ a k))) ∪
        ((Finset.range (kSeq n)).image (Nat.nth (fun k ↦ a k < 1))) := by
  classical
  induction n with
  | zero => simp [hm0, hk0]
  | succ n ih =>
    have hm_le := (hm_lt n).le
    have hk_le := (hk_lt n).le
    have hm_add : mSeq n + (mSeq (n + 1) - mSeq n) = mSeq (n + 1) := by omega
    have hk_add : kSeq n + (kSeq (n + 1) - kSeq n) = kSeq (n + 1) := by omega
    have hsplit : Finset.range (mSeq (n + 1) + kSeq (n + 1)) =
        Finset.range (mSeq n + kSeq n) ∪
          Finset.Ico (mSeq n + kSeq n) (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n)) ∪
          Finset.Ico (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n))
            (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) + (kSeq (n + 1) - kSeq n)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.image_union, Finset.image_union, ih,
      blockEquiv_image_pos_Ico le_rfl, blockEquiv_image_neg_Ico le_rfl, hm_add, hk_add]
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro (((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨i, ⟨_, hi⟩, rfl⟩) | ⟨j, ⟨_, hj⟩, rfl⟩)
      · exact Or.inl ⟨i, lt_of_lt_of_le hi hm_le, rfl⟩
      · exact Or.inr ⟨j, lt_of_lt_of_le hj hk_le, rfl⟩
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · by_cases hi' : i < mSeq n
        · exact Or.inl (Or.inl (Or.inl ⟨i, hi', rfl⟩))
        · exact Or.inl (Or.inr ⟨i, ⟨by omega, hi⟩, rfl⟩)
      · by_cases hj' : j < kSeq n
        · exact Or.inl (Or.inl (Or.inr ⟨j, hj', rfl⟩))
        · exact Or.inr ⟨j, ⟨by omega, hj⟩, rfl⟩

private lemma prod_union_pos_neg {a : ℕ → ℝ}
    (hpos_inf : (Set.ofPred (fun n ↦ 1 ≤ a n)).Infinite)
    (hneg_inf : (Set.ofPred (fun n ↦ a n < 1)).Infinite) (M K : ℕ) :
    ∏ x ∈ ((Finset.range M).image (Nat.nth (fun k ↦ 1 ≤ a k))) ∪
        ((Finset.range K).image (Nat.nth (fun k ↦ a k < 1))), a x =
      (∏ i ∈ Finset.range M, a (Nat.nth (fun k ↦ 1 ≤ a k) i)) *
        (∏ j ∈ Finset.range K, a (Nat.nth (fun k ↦ a k < 1) j)) := by
  have hdisj : Disjoint ((Finset.range M).image (Nat.nth (fun k ↦ 1 ≤ a k)))
      ((Finset.range K).image (Nat.nth (fun k ↦ a k < 1))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j, _, h_eq⟩ := Finset.mem_image.mp hx2
    have h1 : 1 ≤ a (Nat.nth (fun k ↦ 1 ≤ a k) i) := Nat.nth_mem_of_infinite hpos_inf i
    have h2 : a (Nat.nth (fun k ↦ a k < 1) j) < 1 := Nat.nth_mem_of_infinite hneg_inf j
    rw [h_eq] at h2
    linarith
  rw [Finset.prod_union hdisj, Finset.prod_image (Nat.nth_injective hpos_inf).injOn,
    Finset.prod_image (Nat.nth_injective hneg_inf).injOn]

private lemma blockEquiv_partialProd_props {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {hpos_inf : (Set.ofPred (fun n ↦ 1 ≤ a n)).Infinite}
    {hneg_inf : (Set.ofPred (fun n ↦ a n < 1)).Infinite} {mSeq kSeq : ℕ → ℕ}
    {hm0 : mSeq 0 = 0} {hk0 : kSeq 0 = 0}
    {hm_lt : ∀ n, mSeq n < mSeq (n + 1)} {hk_lt : ∀ n, kSeq n < kSeq (n + 1)} :
    let σ := blockEquiv a hpos_inf hneg_inf mSeq kSeq hm0 hk0 hm_lt hk_lt
    let u' := partialProd (fun r ↦ a (σ r))
    let P := fun m ↦ ∏ i ∈ Finset.range m, a (Nat.nth (fun k ↦ 1 ≤ a k) i)
    let Q := fun k ↦ ∏ j ∈ Finset.range k, a (Nat.nth (fun k ↦ a k < 1) j)
    (∀ n, u' (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) - 1) = P (mSeq (n + 1)) * Q (kSeq n)) ∧
      (∀ n, u' (mSeq (n + 1) + kSeq (n + 1) - 1) = P (mSeq (n + 1)) * Q (kSeq (n + 1))) ∧
      (∀ n N, mSeq n + kSeq n ≤ N → N < mSeq (n + 1) + kSeq (n + 1) →
        min (P (mSeq n) * Q (kSeq n)) (P (mSeq (n + 1)) * Q (kSeq (n + 1))) ≤ u' N ∧
          u' N ≤ P (mSeq (n + 1)) * Q (kSeq n)) := by
  classical
  intro σ u' P Q
  have hP_pos : ∀ m, 0 < P m := fun m ↦ Finset.prod_pos fun i _ ↦ ha _
  have hQ_pos : ∀ k, 0 < Q k := fun k ↦ Finset.prod_pos fun j _ ↦ ha _
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun r ↦ by
    dsimp [P]; rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hP_pos r).le (Nat.nth_mem_of_infinite hpos_inf r)
  have hQ_anti : Antitone Q := antitone_nat_of_succ_le fun r ↦ by
    dsimp [Q]; rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (hQ_pos r).le (Nat.nth_mem_of_infinite hneg_inf r).le
  have hpos_val : ∀ n d, 1 ≤ d → d ≤ mSeq (n + 1) - mSeq n →
      u' (mSeq n + kSeq n + d - 1) = P (mSeq n + d) * Q (kSeq n) := by
    intro n d hd1 hd
    have h1 : mSeq n + kSeq n + d - 1 + 1 = mSeq n + kSeq n + d := by omega
    have hsplit : Finset.range (mSeq n + kSeq n + d) =
        Finset.range (mSeq n + kSeq n) ∪
          Finset.Ico (mSeq n + kSeq n) (mSeq n + kSeq n + d) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hunion : (Finset.range (mSeq n + kSeq n + d)).image σ =
        ((Finset.range (mSeq n + d)).image (Nat.nth (fun k ↦ 1 ≤ a k))) ∪
          ((Finset.range (kSeq n)).image (Nat.nth (fun k ↦ a k < 1))) := by
      rw [hsplit, Finset.image_union, blockEquiv_image_range_stage n,
        blockEquiv_image_pos_Ico hd]
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨i, ⟨_, hi⟩, rfl⟩)
        · exact Or.inl ⟨i, by omega, rfl⟩
        · exact Or.inr ⟨j, hj, rfl⟩
        · exact Or.inl ⟨i, hi, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        · by_cases hi' : i < mSeq n
          · exact Or.inl (Or.inl ⟨i, hi', rfl⟩)
          · exact Or.inr ⟨i, ⟨by omega, hi⟩, rfl⟩
        · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
    dsimp [u']
    rw [partialProd_def, h1, ← Finset.prod_image σ.injective.injOn, hunion,
      prod_union_pos_neg hpos_inf hneg_inf]
  have hx_eq : ∀ n, u' (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) - 1) =
      P (mSeq (n + 1)) * Q (kSeq n) := by
    intro n
    have hm1 := hm_lt n
    have h1 := hpos_val n (mSeq (n + 1) - mSeq n) (by omega) le_rfl
    have hadd : mSeq n + (mSeq (n + 1) - mSeq n) = mSeq (n + 1) := by omega
    rwa [hadd] at h1
  have hy_eq : ∀ n, u' (mSeq (n + 1) + kSeq (n + 1) - 1) =
      P (mSeq (n + 1)) * Q (kSeq (n + 1)) := by
    intro n
    have hm1 := hm_lt n; have hk1 := hk_lt n
    have h1 : mSeq (n + 1) + kSeq (n + 1) - 1 + 1 = mSeq (n + 1) + kSeq (n + 1) := by omega
    dsimp [u']
    rw [partialProd_def, h1, ← Finset.prod_image σ.injective.injOn,
      blockEquiv_image_range_stage (n + 1), prod_union_pos_neg hpos_inf hneg_inf]
  refine ⟨hx_eq, hy_eq, fun n N hTn hTn1 ↦ ?_⟩
  have hm_le := (hm_lt n).le
  have hk_le := (hk_lt n).le
  by_cases hoff : N - (mSeq n + kSeq n) < mSeq (n + 1) - mSeq n
  · let d := N - (mSeq n + kSeq n) + 1
    have hN : N = mSeq n + kSeq n + d - 1 := by omega
    rw [hN, hpos_val n d (by omega) (by omega)]
    exact ⟨le_trans (min_le_left _ _)
        (mul_le_mul_of_nonneg_right (hP_mono (by omega)) (hQ_pos _).le),
      mul_le_mul_of_nonneg_right (hP_mono (by omega)) (hQ_pos _).le⟩
  · let e := N - (mSeq n + kSeq n) - (mSeq (n + 1) - mSeq n) + 1
    have hN1 : N + 1 = mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) + e := by omega
    have hsplit : Finset.range (N + 1) =
        Finset.range (mSeq n + kSeq n) ∪
          Finset.Ico (mSeq n + kSeq n) (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n)) ∪
          Finset.Ico (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n))
            (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) + e) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hunion : (Finset.range (N + 1)).image σ =
        ((Finset.range (mSeq (n + 1))).image (Nat.nth (fun k ↦ 1 ≤ a k))) ∪
          ((Finset.range (kSeq n + e)).image (Nat.nth (fun k ↦ a k < 1))) := by
      rw [hsplit, Finset.image_union, Finset.image_union, blockEquiv_image_range_stage n,
        blockEquiv_image_pos_Ico le_rfl, blockEquiv_image_neg_Ico (by omega)]
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      have hm_add : mSeq n + (mSeq (n + 1) - mSeq n) = mSeq (n + 1) := by omega
      constructor
      · rintro (((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨i, ⟨_, hi⟩, rfl⟩) | ⟨j, ⟨_, hj⟩, rfl⟩)
        · exact Or.inl ⟨i, lt_of_lt_of_le hi hm_le, rfl⟩
        · exact Or.inr ⟨j, by omega, rfl⟩
        · exact Or.inl ⟨i, by omega, rfl⟩
        · exact Or.inr ⟨j, hj, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        · by_cases hi' : i < mSeq n
          · exact Or.inl (Or.inl (Or.inl ⟨i, hi', rfl⟩))
          · exact Or.inl (Or.inr ⟨i, ⟨by omega, by omega⟩, rfl⟩)
        · by_cases hj' : j < kSeq n
          · exact Or.inl (Or.inl (Or.inr ⟨j, hj', rfl⟩))
          · exact Or.inr ⟨j, ⟨by omega, hj⟩, rfl⟩
    have huN : u' N = P (mSeq (n + 1)) * Q (kSeq n + e) := by
      dsimp [u']
      rw [partialProd_def, ← Finset.prod_image σ.injective.injOn, hunion,
        prod_union_pos_neg hpos_inf hneg_inf]
    rw [huN]
    exact ⟨le_trans (min_le_right _ _)
        (mul_le_mul_of_nonneg_left (hQ_anti (by omega)) (hP_pos _).le),
      mul_le_mul_of_nonneg_left (hQ_anti (by omega)) (hP_pos _).le⟩

private lemma liminf_le_of_subseq {w : ℕ → ℝ≥0∞} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {L : ℝ≥0∞} (hlim : Tendsto (fun n ↦ w (φ n)) atTop (𝓝 L)) :
    Filter.liminf w atTop ≤ L := by
  calc Filter.liminf w atTop
      ≤ Filter.liminf (w ∘ φ) atTop := hφ.tendsto_atTop.liminf_le_liminf_comp
    _ = L := hlim.liminf_eq

private lemma le_limsup_of_subseq {w : ℕ → ℝ≥0∞} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {L : ℝ≥0∞} (hlim : Tendsto (fun n ↦ w (φ n)) atTop (𝓝 L)) :
    L ≤ Filter.limsup w atTop := by
  calc L = Filter.limsup (w ∘ φ) atTop := hlim.limsup_eq.symm
    _ ≤ Filter.limsup w atTop := hφ.tendsto_atTop.limsup_comp_le_limsup

private lemma le_liminf_of_stage_lower {w y : ℕ → ℝ≥0∞} {α : ℝ≥0∞}
    (hlim : Tendsto y atTop (𝓝 α))
    (hbound : ∀ n₀, ∀ᶠ N in atTop, ∃ n ≥ n₀, y n ≤ w N) :
    α ≤ Filter.liminf w atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hle : c ≤ Filter.liminf w atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (eventually_gt_nhds hc2))
    exact (hbound n₀).mono fun N ⟨n, hn, hyn⟩ ↦ le_trans (hn₀ n hn).le hyn
  exact not_le_of_gt hc1 hle

private lemma limsup_le_of_stage_upper {w x : ℕ → ℝ≥0∞} {β : ℝ≥0∞}
    (hlim : Tendsto x atTop (𝓝 β))
    (hbound : ∀ n₀, ∀ᶠ N in atTop, ∃ n ≥ n₀, w N ≤ x n) :
    Filter.limsup w atTop ≤ β := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hle : Filter.limsup w atTop ≤ c := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hc1))
    exact (hbound n₀).mono fun N ⟨n, hn, hxn⟩ ↦ le_trans hxn (hn₀ n hn).le
  exact not_le_of_gt hc2 hle

/-- **Theorem 3.1** (Multiplicative Riemann Rearrangement Theorem): if `∏ a_n` is a convergent
positive infinite product that does not converge `m`-absolutely, and `0 ≤ α ≤ β ≤ ∞`, then there
exists a permutation `σ : ℕ ≃ ℕ` whose partial products `u'_n = ∏_{k=0}^n a_{σ(k)}` satisfy
`liminf_{n → ∞} u'_n = α` and `limsup_{n → ∞} u'_n = β`. -/
theorem exists_rearrangement_liminf_limsup {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hconv : SeqMultipliable a) (hnot_mabs : ¬ MAbsMultipliable a)
    {α β : ℝ≥0∞} (hαβ : α ≤ β) :
    ∃ σ : ℕ ≃ ℕ,
      let u' : ℕ → ℝ := partialProd (fun n ↦ a (σ n))
      Filter.liminf (fun n ↦ ENNReal.ofReal (u' n)) atTop = α ∧
        Filter.limsup (fun n ↦ ENNReal.ofReal (u' n)) atTop = β := by
  classical
  obtain ⟨hp_lim, hq_lim⟩ := tendsto_partialProd_mulPosPart_and_mulNegPart ha hconv hnot_mabs
  obtain ⟨hpos_inf, hneg_inf⟩ := infinite_pos_and_neg_factors ha hp_lim hq_lim
  let idxPos : ℕ → ℕ := Nat.nth (fun n ↦ 1 ≤ a n)
  let idxNeg : ℕ → ℕ := Nat.nth (fun n ↦ a n < 1)
  let P : ℕ → ℝ := fun m ↦ ∏ i ∈ Finset.range m, a (idxPos i)
  let Q : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, a (idxNeg j)
  have hP0 : P 0 = 1 := by simp [P]
  have hQ0 : Q 0 = 1 := by simp [Q]
  have hP_pos : ∀ m, 0 < P m := fun m ↦ Finset.prod_pos fun i _ ↦ ha _
  have hQ_pos : ∀ k, 0 < Q k := fun k ↦ Finset.prod_pos fun j _ ↦ ha _
  have hP_lim : Tendsto P atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have heq : (fun m ↦ P (m + 1)) = fun m ↦ partialProd (fun n ↦ mulPosPart (a n)) (idxPos m) := by
      ext m
      have h1 := prod_nth_eq_partialProd hpos_inf (fun n ↦ mulPosPart (a n))
        (fun n hn ↦ mulPosPart_eq_one_of_lt_one (ha n) (not_le.mp hn)) m
      rw [← h1]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (mulPosPart_eq_self_of_one_le (Nat.nth_mem_of_infinite hpos_inf i)).symm
    rw [heq]
    exact hp_lim.comp (Nat.nth_strictMono hpos_inf).tendsto_atTop
  have hQ_inv_lim : Tendsto (fun k ↦ (Q k)⁻¹) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have heq : (fun k ↦ (Q (k + 1))⁻¹) =
        fun k ↦ partialProd (fun n ↦ mulNegPart (a n)) (idxNeg k) := by
      ext k
      have h1 := prod_nth_eq_partialProd hneg_inf (fun n ↦ mulNegPart (a n))
        (fun n hn ↦ mulNegPart_eq_one_of_one_le (not_lt.mp hn)) k
      rw [← h1]
      dsimp [Q]
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (mulNegPart_eq_inv_of_lt_one (ha (idxNeg j))
        (Nat.nth_mem_of_infinite hneg_inf j)).symm
    rw [heq]
    exact hq_lim.comp (Nat.nth_strictMono hneg_inf).tendsto_atTop
  obtain ⟨αSeq, βSeq, hα_pos, hβ_pos, hαβ_seq, hβ0, hα_le_β_succ, hα_lim, hβ_lim⟩ :=
    exists_target_seqs α β hαβ
  have hex_m : ∀ (n m k : ℕ), ∃ d : ℕ, βSeq n < P (m + d + 1) * Q k := by
    intro n m k
    have hlim : Tendsto (fun r ↦ P r * Q k) atTop atTop :=
      hP_lim.atTop_mul_const (hQ_pos k)
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop (βSeq n))
    exact ⟨R + m, hR (m + (R + m) + 1) (by omega)⟩
  have hex_k : ∀ (n m k : ℕ), ∃ e : ℕ, P m * Q (k + e + 1) < αSeq n := by
    intro n m k
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
      (hQ_inv_lim.eventually_gt_atTop (P m / αSeq n))
    refine ⟨R + k, ?_⟩
    have hgt := hR (k + (R + k) + 1) (by omega)
    rw [div_lt_iff₀ (hα_pos n)] at hgt
    have hmul := mul_lt_mul_of_pos_right hgt (hQ_pos (k + (R + k) + 1))
    rw [mul_assoc, mul_comm (αSeq n), ← mul_assoc,
      inv_mul_cancel₀ (hQ_pos (k + (R + k) + 1)).ne', one_mul] at hmul
    exact hmul
  have hspec := greedyStage_spec hex_m hex_k hαβ_seq hβ0 hα_le_β_succ hP0 hQ0
  dsimp only at hspec
  let mSeq : ℕ → ℕ := fun n ↦ (greedyStage P Q αSeq βSeq hex_m hex_k n).1
  let kSeq : ℕ → ℕ := fun n ↦ (greedyStage P Q αSeq βSeq hex_m hex_k n).2
  obtain ⟨hm0, hk0, hm_lt, hk_lt, hx_gt, hy_lt, hx_prev_le, hy_prev_ge⟩ :
      mSeq 0 = 0 ∧ kSeq 0 = 0 ∧
        (∀ n, mSeq n < mSeq (n + 1)) ∧ (∀ n, kSeq n < kSeq (n + 1)) ∧
        (∀ n, βSeq n < P (mSeq (n + 1)) * Q (kSeq n)) ∧
        (∀ n, P (mSeq (n + 1)) * Q (kSeq (n + 1)) < αSeq n) ∧
        (∀ n, P (mSeq (n + 1) - 1) * Q (kSeq n) ≤ βSeq n) ∧
        (∀ n, αSeq n ≤ P (mSeq (n + 1)) * Q (kSeq (n + 1) - 1)) := hspec
  let σ : ℕ ≃ ℕ := blockEquiv a hpos_inf hneg_inf mSeq kSeq hm0 hk0 hm_lt hk_lt
  have hprops :=
    blockEquiv_partialProd_props ha (hpos_inf := hpos_inf) (hneg_inf := hneg_inf)
      (hm0 := hm0) (hk0 := hk0) (hm_lt := hm_lt) (hk_lt := hk_lt)
  dsimp only at hprops
  obtain ⟨hu'_x, hu'_y, hu'_bounds⟩ := hprops
  refine ⟨σ, ?_⟩
  dsimp only
  let u' : ℕ → ℝ := partialProd (fun r ↦ a (σ r))
  have hp'_lim1 : Tendsto (fun i ↦ a (idxPos i)) atTop (𝓝 1) :=
    hconv.tendsto_one.comp (Nat.nth_strictMono hpos_inf).tendsto_atTop
  have hq'_lim1 : Tendsto (fun j ↦ a (idxNeg j)) atTop (𝓝 1) :=
    hconv.tendsto_one.comp (Nat.nth_strictMono hneg_inf).tendsto_atTop
  have hlim_x : Tendsto (fun n ↦ ENNReal.ofReal (P (mSeq (n + 1)) * Q (kSeq n))) atTop (𝓝 β) := by
    have hlow : ∀ n, ENNReal.ofReal (βSeq n) ≤
        ENNReal.ofReal (P (mSeq (n + 1)) * Q (kSeq n)) := fun n ↦
      ENNReal.ofReal_le_ofReal (hx_gt n).le
    have hupp : ∀ n, ENNReal.ofReal (P (mSeq (n + 1)) * Q (kSeq n)) ≤
        ENNReal.ofReal (βSeq n) * ENNReal.ofReal (a (idxPos (mSeq (n + 1) - 1))) := by
      intro n
      have hP_split : P (mSeq (n + 1)) =
          P (mSeq (n + 1) - 1) * a (idxPos (mSeq (n + 1) - 1)) := by
        have hm_pos : 1 ≤ mSeq (n + 1) :=
          Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hm_lt n))
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : mSeq (n + 1) ≠ 0)
        rw [hr]
        change P (r + 1) = P r * a (idxPos r)
        dsimp [P]
        rw [Finset.prod_range_succ]
      have hle : P (mSeq (n + 1)) * Q (kSeq n) ≤ βSeq n * a (idxPos (mSeq (n + 1) - 1)) := by
        rw [hP_split]
        calc P (mSeq (n + 1) - 1) * a (idxPos (mSeq (n + 1) - 1)) * Q (kSeq n)
            = (P (mSeq (n + 1) - 1) * Q (kSeq n)) * a (idxPos (mSeq (n + 1) - 1)) := by ring
          _ ≤ βSeq n * a (idxPos (mSeq (n + 1) - 1)) :=
              mul_le_mul_of_nonneg_right (hx_prev_le n) (ha _).le
      rw [← ENNReal.ofReal_mul (hβ_pos n).le]
      exact ENNReal.ofReal_le_ofReal hle
    have hp_sub : Tendsto (fun n ↦ ENNReal.ofReal (a (idxPos (mSeq (n + 1) - 1)))) atTop (𝓝 1) := by
      have hsub_mono : StrictMono (fun n ↦ mSeq (n + 1) - 1) :=
        strictMono_nat_of_lt_succ fun n ↦ by
          have := hm_lt n; have := hm_lt (n + 1); omega
      have h1 : Tendsto (fun n ↦ a (idxPos (mSeq (n + 1) - 1))) atTop (𝓝 1) :=
        hp'_lim1.comp hsub_mono.tendsto_atTop
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      rwa [ENNReal.ofReal_one] at hcomp
    have hupp_lim : Tendsto
        (fun n ↦ ENNReal.ofReal (βSeq n) * ENNReal.ofReal (a (idxPos (mSeq (n + 1) - 1))))
        atTop (𝓝 β) := by
      have hmul := ENNReal.Tendsto.mul hβ_lim (Or.inr ENNReal.one_ne_top)
        hp_sub (Or.inl one_ne_zero)
      rwa [mul_one] at hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hβ_lim hupp_lim hlow hupp
  have hlim_y : Tendsto
      (fun n ↦ ENNReal.ofReal (P (mSeq (n + 1)) * Q (kSeq (n + 1)))) atTop (𝓝 α) := by
    have hupp : ∀ n, ENNReal.ofReal (P (mSeq (n + 1)) * Q (kSeq (n + 1))) ≤
        ENNReal.ofReal (αSeq n) := fun n ↦
      ENNReal.ofReal_le_ofReal (hy_lt n).le
    have hlow : ∀ n, ENNReal.ofReal (αSeq n) * ENNReal.ofReal (a (idxNeg (kSeq (n + 1) - 1))) ≤
        ENNReal.ofReal (P (mSeq (n + 1)) * Q (kSeq (n + 1))) := by
      intro n
      have hQ_split : Q (kSeq (n + 1)) =
          Q (kSeq (n + 1) - 1) * a (idxNeg (kSeq (n + 1) - 1)) := by
        have hk_pos : 1 ≤ kSeq (n + 1) :=
          Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hk_lt n))
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : kSeq (n + 1) ≠ 0)
        rw [hr]
        change Q (r + 1) = Q r * a (idxNeg r)
        dsimp [Q]
        rw [Finset.prod_range_succ]
      have hge : αSeq n * a (idxNeg (kSeq (n + 1) - 1)) ≤ P (mSeq (n + 1)) * Q (kSeq (n + 1)) := by
        rw [hQ_split]
        calc αSeq n * a (idxNeg (kSeq (n + 1) - 1))
            ≤ (P (mSeq (n + 1)) * Q (kSeq (n + 1) - 1)) * a (idxNeg (kSeq (n + 1) - 1)) :=
              mul_le_mul_of_nonneg_right (hy_prev_ge n) (ha _).le
          _ = P (mSeq (n + 1)) * (Q (kSeq (n + 1) - 1) * a (idxNeg (kSeq (n + 1) - 1))) := by ring
      rw [← ENNReal.ofReal_mul (hα_pos n).le]
      exact ENNReal.ofReal_le_ofReal hge
    have hq_sub : Tendsto (fun n ↦ ENNReal.ofReal (a (idxNeg (kSeq (n + 1) - 1)))) atTop (𝓝 1) := by
      have hsub_mono : StrictMono (fun n ↦ kSeq (n + 1) - 1) :=
        strictMono_nat_of_lt_succ fun n ↦ by
          have := hk_lt n; have := hk_lt (n + 1); omega
      have h1 : Tendsto (fun n ↦ a (idxNeg (kSeq (n + 1) - 1))) atTop (𝓝 1) :=
        hq'_lim1.comp hsub_mono.tendsto_atTop
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      rwa [ENNReal.ofReal_one] at hcomp
    have hlow_lim : Tendsto
        (fun n ↦ ENNReal.ofReal (αSeq n) * ENNReal.ofReal (a (idxNeg (kSeq (n + 1) - 1))))
        atTop (𝓝 α) := by
      have hmul := ENNReal.Tendsto.mul hα_lim (Or.inr ENNReal.one_ne_top)
        hq_sub (Or.inl one_ne_zero)
      rwa [mul_one] at hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hα_lim hlow hupp
  have hlim_y0 : Tendsto (fun n ↦ ENNReal.ofReal (P (mSeq n) * Q (kSeq n))) atTop (𝓝 α) :=
    (tendsto_add_atTop_iff_nat 1).mp hlim_y
  have hlim_ymin : Tendsto
      (fun n ↦ ENNReal.ofReal
        (min (P (mSeq n) * Q (kSeq n)) (P (mSeq (n + 1)) * Q (kSeq (n + 1)))))
      atTop (𝓝 α) := by
    have hmin_eq :
        (fun n ↦ ENNReal.ofReal
          (min (P (mSeq n) * Q (kSeq n)) (P (mSeq (n + 1)) * Q (kSeq (n + 1))))) =
        fun n ↦ min (ENNReal.ofReal (P (mSeq n) * Q (kSeq n)))
          (ENNReal.ofReal (P (mSeq (n + 1)) * Q (kSeq (n + 1)))) := by
      ext n; exact ENNReal.ofReal_min _ _
    rw [hmin_eq]
    simpa only [min_self] using hlim_y0.min hlim_y
  have hT0 : mSeq 0 + kSeq 0 = 0 := by omega
  have hT_lt : ∀ n, mSeq n + kSeq n < mSeq (n + 1) + kSeq (n + 1) := fun n ↦ by
    have := hm_lt n; have := hk_lt n; omega
  have hT_sm : StrictMono (fun n ↦ mSeq n + kSeq n) := strictMono_nat_of_lt_succ hT_lt
  have hstage_ge : ∀ n₀ N, mSeq n₀ + kSeq n₀ ≤ N →
      ∃ n ≥ n₀, mSeq n + kSeq n ≤ N ∧ N < mSeq (n + 1) + kSeq (n + 1) := by
    intro n₀ N hN
    obtain ⟨n, hTn, hTn1⟩ :=
      exists_interval_of_strictMono (s := fun n ↦ mSeq n + kSeq n) hT0 hT_lt N
    refine ⟨n, ?_, hTn, hTn1⟩
    by_contra hlt
    have hle : mSeq (n + 1) + kSeq (n + 1) ≤ mSeq n₀ + kSeq n₀ :=
      hT_sm.monotone (Nat.succ_le_of_lt (not_le.mp hlt))
    omega
  refine ⟨?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · have hsub_mono : StrictMono (fun n ↦ mSeq (n + 1) + kSeq (n + 1) - 1) :=
        strictMono_nat_of_lt_succ fun n ↦ by
          have h1 := hT_lt n; have h2 := hT_lt (n + 1); omega
      refine liminf_le_of_subseq hsub_mono ?_
      have heq_y : (fun n ↦ ENNReal.ofReal (u' (mSeq (n + 1) + kSeq (n + 1) - 1))) =
          fun n ↦ ENNReal.ofReal (P (mSeq (n + 1)) * Q (kSeq (n + 1))) := by
        ext n; exact congrArg ENNReal.ofReal (hu'_y n)
      rw [heq_y]; exact hlim_y
    · refine le_liminf_of_stage_lower hlim_ymin fun n₀ ↦
        Filter.eventually_atTop.mpr ⟨mSeq n₀ + kSeq n₀, fun N hN ↦ ?_⟩
      obtain ⟨n, hn_ge, hTn, hTn1⟩ := hstage_ge n₀ N hN
      exact ⟨n, hn_ge, ENNReal.ofReal_le_ofReal (hu'_bounds n N hTn hTn1).1⟩
  · refine le_antisymm ?_ ?_
    · refine limsup_le_of_stage_upper hlim_x fun n₀ ↦
        Filter.eventually_atTop.mpr ⟨mSeq n₀ + kSeq n₀, fun N hN ↦ ?_⟩
      obtain ⟨n, hn_ge, hTn, hTn1⟩ := hstage_ge n₀ N hN
      exact ⟨n, hn_ge, ENNReal.ofReal_le_ofReal (hu'_bounds n N hTn hTn1).2⟩
    · have hsub_mono : StrictMono
          (fun n ↦ mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) - 1) :=
        strictMono_nat_of_lt_succ fun n ↦ by
          have hm1 := hm_lt n; have hm2 := hm_lt (n + 1); have hk1 := hk_lt n
          omega
      refine le_limsup_of_subseq hsub_mono ?_
      have heq_x : (fun n ↦
          ENNReal.ofReal (u' (mSeq n + kSeq n + (mSeq (n + 1) - mSeq n) - 1))) =
          fun n ↦ ENNReal.ofReal (P (mSeq (n + 1)) * Q (kSeq n)) := by
        ext n; exact congrArg ENNReal.ofReal (hu'_x n)
      rw [heq_x]; exact hlim_x

/-- **Remark 3.2**: if `a_n > 0` for all `n` and every rearrangement of `∏ a_n` converges
sequentially, then `∏ a_n` converges `m`-absolutely. -/
theorem mAbsMultipliable_of_forall_rearrangement_seqMultipliable {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hall : ∀ a', IsRearrangement a a' → SeqMultipliable a') :
    MAbsMultipliable a := by
  by_contra hnot
  have hconv : SeqMultipliable a := hall a (isRearrangement_refl a)
  obtain ⟨σ, _, hlimsup⟩ :=
    exists_rearrangement_liminf_limsup ha hconv hnot (bot_le : (0 : ℝ≥0∞) ≤ ⊤)
  obtain ⟨p, hp⟩ := hall (fun n ↦ a (σ n)) ⟨σ, fun _ ↦ rfl⟩
  have hlim_enn : Tendsto (fun n ↦ ENNReal.ofReal (partialProd (fun k ↦ a (σ k)) n))
      atTop (𝓝 (ENNReal.ofReal p)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp.tendsto
  rw [hlim_enn.limsup_eq] at hlimsup
  exact ENNReal.ofReal_ne_top hlimsup

/-! ### Theorem 3.3: Unconditional Convergence Under `m`-Absolute Convergence -/

private lemma finset_prod_diff_le_of_mAbsMultipliable {a f : ℕ → ℝ}
    (ha : MAbsMultipliable a) (hf_bound : ∀ k, (mulModulus (a k))⁻¹ ≤ f k ∧ f k ≤ mulModulus (a k))
    (σ : ℕ ≃ ℕ) :
    Tendsto (fun n ↦ |partialProd f n - partialProd (fun k ↦ f (σ k)) n|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := seqProd (fun k ↦ mulModulus (a k))
  have hM_has := ha.seqMultipliable_mulModulus.hasSeqProd
  have hM_pos : 0 < M := hM_has.pos_limit
  have hM_mono : Monotone (partialProd (fun k ↦ mulModulus (a k))) :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [partialProd_succ]
      exact le_mul_of_one_le_right
        (partialProd_pos (fun j ↦ mulModulus_pos (ha.pos_terms j)) k).le
        (one_le_mulModulus (ha.pos_terms (k + 1)))
  have hM_bound : ∀ n, partialProd (fun k ↦ mulModulus (a k)) n ≤ M := fun n ↦
    ge_of_tendsto hM_has.tendsto (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hM_mono hm⟩)
  have hδ_pos : 0 < min (1 / 2 : ℝ) (ε / (4 * M)) := by positivity
  obtain ⟨N₀, hN₀⟩ := (hasSeqProd_iff_cauchy
    (fun k ↦ mulModulus_pos (ha.pos_terms k))).mp ha.seqMultipliable_mulModulus
    (min (1 / 2) (ε / (4 * M))) hδ_pos
  let N₁ : ℕ := max N₀ ((Finset.range (N₀ + 1)).sup σ.symm)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_abs]
  let R : Finset ℕ := Finset.range (n + 1)
  let R' : Finset ℕ := R.image σ
  let I : Finset ℕ := R ∩ R'
  let E : Finset ℕ := R \ I
  let F : Finset ℕ := R' \ I
  have hR_sub : Finset.range (N₀ + 1) ⊆ R := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    have := le_max_left N₀ ((Finset.range (N₀ + 1)).sup σ.symm)
    omega
  have hR'_sub : Finset.range (N₀ + 1) ⊆ R' := by
    intro k hk
    rw [Finset.mem_image]
    refine ⟨σ.symm k, ?_, Equiv.apply_symm_apply σ k⟩
    rw [Finset.mem_range]
    have hsup : σ.symm k ≤ (Finset.range (N₀ + 1)).sup σ.symm := Finset.le_sup hk
    have := le_max_right N₀ ((Finset.range (N₀ + 1)).sup σ.symm)
    omega
  have hI_sub : Finset.range (N₀ + 1) ⊆ I := Finset.subset_inter hR_sub hR'_sub
  have hf_pos : ∀ k, 0 < f k := fun k ↦
    lt_of_lt_of_le (inv_pos.mpr (mulModulus_pos (ha.pos_terms k))) (hf_bound k).1
  have hprod_R : partialProd f n = (∏ k ∈ I, f k) * (∏ k ∈ E, f k) := by
    rw [partialProd_def, ← Finset.prod_sdiff Finset.inter_subset_left, mul_comm]
  have hprod_R' : partialProd (fun k ↦ f (σ k)) n = (∏ k ∈ I, f k) * (∏ k ∈ F, f k) := by
    rw [partialProd_def, ← Finset.prod_image σ.injective.injOn,
      ← Finset.prod_sdiff Finset.inter_subset_right, mul_comm]
  have hI_bound : ∏ k ∈ I, f k ≤ M := by
    calc ∏ k ∈ I, f k
        ≤ ∏ k ∈ I, mulModulus (a k) :=
          finset_prod_le_prod_nonneg _ (fun k _ ↦ (hf_pos k).le) (fun k _ ↦ (hf_bound k).2)
      _ ≤ ∏ k ∈ R, mulModulus (a k) :=
          finset_prod_le_prod_of_subset Finset.inter_subset_left
            fun k _ ↦ one_le_mulModulus (ha.pos_terms k)
      _ = partialProd (fun k ↦ mulModulus (a k)) n := (partialProd_def _ n).symm
      _ ≤ M := hM_bound n
  have hset_close : ∀ S : Finset ℕ, (∀ k ∈ S, N₀ + 1 ≤ k) →
      |∏ k ∈ S, f k - 1| < ε / (2 * M) := by
    intro S hS
    by_cases hS_empty : S = ∅
    · subst hS_empty
      simp [div_pos hε (by positivity : 0 < 2 * M)]
    · obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      let K : ℕ := max (N₀ + 1) (S.sup id)
      have hS_icc : S ⊆ Finset.Icc (N₀ + 1) K := by
        intro k hk
        rw [Finset.mem_Icc]
        exact ⟨hS k hk, le_trans (Finset.le_sup (f := id) hk) (le_max_right _ _)⟩
      have hN₀_le : N₀ ≤ N₀ + 1 := Nat.le_succ N₀
      have hK_ge : N₀ + 1 ≤ K := le_max_left _ _
      have hcauchy := hN₀ (N₀ + 1) K hN₀_le hK_ge
      have hge1 : 1 ≤ ∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k) :=
        finset_one_le_prod _ fun k _ ↦ one_le_mulModulus (ha.pos_terms k)
      rw [abs_of_nonneg (sub_nonneg.mpr hge1)] at hcauchy
      have hS_upp : ∏ k ∈ S, f k ≤ ∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k) := by
        calc ∏ k ∈ S, f k
            ≤ ∏ k ∈ S, mulModulus (a k) :=
              finset_prod_le_prod_nonneg _ (fun k _ ↦ (hf_pos k).le) (fun k _ ↦ (hf_bound k).2)
          _ ≤ ∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k) :=
              finset_prod_le_prod_of_subset hS_icc
                fun k _ ↦ one_le_mulModulus (ha.pos_terms k)
      have hS_low : (∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k))⁻¹ ≤ ∏ k ∈ S, f k := by
        calc (∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k))⁻¹
            ≤ (∏ k ∈ S, mulModulus (a k))⁻¹ :=
              inv_anti₀ (Finset.prod_pos fun k _ ↦ mulModulus_pos (ha.pos_terms k))
                (finset_prod_le_prod_of_subset hS_icc
                  fun k _ ↦ one_le_mulModulus (ha.pos_terms k))
          _ = ∏ k ∈ S, (mulModulus (a k))⁻¹ :=
              (Finset.prod_inv_distrib (fun k ↦ mulModulus (a k))).symm
          _ ≤ ∏ k ∈ S, f k :=
              finset_prod_le_prod_nonneg _
                (fun k _ ↦ inv_nonneg.mpr (mulModulus_pos (ha.pos_terms k)).le)
                (fun k _ ↦ (hf_bound k).1)
      have hmin2 : min (1 / 2 : ℝ) (ε / (4 * M)) ≤ ε / (4 * M) := min_le_right _ _
      have h3 : 0 < ε / (4 * M) := div_pos hε (by positivity)
      have hhalf : ε / (2 * M) = 2 * (ε / (4 * M)) := by ring
      have hprod_pos : 0 < ∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k) :=
        Finset.prod_pos fun k _ ↦ mulModulus_pos (ha.pos_terms k)
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · have hinv_gt : 1 - ε / (2 * M) <
            (∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k))⁻¹ := by
          rw [← one_div, lt_div_iff₀ hprod_pos]
          have hmul_le : ε / (2 * M) ≤
              (ε / (2 * M)) * ∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k) :=
            le_mul_of_one_le_right (div_nonneg hε.le (by positivity)) hge1
          have hsub_mul :
              (1 - ε / (2 * M)) * ∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k) =
                ∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k) -
                  (ε / (2 * M)) * ∏ k ∈ Finset.Icc (N₀ + 1) K, mulModulus (a k) := by
            ring
          linarith
        linarith
      · linarith
  have hE_ge : ∀ k ∈ E, N₀ + 1 ≤ k := by
    intro k hk
    have hk_not : k ∉ Finset.range (N₀ + 1) := fun hmem ↦ (Finset.mem_sdiff.mp hk).2 (hI_sub hmem)
    rw [Finset.mem_range] at hk_not
    omega
  have hF_ge : ∀ k ∈ F, N₀ + 1 ≤ k := by
    intro k hk
    have hk_not : k ∉ Finset.range (N₀ + 1) := fun hmem ↦ (Finset.mem_sdiff.mp hk).2 (hI_sub hmem)
    rw [Finset.mem_range] at hk_not
    omega
  have hdiff_eq : partialProd f n - partialProd (fun k ↦ f (σ k)) n =
      (∏ k ∈ I, f k) * ((∏ k ∈ E, f k - 1) - (∏ k ∈ F, f k - 1)) := by
    rw [hprod_R, hprod_R']
    ring
  rw [hdiff_eq, abs_mul,
    abs_of_pos (Finset.prod_pos fun k _ ↦ hf_pos k)]
  have htri : |(∏ k ∈ E, f k - 1) - (∏ k ∈ F, f k - 1)| < ε / M := by
    calc |(∏ k ∈ E, f k - 1) - (∏ k ∈ F, f k - 1)|
        ≤ |∏ k ∈ E, f k - 1| + |∏ k ∈ F, f k - 1| := abs_sub _ _
      _ < ε / (2 * M) + ε / (2 * M) := add_lt_add (hset_close E hE_ge) (hset_close F hF_ge)
      _ = ε / M := by ring
  calc (∏ k ∈ I, f k) * |(∏ k ∈ E, f k - 1) - (∏ k ∈ F, f k - 1)|
      ≤ M * |(∏ k ∈ E, f k - 1) - (∏ k ∈ F, f k - 1)| :=
        mul_le_mul_of_nonneg_right hI_bound (abs_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left htri hM_pos
    _ = ε := mul_div_cancel₀ _ hM_pos.ne'

/-- **Theorem 3.3**: if `∏ a_n` converges `m`-absolutely, then every rearrangement
`∏ a_{σ(n)}` converges sequentially and has the same infinite product `seqProd a`. -/
theorem MAbsMultipliable.rearrangement_hasSeqProd {a : ℕ → ℝ}
    (ha : MAbsMultipliable a) (σ : ℕ ≃ ℕ) :
    HasSeqProd (fun n ↦ a (σ n)) (seqProd a) := by
  have hconv := ha.seqMultipliable.hasSeqProd
  have hdiff := finset_prod_diff_le_of_mAbsMultipliable ha
    (fun k ↦ ⟨inv_mulModulus_le (ha.pos_terms k), le_mulModulus (a k)⟩) σ
  refine ⟨fun n ↦ ha.pos_terms (σ n), hconv.pos_limit, ?_⟩
  have heq : partialProd (fun n ↦ a (σ n)) =
      fun n ↦ partialProd a n - (partialProd a n - partialProd (fun k ↦ a (σ k)) n) := by
    ext n; ring
  rw [heq]
  have hsub0 : Tendsto (fun n ↦ partialProd a n - partialProd (fun k ↦ a (σ k)) n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hdiff ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdiff ε hε
    exact ⟨N, fun n hn ↦ by simpa only [Real.dist_eq, sub_zero, abs_abs] using hN n hn⟩
  simpa only [sub_zero] using hconv.tendsto.sub hsub0

/-- Every rearrangement of an `m`-absolutely convergent infinite product is also `m`-absolutely
convergent, with the same `m`-absolute product. -/
theorem MAbsMultipliable.rearrangement_mAbsMultipliable {a : ℕ → ℝ}
    (ha : MAbsMultipliable a) (σ : ℕ ≃ ℕ) :
    MAbsMultipliable (fun n ↦ a (σ n)) := by
  refine ⟨fun n ↦ ha.pos_terms (σ n), ?_⟩
  have hconv := ha.seqMultipliable_mulModulus.hasSeqProd
  have hdiff := finset_prod_diff_le_of_mAbsMultipliable ha
    (fun k ↦ ⟨le_trans (inv_le_one_of_one_le₀ (one_le_mulModulus (ha.pos_terms k)))
      (one_le_mulModulus (ha.pos_terms k)), le_rfl⟩) σ
  refine ⟨seqProd (fun n ↦ mulModulus (a n)), fun n ↦ mulModulus_pos (ha.pos_terms (σ n)),
    hconv.pos_limit, ?_⟩
  have heq : partialProd (fun n ↦ mulModulus (a (σ n))) =
      fun n ↦ partialProd (fun k ↦ mulModulus (a k)) n -
        (partialProd (fun k ↦ mulModulus (a k)) n -
          partialProd (fun k ↦ mulModulus (a (σ k))) n) := by
    ext n; ring
  rw [heq]
  have hsub0 : Tendsto
      (fun n ↦ partialProd (fun k ↦ mulModulus (a k)) n -
        partialProd (fun k ↦ mulModulus (a (σ k))) n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hdiff ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdiff ε hε
    exact ⟨N, fun n hn ↦ by simpa only [Real.dist_eq, sub_zero, abs_abs] using hN n hn⟩
  simpa only [sub_zero] using hconv.tendsto.sub hsub0

/-! ### Definition 3.4, Theorem 3.5, and Corollary 3.6: Subproducts and Uniform Convergence -/

/-- A sequence `b : ℕ → ℝ` defines a subproduct of `∏ a_k` if `b k = a k` or `b k = 1` for every
`k`, and `b k = a k` for infinitely many `k` (Definition 3.4). -/
@[expose] def IsSubproduct (b a : ℕ → ℝ) : Prop :=
  (∀ k, b k = a k ∨ b k = 1) ∧ Set.Infinite {k | b k = a k}

lemma isSubproduct_def (b a : ℕ → ℝ) :
    IsSubproduct b a ↔ (∀ k, b k = a k ∨ b k = 1) ∧ Set.Infinite {k | b k = a k} :=
  Iff.rfl

@[simp]
lemma isSubproduct_iff (b a : ℕ → ℝ) :
    IsSubproduct b a ↔ (∀ k, b k = a k ∨ b k = 1) ∧ Set.Infinite {k | b k = a k} :=
  Iff.rfl

/-- Every subproduct of an `m`-absolutely convergent infinite product is `m`-absolutely
convergent. -/
theorem MAbsMultipliable.subproduct_mAbsMultipliable {a b : ℕ → ℝ}
    (ha : MAbsMultipliable a) (hb : IsSubproduct b a) :
    MAbsMultipliable b := by
  have hb_pos : ∀ k, 0 < b k := fun k ↦ by
    rcases hb.1 k with h | h
    · rw [h]; exact ha.pos_terms k
    · rw [h]; exact zero_lt_one
  refine ⟨hb_pos, ?_⟩
  have hm_le : ∀ k, mulModulus (b k) ≤ mulModulus (a k) := fun k ↦ by
    rcases hb.1 k with h | h
    · rw [h]
    · rw [h, mulModulus_one]
      exact one_le_mulModulus (ha.pos_terms k)
  have hM_has := ha.seqMultipliable_mulModulus.hasSeqProd
  have hM_mono : Monotone (partialProd (fun k ↦ mulModulus (a k))) :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [partialProd_succ]
      exact le_mul_of_one_le_right
        (partialProd_pos (fun j ↦ mulModulus_pos (ha.pos_terms j)) k).le
        (one_le_mulModulus (ha.pos_terms (k + 1)))
  refine seqMultipliable_of_monotone_bddAbove (fun k ↦ one_le_mulModulus (hb_pos k))
    ⟨seqProd (fun k ↦ mulModulus (a k)), fun n ↦ ?_⟩
  calc partialProd (fun k ↦ mulModulus (b k)) n
      ≤ partialProd (fun k ↦ mulModulus (a k)) n := by
        rw [partialProd_def, partialProd_def]
        exact finset_prod_le_prod_nonneg _ (fun k _ ↦ (mulModulus_pos (hb_pos k)).le)
          (fun k _ ↦ hm_le k)
    _ ≤ seqProd (fun k ↦ mulModulus (a k)) :=
        ge_of_tendsto hM_has.tendsto
          (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hM_mono hm⟩)

/-- **Theorem 3.5**: if `∏ a_n` converges `m`-absolutely, then the family of infinite products
`∏ a_n^{c_n}` with `-1 ≤ c_n ≤ 1` converges uniformly: for every `ε > 0`, there is a single `n₀`
valid for all `c : ℕ → ℝ` with `∀ n, c n ∈ Set.Icc (-1 : ℝ) 1` such that
`|1 - ∏_{k=n}^m a_k^{c_k}| < ε` for all `m > n ≥ n₀` and
`|1 - ∏_{k=n}^∞ a_k^{c_k}| ≤ ε` for all `n ≥ n₀`. -/
theorem MAbsMultipliable.uniform_rpow_cauchy {a : ℕ → ℝ} (ha : MAbsMultipliable a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ c : ℕ → ℝ, (∀ n, c n ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ m n, n₀ ≤ n → n < m → |1 - ∏ k ∈ Finset.Icc n m, a k ^ c k| < ε) ∧
      (∀ n, n₀ ≤ n → SeqMultipliable (fun k ↦ a (n + k) ^ c (n + k)) ∧
        |1 - seqProd (fun k ↦ a (n + k) ^ c (n + k))| ≤ ε) := by
  obtain ⟨n₀, hn₀⟩ := (hasSeqProd_iff_cauchy
    (fun k ↦ mulModulus_pos (ha.pos_terms k))).mp ha.seqMultipliable_mulModulus ε hε
  refine ⟨n₀, fun c hc ↦ ?_⟩
  have hmod_le : ∀ k, mulModulus (a k ^ c k) ≤ mulModulus (a k) := fun k ↦ by
    simpa using mulModulus_rpow_le (ha.pos_terms k) (abs_le.mpr (hc k))
  have hseg_lt : ∀ m n, n₀ ≤ n → n < m → |1 - ∏ k ∈ Finset.Icc n m, a k ^ c k| < ε := by
    intro m n hn hnm
    have h1 := hn₀ n m hn hnm.le
    have hge1 : 1 ≤ ∏ k ∈ Finset.Icc n m, mulModulus (a k) :=
      finset_one_le_prod _ fun k _ ↦ one_le_mulModulus (ha.pos_terms k)
    rw [abs_of_nonneg (sub_nonneg.mpr hge1)] at h1
    have hupp : ∏ k ∈ Finset.Icc n m, a k ^ c k ≤ ∏ k ∈ Finset.Icc n m, mulModulus (a k) := by
      calc ∏ k ∈ Finset.Icc n m, a k ^ c k
          ≤ ∏ k ∈ Finset.Icc n m, mulModulus (a k ^ c k) :=
            prod_le_prod_mulModulus _ fun k _ ↦ Real.rpow_pos_of_pos (ha.pos_terms k) (c k)
        _ ≤ ∏ k ∈ Finset.Icc n m, mulModulus (a k) :=
            finset_prod_le_prod_nonneg _
              (fun k _ ↦ (mulModulus_pos (Real.rpow_pos_of_pos (ha.pos_terms k) (c k))).le)
              (fun k _ ↦ hmod_le k)
    have hlow : (∏ k ∈ Finset.Icc n m, mulModulus (a k))⁻¹ ≤
        ∏ k ∈ Finset.Icc n m, a k ^ c k := by
      calc (∏ k ∈ Finset.Icc n m, mulModulus (a k))⁻¹
          ≤ (∏ k ∈ Finset.Icc n m, mulModulus (a k ^ c k))⁻¹ :=
            inv_anti₀
              (Finset.prod_pos fun k _ ↦
                mulModulus_pos (Real.rpow_pos_of_pos (ha.pos_terms k) (c k)))
              (finset_prod_le_prod_nonneg _
                (fun k _ ↦ (mulModulus_pos (Real.rpow_pos_of_pos (ha.pos_terms k) (c k))).le)
                (fun k _ ↦ hmod_le k))
        _ ≤ ∏ k ∈ Finset.Icc n m, a k ^ c k :=
            inv_prod_mulModulus_le _ fun k _ ↦ Real.rpow_pos_of_pos (ha.pos_terms k) (c k)
    have hprod_pos : 0 < ∏ k ∈ Finset.Icc n m, mulModulus (a k) :=
      Finset.prod_pos fun k _ ↦ mulModulus_pos (ha.pos_terms k)
    have hinv_ge : 1 - (∏ k ∈ Finset.Icc n m, mulModulus (a k))⁻¹ ≤
        ∏ k ∈ Finset.Icc n m, mulModulus (a k) - 1 := by
      refine le_of_mul_le_mul_right ?_ hprod_pos
      rw [sub_mul, one_mul, inv_mul_cancel₀ hprod_pos.ne']
      exact le_mul_of_one_le_right (sub_nonneg.mpr hge1) hge1
    rw [abs_lt]
    refine ⟨by linarith, by linarith⟩
  refine ⟨hseg_lt, fun n hn ↦ ?_⟩
  let b : ℕ → ℝ := fun k ↦ a (n + k) ^ c (n + k)
  have hb_mabs : MAbsMultipliable b := by
    refine ⟨fun k ↦ Real.rpow_pos_of_pos (ha.pos_terms (n + k)) (c (n + k)), ?_⟩
    rw [hasSeqProd_iff_cauchy (fun k ↦ mulModulus_pos (Real.rpow_pos_of_pos
      (ha.pos_terms (n + k)) (c (n + k))))]
    intro δ hδ
    obtain ⟨K₀, hK₀⟩ := (hasSeqProd_iff_cauchy
      (fun k ↦ mulModulus_pos (ha.pos_terms k))).mp ha.seqMultipliable_mulModulus δ hδ
    refine ⟨K₀, fun p q hp hpq ↦ ?_⟩
    have hge1 : 1 ≤ ∏ k ∈ Finset.Icc p q, mulModulus (b k) :=
      finset_one_le_prod _ fun k _ ↦
        one_le_mulModulus (Real.rpow_pos_of_pos (ha.pos_terms (n + k)) (c (n + k)))
    rw [abs_of_nonneg (sub_nonneg.mpr hge1)]
    have h1 := hK₀ (n + p) (n + q) (by omega) (by omega)
    have hge1' : 1 ≤ ∏ k ∈ Finset.Icc (n + p) (n + q), mulModulus (a k) :=
      finset_one_le_prod _ fun k _ ↦ one_le_mulModulus (ha.pos_terms k)
    rw [abs_of_nonneg (sub_nonneg.mpr hge1')] at h1
    have hprod_le : ∏ k ∈ Finset.Icc p q, mulModulus (b k) ≤
        ∏ k ∈ Finset.Icc (n + p) (n + q), mulModulus (a k) := by
      have him : Finset.Icc (n + p) (n + q) = (Finset.Icc p q).image (fun k ↦ n + k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨r - n, ⟨by omega, by omega⟩, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
      rw [him, Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
      exact finset_prod_le_prod_nonneg _
        (fun k _ ↦ (mulModulus_pos (Real.rpow_pos_of_pos (ha.pos_terms _) _)).le)
        (fun k _ ↦ hmod_le (n + k))
    linarith
  have hb_conv := hb_mabs.seqMultipliable
  refine ⟨hb_conv, ?_⟩
  have ht : Tendsto (fun K ↦ |1 - partialProd b K|) atTop (𝓝 |1 - seqProd b|) :=
    (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hb_conv.hasSeqProd.tendsto)
  refine le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
  have heq : partialProd b K = ∏ k ∈ Finset.Icc n (n + K), a k ^ c k := by
    have him : Finset.Icc n (n + K) = (Finset.range (K + 1)).image (fun k ↦ n + k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨r - n, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    rw [partialProd_def, him, Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
  rw [heq]; exact (hseg_lt (n + K) n hn (by omega)).le

/-- **Corollary 3.6**: if `∏ a_n` converges `m`-absolutely, then all subproducts `∏ b_k` of
`∏ a_k` converge uniformly: for every `ε > 0`, there is a single `n₀` common to all subproducts
`b` such that `|1 - ∏_{k=n}^m b_k| < ε` for all `m > n ≥ n₀` and
`|1 - ∏_{k=n}^∞ b_k| ≤ ε` for all `n ≥ n₀`. -/
theorem MAbsMultipliable.uniform_subproduct_cauchy {a : ℕ → ℝ} (ha : MAbsMultipliable a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ b : ℕ → ℝ, IsSubproduct b a →
      (∀ m n, n₀ ≤ n → n < m → |1 - ∏ k ∈ Finset.Icc n m, b k| < ε) ∧
      (∀ n, n₀ ≤ n → SeqMultipliable (fun k ↦ b (n + k)) ∧
        |1 - seqProd (fun k ↦ b (n + k))| ≤ ε) := by
  classical
  obtain ⟨n₀, hn₀⟩ := ha.uniform_rpow_cauchy hε
  refine ⟨n₀, fun b hb ↦ ?_⟩
  let c : ℕ → ℝ := fun k ↦ if b k = a k then 1 else 0
  have hc : ∀ k, c k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by dsimp [c]; split_ifs <;> simp
  have hbc : b = fun k ↦ a k ^ c k := by
    ext k; dsimp [c]; split_ifs with h
    · rw [h, Real.rpow_one]
    · rw [(hb.1 k).resolve_left h, Real.rpow_zero]
  rw [hbc]; exact hn₀ c hc
end Papers.arxiv_1912_03410
end
