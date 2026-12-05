module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Papers.arxiv_1910_09208.Partitions

/-!
# Counting `r`-Colorable Graphs via Balanced `r`-Partitions

This module completes Section 6.4 of Balogh and Samotij,
*An efficient container lemma* (`arXiv:1910.09208v2`), proving the pairwise intersection estimate
over balanced `r`-partitions and the Prömel–Steger upper bound (Lemma 6.6) on
`∑ π ∈ rPartitions n r, 2 ^ e(K_π)` in terms of `|Col_r(n)|`.

## Main declarations

- `Papers.arxiv_1910_09208.sum_inter_balanced_le`: upper bound on pairwise intersections of
  complete multipartite graphs over balanced `r`-partitions.
- `Papers.arxiv_1910_09208.lemma_number_r_col`: upper bound on `∑ π ∈ rPartitions n r,
  2 ^ e(K_π)` in terms of `(colorableGraphs n r).card`.

## Source correspondence

Corresponds to `balogh2020.tex`
(`arXiv:1910.09208v2`), Section 6.4:
- Claim inside Lemma 6.6 → `Papers.arxiv_1910_09208.sum_inter_balanced_le`
- Lemma 6.6 → `Papers.arxiv_1910_09208.lemma_number_r_col`

-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset SimpleGraph

section ColorableCount

private lemma exp_ten_pow_ten_le_of_ge {n : ℕ}
    (hn : Nat.ceil (Real.exp ((10 : ℝ) ^ 10)) + 1 ≤ n) :
    Real.exp ((10 : ℝ) ^ 10) ≤ (n : ℝ) ∧ 3 ≤ n ∧ (10 : ℝ) ^ 10 ≤ Real.log n := by
  have hexp_le : Real.exp ((10 : ℝ) ^ 10) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp ((10 : ℝ) ^ 10)) ≤ n))
  have h3 : (3 : ℝ) ≤ (n : ℝ) :=
    (le_trans (by norm_num : (3 : ℝ) ≤ (10 : ℝ) ^ 10 + 1)
      (Real.add_one_le_exp ((10 : ℝ) ^ 10))).trans hexp_le
  exact ⟨hexp_le, Nat.cast_le.mp h3, (Real.le_log_iff_exp_le (by positivity)).mpr hexp_le⟩

private lemma mul_log_pow_le_of_exp_le {c k n : ℕ} (hk7 : k ≤ 7) (hc : c ≤ 128)
    (hn : Real.exp ((10 : ℝ) ^ 10) ≤ (n : ℝ)) : (c : ℝ) * (Real.log n) ^ k ≤ (n : ℝ) := by
  have hn1 : 1 ≤ n := by
    exact_mod_cast (Real.one_le_exp (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 10)).trans hn
  have hlog_ge : (10 : ℝ) ^ 10 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hn1)).mpr hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n := le_trans (by norm_num) hlog_ge
  have h8 : (Real.log n) ^ 8 ≤ (8 : ℝ) ^ 8 * (n : ℝ) := by
    have hy : Real.log n / 8 ≤ Real.exp (Real.log n / 8) := by
      linarith [Real.add_one_le_exp (Real.log n / 8)]
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log n / 8) hy 8
    rw [← Real.exp_nat_mul, show (8 : ℕ) * (Real.log n / 8) = Real.log n by ring,
      Real.exp_log (Nat.cast_pos.mpr hn1), div_pow, div_le_iff₀ (by positivity)] at hpow
    linarith
  have hc_real : (c : ℝ) ≤ 128 := by exact_mod_cast hc
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hnum : (128 : ℝ) * (8 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 10 := by norm_num
  have hprod : (c : ℝ) * (Real.log n) ^ 7 * Real.log n ≤ (n : ℝ) * Real.log n := calc
    (c : ℝ) * (Real.log n) ^ 7 * Real.log n = (c : ℝ) * (Real.log n) ^ 8 := by ring
    _ ≤ 128 * ((8 : ℝ) ^ 8 * (n : ℝ)) := by gcongr
    _ = (128 * (8 : ℝ) ^ 8) * (n : ℝ) := by ring
    _ ≤ (10 : ℝ) ^ 10 * (n : ℝ) := mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg n)
    _ ≤ Real.log n * (n : ℝ) := mul_le_mul_of_nonneg_right hlog_ge (Nat.cast_nonneg n)
    _ = (n : ℝ) * Real.log n := mul_comm _ _
  have h7 := le_of_mul_le_mul_right hprod hlog_pos
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog_ge1 hk7) (Nat.cast_nonneg c)).trans h7

private lemma le_two_pow_two_mul_log {x : ℝ} (hx : 0 < x) (hxlog : Real.log x ≥ 0) :
    x ≤ (2 : ℝ) ^ (2 * Real.log x) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  calc
    x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ Real.exp (2 * Real.log 2 * Real.log x) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 1 ≤ 2 * Real.log 2 := by linarith
      nlinarith
    _ = (2 : ℝ) ^ (2 * Real.log x) := by
      rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf

private lemma card_sdiff_completePartiteGraph_ge_mul {n : ℕ}
    {π π' : Finset (Finset (Fin n))} {A B : Finset (Fin n)} {P Q R : Finset (Fin n)}
    (hP : P ∈ π) (hQ : Q ∈ π) (hPQ : P ≠ Q) (hdisj : (π : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hAP : A ⊆ P) (hBQ : B ⊆ Q) (hR : R ∈ π') (hAR : A ⊆ R) (hBR : B ⊆ R) :
    A.card * B.card ≤ (completePartiteGraph π).edgeFinset.card -
      (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card := by
  classical
  have hAB_disj : Disjoint A B := Disjoint.mono hAP hBQ (hdisj hP hQ hPQ)
  let E := (A ×ˢ B).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
      ((A ×ˢ B : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    dsimp only at h1 h2 heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1.2 (Finset.disjoint_left.mp hAB_disj h2.1)
  have hE_sub : E ⊆ (completePartiteGraph π).edgeFinset \
      (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨haA, hbB⟩ := Finset.mem_product.mp hab
    dsimp only at haA hbB
    have hadj_π : (completePartiteGraph π).Adj a b := by
      refine ⟨fun h_eq ↦ Finset.disjoint_left.mp hAB_disj haA (h_eq ▸ hbB),
        fun T hT ⟨haT, hbT⟩ ↦ ?_⟩
      by_cases hTP : T = P
      · subst hTP; exact Finset.disjoint_left.mp (hdisj hP hQ hPQ) hbT (hBQ hbB)
      · exact Finset.disjoint_left.mp (hdisj hT hP hTP) haT (hAP haA)
    have hnot_π' : ¬ (completePartiteGraph π').Adj a b := fun hadj ↦
      hadj.2 R hR ⟨hAR haA, hBR hbB⟩
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    exact ⟨hadj_π, fun hadj ↦ hnot_π' hadj.2⟩
  calc
    A.card * B.card = E.card := by rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    _ ≤ ((completePartiteGraph π).edgeFinset \
          (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset).card :=
        Finset.card_le_card hE_sub
    _ = (completePartiteGraph π).edgeFinset.card -
          (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card :=
        Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono inf_le_left)

private noncomputable def maxColIdx {n r : ℕ} (hr : 0 < r)
    (c : Fin r → Fin r → Fin n) (i : Fin r) : Fin r :=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun j ↦ (c i j).1) ⟨⟨0, hr⟩, Finset.mem_univ _⟩)

private lemma maxColIdx_spec {n r : ℕ} (hr : 0 < r)
    (c : Fin r → Fin r → Fin n) (i j : Fin r) :
    (c i j).1 ≤ (c i (maxColIdx hr c i)).1 :=
  (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun k ↦ (c i k).1) ⟨⟨0, hr⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ j)

private lemma exists_s_witness_of_balanced {n r : ℕ} (hr : 2 ≤ r)
    {π : Finset (Finset (Fin n))} (hπ : π ∈ balancedPartitions n r)
    (Pᵢ : Fin r → Finset (Fin n)) (hPᵢ_bij : ∀ i, Pᵢ i ∈ π)
    (hPᵢ_inj : Function.Injective Pᵢ) (hPᵢ_surj : ∀ P ∈ π, ∃ i, Pᵢ i = P)
    {π' : Finset (Finset (Fin n))} (hπ' : π' ∈ (balancedPartitions n r).erase π) :
    ∃ (s : ℕ) (c : Fin r → Fin r → Fin n) (M : Fin r × Fin r → Finset (Fin n)),
      1 ≤ s ∧ s ≤ n / 2 ∧
      (∀ i j, j ≠ maxColIdx (by omega : 0 < r) c i → (c i j).1 ≤ s) ∧
      (∀ i j, j ≠ maxColIdx (by omega : 0 < r) c i →
        M (i, j) ⊆ Finset.univ ∧ (M (i, j)).card = (c i j).1) ∧
      (∀ i, M (i, maxColIdx (by omega : 0 < r) c i) = ∅) ∧
      π' = Finset.univ.image (fun j : Fin r ↦
        Finset.univ.biUnion fun i : Fin r ↦
          if j = maxColIdx (by omega : 0 < r) c i then
            Pᵢ i \ (Finset.univ.erase (maxColIdx (by omega : 0 < r) c i)).biUnion
              (fun j' ↦ M (i, j'))
          else M (i, j)) ∧
      (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card +
        s * n / (2 * r ^ 4) ≤ (completePartiteGraph π).edgeFinset.card := by
  classical
  rw [Finset.mem_erase, mem_balancedPartitions_iff] at hπ'
  obtain ⟨hπ'_ne, hR', hcard', _⟩ := hπ'
  rw [mem_balancedPartitions_iff] at hπ
  obtain ⟨hR, _, hbal⟩ := hπ
  have hr_pos : 0 < r := by omega
  let e' : π' ≃ Fin r := π'.equivFin.trans (Fin.castOrderIso hcard').toEquiv
  let Q' : Fin r → Finset (Fin n) := fun j ↦ (e'.symm j).1
  have hQ'_mem : ∀ j, Q' j ∈ π' := fun j ↦ (e'.symm j).2
  have hQ'_inj : Function.Injective Q' := fun j₁ j₂ h ↦ e'.symm.injective (Subtype.ext h)
  have hQ'_surj : ∀ Q ∈ π', ∃ j, Q' j = Q := fun Q hQ ↦
    ⟨e' ⟨Q, hQ⟩, congrArg Subtype.val (e'.symm_apply_apply ⟨Q, hQ⟩)⟩
  let M₀ : Fin r → Fin r → Finset (Fin n) := fun i j ↦ Pᵢ i ∩ Q' j
  have hM₀_disj : ∀ i, ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (M₀ i) :=
    fun _ _ _ _ _ hj ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      Finset.disjoint_left.mp (hR'.2.2.1 (hQ'_mem _) (hQ'_mem _) (hQ'_inj.ne hj))
        (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
  have hM₀_union : ∀ i, Finset.univ.biUnion (M₀ i) = Pᵢ i := by
    intro i
    apply Finset.ext
    intro x
    rw [Finset.mem_biUnion]
    refine ⟨fun ⟨j, _, hxj⟩ ↦ (Finset.mem_inter.mp hxj).1, fun hxP ↦ ?_⟩
    have hx_bi : x ∈ π'.biUnion id := by rw [hR'.2.2.2]; exact Finset.mem_univ x
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hx_bi
    obtain ⟨j, rfl⟩ := hQ'_surj Q hQ
    exact ⟨j, Finset.mem_univ j, Finset.mem_inter.mpr ⟨hxP, hxQ⟩⟩
  have hM₀_lt_n : ∀ i j, (M₀ i j).card < n := fun i j ↦ by
    have huniv_gt1 : 1 < (Finset.univ : Finset (Fin r)).card := by simp; omega
    obtain ⟨i', _, hi'_ne⟩ := Finset.exists_mem_ne huniv_gt1 i
    have hdisj_ii' : Disjoint (Pᵢ i) (Pᵢ i') :=
      hR.2.2.1 (hPᵢ_bij i) (hPᵢ_bij i') (hPᵢ_inj.ne hi'_ne.symm)
    have hcard_sum : (Pᵢ i).card + (Pᵢ i').card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj_ii']
      exact (Finset.card_le_univ (Pᵢ i ∪ Pᵢ i')).trans_eq (Fintype.card_fin n)
    have hpos' := (hR.2.1 (Pᵢ i') (hPᵢ_bij i')).card_pos
    exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) (by omega)
  let c : Fin r → Fin r → Fin n := fun i j ↦ ⟨(M₀ i j).card, hM₀_lt_n i j⟩
  let jL : Fin r → Fin r := maxColIdx hr_pos c
  have hjL_spec : ∀ i j, (c i j).1 ≤ (c i (jL i)).1 := fun i j ↦ maxColIdx_spec hr_pos c i j
  have hjS_ne : ∀ i : Fin r, ((Finset.univ : Finset (Fin r)).erase (jL i)).Nonempty := fun i ↦ by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let jS : Fin r → Fin r := fun i ↦
    Classical.choose (Finset.exists_max_image ((Finset.univ : Finset (Fin r)).erase (jL i))
      (fun j ↦ (M₀ i j).card) (hjS_ne i))
  have hjS_mem : ∀ i, jS i ∈ (Finset.univ : Finset (Fin r)).erase (jL i) := fun i ↦
    (Classical.choose_spec (Finset.exists_max_image ((Finset.univ : Finset (Fin r)).erase (jL i))
      (fun j ↦ (M₀ i j).card) (hjS_ne i))).1
  have hjS_max : ∀ i j, j ≠ jL i → (M₀ i j).card ≤ (M₀ i (jS i)).card := fun i j hj ↦
    (Classical.choose_spec (Finset.exists_max_image ((Finset.univ : Finset (Fin r)).erase (jL i))
      (fun k ↦ (M₀ i k).card) (hjS_ne i))).2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  let s := Finset.sup' Finset.univ ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
    (fun i : Fin r ↦ (M₀ i (jS i)).card)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin r)).Nonempty)
    (fun i : Fin r ↦ (M₀ i (jS i)).card)
  have hs_eq : (M₀ i₀ (jS i₀)).card = s := hi₀.symm
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_zero : s = 0 := by omega
    have hM₀_empty : ∀ i j, j ≠ jL i → M₀ i j = ∅ := fun i j hj ↦ by
      have h1 := hjS_max i j hj
      have h2 := Finset.le_sup' (fun k ↦ (M₀ k (jS k)).card) (Finset.mem_univ i)
      exact Finset.card_eq_zero.mp (by omega)
    have hP_sub_Q' : ∀ i, Pᵢ i ⊆ Q' (jL i) := fun i x hx ↦ by
      obtain ⟨j, -, hxM⟩ := Finset.mem_biUnion.mp (hM₀_union i ▸ hx)
      by_cases hj : j = jL i
      · subst hj; exact (Finset.mem_inter.mp hxM).2
      · rw [hM₀_empty i j hj] at hxM; exact absurd hxM (Finset.notMem_empty x)
    have hjL_surj : Function.Surjective jL := fun k ↦ by
      by_contra hnot; push Not at hnot
      refine (hR'.2.1 (Q' k) (hQ'_mem k)).ne_empty (Finset.eq_empty_iff_forall_notMem.mpr
        fun x hxQ ↦ ?_)
      have hx_bi : x ∈ π.biUnion id := by rw [hR.2.2.2]; exact Finset.mem_univ x
      obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx_bi
      obtain ⟨i, rfl⟩ := hPᵢ_surj P hP
      have hmem : x ∈ M₀ i k := Finset.mem_inter.mpr ⟨hxP, hxQ⟩
      rw [hM₀_empty i k (Ne.symm (hnot i))] at hmem; exact Finset.notMem_empty x hmem
    have hjL_bij := (Fintype.bijective_iff_surjective_and_card jL).mpr ⟨hjL_surj, rfl⟩
    have hPQ'_eq : ∀ i, Pᵢ i = Q' (jL i) := fun i ↦
      Finset.Subset.antisymm (hP_sub_Q' i) fun x hxQ ↦ by
        have hx_bi : x ∈ π.biUnion id := by rw [hR.2.2.2]; exact Finset.mem_univ x
        obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx_bi
        obtain ⟨i', rfl⟩ := hPᵢ_surj P hP
        by_cases hii' : i' = i
        · exact hii' ▸ hxP
        · exact absurd (hP_sub_Q' i' hxP) (Finset.disjoint_right.mp
            (hR'.2.2.1 (hQ'_mem _) (hQ'_mem _) (hQ'_inj.ne (hjL_bij.injective.ne hii'))) hxQ)
    exact hπ'_ne (Finset.ext fun R ↦ ⟨fun hR_m ↦ by
        obtain ⟨k, rfl⟩ := hQ'_surj R hR_m; obtain ⟨i, rfl⟩ := hjL_surj k
        rw [← hPQ'_eq i]; exact hPᵢ_bij i,
      fun hR_m ↦ by
        obtain ⟨i, rfl⟩ := hPᵢ_surj R hR_m; rw [hPQ'_eq i]; exact hQ'_mem (jL i)⟩)
  have hjL_card : ∀ i j, (M₀ i j).card ≤ (M₀ i (jL i)).card := hjL_spec
  have hs_le_half : s ≤ n / 2 := by
    have hle_sum : (M₀ i₀ (jL i₀)).card + (M₀ i₀ (jS i₀)).card ≤ n := by
      rw [← Finset.card_union_of_disjoint (hM₀_disj i₀ (Finset.mem_univ _) (Finset.mem_univ _)
        (Finset.mem_erase.mp (hjS_mem i₀)).1.symm)]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hspec := hjL_card i₀ (jS i₀)
    omega
  have hL_ge : ∀ i, (n : ℝ) / (2 * (r : ℝ) ^ 2) ≤ ((M₀ i (jL i)).card : ℝ) := fun i ↦ by
    have hP_ge := hbal (Pᵢ i) (hPᵢ_bij i)
    have hsum_L : (Pᵢ i).card ≤ r * (M₀ i (jL i)).card := calc
      (Pᵢ i).card = (Finset.univ.biUnion (M₀ i)).card := by rw [hM₀_union i]
      _ = ∑ j : Fin r, (M₀ i j).card :=
        Finset.card_biUnion (fun a ha b hb hab ↦ hM₀_disj i ha hb hab)
      _ ≤ r * (M₀ i (jL i)).card := by
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
          Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hjL_card i j
    have hsum_L_r : ((Pᵢ i).card : ℝ) ≤ (r : ℝ) * ((M₀ i (jL i)).card : ℝ) := by
      exact_mod_cast hsum_L
    have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
    rw [div_le_iff₀ (by positivity)]
    calc (n : ℝ) = (2 * (r : ℝ)) * ((n : ℝ) / (2 * (r : ℝ))) := by field_simp [hr_real.ne']
      _ ≤ (2 * (r : ℝ)) * ((Pᵢ i).card : ℝ) := mul_le_mul_of_nonneg_left hP_ge (by positivity)
      _ ≤ (2 * (r : ℝ)) * ((r : ℝ) * ((M₀ i (jL i)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_L_r (by positivity)
      _ = ((M₀ i (jL i)).card : ℝ) * (2 * (r : ℝ) ^ 2) := by ring
  have hedge_drop : s * n / (2 * r ^ 4) ≤ (completePartiteGraph π).edgeFinset.card -
      (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card := by
    have hdrop_real : (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) ≤
        (((completePartiteGraph π).edgeFinset.card -
          (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card : ℕ) : ℝ) := by
      by_cases hinj : Function.Injective jL
      · obtain ⟨i₁, hi₁⟩ :=
          ((Fintype.bijective_iff_injective_and_card jL).mpr ⟨hinj, rfl⟩).2 (jS i₀)
        have hi₁_ne : i₁ ≠ i₀ := fun heq ↦
          (Finset.mem_erase.mp (hjS_mem i₀)).1 (heq ▸ hi₁.symm)
        have hsub₁ : M₀ i₁ (jL i₁) ⊆ Q' (jS i₀) :=
          hi₁ ▸ (Finset.inter_subset_right : M₀ i₁ (jL i₁) ⊆ Q' (jL i₁))
        have hdrop_nat := card_sdiff_completePartiteGraph_ge_mul (hPᵢ_bij i₁) (hPᵢ_bij i₀)
          (hPᵢ_inj.ne hi₁_ne) hR.2.2.1 Finset.inter_subset_left Finset.inter_subset_left
          (hQ'_mem (jS i₀)) hsub₁ Finset.inter_subset_right
        have hcast : ((M₀ i₁ (jL i₁)).card : ℝ) * (s : ℝ) ≤
            (((completePartiteGraph π).edgeFinset.card -
              (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card : ℕ) : ℝ) := by
          rw [← hs_eq]; exact_mod_cast hdrop_nat
        have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
        have hr2_le : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num)
        have h1 : (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) ≤
            (n : ℝ) / (2 * (r : ℝ) ^ 2) * (s : ℝ) := by
          rw [div_mul_eq_mul_div, mul_comm (n : ℝ) (s : ℝ)]; gcongr
        exact h1.trans ((mul_le_mul_of_nonneg_right (hL_ge i₁) (Nat.cast_nonneg s)).trans hcast)
      · rw [Function.Injective] at hinj; push Not at hinj
        obtain ⟨i₁, i₂, heq_k, hi₁₂⟩ := hinj
        have hsub₁ : M₀ i₁ (jL i₁) ⊆ Q' (jL i₂) :=
          heq_k ▸ (Finset.inter_subset_right : M₀ i₁ (jL i₁) ⊆ Q' (jL i₁))
        have hdrop_nat := card_sdiff_completePartiteGraph_ge_mul (hPᵢ_bij i₁) (hPᵢ_bij i₂)
          (hPᵢ_inj.ne hi₁₂) hR.2.2.1 Finset.inter_subset_left Finset.inter_subset_left
          (hQ'_mem (jL i₂)) hsub₁ Finset.inter_subset_right
        have hcast : ((M₀ i₁ (jL i₁)).card : ℝ) * ((M₀ i₂ (jL i₂)).card : ℝ) ≤
            (((completePartiteGraph π).edgeFinset.card -
              (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card : ℕ) : ℝ) := by
          exact_mod_cast hdrop_nat
        have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
        have hs_real : (s : ℝ) ≤ (n : ℝ) / 2 := by
          have : 2 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * s ≤ n)
          linarith
        have h1 : (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) ≤
            ((n : ℝ) / (2 * (r : ℝ) ^ 2)) * ((n : ℝ) / (2 * (r : ℝ) ^ 2)) := by
          calc (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4)
              ≤ ((n : ℝ) / 2) * (n : ℝ) / (2 * (r : ℝ) ^ 4) := by gcongr
            _ = ((n : ℝ) / (2 * (r : ℝ) ^ 2)) * ((n : ℝ) / (2 * (r : ℝ) ^ 2)) := by ring
        exact (h1.trans (mul_le_mul (hL_ge i₁) (hL_ge i₂) (by positivity)
          (Nat.cast_nonneg _))).trans hcast
    have hle_div : ((s * n / (2 * r ^ 4) : ℕ) : ℝ) ≤ (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (s * n) (2 * r ^ 4))
    exact Nat.cast_le.mp (hle_div.trans hdrop_real)
  have hedge_sum : (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card +
      s * n / (2 * r ^ 4) ≤ (completePartiteGraph π).edgeFinset.card := by
    have hle := Finset.card_le_card (SimpleGraph.edgeFinset_mono
      (inf_le_left : completePartiteGraph π ⊓ completePartiteGraph π' ≤ completePartiteGraph π))
    omega
  let M : Fin r × Fin r → Finset (Fin n) := fun p ↦ if p.2 = jL p.1 then ∅ else M₀ p.1 p.2
  refine ⟨s, c, M, hs_pos, hs_le_half,
    fun i j hj ↦ (hjS_max i j hj).trans (Finset.le_sup' (fun k ↦ (M₀ k (jS k)).card)
      (Finset.mem_univ i)),
    fun i j hj ↦ ⟨Finset.subset_univ _, by simp [M, jL, hj, c]⟩,
    fun i ↦ by simp [M, jL], ?_, hedge_sum⟩
  have hM_rec : ∀ i,
      Pᵢ i \ (Finset.univ.erase (jL i)).biUnion (fun j' ↦ M (i, j')) = M₀ i (jL i) := by
    intro i; ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, M]
    refine ⟨fun ⟨hxP, hno⟩ ↦ ?_, fun hxL ↦ ⟨(Finset.mem_inter.mp hxL).1, fun ⟨j, hj, hxj⟩ ↦ ?_⟩⟩
    · obtain ⟨j, -, hxM⟩ := Finset.mem_biUnion.mp (hM₀_union i ▸ hxP)
      by_cases hj : j = jL i
      · exact hj ▸ hxM
      · exact absurd ⟨j, hj, by simp [hj, hxM]⟩ hno
    · simp only [hj, ↓reduceIte] at hxj
      exact Finset.disjoint_left.mp (hM₀_disj i (Finset.mem_univ _) (Finset.mem_univ _) hj) hxj hxL
  have hQ_rec : ∀ j, (Finset.univ.biUnion fun i : Fin r ↦
      if j = jL i then Pᵢ i \ (Finset.univ.erase (jL i)).biUnion (fun j' ↦ M (i, j'))
      else M (i, j)) = Q' j := fun j ↦ by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hxi⟩ ↦ ?_, fun hxQ ↦ ?_⟩
    · by_cases hj : j = jL i
      · simp only [hj, ↓reduceIte, hM_rec i] at hxi
        exact hj ▸ (Finset.mem_inter.mp hxi).2
      · simp only [M, hj, ↓reduceIte] at hxi
        exact (Finset.mem_inter.mp hxi).2
    · have hx_bi : x ∈ π.biUnion id := by rw [hR.2.2.2]; exact Finset.mem_univ x
      obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx_bi
      obtain ⟨i, rfl⟩ := hPᵢ_surj P hP; refine ⟨i, ?_⟩
      by_cases hj : j = jL i
      · simp only [hj, ↓reduceIte, hM_rec i]
        exact Finset.mem_inter.mpr ⟨hxP, hj ▸ hxQ⟩
      · simp only [M, hj, ↓reduceIte]
        exact Finset.mem_inter.mpr ⟨hxP, hxQ⟩
  ext Q; simp only [Finset.mem_image, Finset.mem_univ, true_and, jL, hQ_rec]
  exact ⟨fun hQ ↦ hQ'_surj Q hQ, fun ⟨j, hj⟩ ↦ hj ▸ hQ'_mem j⟩

private lemma sum_geom_half_le {M : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    ∑ k ∈ Finset.range M, q ^ k ≤ 2 := by
  suffices h : (∑ k ∈ Finset.range M, q ^ k) + 2 * q ^ M ≤ 2 by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hq0 M)]
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hstep : q ^ k + 2 * (q ^ k * q) ≤ 2 * q ^ k := by nlinarith [pow_nonneg hq0 k]
    linarith

/-- **Embedded Claim in Lemma 6.6:** For sufficiently large `n` and all `r`
with `2 ≤ r ≤ log n`, for every balanced `r`-partition `π`,
`∑ π' ∈ (balancedPartitions n r).erase π, 2 ^ e(K_π ⊓ K_π') ≤ 2 ^ (e(K_π) - n / (4 * r ^ 4))`. -/
theorem sum_inter_balanced_le :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ Real.log n →
      ∀ π ∈ balancedPartitions n r,
        ∑ π' ∈ (balancedPartitions n r).erase π,
          (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card) ≤
            (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
              (n : ℝ) / (4 * (r : ℝ) ^ 4)) := by
  refine ⟨Nat.ceil (Real.exp ((10 : ℝ) ^ 10)) + 1, fun n hn r hr2 hr_log π hπ ↦ ?_⟩
  classical
  obtain ⟨hexp_le, hn3, hlog_ge⟩ := exp_ten_pow_ten_le_of_ge hn
  have hn1 : 1 ≤ n := by omega
  have hr_pos_nat : 0 < r := by omega
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlog_ge
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos_nat
  have hπ_bal := (mem_balancedPartitions_iff n r π).mp hπ
  let e : π ≃ Fin r := π.equivFin.trans (Fin.castOrderIso hπ_bal.2.1).toEquiv
  let Pᵢ : Fin r → Finset (Fin n) := fun i ↦ (e.symm i).1
  have hPᵢ_bij : ∀ i, Pᵢ i ∈ π := fun i ↦ (e.symm i).2
  have hPᵢ_inj : Function.Injective Pᵢ := fun i₁ i₂ h ↦ e.symm.injective (Subtype.ext h)
  have hPᵢ_surj : ∀ P ∈ π, ∃ i, Pᵢ i = P := fun P hP ↦
    ⟨e ⟨P, hP⟩, congrArg Subtype.val (e.symm_apply_apply ⟨P, hP⟩)⟩
  let jL : (Fin r → Fin r → Fin n) → Fin r → Fin r := maxColIdx hr_pos_nat
  let Box : (Fin r → Fin r → Fin n) → Finset (Fin r × Fin r → Finset (Fin n)) := fun c ↦
    Fintype.piFinset fun p : Fin r × Fin r ↦ if p.2 = jL c p.1 then {∅}
      else (Finset.univ : Finset (Fin n)).powersetCard (c p.1 p.2).1
  let decode : (Fin r → Fin r → Fin n) → (Fin r × Fin r → Finset (Fin n)) →
      Finset (Finset (Fin n)) := fun c M ↦ Finset.univ.image fun j : Fin r ↦
    Finset.univ.biUnion fun i : Fin r ↦
      if j = jL c i then Pᵢ i \ (Finset.univ.erase (jL c i)).biUnion (fun j' ↦ M (i, j'))
      else M (i, j)
  let GoodC : ℕ → Finset (Fin r → Fin r → Fin n) := fun s ↦
    Finset.univ.filter fun c : Fin r → Fin r → Fin n ↦ ∀ i j, j ≠ jL c i → (c i j).1 ≤ s
  let PartCand : ℕ → Finset (Finset (Finset (Fin n))) := fun s ↦
    (GoodC s).biUnion fun c ↦ (Box c).image (decode c)
  have hPartCand_card : ∀ s : ℕ, (PartCand s).card ≤ n ^ ((s + 1) * r ^ 2) := fun s ↦ by
    have hBox_card : ∀ c ∈ GoodC s, (Box c).card ≤ n ^ (s * r ^ 2) := fun c hc ↦ by
      rw [Finset.mem_filter] at hc
      rw [Fintype.card_piFinset]
      calc ∏ p : Fin r × Fin r, _ ≤ ∏ _p : Fin r × Fin r, n ^ s :=
            Finset.prod_le_prod fun ⟨i, j⟩ _ ↦ by
              split_ifs with h
              · simp only [Finset.card_singleton]; exact Nat.one_le_pow s n hn1
              · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
                exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn1 (hc.2 i j h))
        _ = n ^ (s * r ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            ← pow_mul, sq]
    have hGoodC_card : (GoodC s).card ≤ n ^ (r ^ 2) :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [← pow_mul, sq])
    calc (PartCand s).card
        ≤ ∑ c ∈ GoodC s, ((Box c).image (decode c)).card := Finset.card_biUnion_le
      _ ≤ ∑ c ∈ GoodC s, (Box c).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ (GoodC s).card * n ^ (s * r ^ 2) := by
        simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hBox_card
      _ ≤ n ^ (r ^ 2) * n ^ (s * r ^ 2) := Nat.mul_le_mul_right _ hGoodC_card
      _ = n ^ ((s + 1) * r ^ 2) := by rw [← pow_add]; congr 1; ring
  have hwit : ∀ π' ∈ (balancedPartitions n r).erase π, ∃ s ∈ Finset.Icc 1 (n / 2),
      π' ∈ PartCand s ∧
      (completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card +
        s * n / (2 * r ^ 4) ≤ (completePartiteGraph π).edgeFinset.card := fun π' hπ' ↦ by
    obtain ⟨s, c, M, hs1, hsn2, hcs, hM_off, hM_diag, hdec, hdrop⟩ :=
      exists_s_witness_of_balanced hr2 hπ Pᵢ hPᵢ_bij hPᵢ_inj hPᵢ_surj hπ'
    refine ⟨s, Finset.mem_Icc.mpr ⟨hs1, hsn2⟩, Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs⟩, Finset.mem_image.mpr
        ⟨M, Fintype.mem_piFinset.mpr fun ⟨i, j⟩ ↦ ?_, hdec.symm⟩⟩, hdrop⟩
    by_cases hj : j = jL c i
    · simp [jL, hj, hM_diag i]
    · simp only [hj, ↓reduceIte, Finset.mem_powersetCard]; exact hM_off i j hj
  choose s_of hs_mem hs_cand hs_drop using fun π' (h : π' ∈ (balancedPartitions n r).erase π) ↦
    hwit π' h
  let sFun : Finset (Finset (Fin n)) → ℕ := fun π' ↦
    if h : π' ∈ (balancedPartitions n r).erase π then s_of π' h else 0
  have hsFun_eq : ∀ π' (h : π' ∈ (balancedPartitions n r).erase π), sFun π' = s_of π' h :=
    fun π' h ↦ by simp only [sFun, h, ↓reduceDIte]
  have hmaps : ∀ π' ∈ (balancedPartitions n r).erase π, sFun π' ∈ Finset.Icc 1 (n / 2) :=
    fun π' hπ' ↦ hsFun_eq π' hπ' ▸ hs_mem π' hπ'
  have hfib_le : ∀ s ∈ Finset.Icc 1 (n / 2),
      ∑ π' ∈ ((balancedPartitions n r).erase π).filter (fun π' ↦ sFun π' = s),
        (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card) ≤
      (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ)) *
        ((2 : ℝ) ^ (-(n : ℝ) / (3 * (r : ℝ) ^ 4))) ^ s := fun s hs ↦ by
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    let Fs := ((balancedPartitions n r).erase π).filter (fun π' ↦ sFun π' = s)
    have hFs_sub : Fs ⊆ PartCand s := fun π' hπ' ↦ by
      rw [Finset.mem_filter] at hπ'
      have heq : s_of π' hπ'.1 = s := (hsFun_eq π' hπ'.1).symm.trans hπ'.2
      exact heq ▸ hs_cand π' hπ'.1
    have hterm : ∀ π' ∈ Fs,
        (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card) ≤
          (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
            (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) + 1) := fun π' hπ' ↦ by
      rw [Finset.mem_filter] at hπ'
      have heq : s_of π' hπ'.1 = s := (hsFun_eq π' hπ'.1).symm.trans hπ'.2
      have hdrop := hs_drop π' hπ'.1
      rw [heq] at hdrop
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hdrop_r : ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card : ℝ) +
          ((s * n / (2 * r ^ 4) : ℕ) : ℝ) ≤ ((completePartiteGraph π).edgeFinset.card : ℝ) := by
        exact_mod_cast hdrop
      have hdiv_lt : (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) <
          ((s * n / (2 * r ^ 4) : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt_nat : s * n < (s * n / (2 * r ^ 4) + 1) * (2 * r ^ 4) := by
          rw [Nat.mul_comm (_ + 1) (2 * r ^ 4)]
          exact Nat.lt_mul_div_succ (s * n) (by positivity : 0 < 2 * r ^ 4)
        exact_mod_cast hlt_nat
      linarith
    have hsum1 : ∑ π' ∈ Fs,
        (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card) ≤
        ((n : ℝ) ^ ((s + 1) * r ^ 2)) *
          (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
            (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) + 1) := calc
      ∑ π' ∈ Fs, _ ≤ (Fs.card : ℝ) * (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
            (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) + 1) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ ((n : ℝ) ^ ((s + 1) * r ^ 2)) * _ := by
          gcongr; exact_mod_cast (Finset.card_le_card hFs_sub).trans (hPartCand_card s)
    have hn_le_2 : (n : ℝ) ≤ (2 : ℝ) ^ (2 * Real.log n) :=
      le_two_pow_two_mul_log (by positivity) hlog_pos.le
    have hn_pow : (n : ℝ) ^ ((s + 1) * r ^ 2) ≤
        (2 : ℝ) ^ (4 * (s : ℝ) * (r : ℝ) ^ 2 * Real.log n) := by
      calc (n : ℝ) ^ ((s + 1) * r ^ 2) ≤ ((2 : ℝ) ^ (2 * Real.log n)) ^ ((s + 1) * r ^ 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_2 _
        _ = (2 : ℝ) ^ ((2 * Real.log n) * (((s + 1) * r ^ 2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        _ ≤ (2 : ℝ) ^ (4 * (s : ℝ) * (r : ℝ) ^ 2 * Real.log n) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have hs1_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
            have hnn : 0 ≤ (r : ℝ) ^ 2 * Real.log n := by positivity
            push_cast; nlinarith
    have hlog7 : ((48 : ℕ) : ℝ) * (Real.log n) ^ 7 ≤ (n : ℝ) :=
      mul_log_pow_le_of_exp_le (by norm_num) (by norm_num) hexp_le
    push_cast at hlog7
    have hr6 : (r : ℝ) ^ 6 ≤ (Real.log n) ^ 6 := pow_le_pow_left₀ hr_pos.le hr_log 6
    have h48_r : 48 * (r : ℝ) ^ 6 * Real.log n ≤ (n : ℝ) := calc
      48 * (r : ℝ) ^ 6 * Real.log n ≤ 48 * (Real.log n) ^ 6 * Real.log n := by gcongr
      _ = 48 * (Real.log n) ^ 7 := by ring
      _ ≤ (n : ℝ) := hlog7
    have hexp_comb : 4 * (s : ℝ) * (r : ℝ) ^ 2 * Real.log n +
          (((completePartiteGraph π).edgeFinset.card : ℝ) -
            (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) + 1) ≤
          ((completePartiteGraph π).edgeFinset.card : ℝ) +
            (s : ℝ) * (-(n : ℝ) / (3 * (r : ℝ) ^ 4)) := by
      have h1_le : 1 ≤ (s : ℝ) * (n : ℝ) / (12 * (r : ℝ) ^ 4) := by
        have h46 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 6 :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num)
        have hr4_nn : 0 ≤ (r : ℝ) ^ 4 := by positivity
        have hlog1 : 1 ≤ Real.log n := le_trans (by norm_num) hlog_ge
        have h12 : 12 * (r : ℝ) ^ 4 ≤ (n : ℝ) := by
          have : 12 * (r : ℝ) ^ 4 ≤ 48 * (r : ℝ) ^ 6 := by linarith
          exact (this.trans (le_mul_of_one_le_right (by positivity) hlog1)).trans h48_r
        rw [le_div_iff₀ (by positivity)]
        have hs1_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
        nlinarith
      have h4_le : 4 * (s : ℝ) * (r : ℝ) ^ 2 * Real.log n ≤
          (s : ℝ) * (n : ℝ) / (12 * (r : ℝ) ^ 4) := by
        rw [le_div_iff₀ (by positivity)]
        calc 4 * (s : ℝ) * (r : ℝ) ^ 2 * Real.log n * (12 * (r : ℝ) ^ 4)
            = (s : ℝ) * (48 * (r : ℝ) ^ 6 * Real.log n) := by ring
          _ ≤ (s : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left h48_r (Nat.cast_nonneg s)
      have halg : (s : ℝ) * (n : ℝ) / (12 * (r : ℝ) ^ 4) +
          (s : ℝ) * (n : ℝ) / (12 * (r : ℝ) ^ 4) =
          (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) +
            (s : ℝ) * (-(n : ℝ) / (3 * (r : ℝ) ^ 4)) := by field_simp [hr_pos.ne']; ring
      linarith
    calc
      ∑ π' ∈ Fs, (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card)
        ≤ (2 : ℝ) ^ (4 * (s : ℝ) * (r : ℝ) ^ 2 * Real.log n) *
            (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
              (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) + 1) :=
          hsum1.trans (mul_le_mul_of_nonneg_right hn_pow (Real.rpow_nonneg zero_le_two _))
      _ = (2 : ℝ) ^ (4 * (s : ℝ) * (r : ℝ) ^ 2 * Real.log n +
            (((completePartiteGraph π).edgeFinset.card : ℝ) -
              (s : ℝ) * (n : ℝ) / (2 * (r : ℝ) ^ 4) + 1)) := (Real.rpow_add zero_lt_two _ _).symm
      _ ≤ (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) +
            (s : ℝ) * (-(n : ℝ) / (3 * (r : ℝ) ^ 4))) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_comb
      _ = (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ)) *
            ((2 : ℝ) ^ (-(n : ℝ) / (3 * (r : ℝ) ^ 4))) ^ s := by
          rw [Real.rpow_add zero_lt_two, mul_comm (s : ℝ), Real.rpow_mul zero_le_two,
            Real.rpow_natCast _ s]
  let q : ℝ := (2 : ℝ) ^ (-(n : ℝ) / (3 * (r : ℝ) ^ 4))
  have h12r4_le_n : 12 * (r : ℝ) ^ 4 ≤ (n : ℝ) := by
    have hlog4 : ((12 : ℕ) : ℝ) * (Real.log n) ^ 4 ≤ (n : ℝ) :=
      mul_log_pow_le_of_exp_le (by norm_num) (by norm_num) hexp_le
    push_cast at hlog4
    have hr4 : (r : ℝ) ^ 4 ≤ (Real.log n) ^ 4 := pow_le_pow_left₀ hr_pos.le hr_log 4
    linarith
  have hq_le_half : q ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [neg_div, neg_le_neg_iff, one_le_div (by positivity)]
    nlinarith [pow_nonneg hr_pos.le 4]
  have hgeom : ∑ s ∈ Finset.Icc 1 (n / 2), q ^ s ≤ 2 * q := by
    have hIcc : Finset.Icc 1 (n / 2) =
        (Finset.range (n / 2)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨s - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, pow_succ', ← Finset.mul_sum]
    have hg := sum_geom_half_le (M := n / 2) (Real.rpow_nonneg zero_le_two _) hq_le_half
    have hq_nn : 0 ≤ q := Real.rpow_nonneg zero_le_two _
    linarith [mul_le_mul_of_nonneg_left hg hq_nn]
  have h2q_le : 2 * q ≤ (2 : ℝ) ^ (-(n : ℝ) / (4 * (r : ℝ) ^ 4)) := by
    rw [show 2 * q = (2 : ℝ) ^ (1 + -(n : ℝ) / (3 * (r : ℝ) ^ 4)) by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hdiff : (n : ℝ) / (3 * (r : ℝ) ^ 4) - (n : ℝ) / (4 * (r : ℝ) ^ 4) =
        (n : ℝ) / (12 * (r : ℝ) ^ 4) := by field_simp [hr_pos.ne']; ring
    have hge1 : 1 ≤ (n : ℝ) / (12 * (r : ℝ) ^ 4) := (one_le_div (by positivity)).mpr h12r4_le_n
    rw [neg_div, neg_div]
    linarith
  calc
    ∑ π' ∈ (balancedPartitions n r).erase π,
        (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card)
      = ∑ s ∈ Finset.Icc 1 (n / 2),
          ∑ π' ∈ ((balancedPartitions n r).erase π).filter (fun π' ↦ sFun π' = s),
            (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ)) *
          ∑ s ∈ Finset.Icc 1 (n / 2), q ^ s := by
        simpa [← Finset.mul_sum] using Finset.sum_le_sum hfib_le
    _ ≤ (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ)) * (2 * q) :=
        mul_le_mul_of_nonneg_left hgeom (Real.rpow_nonneg zero_le_two _)
    _ ≤ (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) / (4 * (r : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left h2q_le (Real.rpow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
          (n : ℝ) / (4 * (r : ℝ) ^ 4)) := by rw [← Real.rpow_add zero_lt_two]; ring_nf

private lemma card_biUnion_ge_bonferroni {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (A : α → Finset β) :
    (∑ i ∈ S, ((A i).card : ℝ)) -
      (1 / 2 : ℝ) * (∑ i ∈ S, ∑ j ∈ S.erase i, ((A i ∩ A j).card : ℝ)) ≤
      ((S.biUnion A).card : ℝ) := by
  let U := S.biUnion A
  let c : β → ℕ := fun x ↦ (S.filter fun i ↦ x ∈ A i).card
  have hsum1 : ∑ i ∈ S, (A i).card = ∑ x ∈ U, c x := by
    have hA : ∀ i ∈ S, (A i).card = ∑ x ∈ U, if x ∈ A i then 1 else 0 := fun i hi ↦ by
      rw [← Finset.card_filter]; congr 1; ext x; simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨Finset.mem_biUnion.mpr ⟨i, hi, hx⟩, hx⟩, fun hx ↦ hx.2⟩
    rw [Finset.sum_congr rfl hA, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.card_filter]
  have hsum2 : ∑ i ∈ S, ∑ j ∈ S.erase i, (A i ∩ A j).card = ∑ x ∈ U, c x * (c x - 1) := by
    have hA : ∀ i ∈ S, ∀ j ∈ S.erase i,
        (A i ∩ A j).card = ∑ x ∈ U, if x ∈ A i ∧ x ∈ A j then 1 else 0 := fun i hi _ _ ↦ by
      rw [← Finset.card_filter]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun hx ↦ ⟨Finset.mem_biUnion.mpr ⟨i, hi, hx.1⟩, hx⟩, fun hx ↦ hx.2⟩
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hA i hi j hj]
    simp_rw [Finset.sum_comm (s := S.erase _)]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let Sx := S.filter fun i ↦ x ∈ A i
    have h1 : ∀ i ∈ S, (∑ j ∈ S.erase i, if x ∈ A i ∧ x ∈ A j then 1 else 0) =
        if i ∈ Sx then (Sx.erase i).card else 0 := fun i hi ↦ by
      by_cases hx : x ∈ A i
      · have hiSx : i ∈ Sx := Finset.mem_filter.mpr ⟨hi, hx⟩
        simp only [hiSx, ↓reduceIte, hx, true_and, ← Finset.card_filter]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_erase, Sx]; tauto
      · have hiSx : i ∉ Sx := fun h ↦ hx (Finset.mem_filter.mp h).2
        simp only [hiSx, ↓reduceIte, hx, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hfilter_eq : S.filter (· ∈ Sx) = Sx := by
      ext i; simp only [Finset.mem_filter, Sx]; tauto
    rw [hfilter_eq]
    have h2 : ∀ i ∈ Sx, (Sx.erase i).card = c x - 1 := fun i hi ↦ Finset.card_erase_of_mem hi
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have hsum2_r : (∑ i ∈ S, ∑ j ∈ S.erase i, ((A i ∩ A j).card : ℝ)) =
      ∑ x ∈ U, (c x : ℝ) * ((c x : ℝ) - 1) := by
    rw [show (∑ i ∈ S, ∑ j ∈ S.erase i, ((A i ∩ A j).card : ℝ)) =
        ∑ x ∈ U, ((c x * (c x - 1) : ℕ) : ℝ) by exact_mod_cast hsum2]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have hcx : 1 ≤ c x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
    rw [Nat.cast_mul, Nat.cast_sub hcx, Nat.cast_one]
  rw [show (∑ i ∈ S, ((A i).card : ℝ)) = ∑ x ∈ U, (c x : ℝ) by exact_mod_cast hsum1,
    hsum2_r, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    ∑ x ∈ U, ((c x : ℝ) - (1 / 2 : ℝ) * ((c x : ℝ) * ((c x : ℝ) - 1)))
      ≤ ∑ _x ∈ U, (1 : ℝ) := Finset.sum_le_sum fun x hx ↦ by
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        have hcx : 1 ≤ c x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
        rcases (show c x = 1 ∨ 2 ≤ c x by omega) with h1 | h2
        · rw [h1]; norm_num
        · have hcx_r : (2 : ℝ) ≤ (c x : ℝ) := by exact_mod_cast h2
          nlinarith
    _ = (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Lemma 6.6:** For sufficiently large `n` and all `r` with
`2 ≤ r ≤ log n`,
`∑ π ∈ rPartitions n r, 2 ^ e(K_π) ≤ (1 + 2 ^ (-n / (5 * r ^ 4))) * |Col_r(n)|`. -/
theorem lemma_number_r_col :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ Real.log n →
      ∑ π ∈ rPartitions n r, (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card ≤
        (1 + (2 : ℝ) ^ (-(n : ℝ) / (5 * (r : ℝ) ^ 4))) * ((colorableGraphs n r).card : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := sum_inter_balanced_le
  refine ⟨max n₁ (Nat.ceil (Real.exp ((10 : ℝ) ^ 10)) + 1), fun n hn r hr2 hr_log ↦ ?_⟩
  classical
  have hn_n₁ : n ≥ n₁ := le_trans (le_max_left _ _) hn
  obtain ⟨hexp_le, hn3, hlog_ge⟩ := exp_ten_pow_ten_le_of_ge (le_trans (le_max_right _ _) hn)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hcol_ge_turan :
      (2 : ℝ) ^ ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) ≤
        ((colorableGraphs n r).card : ℝ) := by
    have hsub : (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
        G ≤ SimpleGraph.turanGraph n r) ⊆ colorableGraphs n r := fun G hG ↦ by
      rw [mem_colorableGraphs_iff]
      have : NeZero r := ⟨by omega⟩
      obtain ⟨c⟩ := SimpleGraph.Colorable.turanGraph n r
      exact ⟨c.comp (SimpleGraph.Hom.ofLE (Finset.mem_filter.mp hG).2)⟩
    have hnat : 2 ^ (SimpleGraph.turanGraph n r).edgeFinset.card ≤ (colorableGraphs n r).card := by
      rw [← card_filter_le_graph (SimpleGraph.turanGraph n r)]
      exact Finset.card_le_card hsub
    simpa [← Real.rpow_natCast] using (Nat.cast_le (α := ℝ).mpr hnat)
  have hunbal_sum :
      ∑ π ∈ unbalancedPartitions n r, (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card ≤
        (2 : ℝ) ^ (-(n : ℝ)) * ((colorableGraphs n r).card : ℝ) := by
    have hr_2n := unbalancedPartitions_card_le hn3 (by omega : 1 ≤ r) hr_log
    have hterm : ∀ π ∈ unbalancedPartitions n r,
        (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card ≤
          (2 : ℝ) ^ (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) -
            (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ)) := fun π hπ ↦ by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (fact_unbalanced_partition hr2 hπ)
    have hexp_bound : 2 * (n : ℝ) * Real.log n +
          (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) -
            (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ)) ≤
          ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) - (n : ℝ) := by
      have hpow3 : ((64 : ℕ) : ℝ) * (Real.log n) ^ 3 ≤ (n : ℝ) :=
        mul_log_pow_le_of_exp_le (by norm_num) (by norm_num) hexp_le
      push_cast at hpow3
      have hr_sq : (r : ℝ) ^ 2 ≤ (Real.log n) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_log 2
      have hlog1 : 1 ≤ Real.log n := le_trans (by norm_num) hlog_ge
      have h2n_le : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * Real.log n :=
        le_mul_of_one_le_right (by positivity) hlog1
      have hle_t : 2 * (n : ℝ) + 2 * (n : ℝ) * Real.log n ≤
          (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        calc (2 * (n : ℝ) + 2 * (n : ℝ) * Real.log n) * (16 * (r : ℝ) ^ 2)
            ≤ (2 * (n : ℝ) * Real.log n + 2 * (n : ℝ) * Real.log n) *
                (16 * (Real.log n) ^ 2) :=
              mul_le_mul (add_le_add h2n_le le_rfl)
                (mul_le_mul_of_nonneg_left hr_sq (by norm_num)) (by positivity) (by positivity)
          _ = (n : ℝ) * (64 * (Real.log n) ^ 3) := by ring
          _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hpow3 (Nat.cast_nonneg n)
          _ = (n : ℝ) ^ 2 := by ring
      linarith
    calc
      ∑ π ∈ unbalancedPartitions n r, (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card
        ≤ ((unbalancedPartitions n r).card : ℝ) *
            (2 : ℝ) ^ (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) -
              (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.log n) * _ :=
          mul_le_mul_of_nonneg_right hr_2n (Real.rpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ (2 * (n : ℝ) * Real.log n +
            (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) -
              (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) + (n : ℝ))) := (Real.rpow_add zero_lt_two _ _).symm
      _ ≤ (2 : ℝ) ^ (((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) - (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_bound
      _ = (2 : ℝ) ^ (-(n : ℝ)) *
            (2 : ℝ) ^ ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(n : ℝ)) * ((colorableGraphs n r).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcol_ge_turan (Real.rpow_nonneg zero_le_two _)
  let A : Finset (Finset (Fin n)) → Finset (SimpleGraph (Fin n)) := fun π ↦
    Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G ≤ completePartiteGraph π
  have hA_card : ∀ π, ((A π).card : ℝ) = (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card :=
    fun π ↦ by exact_mod_cast card_graphs_le_completePartiteGraph π
  have hAA_card : ∀ π π', ((A π ∩ A π').card : ℝ) =
      (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card) :=
    fun π π' ↦ by
      have hinter : A π ∩ A π' = Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
          G ≤ completePartiteGraph π ⊓ completePartiteGraph π' := by
        ext G
        simp only [A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, le_inf_iff]
      rw [hinter, card_filter_le_graph (completePartiteGraph π ⊓ completePartiteGraph π')]
      push_cast; rfl
  have hbi_sub : (balancedPartitions n r).biUnion A ⊆ colorableGraphs n r := fun G hG ↦ by
    obtain ⟨π, hπ, hGA⟩ := Finset.mem_biUnion.mp hG
    rw [mem_colorableGraphs_iff]
    obtain ⟨c⟩ := colorable_completePartiteGraph ((mem_balancedPartitions_iff n r π).mp hπ).1
    exact ⟨c.comp (SimpleGraph.Hom.ofLE (Finset.mem_filter.mp hGA).2)⟩
  have hcol_ge_bonf :
      (∑ π ∈ balancedPartitions n r, (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card) -
        (1 / 2 : ℝ) * (∑ π ∈ balancedPartitions n r,
          ∑ π' ∈ (balancedPartitions n r).erase π,
            (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card)) ≤
        ((colorableGraphs n r).card : ℝ) := by
    have hbonf := card_biUnion_ge_bonferroni (balancedPartitions n r) A
    simp_rw [← hA_card, ← hAA_card]
    exact hbonf.trans (by exact_mod_cast Finset.card_le_card hbi_sub)
  have hinter_sum :
      ∑ π ∈ balancedPartitions n r,
        ∑ π' ∈ (balancedPartitions n r).erase π,
          (2 : ℝ) ^ ((completePartiteGraph π ⊓ completePartiteGraph π').edgeFinset.card) ≤
      (2 : ℝ) ^ (-(n : ℝ) / (4 * (r : ℝ) ^ 4)) *
        ∑ π ∈ balancedPartitions n r, (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card := by
    calc ∑ π ∈ balancedPartitions n r, _
        ≤ ∑ π ∈ balancedPartitions n r,
            (2 : ℝ) ^ (((completePartiteGraph π).edgeFinset.card : ℝ) -
              (n : ℝ) / (4 * (r : ℝ) ^ 4)) := Finset.sum_le_sum (hn₁ n hn_n₁ r hr2 hr_log)
      _ = (2 : ℝ) ^ (-(n : ℝ) / (4 * (r : ℝ) ^ 4)) *
            ∑ π ∈ balancedPartitions n r, (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [← Real.rpow_natCast (2 : ℝ) (completePartiteGraph π).edgeFinset.card,
            ← Real.rpow_add zero_lt_two]
          congr 1; ring
  let δ : ℝ := (2 : ℝ) ^ (-(n : ℝ) / (4 * (r : ℝ) ^ 4))
  have h40r4 : 40 * (r : ℝ) ^ 4 ≤ (n : ℝ) := by
    have hlog4 : ((40 : ℕ) : ℝ) * (Real.log n) ^ 4 ≤ (n : ℝ) :=
      mul_log_pow_le_of_exp_le (by norm_num) (by norm_num) hexp_le
    push_cast at hlog4
    have hr4 : (r : ℝ) ^ 4 ≤ (Real.log n) ^ 4 := pow_le_pow_left₀ hr_pos.le hr_log 4
    linarith
  have hδ_le_half : δ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [neg_div, neg_le_neg_iff, one_le_div (by positivity)]
    nlinarith [pow_nonneg hr_pos.le 4]
  have hδ_nn : 0 ≤ δ := Real.rpow_nonneg zero_le_two _
  let Sb : ℝ := ∑ π ∈ balancedPartitions n r, (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card
  have hSb_le_col : (1 - δ / 2) * Sb ≤ ((colorableGraphs n r).card : ℝ) := by
    have h1 : Sb - (1 / 2 : ℝ) * (δ * Sb) ≤ ((colorableGraphs n r).card : ℝ) := by linarith
    linarith
  have hinv_le : 1 / (1 - δ / 2) ≤ 1 + δ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hSb_bound : Sb ≤ (1 + δ) * ((colorableGraphs n r).card : ℝ) := by
    have h1 : Sb ≤ ((colorableGraphs n r).card : ℝ) / (1 - δ / 2) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    calc Sb ≤ ((colorableGraphs n r).card : ℝ) * (1 / (1 - δ / 2)) := by rwa [mul_one_div]
      _ ≤ ((colorableGraphs n r).card : ℝ) * (1 + δ) :=
        mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg _)
      _ = (1 + δ) * ((colorableGraphs n r).card : ℝ) := mul_comm _ _
  have h2neg_n : (2 : ℝ) ^ (-(n : ℝ)) ≤ δ := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hr4_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ hr1
    have h4 : (1 : ℝ) ≤ 4 * (r : ℝ) ^ 4 := by linarith
    exact le_mul_of_one_le_right (Nat.cast_nonneg n) h4
  have hδ_bound : δ + (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ) / (5 * (r : ℝ) ^ 4)) := by
    have h2δ : 2 * δ = (2 : ℝ) ^ (1 + -(n : ℝ) / (4 * (r : ℝ) ^ 4)) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    have hexp_5 : 1 + -(n : ℝ) / (4 * (r : ℝ) ^ 4) ≤ -(n : ℝ) / (5 * (r : ℝ) ^ 4) := by
      have hdiff : (n : ℝ) / (4 * (r : ℝ) ^ 4) - (n : ℝ) / (5 * (r : ℝ) ^ 4) =
          (n : ℝ) / (20 * (r : ℝ) ^ 4) := by field_simp [hr_pos.ne']; ring
      have hge1 : 1 ≤ (n : ℝ) / (20 * (r : ℝ) ^ 4) :=
        (one_le_div (by positivity)).mpr (by linarith)
      rw [neg_div, neg_div]
      linarith
    have h2δ_le := h2δ ▸ Real.rpow_le_rpow_of_exponent_le one_le_two hexp_5
    linarith
  have hsplit_sum :
      ∑ π ∈ rPartitions n r, (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card =
        Sb + ∑ π ∈ unbalancedPartitions n r,
          (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card := by
    rw [← balancedPartitions_union_unbalancedPartitions n r,
      Finset.sum_union (disjoint_balancedPartitions_unbalancedPartitions n r)]
  calc
    ∑ π ∈ rPartitions n r, (2 : ℝ) ^ (completePartiteGraph π).edgeFinset.card
      ≤ (1 + δ) * ((colorableGraphs n r).card : ℝ) +
          (2 : ℝ) ^ (-(n : ℝ)) * ((colorableGraphs n r).card : ℝ) :=
        hsplit_sum ▸ add_le_add hSb_bound hunbal_sum
    _ = (1 + (δ + (2 : ℝ) ^ (-(n : ℝ)))) * ((colorableGraphs n r).card : ℝ) := by ring
    _ ≤ (1 + (2 : ℝ) ^ (-(n : ℝ) / (5 * (r : ℝ) ^ 4))) * ((colorableGraphs n r).card : ℝ) := by
        gcongr

end ColorableCount

end Papers.arxiv_1910_09208
