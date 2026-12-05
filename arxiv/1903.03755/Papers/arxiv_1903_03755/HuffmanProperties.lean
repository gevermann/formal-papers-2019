module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivkumar K. Manickam, "Probability Mass
   Functions for which Sources have the Maximum Minimum Expected Length", arXiv:1903.03755 (v1),
   https://arxiv.org/abs/1903.03755v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_03755.HuffmanOptimalProps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Huffman Trees via Sibling Properties (Theorem 1)

This module establishes the inverse expansion lemma and Theorem 1 (
of `arXiv:1903.03755v1`) characterizing $D$-ary Huffman trees for positive sorted probability mass
functions $P \in \mathcal{P}_n$:
1. `IsHuffmanTree.expandLowestSiblings`: expanding the lowest-probability sibling set of a
   contracted Huffman tree back into $T$ yields a Huffman tree for $P$.
2. `isHuffmanTree_of_properties`: sufficiency of `(P1)`, `(P2)`, and `(P3)`.
3. `isHuffmanTree_iff_properties`: Theorem 1, showing
   `IsHuffmanTree T P ↔`
   `HasLevelProperty T P ∧ HasMaxLevelSiblingProperty T P ∧ HasSiblingProperty T P`.

## Main declarations

- `Papers.arxiv_1903_03755.IsHuffmanTree.expandLowestSiblings`: inverse of Huffman contraction.
- `Papers.arxiv_1903_03755.isHuffmanTree_of_properties`: sufficiency of `(P1)`–`(P3)`.
- `Papers.arxiv_1903_03755.isHuffmanTree_iff_properties`: Theorem 1.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Theorem 1: `isHuffmanTree_iff_properties`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Expansion of a contracted Huffman tree -/

/-- Expanding a lowest-probability leaf-sibling set `S` of size `huffmanFirstMergeSize D n` from a
Huffman tree `T'` for `contractProbDist` produces a Huffman tree `T` for `P`. -/
lemma IsHuffmanTree.expandLowestSiblings {D n : ℕ} (hD : 2 ≤ D) (hDn : D < n)
    (P : SortedProbDist n) (T : CodeTree D n) {u : List (Fin D)}
    (hint : T.isInternal u) (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c)
    (hcard_u : (T.children u).card = huffmanFirstMergeSize D n)
    (hS_le : ∀ i ∈ T.childLeafIndices u, ∀ j ∉ T.childLeafIndices u, P i ≤ P j)
    (hh' : IsHuffmanTree
      (T.contractSiblings P u hint hall_leaf (by have := huffmanFirstMergeSize_le hD n; omega))
      (contractProbDist P (T.childLeafIndices u) (T.card_childLeafIndices hall_leaf)
        (by have := huffmanFirstMergeSize_le hD n; omega))) :
    IsHuffmanTree T P := by
  classical
  let k := (T.children u).card
  have hk_eq : k = huffmanFirstMergeSize D n := hcard_u
  have hm_ge2 : 2 ≤ k := by rw [hk_eq]; exact two_le_huffmanFirstMergeSize D n
  have hm_leD : k ≤ D := by rw [hk_eq]; exact huffmanFirstMergeSize_le hD n
  have hkn : k < n := by omega
  let S : Finset (Fin n) := T.childLeafIndices u
  have hS_card : S.card = (T.children u).card := T.card_childLeafIndices hall_leaf
  let R : Finset (Fin n) := Finset.univ \ T.childLeafIndices u
  have hR_card : R.card = n - (T.children u).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      T.card_childLeafIndices hall_leaf]
  let embR : Fin (n - (T.children u).card) ↪o Fin n :=
    (Finset.univ \ T.childLeafIndices u).orderEmbOfFin hR_card
  let σ : Fin (n - (T.children u).card + 1) ≃ Fin (n - (T.children u).card + 1) :=
    Tuple.sortDesc (fun j' : Fin (n - (T.children u).card + 1) ↦
      if hj : j'.1 < n - (T.children u).card then P (embR ⟨j'.1, hj⟩)
      else ∑ i ∈ T.childLeafIndices u, P i)
  let P' : SortedProbDist (n - (T.children u).card + 1) :=
    contractProbDist P (T.childLeafIndices u) (T.card_childLeafIndices hall_leaf) hkn
  let T' : CodeTree D (n - (T.children u).card + 1) :=
    T.contractSiblings P u hint hall_leaf hkn
  obtain ⟨τ', hF', hreal'⟩ := hh'
  let j_u : Fin (n - (T.children u).card + 1) := σ.symm (Fin.last (n - (T.children u).card))
  let rOfLeaf : Fin (n - (T.children u).card + 1) → Fin n := fun j ↦
    if hj : (σ j).1 < n - (T.children u).card then embR ⟨(σ j).1, hj⟩ else ⟨n - 1, by omega⟩
  have hj_u_leaf : T'.leaf j_u = u := by
    have h1 := T.contractSiblings_leaf P hint hall_leaf hkn j_u
    change T'.leaf j_u = _ at h1
    rw [h1]
    dsimp only [j_u, σ, embR]
    simp
  have hj_u_prob : P' j_u = ∑ i ∈ S, P i := by
    rw [contractProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
    dsimp only [Function.comp_apply, j_u, σ, embR]
    simp [S]
  have hrOfLeaf_leaf : ∀ j ≠ j_u, T'.leaf j = T.leaf (rOfLeaf j) := by
    intro j hj_ne
    have hσ_ne : (σ j).1 < n - (T.children u).card := by
      have hne1 : σ j ≠ Fin.last (n - (T.children u).card) := fun h ↦
        hj_ne (σ.injective (h.trans (σ.apply_symm_apply _).symm))
      have hlt1 : (σ j).1 ≠ n - (T.children u).card := fun h ↦ hne1 (Fin.ext h)
      have hle1 := (σ j).2
      omega
    have h1 := T.contractSiblings_leaf P hint hall_leaf hkn j
    change T'.leaf j = _ at h1
    rw [h1]
    dsimp only [rOfLeaf, σ, embR]
    dsimp only [σ] at hσ_ne
    split_ifs <;> simp_all
  have hrOfLeaf_prob : ∀ j ≠ j_u, P (rOfLeaf j) = P' j := by
    intro j hj_ne
    have hσ_ne : (σ j).1 < n - (T.children u).card := by
      have hne1 : σ j ≠ Fin.last (n - (T.children u).card) := fun h ↦
        hj_ne (σ.injective (h.trans (σ.apply_symm_apply _).symm))
      have hlt1 : (σ j).1 ≠ n - (T.children u).card := fun h ↦ hne1 (Fin.ext h)
      have hle1 := (σ j).2
      omega
    rw [contractProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
    dsimp only [Function.comp_apply, rOfLeaf, σ, embR]
    dsimp only [σ] at hσ_ne
    split_ifs <;> simp_all
  let chosen₀ : List (WTree n) := S.toList.map (fun i ↦ WTree.leaf i (P i))
  let rest₀ : List (WTree n) := R.toList.map (fun i ↦ WTree.leaf i (P i))
  let τ₀ : WTree n := WTree.node (chosen₀.map WTree.weight).sum chosen₀
  have hlen_ch₀ : chosen₀.length = huffmanFirstMergeSize D n := by simp [chosen₀, hS_card, hcard_u]
  have hτ₀_weight : τ₀.weight = P' j_u := by
    rw [hj_u_prob]
    dsimp [τ₀, chosen₀]
    rw [List.map_map]
    have hcomp : (WTree.weight ∘ fun i : Fin n ↦ WTree.leaf i (P i)) = P := rfl
    rw [hcomp]
    change (S.toList.map P).sum = ∑ i ∈ S, P i
    exact Finset.sum_map_toList S P
  have hperm_all : (List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)).Perm (chosen₀ ++ rest₀) := by
    refine List.perm_ext_iff_of_nodup ?_ ?_ |>.mpr fun t ↦ ?_
    · exact (List.nodup_ofFn (f := fun i : Fin n ↦ WTree.leaf i (P i))).mpr
        fun a b h ↦ by injection h
    · rw [List.nodup_append]
      refine ⟨(S.nodup_toList).map fun a b h ↦ by injection h,
        (R.nodup_toList).map fun a b h ↦ by injection h, ?_⟩
      intro t₁ ht₁ t₂ ht₂ heq
      subst heq
      rw [List.mem_map] at ht₁ ht₂
      obtain ⟨i₁, hi₁, h1⟩ := ht₁
      obtain ⟨i₂, hi₂, h2⟩ := ht₂
      have hi_eq : i₁ = i₂ := by
        have h12 := h1.trans h2.symm
        injection h12
      subst hi_eq
      rw [Finset.mem_toList] at hi₁ hi₂
      exact (Finset.mem_sdiff.mp hi₂).2 hi₁
    · simp only [chosen₀, rest₀, List.mem_ofFn, List.mem_append, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i ∈ S
        · exact Or.inl ⟨i, hi, rfl⟩
        · exact Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
  have hle_ch₀ : ∀ t₁ ∈ chosen₀, ∀ t₂ ∈ rest₀, t₁.weight ≤ t₂.weight := by
    intro t₁ ht₁ t₂ ht₂
    rw [List.mem_map] at ht₁ ht₂
    obtain ⟨i₁, hi₁, rfl⟩ := ht₁
    obtain ⟨i₂, hi₂, rfl⟩ := ht₂
    rw [Finset.mem_toList] at hi₁ hi₂
    exact hS_le i₁ hi₁ i₂ (Finset.mem_sdiff.mp hi₂).2
  have hτ₀_real : τ₀.Realizes T u := by
    let f_bij : Fin chosen₀.length → T.children u := fun idx ↦
      let idx_s : Fin S.toList.length := idx.cast (List.length_map _)
      ⟨T.leaf (S.toList.get idx_s),
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem S.toList idx_s))).2⟩
    have hf_inj : Function.Injective f_bij := by
      intro idx₁ idx₂ h
      have hval := T.leaf.injective (congrArg Subtype.val h)
      have hget := (S.nodup_toList.get_inj_iff).mp hval
      exact Fin.ext (congrArg Fin.val (Fin.cast_inj _ |>.mp hget))
    have hf_surj : Function.Surjective f_bij := by
      rintro ⟨c, hc⟩
      obtain ⟨i, hi⟩ := (T.isLeaf_iff_mem_range).mp (hall_leaf c hc)
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hc⟩
      obtain ⟨idx_s, hidx_s⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hiS)
      refine ⟨idx_s.cast (List.length_map _).symm, Subtype.ext ?_⟩
      change T.leaf (S.toList.get idx_s) = c
      rw [hidx_s, hi]
    refine WTree.Realizes.node _ _ u hint.1 hint (Equiv.ofBijective f_bij ⟨hf_inj, hf_surj⟩) ?_
    intro idx
    let idx_s : Fin S.toList.length := idx.cast (List.length_map _)
    have hget_ch : chosen₀.get idx =
        WTree.leaf (S.toList.get idx_s) (P (S.toList.get idx_s)) := by
      simp [chosen₀, idx_s]
    rw [hget_ch]
    exact WTree.Realizes.leaf _ _
  let g : WTree (n - (T.children u).card + 1) → WTree n := expandWTree P rOfLeaf j_u τ₀
  have hreal_full : (g τ').Realizes T [] :=
    expandWTree_realizes hrOfLeaf_leaf hj_u_leaf
      (T.isInternal_contractSiblings P hint hall_leaf hkn)
      (fun v hv ↦ T.children_contractSiblings_of_ne P hint hall_leaf hkn hv)
      hτ₀_real (isHuffmanForest_validWeights hF' τ' (List.mem_singleton.mpr rfl)) hreal'
  have hm'_eq_D : huffmanFirstMergeSize D (n - (T.children u).card + 1) = D := by
    refine (eq_huffmanFirstMergeSize hD (by omega) hD le_rfl ?_).symm
    obtain ⟨q, hq⟩ := dvd_sub_huffmanFirstMergeSize (D := D) (by omega : 2 ≤ n)
    have hq' : n - (T.children u).card = (D - 1) * q := by rw [hcard_u]; exact hq
    have h1_le_q : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this; simp at hq'; omega
    refine ⟨q - 1, ?_⟩
    have hnat : n - (T.children u).card + 1 - D = (D - 1) * (q - 1) := by
      calc
        n - (T.children u).card + 1 - D = (n - (T.children u).card) - (D - 1) := by omega
        _ = (D - 1) * q - (D - 1) * 1 := by rw [hq', mul_one]
        _ = (D - 1) * (q - 1) := (Nat.mul_sub_left_distrib (D - 1) q 1).symm
    have hD_le : D ≤ n - (T.children u).card + 1 := by
      have : (D - 1) * 1 ≤ (D - 1) * q := Nat.mul_le_mul_left (D - 1) h1_le_q
      omega
    zify [hD_le, show 1 ≤ D by omega, h1_le_q] at hnat
    exact hnat
  have hlift_merge : ∀ {r : ℕ} {L₁ L₂ : List (WTree (n - (T.children u).card + 1))},
      (∀ t ∈ L₁, t.ValidWeights P') → IsHuffmanMerge r L₁ L₂ →
      IsHuffmanMerge r (L₁.map g) (L₂.map g) := by
    intro r L₁ L₂ hva hm_step
    obtain ⟨ch, rs, hp1, hl1, hle1, hp2⟩ := hm_step
    refine ⟨ch.map g, rs.map g, ?_, by simp [hl1], ?_, ?_⟩
    · have h1 := hp1.map g
      rw [List.map_append] at h1
      exact h1
    · intro t₁ ht₁ t₂ ht₂
      rw [List.mem_map] at ht₁ ht₂
      obtain ⟨s₁, hs₁, rfl⟩ := ht₁
      obtain ⟨s₂, hs₂, rfl⟩ := ht₂
      have hs₁_va := hva s₁ (hp1.mem_iff.mpr (List.mem_append_left rs hs₁))
      have hs₂_va := hva s₂ (hp1.mem_iff.mpr (List.mem_append_right ch hs₂))
      rw [expandWTree_weight hrOfLeaf_prob hτ₀_weight hs₁_va,
        expandWTree_weight hrOfLeaf_prob hτ₀_weight hs₂_va]
      exact hle1 s₁ hs₁ s₂ hs₂
    · have h2 := hp2.map g
      simp only [List.map_cons] at h2
      have hg_node : g (WTree.node (ch.map WTree.weight).sum ch) =
          WTree.node ((ch.map g).map WTree.weight).sum (ch.map g) :=
        expandWTree_node P rOfLeaf j_u τ₀ _ ch
      rw [hg_node] at h2
      exact h2
  have hrOfLeaf_eq_emb : ∀ {j : Fin (n - (T.children u).card + 1)}
      (h : (σ j).1 < n - (T.children u).card), rOfLeaf j = embR ⟨(σ j).1, h⟩ := by
    intro j h
    dsimp only [rOfLeaf]
    split_ifs
    rfl
  have hinit_map_perm :
      ((List.ofFn fun j : Fin (n - (T.children u).card + 1) ↦ WTree.leaf j (P' j)).map g).Perm
        (τ₀ :: rest₀) := by
    refine List.perm_ext_iff_of_nodup ?_ ?_ |>.mpr fun t ↦ ?_
    · refine (List.nodup_map_iff_inj_on
        ((List.nodup_ofFn
          (f := fun j : Fin (n - (T.children u).card + 1) ↦ WTree.leaf j (P' j))).mpr
          fun a b h ↦ by injection h)).mpr ?_
      intro t₁ ht₁ t₂ ht₂ heq
      rw [List.mem_ofFn] at ht₁ ht₂
      obtain ⟨j₁, rfl⟩ := ht₁
      obtain ⟨j₂, rfl⟩ := ht₂
      have hg1 : g (WTree.leaf j₁ (P' j₁)) =
          if j₁ = j_u then τ₀ else WTree.leaf (rOfLeaf j₁) (P (rOfLeaf j₁)) :=
        expandWTree_leaf P rOfLeaf j_u τ₀ j₁ (P' j₁)
      have hg2 : g (WTree.leaf j₂ (P' j₂)) =
          if j₂ = j_u then τ₀ else WTree.leaf (rOfLeaf j₂) (P (rOfLeaf j₂)) :=
        expandWTree_leaf P rOfLeaf j_u τ₀ j₂ (P' j₂)
      by_cases hj1 : j₁ = j_u <;> by_cases hj2 : j₂ = j_u
      · exact congrArg (fun j ↦ WTree.leaf j (P' j)) (hj1.trans hj2.symm)
      · rw [hg1, hg2] at heq
        simp only [hj1, hj2, ↓reduceIte] at heq
        change WTree.node _ _ = _ at heq; cases heq
      · rw [hg1, hg2] at heq
        simp only [hj1, hj2, ↓reduceIte] at heq
        change _ = WTree.node _ _ at heq; cases heq
      · rw [hg1, hg2, ite_eq_right (fun h ↦ absurd h hj1),
          ite_eq_right (fun h ↦ absurd h hj2)] at heq
        have hr_eq : rOfLeaf j₁ = rOfLeaf j₂ := (WTree.leaf.inj heq).1
        have hσ1 : (σ j₁).1 < n - (T.children u).card := by
          have hne1 : σ j₁ ≠ Fin.last (n - (T.children u).card) := fun h ↦
            hj1 (σ.injective (h.trans (σ.apply_symm_apply _).symm))
          have hlt1 : (σ j₁).1 ≠ n - (T.children u).card := fun h ↦ hne1 (Fin.ext h)
          have hle1 := (σ j₁).2; omega
        have hσ2 : (σ j₂).1 < n - (T.children u).card := by
          have hne2 : σ j₂ ≠ Fin.last (n - (T.children u).card) := fun h ↦
            hj2 (σ.injective (h.trans (σ.apply_symm_apply _).symm))
          have hlt2 : (σ j₂).1 ≠ n - (T.children u).card := fun h ↦ hne2 (Fin.ext h)
          have hle2 := (σ j₂).2; omega
        rw [hrOfLeaf_eq_emb hσ1, hrOfLeaf_eq_emb hσ2] at hr_eq
        have hidx_eq := embR.injective hr_eq
        have hσ_eq : σ j₁ = σ j₂ :=
          Fin.ext (congrArg (Fin.val : Fin (n - (T.children u).card) → ℕ) hidx_eq)
        exact congrArg (fun j ↦ WTree.leaf j (P' j)) (σ.injective hσ_eq)
    · refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_,
        (R.nodup_toList).map fun a b h ↦ by injection h⟩
      rw [List.mem_map] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      dsimp only [τ₀] at hi
      cases hi
    · simp only [rest₀, List.mem_map, List.mem_ofFn, List.mem_cons]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        have hg_j : g (WTree.leaf j (P' j)) =
            if j = j_u then τ₀ else WTree.leaf (rOfLeaf j) (P (rOfLeaf j)) :=
          expandWTree_leaf P rOfLeaf j_u τ₀ j (P' j)
        rw [hg_j]
        split_ifs with hj
        · exact Or.inl rfl
        · refine Or.inr ⟨rOfLeaf j, Finset.mem_toList.mpr ?_, rfl⟩
          have hσj : (σ j).1 < n - (T.children u).card := by
            have hne1 : σ j ≠ Fin.last (n - (T.children u).card) := fun h ↦
              hj (σ.injective (h.trans (σ.apply_symm_apply _).symm))
            have hlt1 : (σ j).1 ≠ n - (T.children u).card := fun h ↦ hne1 (Fin.ext h)
            have hle1 := (σ j).2; omega
          rw [hrOfLeaf_eq_emb hσj]
          exact R.orderEmbOfFin_mem hR_card _
      · rintro (rfl | ⟨i, hiR, rfl⟩)
        · refine ⟨WTree.leaf j_u (P' j_u), ⟨j_u, rfl⟩, ?_⟩
          have hg_ju : g (WTree.leaf j_u (P' j_u)) =
              if j_u = j_u then τ₀ else WTree.leaf (rOfLeaf j_u) (P (rOfLeaf j_u)) :=
            expandWTree_leaf P rOfLeaf j_u τ₀ j_u (P' j_u)
          simp [hg_ju]
        · have hiR' : i ∈ R := Finset.mem_toList.mp hiR
          have hmem_range : i ∈ Set.range embR := by
            rw [Finset.range_orderEmbOfFin]; exact hiR'
          obtain ⟨idx, rfl⟩ := hmem_range
          let j : Fin (n - (T.children u).card + 1) := σ.symm idx.castSucc
          have hj_ne : j ≠ j_u := fun h ↦ by
            have := congrArg σ h
            simp only [j, j_u, Equiv.apply_symm_apply] at this
            have hval := congrArg Fin.val this
            simp only [Fin.val_castSucc, Fin.val_last] at hval
            omega
          refine ⟨WTree.leaf j (P' j), ⟨j, rfl⟩, ?_⟩
          have hg_j : g (WTree.leaf j (P' j)) =
              if j = j_u then τ₀ else WTree.leaf (rOfLeaf j) (P (rOfLeaf j)) :=
            expandWTree_leaf P rOfLeaf j_u τ₀ j (P' j)
          rw [hg_j, ite_eq_right (fun h ↦ absurd h hj_ne)]
          have hσj_lt : (σ j).1 < n - (T.children u).card := by
            simp [j]
          have hr_j : rOfLeaf j = embR idx := by
            rw [hrOfLeaf_eq_emb hσj_lt]
            congr 1
            ext
            simp [j]
          rw [hr_j]
  have hfor_perm : ∀ {L₁ L₂ : List (WTree n)},
      L₁.length < n → IsHuffmanForest D P L₁ → L₁.Perm L₂ → IsHuffmanForest D P L₂ := by
    intro L₁ L₂ hlt hf hp
    cases hf with
    | init => simp at hlt
    | first hinit hm_f =>
      obtain ⟨ch, rs, hp1, hl1, hle1, hp2⟩ := hm_f
      exact IsHuffmanForest.first hinit ⟨ch, rs, hp1, hl1, hle1, hp.symm.trans hp2⟩
    | step hf' h1 h2 hm_s =>
      obtain ⟨ch, rs, hp1, hl1, hle1, hp2⟩ := hm_s
      exact IsHuffmanForest.step hf' h1 h2 ⟨ch, rs, hp1, hl1, hle1, hp.symm.trans hp2⟩
  have hforest_replay : ∀ {L : List (WTree (n - (T.children u).card + 1))},
      IsHuffmanForest D P' L →
      L.Perm (List.ofFn fun j : Fin (n - (T.children u).card + 1) ↦ WTree.leaf j (P' j)) ∨
        IsHuffmanForest D P (L.map g) := by
    intro L hFL
    induction hFL with
    | init => exact Or.inl (List.Perm.refl _)
    | @first L₁ L₂ hL₁ hm_f =>
      right
      have hfor_L₁ : IsHuffmanForest D P (L₁.map g) := by
        have hbase : IsHuffmanForest D P (τ₀ :: rest₀) :=
          IsHuffmanForest.first hperm_all.symm
            ⟨chosen₀, rest₀, List.Perm.refl _, hlen_ch₀, hle_ch₀, List.Perm.refl _⟩
        exact hfor_perm (by simp [rest₀, hR_card]; omega) hbase
          (hinit_map_perm.symm.trans (hL₁.symm.map g))
      have hm_g := hlift_merge (fun t ht ↦ by
        rw [hL₁.mem_iff, List.mem_ofFn] at ht
        obtain ⟨j, rfl⟩ := ht
        exact WTree.ValidWeights.leaf j) hm_f
      rw [hm'_eq_D] at hm_g
      have hlen_L₁ : (L₁.map g).length = n - (T.children u).card + 1 := by
        rw [List.length_map, hL₁.length_eq, List.length_ofFn]
      exact IsHuffmanForest.step hfor_L₁ (by omega) (by omega) hm_g
    | @step F_cur F_nxt hF_cur hnotInit hgt hm_s ih =>
      right
      rcases ih with hp_init | hfor_cur
      · exfalso
        have := hp_init.length_eq
        rw [List.length_ofFn] at this
        omega
      · have hm_g := hlift_merge (isHuffmanForest_validWeights hF_cur) hm_s
        have hlen_cur : (F_cur.map g).length = F_cur.length := List.length_map _
        exact IsHuffmanForest.step hfor_cur (by omega) (by omega) hm_g
  rcases hforest_replay hF' with hp_top | hfor_top
  · exfalso
    have := hp_top.length_eq
    simp only [List.length_singleton, List.length_ofFn] at this
    omega
  · exact ⟨g τ', hfor_top, hreal_full⟩

/-! ### Base case $2 \le n \le D$ for Theorem 1 -/

private lemma isHuffmanTree_of_all_length_one {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n) (hnD : n ≤ D)
    (P : SortedProbDist n) {T : CodeTree D n} (hlen1 : ∀ i : Fin n, (T.leaf i).length = 1) :
    IsHuffmanTree T P := by
  classical
  have hleaf_ch : ∀ i : Fin n, T.leaf i ∈ T.children [] := by
    intro i
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hlen1 i)
    exact (T.mem_children_iff).mpr ⟨(T.leaf_isLeaf i).1, a, ha.symm⟩
  have hch_eq : T.children [] = Finset.univ.image T.leaf := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hc
      obtain ⟨_, a, rfl⟩ := (T.mem_children_iff).mp hc
      obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix ((T.mem_children_iff).mp hc).1
      obtain ⟨t, ht⟩ := hi_pref
      cases t with
      | nil =>
        simp only [List.append_nil] at ht
        exact ⟨i, ht.symm⟩
      | cons b rest =>
        have hlen := congrArg List.length ht
        rw [hlen1 i] at hlen
        simp at hlen
    · rintro ⟨i, rfl⟩
      exact hleaf_ch i
  have hm_eq : huffmanFirstMergeSize D n = n :=
    (eq_huffmanFirstMergeSize hD hn (by omega) (by omega) (by simp)).symm
  let chosen : List (WTree n) := List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)
  have hfor : IsHuffmanForest D P [WTree.node (chosen.map WTree.weight).sum chosen] :=
    IsHuffmanForest.first (List.Perm.refl _)
      ⟨chosen, [], List.Perm.of_eq (List.append_nil chosen).symm, by simp [chosen, hm_eq],
        fun _ _ _ h ↦ by simp at h, List.Perm.refl _⟩
  let f_bij : Fin chosen.length → T.children [] := fun idx ↦
    ⟨T.leaf (idx.cast (List.length_ofFn)), hleaf_ch _⟩
  have hf_inj : Function.Injective f_bij := by
    intro idx₁ idx₂ h
    have hval := T.leaf.injective (congrArg Subtype.val h)
    exact Fin.ext (congrArg Fin.val (Fin.cast_inj _ |>.mp hval))
  have hf_surj : Function.Surjective f_bij := by
    rintro ⟨c, hc⟩
    rw [hch_eq, Finset.mem_image] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact ⟨i.cast (List.length_ofFn).symm, Subtype.ext rfl⟩
  have hroot_int : T.isInternal [] := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hlen1 ⟨0, by omega⟩)
    exact ⟨T.root_mem, a, by rw [← ha]; exact (T.leaf_isLeaf _).1⟩
  refine ⟨WTree.node (chosen.map WTree.weight).sum chosen, hfor,
    WTree.Realizes.node _ _ [] T.root_mem hroot_int (Equiv.ofBijective f_bij ⟨hf_inj, hf_surj⟩) ?_⟩
  intro idx
  have hget : chosen.get idx =
      WTree.leaf (idx.cast (List.length_ofFn)) (P (idx.cast (List.length_ofFn))) :=
    List.get_ofFn _ idx
  rw [hget]
  exact WTree.Realizes.leaf _ _

private lemma hasMaxLevelSiblingProperty_of_all_length_one {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnD : n ≤ D) (P : SortedProbDist n) {T : CodeTree D n}
    (hlen1 : ∀ i : Fin n, (T.leaf i).length = 1) :
    HasMaxLevelSiblingProperty T P := by
  classical
  have hleaf_ch : ∀ i : Fin n, T.leaf i ∈ T.children [] := by
    intro i
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hlen1 i)
    exact (T.mem_children_iff).mpr ⟨(T.leaf_isLeaf i).1, a, ha.symm⟩
  have hch_eq : T.children [] = Finset.univ.image T.leaf := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hc
      obtain ⟨_, a, rfl⟩ := (T.mem_children_iff).mp hc
      obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix ((T.mem_children_iff).mp hc).1
      obtain ⟨t, ht⟩ := hi_pref
      cases t with
      | nil => simp only [List.append_nil] at ht; exact ⟨i, ht.symm⟩
      | cons b rest =>
        have hlen := congrArg List.length ht
        rw [hlen1 i] at hlen; simp at hlen
    · rintro ⟨i, rfl⟩; exact hleaf_ch i
  have hmax1 : T.maxLevel = 1 := by
    refine le_antisymm (Finset.sup_le fun v hv ↦ ?_) ?_
    · by_cases hnil : v = []
      · subst hnil; simp
      · obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix hv
        obtain ⟨t, ht⟩ := hi_pref
        cases t with
        | nil =>
          simp only [List.append_nil] at ht
          rw [ht, hlen1 i]
        | cons a rest =>
          have hlen := congrArg List.length ht
          rw [hlen1 i] at hlen
          simp at hlen
          omega
    · calc
        1 = (T.leaf ⟨0, by omega⟩).length := (hlen1 _).symm
        _ ≤ T.maxLevel := T.length_le_maxLevel (T.leaf_isLeaf _).1
  have hm_eq : huffmanFirstMergeSize D n = n :=
    (eq_huffmanFirstMergeSize hD hn (by omega) (by omega) (by simp)).symm
  have hroot_int : T.isInternal [] := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hlen1 ⟨0, by omega⟩)
    exact ⟨T.root_mem, a, by rw [← ha]; exact (T.leaf_isLeaf _).1⟩
  refine ⟨[], T.root_mem, hroot_int, by simp [hmax1], ?_, ?_, ?_⟩
  · rw [hch_eq, Finset.card_image_of_injective _ T.leaf.injective, Finset.card_univ,
      Fintype.card_fin, hm_eq]
  · rw [hch_eq, Finset.image_val_of_injOn (fun a _ b _ h ↦ T.leaf.injective h), Multiset.map_map]
    simp only [Function.comp_def, T.nodeProb_leaf]
    congr 1
    ext i
    simp [hm_eq]
  · intro v hv hint hv_ne
    exfalso
    obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix hv
    obtain ⟨_, a, ha⟩ := hint
    obtain ⟨t, ht⟩ := hi_pref
    cases t with
    | nil =>
      simp only [List.append_nil] at ht
      subst ht
      exact (T.leaf_isLeaf i).2 a ha
    | cons b rest =>
      have hv_pos := List.length_pos_of_ne_nil hv_ne
      have hlen := congrArg List.length ht
      rw [hlen1 i] at hlen
      simp only [List.length_append, List.length_cons] at hlen
      omega

private lemma all_length_one_of_properties {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n) (hnD : n ≤ D)
    {P : SortedProbDist n} {T : CodeTree D n} (hP2 : HasMaxLevelSiblingProperty T P) :
    ∀ i : Fin n, (T.leaf i).length = 1 := by
  classical
  obtain ⟨u, hu_mem, hu_int, hu_max, hu_card, _, hu_others⟩ := hP2
  have hm_eq : huffmanFirstMergeSize D n = n :=
    (eq_huffmanFirstMergeSize hD hn (by omega) (by omega) (by simp)).symm
  rw [hm_eq] at hu_card
  have hall_leaf_u : ∀ c ∈ T.children u, T.isLeaf c := by
    intro c hc
    obtain ⟨hc_mem, a, rfl⟩ := (T.mem_children_iff).mp hc
    exact T.isLeaf_of_length_eq_maxLevel hc_mem (by simp [hu_max])
  have hS_card := T.card_childLeafIndices hall_leaf_u
  rw [hu_card] at hS_card
  have hS_eq : T.childLeafIndices u = Finset.univ :=
    Finset.eq_univ_of_card (T.childLeafIndices u) (by rw [hS_card, Fintype.card_fin])
  have hlen_u : ∀ i : Fin n, (T.leaf i).length = u.length + 1 := by
    intro i
    have hiS : i ∈ T.childLeafIndices u := hS_eq ▸ Finset.mem_univ i
    have hch : T.leaf i ∈ T.children u := (Finset.mem_filter.mp hiS).2
    obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp hch
    rw [← ha]
    simp
  have hu_nil : u = [] := by
    by_contra hu_ne
    obtain ⟨a₀, rest, hu_eq⟩ := List.exists_cons_of_ne_nil hu_ne
    have hroot_int : T.isInternal [] :=
      ⟨T.root_mem, a₀, T.prefix_closed hu_mem ⟨rest, by simp [hu_eq]⟩⟩
    have hroot_card := hu_others [] T.root_mem hroot_int (Ne.symm hu_ne)
    let f_first : Fin n → T.children [] := fun i ↦
      ⟨[(T.leaf i).get ⟨0, by rw [hlen_u i]; omega⟩], by
        refine (T.mem_children_iff).mpr ⟨T.prefix_closed (T.leaf_isLeaf i).1 ?_, _, rfl⟩
        have hlen_pos : 0 < (T.leaf i).length := by rw [hlen_u i]; omega
        obtain ⟨b, tl, hcons⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hlen_pos)
        exact ⟨tl, by simp [hcons]⟩⟩
    have hf_const : ∀ i : Fin n, f_first i = ⟨[a₀], by
        refine (T.mem_children_iff).mpr
          ⟨T.prefix_closed hu_mem ⟨rest, by simp [hu_eq]⟩, a₀, rfl⟩⟩ := by
      intro i
      have hiS : i ∈ T.childLeafIndices u := hS_eq ▸ Finset.mem_univ i
      obtain ⟨_, b, hb⟩ := (T.mem_children_iff).mp (Finset.mem_filter.mp hiS).2
      have hli : T.leaf i = a₀ :: (rest ++ [b]) := by
        rw [← hb, hu_eq]; rfl
      have h0 : (T.leaf i).get ⟨0, by rw [hlen_u i]; omega⟩ = a₀ := by
        simp only [List.get_eq_getElem]
        have : (T.leaf i)[0]'(by rw [hlen_u i]; omega) = (a₀ :: (rest ++ [b]))[0] := by
          simp [hli]
        exact this
      exact Subtype.ext (congrArg (fun x ↦ [x]) h0)
    have himg_le : (Finset.univ.image f_first).card ≤ 1 := by
      have hsub : Finset.univ.image f_first ⊆ {⟨[a₀], by
          refine (T.mem_children_iff).mpr
            ⟨T.prefix_closed hu_mem ⟨rest, by simp [hu_eq]⟩, a₀, rfl⟩⟩} := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [Finset.mem_singleton]
        exact hf_const i
      exact (Finset.card_le_card hsub).trans (by simp)
    have himg_eq : Finset.univ.image f_first = Finset.univ := by
      ext ⟨w, hw⟩
      constructor
      · intro _; exact Finset.mem_univ _
      · intro _
        obtain ⟨hw_mem, a, rfl⟩ := (T.mem_children_iff).mp hw
        obtain ⟨i, t, ht⟩ := T.exists_leaf_prefix hw_mem
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        have hli : T.leaf i = a :: t := by
          simpa using ht.symm
        have h0 : (T.leaf i).get ⟨0, by rw [hlen_u i]; omega⟩ = a := by
          simp only [List.get_eq_getElem]
          have : (T.leaf i)[0]'(by rw [hlen_u i]; omega) = (a :: t)[0] := by
            simp [hli]
          exact this
        exact Subtype.ext (congrArg (fun x ↦ [x]) h0)
    rw [himg_eq, Finset.card_univ, Fintype.card_coe, hroot_card] at himg_le
    omega
  intro i
  rw [hlen_u i, hu_nil]
  rfl

private def filterIdx {α : Type*} (p : α → Bool) :
    (xs : List α) → Fin (xs.filter p).length → Fin xs.length
  | [], i => Fin.elim0 i
  | x :: xs, i =>
    match hpx : p x with
    | false =>
      have hp_neg : ¬p x = true := by simp [hpx]
      let i' : Fin (xs.filter p).length :=
        i.cast (by rw [List.filter_cons_of_neg hp_neg])
      (filterIdx p xs i').succ
    | true =>
      let i' : Fin ((xs.filter p).length + 1) :=
        i.cast (by rw [List.filter_cons_of_pos hpx]; rfl)
      i'.cases 0 (fun j' ↦ (filterIdx p xs j').succ)

private lemma filterIdx_mono_aux {α : Type*} (p : α → Bool) :
    ∀ (xs : List α) (i j : Fin (xs.filter p).length),
      i.1 ≤ j.1 → (filterIdx p xs i).1 ≤ (filterIdx p xs j).1
  | [], i, _, _ => Fin.elim0 i
  | x :: xs, i, j, hij => by
    simp only [filterIdx]
    split
    · next hpx =>
      simp only [Fin.val_succ]
      exact Nat.succ_le_succ (filterIdx_mono_aux p xs _ _ hij)
    · next hpx =>
      have hlen : ((x :: xs).filter p).length = (xs.filter p).length + 1 := by
        rw [List.filter_cons_of_pos hpx]; rfl
      cases hi : i.1 with
      | zero =>
        have h1 : i.cast hlen = 0 := Fin.ext hi
        rw [h1, Fin.cases_zero]
        exact Nat.zero_le _
      | succ i' =>
        cases hj : j.1 with
        | zero => omega
        | succ j' =>
          have hi_lt : i' < (xs.filter p).length := by omega
          have hj_lt : j' < (xs.filter p).length := by omega
          have h1 : i.cast hlen = Fin.succ ⟨i', hi_lt⟩ := Fin.ext hi
          have h2 : j.cast hlen = Fin.succ ⟨j', hj_lt⟩ := Fin.ext hj
          rw [h1, h2, Fin.cases_succ, Fin.cases_succ, Fin.val_succ, Fin.val_succ]
          exact Nat.succ_le_succ
            (filterIdx_mono_aux p xs ⟨i', hi_lt⟩ ⟨j', hj_lt⟩ (by dsimp; omega))

private lemma filterIdx_mono {α : Type*} (p : α → Bool)
    (xs : List α) {i j : Fin (xs.filter p).length} (hij : i ≤ j) :
    filterIdx p xs i ≤ filterIdx p xs j :=
  Fin.le_def.mpr (filterIdx_mono_aux p xs i j (Fin.le_def.mp hij))

private lemma filterIdx_get {α : Type*} (p : α → Bool) :
    ∀ (xs : List α) (i : Fin (xs.filter p).length),
      xs.get (filterIdx p xs i) = (xs.filter p).get i
  | [], i => Fin.elim0 i
  | x :: xs, i => by
    simp only [filterIdx]
    split
    · next hpx =>
      have hp_neg : ¬p x = true := by simp [hpx]
      have h1 := filterIdx_get p xs (i.cast (by rw [List.filter_cons_of_neg hp_neg]))
      simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, Fin.val_cast] at h1 ⊢
      rw [h1]
      congr 1
      rw [List.filter_cons_of_neg hp_neg]
    · next hpx =>
      have hi_eq : (x :: xs).filter p = x :: xs.filter p := List.filter_cons_of_pos hpx
      have hlen : ((x :: xs).filter p).length = (xs.filter p).length + 1 := by
        rw [hi_eq]; rfl
      cases hi : i.1 with
      | zero =>
        have h1 : i.cast hlen = 0 := Fin.ext hi
        rw [h1, Fin.cases_zero]
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
        simp [hi, hi_eq]
      | succ j' =>
        have hj_lt : j' < (xs.filter p).length := by omega
        have h1 : i.cast hlen = Fin.succ ⟨j', hj_lt⟩ := Fin.ext hi
        rw [h1, Fin.cases_succ]
        have h2 := filterIdx_get p xs ⟨j', hj_lt⟩
        simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at h2 ⊢
        rw [h2]
        simp [hi, hi_eq]

private lemma dropLast_contiguous_filter {D : ℕ} (p : List (Fin D) → Bool)
    (L : List (List (Fin D)))
    (hL : ∀ i j k : Fin L.length, i ≤ j → j ≤ k →
      (L.get i).dropLast = (L.get k).dropLast →
      (L.get j).dropLast = (L.get i).dropLast)
    (i j k : Fin (L.filter p).length) (hij : i ≤ j) (hjk : j ≤ k)
    (hik : ((L.filter p).get i).dropLast = ((L.filter p).get k).dropLast) :
    ((L.filter p).get j).dropLast = ((L.filter p).get i).dropLast := by
  rw [← filterIdx_get p L i] at hik ⊢
  rw [← filterIdx_get p L j]
  rw [← filterIdx_get p L k] at hik
  exact hL (filterIdx p L i) (filterIdx p L j) (filterIdx p L k)
    (filterIdx_mono p L hij) (filterIdx_mono p L hjk) hik

/-! ### Sufficiency of `(P1)`–`(P3)` and Theorem 1 -/

/-- Sufficiency of `(P1)`–`(P3)`: any `CodeTree D n` satisfying `(P1)`, `(P2)`, and `(P3)` for a
positive PMF `P` (`2 ≤ D`, `2 ≤ n`) is a Huffman tree for `P`. -/
theorem isHuffmanTree_of_properties {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hP1 : HasLevelProperty T P)
    (hP2 : HasMaxLevelSiblingProperty T P) (hP3 : HasSiblingProperty T P) :
    IsHuffmanTree T P := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hnD : n ≤ D
    · exact isHuffmanTree_of_all_length_one hD hn hnD P (all_length_one_of_properties hD hn hnD hP2)
    · have hDn : D < n := by omega
      obtain ⟨u, hu_mem, hu_int, hu_max, hu_card, hu_mult, hu_others⟩ := hP2
      let m := huffmanFirstMergeSize D n
      have hm_ge2 : 2 ≤ m := two_le_huffmanFirstMergeSize D n
      have hm_leD : m ≤ D := huffmanFirstMergeSize_le hD n
      have hall_leaf : ∀ c ∈ T.children u, T.isLeaf c := by
        intro c hc
        obtain ⟨hc_mem, a, rfl⟩ := (T.mem_children_iff).mp hc
        exact T.isLeaf_of_length_eq_maxLevel hc_mem (by simp [hu_max])
      let S := T.childLeafIndices u
      have hS_card : S.card = (T.children u).card := T.card_childLeafIndices hall_leaf
      have hkn : (T.children u).card < n := by omega
      have hS_mult : S.val.map P =
          (Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)).val.map P := by
        have hS_eq_img : T.children u = S.image T.leaf := by
          ext c
          have hmem_S : ∀ i : Fin n, i ∈ S ↔ T.leaf i ∈ T.children u := fun i ↦
            Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
          simp only [Finset.mem_image, hmem_S]
          constructor
          · intro hc
            obtain ⟨i, rfl⟩ := (T.isLeaf_iff_mem_range).mp (hall_leaf c hc)
            exact ⟨i, hc, rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact hi
        have hmap_eq : (T.children u).val.map (T.nodeProb P) = S.val.map P := by
          rw [hS_eq_img, Finset.image_val_of_injOn (fun a _ b _ h ↦ T.leaf.injective h),
            Multiset.map_map]
          simp only [Function.comp_def, T.nodeProb_leaf]
        exact hmap_eq.symm.trans hu_mult
      have hS_le : ∀ i ∈ S, ∀ j ∉ S, P i ≤ P j := by
        intro i hiS j hjS
        by_contra hlt
        push Not at hlt
        let tailIdx := Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)
        have htail_card : tailIdx.card = m := by
          have hbij : tailIdx = (Finset.range m).attach.image
              (fun k ↦ (⟨n - m + k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin n)) := by
            ext k
            have hk := k.2
            simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro h; exact ⟨k.1 - (n - m), by omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨r, hr, rfl⟩; dsimp; omega
          rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
            have := congrArg Fin.val h; dsimp at this; omega))]
          simp
        have hsum_S : ∑ k ∈ S, P k = ∑ k ∈ tailIdx, P k := by
          have h1 := congrArg Multiset.sum hS_mult
          simp only [Finset.sum_map_val] at h1
          exact h1
        let S' := insert j (S.erase i)
        have hS'_card : S'.card = m := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hjS (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hiS, hS_card, hu_card]
          change m - 1 + 1 = m
          omega
        have hsum_S'_lt : ∑ k ∈ S', P k < ∑ k ∈ S, P k := by
          rw [Finset.sum_insert (fun h ↦ hjS (Finset.mem_of_mem_erase h)),
            ← Finset.add_sum_erase S P hiS]
          linarith
        have htail_le_S' : ∑ k ∈ tailIdx, P k ≤ ∑ k ∈ S', P k := by
          have hcard_d : (tailIdx \ S').card = (S' \ tailIdx).card := by
            have h1 := Finset.card_sdiff_add_card_inter tailIdx S'
            have h2 := Finset.card_sdiff_add_card_inter S' tailIdx
            rw [Finset.inter_comm] at h1
            omega
          let e : ↥(tailIdx \ S') ≃ ↥(S' \ tailIdx) :=
            (Finset.equivFinOfCardEq hcard_d).trans (Finset.equivFin (S' \ tailIdx)).symm
          have hdiff_le : ∑ k ∈ tailIdx \ S', P k ≤ ∑ k ∈ S' \ tailIdx, P k := by
            have h1 : ∑ x : ↥(tailIdx \ S'), P x.1 ≤ ∑ x : ↥(tailIdx \ S'), P (e x).1 := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hx := (Finset.mem_sdiff.mp x.2).1
              have hex := (Finset.mem_sdiff.mp (e x).2).2
              simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx hex
              exact P.antitone (Fin.le_def.mpr (by omega))
            have h2 : ∑ x : ↥(tailIdx \ S'), P (e x).1 = ∑ k ∈ S' \ tailIdx, P k := by
              rw [Equiv.sum_comp e (fun y : ↥(S' \ tailIdx) ↦ P y.1), Finset.sum_coe_sort]
            rw [Finset.sum_coe_sort] at h1
            linarith
          have h1 := Finset.sum_sdiff (f := P) (Finset.inter_subset_left (s₁ := tailIdx) (s₂ := S'))
          have h2 := Finset.sum_sdiff (f := P) (Finset.inter_subset_left (s₁ := S') (s₂ := tailIdx))
          rw [Finset.sdiff_inter_self_left] at h1 h2
          rw [Finset.inter_comm] at h1
          linarith
        linarith
      obtain ⟨P', hP'_def⟩ :
          ∃ P', contractProbDist P S hS_card hkn = P' := ⟨_, rfl⟩
      obtain ⟨T', hT'_def⟩ :
          ∃ T', T.contractSiblings P u hu_int hall_leaf hkn = T' := ⟨_, rfl⟩
      have hP'_pos : ∀ j : Fin (n - (T.children u).card + 1), 0 < P' j := by
        rw [← hP'_def]
        exact contractProbDist_pos hP_pos hS_card (by rw [hu_card]; exact hm_ge2) hkn
      have hP1' : HasLevelProperty T' P' := by
        intro v₁ hv₁ v₂ hv₂ hlt
        rw [← hT'_def] at hv₁ hv₂
        have hv₁_T := ((T.mem_contractSiblings_nodes P hu_int hall_leaf hkn v₁).mp hv₁).1
        have hv₂_T := ((T.mem_contractSiblings_nodes P hu_int hall_leaf hkn v₂).mp hv₂).1
        rw [← hT'_def, ← hP'_def, T.nodeProb_contractSiblings P hu_int hall_leaf hkn hv₁,
          T.nodeProb_contractSiblings P hu_int hall_leaf hkn hv₂]
        exact hP1 v₁ hv₁_T v₂ hv₂_T hlt
      have hP3' : HasSiblingProperty T' P' := by
        intro l
        obtain ⟨L, hL_nd, hL_mem, hL_pair, hL_sib⟩ := hP3 l
        let L' := L.filter (fun v ↦ decide (v ∉ T.children u))
        refine ⟨L', hL_nd.filter _, ?_, ?_, dropLast_contiguous_filter _ L hL_sib⟩
        · intro v
          rw [← hT'_def]
          have hmem_T' := T.mem_contractSiblings_nodes P hu_int hall_leaf hkn v
          simp only [L', List.mem_filter, decide_eq_true_eq, hL_mem, hmem_T']
          tauto
        · have hp_sub : L'.Pairwise (fun a b ↦ T.nodeProb P a ≤ T.nodeProb P b) :=
            hL_pair.filter _
          refine hp_sub.imp_of_mem fun {a b} ha hb hab ↦ ?_
          rw [← hT'_def, ← hP'_def]
          have ha_T' : a ∈ (T.contractSiblings P u hu_int hall_leaf hkn).nodes :=
            (T.mem_contractSiblings_nodes P hu_int hall_leaf hkn a).mpr
              ⟨((hL_mem a).mp (List.mem_filter.mp ha).1).1,
               of_decide_eq_true (List.mem_filter.mp ha).2⟩
          have hb_T' : b ∈ (T.contractSiblings P u hu_int hall_leaf hkn).nodes :=
            (T.mem_contractSiblings_nodes P hu_int hall_leaf hkn b).mpr
              ⟨((hL_mem b).mp (List.mem_filter.mp hb).1).1,
               of_decide_eq_true (List.mem_filter.mp hb).2⟩
          rw [T.nodeProb_contractSiblings P hu_int hall_leaf hkn ha_T',
            T.nodeProb_contractSiblings P hu_int hall_leaf hkn hb_T']
          exact hab
      have hm'_eq_D : huffmanFirstMergeSize D (n - (T.children u).card + 1) = D := by
        refine (eq_huffmanFirstMergeSize hD (by omega) hD le_rfl ?_).symm
        obtain ⟨q, hq⟩ := dvd_sub_huffmanFirstMergeSize (D := D) (by omega : 2 ≤ n)
        have hq' : n - (T.children u).card = (D - 1) * q := by rw [hu_card]; exact hq
        have h1_le_q : 1 ≤ q := by
          by_contra hq0
          have : q = 0 := by omega
          subst this; simp at hq'; omega
        refine ⟨q - 1, ?_⟩
        have hnat : n - (T.children u).card + 1 - D = (D - 1) * (q - 1) := by
          calc
            n - (T.children u).card + 1 - D = (n - (T.children u).card) - (D - 1) := by omega
            _ = (D - 1) * q - (D - 1) * 1 := by rw [hq', mul_one]
            _ = (D - 1) * (q - 1) := (Nat.mul_sub_left_distrib (D - 1) q 1).symm
        have hD_le : D ≤ n - (T.children u).card + 1 := by
          have : (D - 1) * 1 ≤ (D - 1) * q := Nat.mul_le_mul_left (D - 1) h1_le_q
          omega
        zify [hD_le, show 1 ≤ D by omega, h1_le_q] at hnat
        exact hnat
      have hP2' : HasMaxLevelSiblingProperty T' P' := by
        have hcard_le_D : (T.children u).card ≤ D := T.card_children_le u
        have hmax'_pos : 1 ≤ T'.maxLevel := by
          by_contra h0
          have hm0 : T'.maxLevel = 0 := by omega
          have hl0 := T'.length_le_maxLevel (T'.leaf_isLeaf ⟨0, by omega⟩).1
          have hl1 := T'.length_le_maxLevel (T'.leaf_isLeaf ⟨1, by omega⟩).1
          have heq : T'.leaf ⟨0, by omega⟩ = T'.leaf ⟨1, by omega⟩ :=
            (List.length_eq_zero_iff.mp (by omega)).trans
              (List.length_eq_zero_iff.mp (by omega)).symm
          have hv := congrArg Fin.val (T'.leaf.injective heq)
          dsimp at hv
          omega
        obtain ⟨L_max, hLm_nd, hLm_mem, hLm_pair, hLm_sib⟩ := hP3' T'.maxLevel
        obtain ⟨w_max, hw_max_mem, hw_max_len⟩ :=
          Finset.exists_mem_eq_sup T'.nodes ⟨[], T'.root_mem⟩ List.length
        have hw_in_Lm : w_max ∈ L_max := (hLm_mem w_max).mpr ⟨hw_max_mem, hw_max_len.symm⟩
        have hLm_pos : 0 < L_max.length := List.length_pos_of_mem hw_in_Lm
        let w₀ := L_max.get ⟨0, hLm_pos⟩
        obtain ⟨hw₀_mem, hw₀_len⟩ := (hLm_mem w₀).mp (List.get_mem L_max ⟨0, hLm_pos⟩)
        have hw₀_ne : w₀ ≠ [] := fun h ↦ by
          have := congrArg List.length h
          rw [hw₀_len] at this; simp at this; omega
        let p' := w₀.dropLast
        have hp'_eq : p' ++ [w₀.getLast hw₀_ne] = w₀ := List.dropLast_append_getLast hw₀_ne
        have hp'_mem : p' ∈ T'.nodes := T'.prefix_closed hw₀_mem ⟨[w₀.getLast hw₀_ne], hp'_eq⟩
        have hp'_int : T'.isInternal p' := ⟨hp'_mem, w₀.getLast hw₀_ne, by rwa [hp'_eq]⟩
        have hp'_len : p'.length + 1 = T'.maxLevel := by
          have := congrArg List.length hp'_eq
          simp only [List.length_append, List.length_singleton, hw₀_len] at this
          exact this
        have hp'_int_T' : (T.contractSiblings P u hu_int hall_leaf hkn).isInternal p' :=
          hT'_def ▸ hp'_int
        obtain ⟨hp'_int_T, hp'_ne_u⟩ :=
          (T.isInternal_contractSiblings P hu_int hall_leaf hkn p').mp hp'_int_T'
        have hp'_card : (T'.children p').card = D := by
          rw [← hT'_def, T.children_contractSiblings_of_ne P hu_int hall_leaf hkn hp'_ne_u]
          exact hu_others p' hp'_int_T.1 hp'_int_T hp'_ne_u
        have hch_sub_Lm : ∀ c ∈ T'.children p', c ∈ L_max := by
          intro c hc
          obtain ⟨hc_mem, a, rfl⟩ := (T'.mem_children_iff).mp hc
          exact (hLm_mem _).mpr ⟨hc_mem, by simp [hp'_len]⟩
        have hD_le_Lm : D ≤ L_max.length := by
          have hsub : T'.children p' ⊆ L_max.toFinset := fun c hc ↦
            List.mem_toFinset.mpr (hch_sub_Lm c hc)
          calc
            D = (T'.children p').card := hp'_card.symm
            _ ≤ L_max.toFinset.card := Finset.card_le_card hsub
            _ ≤ L_max.length := List.toFinset_card_le L_max
        have hfirst_drop : ∀ idx : Fin L_max.length, idx.1 < D → (L_max.get idx).dropLast = p' := by
          intro idx hidx
          have h_exists_far : ∃ k : Fin L_max.length, idx ≤ k ∧ (L_max.get k).dropLast = p' := by
            by_contra hno
            push Not at hno
            have hsub_inj : T'.children p' ⊆ (Finset.range idx.1).attach.image
                (fun r ↦ L_max.get ⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩) := by
              intro c hc
              obtain ⟨k, hk⟩ := List.mem_iff_get.mp (hch_sub_Lm c hc)
              have hk_drop : (L_max.get k).dropLast = p' := by
                rw [hk]
                obtain ⟨_, a, rfl⟩ := (T'.mem_children_iff).mp hc
                simp
              have hk_lt : k.1 < idx.1 := by
                by_contra hge
                exact hno k (Fin.le_def.mpr (by omega)) hk_drop
              exact Finset.mem_image.mpr ⟨⟨k.1, Finset.mem_range.mpr hk_lt⟩,
                Finset.mem_attach _ _, hk⟩
            have hle_idx : (T'.children p').card ≤ idx.1 :=
              (Finset.card_le_card hsub_inj).trans ((Finset.card_image_le).trans (by simp))
            omega
          obtain ⟨k, hik, hk_eq⟩ := h_exists_far
          have h0_drop : (L_max.get ⟨0, hLm_pos⟩).dropLast = p' := by
            change w₀.dropLast = p'; rfl
          exact hLm_sib ⟨0, hLm_pos⟩ idx k (Fin.le_def.mpr (Nat.zero_le _)) hik
            (h0_drop.trans hk_eq.symm)
        have hch_eq_take : T'.children p' = (L_max.take D).toFinset := by
          refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) ?_
          · by_contra hnot_take
            obtain ⟨k, hk⟩ := List.mem_iff_get.mp (hch_sub_Lm c hc)
            have hk_ge : D ≤ k.1 := by
              by_contra hltD
              apply hnot_take
              rw [List.mem_toFinset, ← hk, List.mem_take_iff_getElem]
              exact ⟨k.1, by omega, rfl⟩
            have hsub_take : (L_max.take D).toFinset ⊆ (T'.children p').erase c := by
              intro y hy
              rw [List.mem_toFinset, List.mem_take_iff_getElem] at hy
              obtain ⟨r, hr, rfl⟩ := hy
              have hmin_eq : min D L_max.length = D := Nat.min_eq_left hD_le_Lm
              have hr_lt : r < L_max.length := by omega
              have hdrop_r : (L_max.get ⟨r, hr_lt⟩).dropLast = p' :=
                hfirst_drop ⟨r, hr_lt⟩ (by dsimp; omega)
              obtain ⟨hy_mem, hy_len⟩ := (hLm_mem _).mp (List.get_mem L_max ⟨r, hr_lt⟩)
              have hy_ne : L_max[r] ≠ [] := fun h ↦ by
                have hlen0 : (L_max.get ⟨r, hr_lt⟩).length = 0 := congrArg List.length h
                omega
              have hy_eq : p' ++ [L_max[r].getLast hy_ne] = L_max[r] := by
                rw [← hdrop_r]
                exact List.dropLast_append_getLast hy_ne
              refine Finset.mem_erase.mpr
                ⟨fun h_eq ↦ ?_, (T'.mem_children_iff).mpr ⟨hy_mem, _, hy_eq⟩⟩
              have h_get_eq : L_max.get ⟨r, hr_lt⟩ = L_max.get k := h_eq.trans hk.symm
              have := hLm_nd.get_inj_iff.mp h_get_eq
              have hval := congrArg Fin.val this
              dsimp at hval
              omega
            have hle1 := Finset.card_le_card hsub_take
            have hc_in : c ∈ T'.children p' := hc
            rw [Finset.card_erase_of_mem hc_in, hp'_card] at hle1
            have htake_card : (L_max.take D).toFinset.card = D := by
              rw [List.toFinset_card_of_nodup (hLm_nd.take), List.length_take_of_le hD_le_Lm]
            omega
          · rw [hp'_card, List.toFinset_card_of_nodup (hLm_nd.take),
              List.length_take_of_le hD_le_Lm]
        have hall_leaf_p' : ∀ c ∈ T'.children p', T'.isLeaf c := by
          intro c hc
          obtain ⟨hc_mem, a, rfl⟩ := (T'.mem_children_iff).mp hc
          exact T'.isLeaf_of_length_eq_maxLevel hc_mem (by simp [hp'_len])
        let S' := T'.childLeafIndices p'
        have hS'_card : S'.card = D := (T'.card_childLeafIndices hall_leaf_p').trans hp'_card
        have hS'_le_all : ∀ j₁ ∈ S', ∀ j₂ ∉ S', P' j₁ ≤ P' j₂ := by
          intro j₁ hj₁ j₂ hj₂
          have h1_ch : T'.leaf j₁ ∈ T'.children p' := (Finset.mem_filter.mp hj₁).2
          have h2_not_ch : T'.leaf j₂ ∉ T'.children p' := fun h ↦
            hj₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h⟩)
          have h1_len : (T'.leaf j₁).length = T'.maxLevel := by
            obtain ⟨_, a, ha⟩ := (T'.mem_children_iff).mp h1_ch
            rw [← ha]; simp [hp'_len]
          by_cases h2_lt : (T'.leaf j₂).length < T'.maxLevel
          · have h := hP1' (T'.leaf j₂) (T'.leaf_isLeaf j₂).1
              (T'.leaf j₁) (T'.leaf_isLeaf j₁).1 (by omega)
            rwa [T'.nodeProb_leaf, T'.nodeProb_leaf] at h
          · have h2_eq : (T'.leaf j₂).length = T'.maxLevel := by
              have := T'.length_le_maxLevel (T'.leaf_isLeaf j₂).1; omega
            have h1_in : T'.leaf j₁ ∈ L_max := hch_sub_Lm _ h1_ch
            have h2_in : T'.leaf j₂ ∈ L_max :=
              (hLm_mem _).mpr ⟨(T'.leaf_isLeaf j₂).1, h2_eq⟩
            obtain ⟨k₁, hk₁⟩ := List.mem_iff_get.mp h1_in
            obtain ⟨k₂, hk₂⟩ := List.mem_iff_get.mp h2_in
            have hk₁_lt : k₁.1 < D := by
              have hmem_t : T'.leaf j₁ ∈ (L_max.take D).toFinset := hch_eq_take ▸ h1_ch
              rw [List.mem_toFinset, List.mem_take_iff_getElem] at hmem_t
              obtain ⟨r, hr, hr_eq⟩ := hmem_t
              have hmin_eq : min D L_max.length = D := Nat.min_eq_left hD_le_Lm
              have : k₁ = ⟨r, by omega⟩ := hLm_nd.get_inj_iff.mp (hk₁.trans hr_eq.symm)
              rw [this]; dsimp; omega
            have hk₂_ge : D ≤ k₂.1 := by
              by_contra hlt2
              have hmem_t : T'.leaf j₂ ∈ (L_max.take D).toFinset := by
                rw [List.mem_toFinset, List.mem_take_iff_getElem]
                exact ⟨k₂.1, by omega, hk₂⟩
              rw [← hch_eq_take] at hmem_t
              exact h2_not_ch hmem_t
            have hpair := List.pairwise_iff_getElem.mp hLm_pair k₁.1 k₂.1 k₁.2 k₂.2 (by omega)
            change T'.nodeProb P' (L_max.get k₁) ≤ T'.nodeProb P' (L_max.get k₂) at hpair
            rw [hk₁, hk₂, T'.nodeProb_leaf, T'.nodeProb_leaf] at hpair
            exact hpair
        have hD_le_n' : D ≤ n - (T.children u).card + 1 := by
          obtain ⟨q, hq⟩ := dvd_sub_huffmanFirstMergeSize (D := D) (by omega : 2 ≤ n)
          have hq' : n - (T.children u).card = (D - 1) * q := by rw [hu_card]; exact hq
          have h1_le_q : 1 ≤ q := by
            by_contra hq0
            have : q = 0 := by omega
            subst this; simp at hq'; omega
          have : (D - 1) * 1 ≤ (D - 1) * q := Nat.mul_le_mul_left (D - 1) h1_le_q
          omega
        have hS'_mult : (T'.children p').val.map (T'.nodeProb P') =
            (Finset.univ.filter (fun j : Fin (n - (T.children u).card + 1) ↦
              n - (T.children u).card + 1 -
                huffmanFirstMergeSize D (n - (T.children u).card + 1) ≤ j.1)).val.map P' := by
          rw [hm'_eq_D]
          let n' := n - (T.children u).card + 1
          let tail' := Finset.univ.filter (fun j : Fin n' ↦ n' - D ≤ j.1)
          have htail'_card : tail'.card = D := by
            have hbij : tail' = (Finset.range D).attach.image
                (fun k ↦ (⟨n' - D + k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin n')) := by
              ext k
              have hk := k.2
              simp only [tail', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro h; exact ⟨k.1 - (n' - D), by omega, Fin.ext (by dsimp; omega)⟩
              · rintro ⟨r, hr, rfl⟩; dsimp; omega
            rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
              have := congrArg Fin.val h; dsimp at this; omega))]
            simp
          have hsum_eq' : ∑ j ∈ S', P' j = ∑ j ∈ tail', P' j := by
            have hcard_d : (tail' \ S').card = (S' \ tail').card := by
              have h1 := Finset.card_sdiff_add_card_inter tail' S'
              have h2 := Finset.card_sdiff_add_card_inter S' tail'
              rw [Finset.inter_comm] at h1
              omega
            let e : ↥(tail' \ S') ≃ ↥(S' \ tail') :=
              (Finset.equivFinOfCardEq hcard_d).trans (Finset.equivFin (S' \ tail')).symm
            have hle1 : ∑ x : ↥(tail' \ S'), P' x.1 ≤ ∑ x : ↥(tail' \ S'), P' (e x).1 := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hx := (Finset.mem_sdiff.mp x.2).1
              have hex := (Finset.mem_sdiff.mp (e x).2).2
              simp only [tail', Finset.mem_filter, Finset.mem_univ, true_and] at hx hex
              exact P'.antitone (Fin.le_def.mpr (by omega))
            have hle2 : ∑ x : ↥(tail' \ S'), P' (e x).1 ≤ ∑ x : ↥(tail' \ S'), P' x.1 := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              exact hS'_le_all (e x).1 (Finset.mem_sdiff.mp (e x).2).1
                x.1 (Finset.mem_sdiff.mp x.2).2
            have h1 : ∑ x : ↥(tail' \ S'), P' (e x).1 = ∑ j ∈ S' \ tail', P' j := by
              rw [Equiv.sum_comp e (fun y : ↥(S' \ tail') ↦ P' y.1), Finset.sum_coe_sort]
            have h2 : ∑ x : ↥(tail' \ S'), P' x.1 = ∑ j ∈ tail' \ S', P' j :=
              Finset.sum_coe_sort _ P'
            have hdiff_eq : ∑ j ∈ tail' \ S', P' j = ∑ j ∈ S' \ tail', P' j :=
              le_antisymm (by linarith) (by linarith)
            have hs1 :=
              Finset.sum_sdiff (f := P') (Finset.inter_subset_left (s₁ := tail') (s₂ := S'))
            have hs2 :=
              Finset.sum_sdiff (f := P') (Finset.inter_subset_left (s₁ := S') (s₂ := tail'))
            rw [Finset.sdiff_inter_self_left] at hs1 hs2
            rw [Finset.inter_comm] at hs1
            linarith
          have hS'_eq_img : T'.children p' = S'.image T'.leaf := by
            ext c
            have hmem_S' : ∀ j : Fin (n - (T.children u).card + 1),
                j ∈ S' ↔ T'.leaf j ∈ T'.children p' := fun j ↦
              Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))
            simp only [Finset.mem_image, hmem_S']
            constructor
            · intro hc
              obtain ⟨j, rfl⟩ := (T'.isLeaf_iff_mem_range).mp (hall_leaf_p' c hc)
              exact ⟨j, hc, rfl⟩
            · rintro ⟨j, hj, rfl⟩; exact hj
          rw [hS'_eq_img, Finset.image_val_of_injOn (fun a _ b _ h ↦ T'.leaf.injective h),
            Multiset.map_map]
          simp only [Function.comp_def, T'.nodeProb_leaf]
          exact multiset_eq_tail_of_sum_eq P' hD_le_n' hS'_card hsum_eq'
        refine ⟨p', hp'_mem, hp'_int, hp'_len, hp'_card.trans hm'_eq_D.symm, hS'_mult, ?_⟩
        intro v hv hint_v _
        rw [← hT'_def] at hint_v ⊢
        obtain ⟨hint_v_T, hv_ne_u⟩ :=
          (T.isInternal_contractSiblings P hu_int hall_leaf hkn v).mp hint_v
        rw [T.children_contractSiblings_of_ne P hu_int hall_leaf hkn hv_ne_u]
        exact hu_others v hint_v_T.1 hint_v_T hv_ne_u
      have hh' : IsHuffmanTree T' P' :=
        ih (n - (T.children u).card + 1) (by omega) (by omega) hP'_pos hP1' hP2' hP3'
      rw [← hT'_def, ← hP'_def] at hh'
      exact IsHuffmanTree.expandLowestSiblings hD hDn P T hu_int hall_leaf hu_card hS_le hh'

/-- For a positive sorted PMF $P \in \mathcal{P}_n$ ($2 \le D$, $2 \le n$), a $D$-ary code tree $T$
is a Huffman tree for $P$ if and only if $T$ satisfies `(P1)` (`HasLevelProperty`), `(P2)`
(`HasMaxLevelSiblingProperty`), and `(P3)` (`HasSiblingProperty`). -/
theorem isHuffmanTree_iff_properties {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i) (T : CodeTree D n) :
    IsHuffmanTree T P ↔
      HasLevelProperty T P ∧ HasMaxLevelSiblingProperty T P ∧ HasSiblingProperty T P :=
  ⟨fun hh ↦ ⟨hh.hasLevelProperty hD hn hP_pos, hh.hasMaxLevelSiblingProperty hD hn hP_pos,
      hh.hasSiblingProperty hD hn⟩,
   fun ⟨h1, h2, h3⟩ ↦ isHuffmanTree_of_properties hD hn hP_pos h1 h2 h3⟩

end Papers.arxiv_1903_03755
