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

public import Papers.arxiv_1903_03755.CodeTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subtree Interchanges, Level Property for Optimal Trees, and Existence of Optimal Trees

This module proves the subtree-interchange expected-length identity (Equations (1)–(2)), deduces
that every optimal code tree satisfies the level property `(P1)` (Remark 1), and proves that an
optimal $D$-ary code tree attaining $\mathcal{L}_D(P)$ exists for every $D \ge 2$ and $n \ge 1$.

## Main declarations

- `Papers.arxiv_1903_03755.CodeTree.swapWord`,
  `Papers.arxiv_1903_03755.CodeTree.swapWord_injective`,
  `Papers.arxiv_1903_03755.CodeTree.swapSubtrees`: prefix exchange on words and interchange of
  subtrees rooted at two incomparable nontrivial nodes.
- `Papers.arxiv_1903_03755.CodeTree.expectedLength_swapSubtrees`: exact expected-length
  difference $L(T') - L(T) = (l_1 - l_2)(p(v_2) - p(v_1))$.
- `Papers.arxiv_1903_03755.IsOptimalTree.hasLevelProperty`: every optimal tree satisfies the
  level property `(P1)`.
- `Papers.arxiv_1903_03755.exists_optimal_codeTree`: existence of an optimal `CodeTree D n`
  attaining `minExpectedLength D P` for $D \ge 2$ and $n \ge 1$.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Equations –: `CodeTree.swapSubtrees`,
  `CodeTree.expectedLength_swapSubtrees`.
- Remark : `IsOptimalTree.hasLevelProperty`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory

namespace Papers.arxiv_1903_03755

namespace CodeTree

variable {D n : ℕ}

/-- Exchange prefixes `v₁` and `v₂` in a word `w : List (Fin D)`. -/
def swapWord {D : ℕ} (v₁ v₂ w : List (Fin D)) : List (Fin D) :=
  if v₁ <+: w then v₂ ++ w.drop v₁.length
  else if v₂ <+: w then v₁ ++ w.drop v₂.length
  else w

private lemma swapWord_of_prefix_left {D : ℕ} {v₁ v₂ w : List (Fin D)} (h1 : v₁ <+: w) :
    swapWord v₁ v₂ w = v₂ ++ w.drop v₁.length := by
  simp [swapWord, h1]

private lemma swapWord_of_prefix_right {D : ℕ} {v₁ v₂ w : List (Fin D)} (h1 : ¬ v₁ <+: w)
    (h2 : v₂ <+: w) :
    swapWord v₁ v₂ w = v₁ ++ w.drop v₂.length := by
  simp [swapWord, h1, h2]

private lemma swapWord_of_not_prefix {D : ℕ} {v₁ v₂ w : List (Fin D)} (h1 : ¬ v₁ <+: w)
    (h2 : ¬ v₂ <+: w) :
    swapWord v₁ v₂ w = w := by
  simp [swapWord, h1, h2]

private lemma not_prefix_append_of_incomp {D : ℕ} {v₁ v₂ t : List (Fin D)}
    (h12 : ¬ v₁ <+: v₂) (h21 : ¬ v₂ <+: v₁) : ¬ v₁ <+: v₂ ++ t := by
  intro hp
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append v₂ t) with h | h
  · exact h12 h
  · exact h21 h

private lemma swapWord_involutive {D : ℕ} {v₁ v₂ : List (Fin D)}
    (h12 : ¬ v₁ <+: v₂) (h21 : ¬ v₂ <+: v₁) (w : List (Fin D)) :
    swapWord v₁ v₂ (swapWord v₁ v₂ w) = w := by
  by_cases h1 : v₁ <+: w
  · rw [swapWord_of_prefix_left h1,
      swapWord_of_prefix_right (not_prefix_append_of_incomp h12 h21) (List.prefix_append v₂ _)]
    simp only [List.drop_left]
    exact (List.prefix_append_drop h1).symm
  · by_cases h2 : v₂ <+: w
    · rw [swapWord_of_prefix_right h1 h2, swapWord_of_prefix_left (List.prefix_append v₁ _)]
      simp only [List.drop_left]
      exact (List.prefix_append_drop h2).symm
    · rw [swapWord_of_not_prefix h1 h2, swapWord_of_not_prefix h1 h2]

/-- Injectivity of `swapWord v₁ v₂` when `v₁` and `v₂` are prefix-incomparable. -/
theorem swapWord_injective {D : ℕ} {v₁ v₂ : List (Fin D)}
    (h12 : ¬ v₁ <+: v₂) (h21 : ¬ v₂ <+: v₁) :
    Function.Injective (swapWord v₁ v₂) :=
  Function.Involutive.injective (swapWord_involutive h12 h21)

private lemma swapWord_prefix_closed {D : ℕ} {v₁ v₂ : List (Fin D)}
    (h12 : ¬ v₁ <+: v₂) (h21 : ¬ v₂ <+: v₁)
    {u w : List (Fin D)} (huw : u <+: swapWord v₁ v₂ w) :
    (∃ u₀ : List (Fin D), u₀ <+: w ∧ swapWord v₁ v₂ u₀ = u) ∨ (u <+: v₁) ∨ (u <+: v₂) := by
  by_cases h1 : v₁ <+: u
  · refine Or.inl ?_
    have h1sw : v₁ <+: swapWord v₁ v₂ w := h1.trans huw
    rcases h1 with ⟨t, rfl⟩
    have hnot1w : ¬ v₁ <+: w := by
      intro h1w
      rw [swapWord_of_prefix_left h1w] at h1sw
      exact not_prefix_append_of_incomp h12 h21 h1sw
    have h2w : v₂ <+: w := by
      by_contra hnot2w
      rw [swapWord_of_not_prefix hnot1w hnot2w] at h1sw
      exact hnot1w h1sw
    rw [swapWord_of_prefix_right hnot1w h2w] at huw
    rcases h2w with ⟨s, hs⟩
    have hdrop : w.drop v₂.length = s := by
      rw [← hs, List.drop_left]
    rw [hdrop, List.prefix_append_right_inj v₁] at huw
    refine ⟨v₂ ++ t, ?_, ?_⟩
    · rw [← hs, List.prefix_append_right_inj v₂]
      exact huw
    · rw [swapWord_of_prefix_right (not_prefix_append_of_incomp h12 h21) (List.prefix_append v₂ t)]
      simp
  · by_cases h2 : v₂ <+: u
    · refine Or.inl ?_
      have h2sw : v₂ <+: swapWord v₁ v₂ w := h2.trans huw
      rcases h2 with ⟨t, rfl⟩
      have h1w : v₁ <+: w := by
        by_contra hnot1w
        by_cases h2w : v₂ <+: w
        · rw [swapWord_of_prefix_right hnot1w h2w] at h2sw
          exact not_prefix_append_of_incomp h21 h12 h2sw
        · rw [swapWord_of_not_prefix hnot1w h2w] at h2sw
          exact h2w h2sw
      rw [swapWord_of_prefix_left h1w] at huw
      rcases h1w with ⟨s, hs⟩
      have hdrop : w.drop v₁.length = s := by
        rw [← hs, List.drop_left]
      rw [hdrop, List.prefix_append_right_inj v₂] at huw
      refine ⟨v₁ ++ t, ?_, ?_⟩
      · rw [← hs, List.prefix_append_right_inj v₁]
        exact huw
      · rw [swapWord_of_prefix_left (List.prefix_append v₁ t)]
        simp
    · by_cases h1w : v₁ <+: w
      · rw [swapWord_of_prefix_left h1w] at huw
        rcases List.prefix_or_prefix_of_prefix huw (List.prefix_append v₂ _) with h | h
        · exact Or.inr (Or.inr h)
        · exact False.elim (h2 h)
      · by_cases h2w : v₂ <+: w
        · rw [swapWord_of_prefix_right h1w h2w] at huw
          rcases List.prefix_or_prefix_of_prefix huw (List.prefix_append v₁ _) with h | h
          · exact Or.inr (Or.inl h)
          · exact False.elim (h1 h)
        · rw [swapWord_of_not_prefix h1w h2w] at huw
          exact Or.inl ⟨u, huw, swapWord_of_not_prefix h1 h2⟩

private lemma not_has_child_of_swapWord_prefix {D n : ℕ} (T : CodeTree D n)
    {v₁ v₂ : List (Fin D)} (hv₁_mem : v₁ ∈ T.nodes)
    (h12 : ¬ v₁ <+: v₂) (h21 : ¬ v₂ <+: v₁) (i : Fin n)
    {w₀ : List (Fin D)} (hw₀ : w₀ ∈ T.nodes) {a : Fin D}
    (heq : swapWord v₁ v₂ w₀ = swapWord v₁ v₂ (T.leaf i) ++ [a])
    (hu1 : swapWord v₁ v₂ (T.leaf i) <+: v₁) : False := by
  by_cases h1 : v₁ <+: T.leaf i
  · rw [swapWord_of_prefix_left h1] at hu1
    exact h21 ((List.prefix_append v₂ _).trans hu1)
  · by_cases h2 : v₂ <+: T.leaf i
    · rw [swapWord_of_prefix_right h1 h2] at hu1
      have heq1 : v₁ ++ (T.leaf i).drop v₂.length = v₁ :=
        List.IsPrefix.eq_of_length hu1
          (le_antisymm hu1.length_le (List.prefix_append v₁ _).length_le)
      have hdrop_nil : (T.leaf i).drop v₂.length = [] := by
        have := congrArg List.length heq1
        simp only [List.length_append, Nat.add_eq_left, List.length_eq_zero_iff] at this
        exact this
      have hli_v2 : T.leaf i = v₂ := by
        have hrec := List.prefix_append_drop h2
        rw [hdrop_nil, List.append_nil] at hrec
        exact hrec
      have hsw_li : swapWord v₁ v₂ (T.leaf i) = v₁ := by
        rw [hli_v2, swapWord_of_prefix_right h12 (List.prefix_refl v₂)]
        simp
      rw [hsw_li] at heq
      have hw₀_eq : w₀ = v₂ ++ [a] := by
        rw [← swapWord_involutive h12 h21 w₀, heq,
          swapWord_of_prefix_left (List.prefix_append v₁ [a]), List.drop_left]
      exact (T.leaf_isLeaf i).2 a (hli_v2 ▸ hw₀_eq ▸ hw₀)
    · rw [swapWord_of_not_prefix h1 h2] at hu1
      obtain ⟨t, ht⟩ := hu1
      cases t with
      | nil =>
        simp only [List.append_nil] at ht
        exact h1 (ht ▸ List.prefix_refl _)
      | cons b rest =>
        exact (T.leaf_isLeaf i).2 b (T.prefix_closed hv₁_mem
          ⟨rest, by simp [← ht, List.append_assoc]⟩)

/-- Interchange the subtrees rooted at two incomparable nontrivial nodes `v₁, v₂ ∈ T.nodes`. -/
def swapSubtrees (T : CodeTree D n) (v₁ v₂ : List (Fin D))
    (hv₁_mem : v₁ ∈ T.nodes) (hv₂_mem : v₂ ∈ T.nodes)
    (hv₁_ne : v₁ ≠ []) (hv₂_ne : v₂ ≠ [])
    (h12 : ¬ v₁ <+: v₂) (h21 : ¬ v₂ <+: v₁) : CodeTree D n where
  nodes := T.nodes.image (swapWord v₁ v₂)
  root_mem := by
    refine Finset.mem_image.mpr ⟨[], T.root_mem, ?_⟩
    have hnot1 : ¬ v₁ <+: [] := fun h ↦ hv₁_ne (List.prefix_nil.mp h)
    have hnot2 : ¬ v₂ <+: [] := fun h ↦ hv₂_ne (List.prefix_nil.mp h)
    exact swapWord_of_not_prefix hnot1 hnot2
  prefix_closed := by
    intro u w hw huw
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
    rcases swapWord_prefix_closed h12 h21 huw with ⟨u₀, hu₀w₀, rfl⟩ | hu1 | hu2
    · exact Finset.mem_image.mpr ⟨u₀, T.prefix_closed hw₀ hu₀w₀, rfl⟩
    · by_cases heq1 : u = v₁
      · subst heq1
        refine Finset.mem_image.mpr ⟨v₂, hv₂_mem, ?_⟩
        rw [swapWord_of_prefix_right h12 (List.prefix_refl v₂)]
        simp
      · refine Finset.mem_image.mpr ⟨u, T.prefix_closed hv₁_mem hu1, ?_⟩
        have hnot1 : ¬ v₁ <+: u := fun hp ↦ heq1 (List.IsPrefix.eq_of_length hu1
          (le_antisymm hu1.length_le hp.length_le))
        have hnot2 : ¬ v₂ <+: u := fun hp ↦ h21 (hp.trans hu1)
        exact swapWord_of_not_prefix hnot1 hnot2
    · by_cases heq2 : u = v₂
      · subst heq2
        refine Finset.mem_image.mpr ⟨v₁, hv₁_mem, ?_⟩
        rw [swapWord_of_prefix_left (List.prefix_refl v₁)]
        simp
      · refine Finset.mem_image.mpr ⟨u, T.prefix_closed hv₂_mem hu2, ?_⟩
        have hnot1 : ¬ v₁ <+: u := fun hp ↦ h12 (hp.trans hu2)
        have hnot2 : ¬ v₂ <+: u := fun hp ↦ heq2 (List.IsPrefix.eq_of_length hu2
          (le_antisymm hu2.length_le hp.length_le))
        exact swapWord_of_not_prefix hnot1 hnot2
  leaf := T.leaf.trans ⟨swapWord v₁ v₂, swapWord_injective h12 h21⟩
  leaf_isLeaf := by
    intro i
    refine ⟨Finset.mem_image.mpr ⟨T.leaf i, (T.leaf_isLeaf i).1, rfl⟩, fun a ha ↦ ?_⟩
    obtain ⟨w₀, hw₀, heq⟩ := Finset.mem_image.mp ha
    have heq' : swapWord v₁ v₂ w₀ = swapWord v₁ v₂ (T.leaf i) ++ [a] := heq
    have hpref : swapWord v₁ v₂ (T.leaf i) <+: swapWord v₁ v₂ w₀ := ⟨[a], heq'.symm⟩
    rcases swapWord_prefix_closed h12 h21 hpref with ⟨u₀, hu₀w₀, hu₀_eq⟩ | hu1 | hu2
    · have hu₀_leaf : u₀ = T.leaf i := swapWord_injective h12 h21 hu₀_eq
      subst hu₀_leaf
      rcases hu₀w₀ with ⟨t, ht⟩
      cases t with
      | nil =>
        rw [List.append_nil] at ht
        subst ht
        have hlen := congrArg List.length heq'
        simp at hlen
      | cons b rest =>
        have hmem : T.leaf i ++ [b] ∈ T.nodes :=
          T.prefix_closed hw₀ ⟨rest, by simp [← ht, List.append_assoc]⟩
        exact (T.leaf_isLeaf i).2 b hmem
    · exact not_has_child_of_swapWord_prefix T hv₁_mem h12 h21 i hw₀ heq' hu1
    · have hcomm : ∀ x, swapWord v₂ v₁ x = swapWord v₁ v₂ x := by
        intro x
        by_cases h1 : v₁ <+: x
        · have hnot2 : ¬ v₂ <+: x := fun h2 ↦ by
            rcases List.prefix_or_prefix_of_prefix h1 h2 with h | h
            · exact h12 h
            · exact h21 h
          rw [swapWord_of_prefix_left h1, swapWord_of_prefix_right hnot2 h1]
        · by_cases h2 : v₂ <+: x
          · rw [swapWord_of_prefix_right h1 h2, swapWord_of_prefix_left h2]
          · rw [swapWord_of_not_prefix h1 h2, swapWord_of_not_prefix h2 h1]
      have hu2' : swapWord v₂ v₁ (T.leaf i) <+: v₂ := by rwa [hcomm]
      have heq2' : swapWord v₂ v₁ w₀ = swapWord v₂ v₁ (T.leaf i) ++ [a] := by
        rw [hcomm, hcomm]; exact heq'
      exact not_has_child_of_swapWord_prefix T hv₂_mem h21 h12 i hw₀ heq2' hu2'
  isLeaf_mem_range := by
    intro v hv hnochild
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    have hv₀_leaf : T.isLeaf v₀ := by
      refine ⟨hv₀, fun a ha ↦ ?_⟩
      by_cases heq1 : v₀ ++ [a] = v₁
      · have hnot1 : ¬ v₁ <+: v₀ := by
          intro hp
          have := hp.length_le
          have := congrArg List.length heq1
          simp at *; omega
        have hnot2 : ¬ v₂ <+: v₀ := fun hp ↦ h21 (hp.trans ⟨[a], heq1⟩)
        have hsw_v₀ : swapWord v₁ v₂ v₀ = v₀ := swapWord_of_not_prefix hnot1 hnot2
        have hsw_v₂ : swapWord v₁ v₂ v₂ = v₁ := by
          rw [swapWord_of_prefix_right h12 (List.prefix_refl v₂)]
          simp
        have hstep1 : swapWord v₁ v₂ v₀ ++ [a] = swapWord v₁ v₂ v₂ := by
          rw [hsw_v₀, heq1, hsw_v₂]
        refine hnochild a ?_
        rw [hstep1]
        exact Finset.mem_image.mpr ⟨v₂, hv₂_mem, rfl⟩
      · by_cases heq2 : v₀ ++ [a] = v₂
        · have hnot1 : ¬ v₁ <+: v₀ := fun hp ↦ h12 (hp.trans ⟨[a], heq2⟩)
          have hnot2 : ¬ v₂ <+: v₀ := by
            intro hp
            have := hp.length_le
            have := congrArg List.length heq2
            simp at *; omega
          have hsw_v₀ : swapWord v₁ v₂ v₀ = v₀ := swapWord_of_not_prefix hnot1 hnot2
          have hsw_v₁ : swapWord v₁ v₂ v₁ = v₂ := by
            rw [swapWord_of_prefix_left (List.prefix_refl v₁)]
            simp
          have hstep2 : swapWord v₁ v₂ v₀ ++ [a] = swapWord v₁ v₂ v₁ := by
            rw [hsw_v₀, heq2, hsw_v₁]
          refine hnochild a ?_
          rw [hstep2]
          exact Finset.mem_image.mpr ⟨v₁, hv₁_mem, rfl⟩
        · have hva : v₀ <+: v₀ ++ [a] := ⟨[a], rfl⟩
          have hsw_step : swapWord v₁ v₂ (v₀ ++ [a]) = swapWord v₁ v₂ v₀ ++ [a] := by
            by_cases h1 : v₁ <+: v₀
            · obtain ⟨t, ht⟩ := h1
              have h1a : v₁ <+: v₀ ++ [a] := ⟨t ++ [a], by rw [← ht, List.append_assoc]⟩
              rw [swapWord_of_prefix_left ⟨t, ht⟩, swapWord_of_prefix_left h1a, ← ht]
              simp [List.append_assoc]
            · by_cases h2 : v₂ <+: v₀
              · obtain ⟨t, ht⟩ := h2
                have h2a : v₂ <+: v₀ ++ [a] := ⟨t ++ [a], by rw [← ht, List.append_assoc]⟩
                have hnot1a : ¬ v₁ <+: v₀ ++ [a] := by
                  rw [← ht, List.append_assoc]
                  exact not_prefix_append_of_incomp h12 h21
                rw [swapWord_of_prefix_right h1 ⟨t, ht⟩,
                  swapWord_of_prefix_right hnot1a h2a, ← ht]
                simp [List.append_assoc]
              · have hnot1' : ¬ v₁ <+: v₀ ++ [a] := by
                  intro hp
                  rcases List.prefix_or_prefix_of_prefix hp hva with h | h
                  · exact h1 h
                  · have hlen1 := h.length_le
                    have hlen2 := hp.length_le
                    simp only [List.length_append, List.length_singleton] at hlen2
                    by_cases heql : v₁.length = v₀.length
                    · exact h1 ((List.IsPrefix.eq_of_length h heql.symm) ▸ List.prefix_refl v₁)
                    · have heq_len : v₁.length = (v₀ ++ [a]).length := by
                        simp only [List.length_append, List.length_singleton]; omega
                      exact heq1 (List.IsPrefix.eq_of_length hp heq_len).symm
                have hnot2' : ¬ v₂ <+: v₀ ++ [a] := by
                  intro hp
                  rcases List.prefix_or_prefix_of_prefix hp hva with h | h
                  · exact h2 h
                  · have hlen1 := h.length_le
                    have hlen2 := hp.length_le
                    simp only [List.length_append, List.length_singleton] at hlen2
                    by_cases heql : v₂.length = v₀.length
                    · exact h2 ((List.IsPrefix.eq_of_length h heql.symm) ▸ List.prefix_refl v₂)
                    · have heq_len : v₂.length = (v₀ ++ [a]).length := by
                        simp only [List.length_append, List.length_singleton]; omega
                      exact heq2 (List.IsPrefix.eq_of_length hp heq_len).symm
                rw [swapWord_of_not_prefix h1 h2, swapWord_of_not_prefix hnot1' hnot2']
          refine hnochild a ?_
          rw [← hsw_step]
          exact Finset.mem_image.mpr ⟨v₀ ++ [a], ha, rfl⟩
    obtain ⟨i, rfl⟩ := (T.isLeaf_iff_mem_range).mp hv₀_leaf
    exact ⟨i, rfl⟩

/-- Expected-length identity under subtree interchange:
$L(T') - L(T) = (l_1 - l_2)(p(v_2) - p(v_1))$. -/
theorem expectedLength_swapSubtrees (T : CodeTree D n) (P : SortedProbDist n)
    (v₁ v₂ : List (Fin D)) (hv₁_mem : v₁ ∈ T.nodes) (hv₂_mem : v₂ ∈ T.nodes)
    (hv₁_ne : v₁ ≠ []) (hv₂_ne : v₂ ≠ []) (h12 : ¬ v₁ <+: v₂) (h21 : ¬ v₂ <+: v₁) :
    (T.swapSubtrees v₁ v₂ hv₁_mem hv₂_mem hv₁_ne hv₂_ne h12 h21).expectedLength P -
      T.expectedLength P =
      ((v₁.length : ℝ) - (v₂.length : ℝ)) * (T.nodeProb P v₂ - T.nodeProb P v₁) := by
  classical
  have hterm : ∀ i : Fin n,
      P i * (((swapWord v₁ v₂ (T.leaf i)).length : ℝ) - ((T.leaf i).length : ℝ)) =
        ((v₁.length : ℝ) - (v₂.length : ℝ)) *
          ((if v₂ <+: T.leaf i then P i else 0) - (if v₁ <+: T.leaf i then P i else 0)) := by
    intro i
    by_cases h1 : v₁ <+: T.leaf i
    · have hnot2 : ¬ v₂ <+: T.leaf i := by
        intro h2
        rcases List.prefix_or_prefix_of_prefix h1 h2 with h | h
        · exact h12 h
        · exact h21 h
      rw [swapWord_of_prefix_left h1, List.length_append, List.length_drop, Nat.cast_add,
        Nat.cast_sub h1.length_le]
      simp only [h1, ↓reduceIte, hnot2]
      ring
    · by_cases h2 : v₂ <+: T.leaf i
      · rw [swapWord_of_prefix_right h1 h2, List.length_append, List.length_drop, Nat.cast_add,
          Nat.cast_sub h2.length_le]
        simp only [h1, ↓reduceIte, h2]
        ring
      · rw [swapWord_of_not_prefix h1 h2]
        simp only [h1, ↓reduceIte, h2]
        ring
  calc
    (T.swapSubtrees v₁ v₂ hv₁_mem hv₂_mem hv₁_ne hv₂_ne h12 h21).expectedLength P -
        T.expectedLength P =
        ∑ i : Fin n,
          P i * (((swapWord v₁ v₂ (T.leaf i)).length : ℝ) - ((T.leaf i).length : ℝ)) := by
      simp only [expectedLength_def, swapSubtrees, Function.Embedding.trans_apply,
        Function.Embedding.coeFn_mk, ← Finset.sum_sub_distrib, ← mul_sub]
    _ = ∑ i : Fin n, ((v₁.length : ℝ) - (v₂.length : ℝ)) *
          ((if v₂ <+: T.leaf i then P i else 0) - (if v₁ <+: T.leaf i then P i else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ((v₁.length : ℝ) - (v₂.length : ℝ)) *
          (∑ i : Fin n, (if v₂ <+: T.leaf i then P i else 0) -
            ∑ i : Fin n, (if v₁ <+: T.leaf i then P i else 0)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = ((v₁.length : ℝ) - (v₂.length : ℝ)) * (T.nodeProb P v₂ - T.nodeProb P v₁) := by
      simp only [nodeProb_def, Finset.sum_filter]

end CodeTree

/-- Every optimal code tree for a sorted PMF `P` satisfies the level property `(P1)`:
lower-level nodes have probability greater than or equal to higher-level nodes. -/
theorem IsOptimalTree.hasLevelProperty {D n : ℕ} {P : SortedProbDist n}
    {T : CodeTree D n} (hopt : IsOptimalTree D P T) :
    ∀ u ∈ T.nodes, ∀ v ∈ T.nodes, u.length < v.length → T.nodeProb P v ≤ T.nodeProb P u := by
  intro u hu v hv hlen
  by_contra hlt
  push Not at hlt
  have hu_ne : u ≠ [] := by
    intro hnil
    subst hnil
    rw [T.nodeProb_nil] at hlt
    have hv_le : T.nodeProb P v ≤ 1 := by
      rw [← T.nodeProb_nil P]
      exact T.nodeProb_le_of_prefix P List.nil_prefix
    linarith
  have hv_ne : v ≠ [] := by
    intro hnil
    subst hnil
    simp at hlen
  have h12 : ¬ u <+: v := fun hpref ↦ not_lt_of_ge (T.nodeProb_le_of_prefix P hpref) hlt
  have h21 : ¬ v <+: u := by
    intro hpref
    have := hpref.length_le
    omega
  let T' := T.swapSubtrees u v hu hv hu_ne hv_ne h12 h21
  have hdiff := T.expectedLength_swapSubtrees P u v hu hv hu_ne hv_ne h12 h21
  have hlen_real : (u.length : ℝ) < (v.length : ℝ) := Nat.cast_lt.mpr hlen
  have hneg : ((u.length : ℝ) - (v.length : ℝ)) * (T.nodeProb P v - T.nodeProb P u) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hlen_real) (sub_pos.mpr hlt)
  have hle_min : minExpectedLength D P ≤ T'.expectedLength P :=
    minExpectedLength_le_expectedLength T' P
  linarith [hopt.symm]

/-! ### Existence of an optimal code tree -/

private lemma length_le_sub_one_of_two_children {D n : ℕ} (T : CodeTree D n)
    (h2 : ∀ u ∈ T.nodes, T.isInternal u → 2 ≤ (T.children u).card)
    {v : List (Fin D)} (hv : v ∈ T.nodes) : v.length ≤ n - 1 := by
  have hdown : ∀ (d : ℕ), d ≤ v.length →
      d + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ v.take (v.length - d) <+: T.leaf i)).card := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, List.take_length]
      obtain ⟨i, hi⟩ := T.exists_leaf_prefix hv
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    | succ d ih =>
      intro hd
      let k := v.length - (d + 1)
      have hk : k < v.length := by omega
      have hsucc_eq : v.length - d = k + 1 := by omega
      have htake_strict : v.take k ≠ v.take (k + 1) := by
        intro heq
        have := congrArg List.length heq
        simp only [List.length_take] at this
        omega
      have htake_pref : v.take k <+: v.take (k + 1) := List.take_prefix_take_left (Nat.le_succ k)
      have htake_mem : v.take (k + 1) ∈ T.nodes :=
        T.prefix_closed hv (List.take_prefix (k + 1) v)
      have hint : T.isInternal (v.take k) :=
        T.isInternal_of_strict_prefix htake_mem htake_pref htake_strict
      have hcard_ch : 2 ≤ (T.children (v.take k)).card := h2 (v.take k) hint.1 hint
      have hchild_mem : v.take (k + 1) ∈ T.children (v.take k) := by
        rw [T.mem_children_iff]
        refine ⟨htake_mem, v[k], ?_⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hk]
        simp
      obtain ⟨w', hw'_ch, hw'_ne⟩ := Finset.exists_mem_ne hcard_ch (v.take (k + 1))
      obtain ⟨hw'_mem, a', ha'⟩ := (T.mem_children_iff).mp hw'_ch
      obtain ⟨i', hi'⟩ := T.exists_leaf_prefix hw'_mem
      have hi'_pref_k : v.take k <+: T.leaf i' :=
        List.IsPrefix.trans ⟨[a'], ha'⟩ hi'
      have hi'_not_succ : ¬ v.take (k + 1) <+: T.leaf i' := by
        intro hpref2
        have hlen_eq : (v.take (k + 1)).length = w'.length := by
          have h2' := congrArg List.length ha'
          simp only [List.length_take, List.length_append, List.length_singleton] at h2' ⊢
          omega
        have heq_w : v.take (k + 1) = w' := by
          rcases List.prefix_or_prefix_of_prefix hpref2 hi' with h | h
          · exact List.IsPrefix.eq_of_length h hlen_eq
          · exact (List.IsPrefix.eq_of_length h hlen_eq.symm).symm
        exact hw'_ne heq_w.symm
      have hssub : Finset.univ.filter (fun i : Fin n ↦ v.take (k + 1) <+: T.leaf i) ⊂
          Finset.univ.filter (fun i : Fin n ↦ v.take k <+: T.leaf i) := by
        refine ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact htake_pref.trans hi
        · have hmem' : i' ∈ Finset.univ.filter (fun i : Fin n ↦ v.take k <+: T.leaf i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'_pref_k⟩
          have := Finset.mem_filter.mp (hsub hmem')
          exact hi'_not_succ this.2
      have hlt_card : (Finset.univ.filter (fun i : Fin n ↦ v.take (k + 1) <+: T.leaf i)).card <
          (Finset.univ.filter (fun i : Fin n ↦ v.take k <+: T.leaf i)).card :=
        Finset.card_lt_card hssub
      have hih := ih (Nat.le_of_succ_le hd)
      rw [hsucc_eq] at hih
      change d + 1 + 1 ≤
        (Finset.univ.filter (fun i : Fin n ↦ v.take k <+: T.leaf i)).card
      omega
  have hfin := hdown v.length le_rfl
  rw [Nat.sub_self, List.take_zero] at hfin
  have hle_n :
      (Finset.univ.filter (fun i : Fin n ↦ ([] : List (Fin D)) <+: T.leaf i)).card ≤ n := by
    calc
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Finset.card_fin n
  omega

private lemma exists_bounded_length_codeTree {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n) :
    ∃ T' : CodeTree D n, T'.expectedLength P ≤ T.expectedLength P ∧
      ∀ i : Fin n, (T'.leaf i).length ≤ n - 1 := by
  classical
  have hind : ∀ (m : ℕ) (T : CodeTree D n), T.nodes.card ≤ m →
      ∃ T' : CodeTree D n, T'.expectedLength P ≤ T.expectedLength P ∧
        ∀ i : Fin n, (T'.leaf i).length ≤ n - 1 := by
    intro m
    induction m with
    | zero =>
      intro T hm
      have h0 : T.nodes.card = 0 := Nat.eq_zero_of_le_zero hm
      have hempty := Finset.card_eq_zero.mp h0
      exfalso
      have := T.root_mem
      rw [hempty] at this
      exact Finset.notMem_empty [] this
    | succ m ih =>
      intro T hm
      by_cases h2 : ∀ u ∈ T.nodes, T.isInternal u → 2 ≤ (T.children u).card
      · exact ⟨T, le_rfl, fun i ↦ length_le_sub_one_of_two_children T h2 (T.leaf_isLeaf i).1⟩
      · push Not at h2
        obtain ⟨u, hu_mem, hu_int, hu_lt2⟩ := h2
        obtain ⟨a₀, ha₀_mem⟩ := hu_int.2
        have hch_eq : T.children u = {u ++ [a₀]} := by
          have hsub : {u ++ [a₀]} ⊆ T.children u := by
            intro w hw
            rw [Finset.mem_singleton] at hw
            subst hw
            exact (T.mem_children_iff).mpr ⟨ha₀_mem, a₀, rfl⟩
          have hcard1 : ({u ++ [a₀]} : Finset (List (Fin D))).card = 1 := Finset.card_singleton _
          have hcard_le : (T.children u).card ≤ ({u ++ [a₀]} : Finset (List (Fin D))).card := by
            omega
          exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
        let contract : List (Fin D) → List (Fin D) := fun w ↦
          if u ++ [a₀] <+: w then u ++ w.drop (u.length + 1) else w
        have hcontract_len : ∀ i : Fin n, (contract (T.leaf i)).length ≤ (T.leaf i).length := by
          intro i
          simp only [contract]
          split_ifs with hp
          · have hle := hp.length_le
            simp only [List.length_append, List.length_drop, List.length_singleton] at hle ⊢
            omega
          · exact le_rfl
        have hleaf_ne_u : ∀ i : Fin n, T.leaf i ≠ u := by
          intro i heq
          obtain ⟨a, ha⟩ := hu_int.2
          exact (T.leaf_isLeaf i).2 a (heq ▸ ha)
        have hnot_u_of_not_ua :
            ∀ i : Fin n, ¬ u ++ [a₀] <+: T.leaf i → ¬ u <+: T.leaf i := by
          intro i hnot_ua hu_i
          obtain ⟨q, hq⟩ := hu_i
          cases q with
          | nil => exact hleaf_ne_u i (by simpa using hq.symm)
          | cons d dq =>
            have hd_ch : u ++ [d] ∈ T.children u := by
              rw [T.mem_children_iff]
              refine ⟨T.prefix_closed (T.leaf_isLeaf i).1
                ⟨dq, by simpa [List.append_assoc] using hq⟩, d, rfl⟩
            rw [hch_eq, Finset.mem_singleton] at hd_ch
            simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at hd_ch
            subst hd_ch
            exact hnot_ua ⟨dq, by simpa [List.append_assoc] using hq⟩
        let c' : Fin n → List (Fin D) := fun i ↦ contract (T.leaf i)
        have hc'_pf : IsPrefixFreeCode c' := by
          refine isPrefixFreeCode_iff_forall_prefix.mpr fun i j hpref ↦ ?_
          have hpfT := isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j
          by_cases hpi : u ++ [a₀] <+: T.leaf i
          · obtain ⟨q, hq⟩ := hpi
            have hc'i : c' i = u ++ q := by
              simp only [c', contract, ← hq, List.prefix_append, ↓reduceIte]
              have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
              rw [← hlen, List.drop_left]
            by_cases hpj : u ++ [a₀] <+: T.leaf j
            · obtain ⟨s, hs⟩ := hpj
              have hc'j : c' j = u ++ s := by
                simp only [c', contract, ← hs, List.prefix_append, ↓reduceIte]
                have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
                rw [← hlen, List.drop_left]
              rw [hc'i, hc'j, List.prefix_append_right_inj u] at hpref
              refine hpfT ?_
              obtain ⟨r, rfl⟩ := hpref
              exact ⟨r, by simp [← hq, ← hs, List.append_assoc]⟩
            · exfalso
              have hupref : u <+: T.leaf j := by
                have h1 : u <+: c' i := hc'i ▸ List.prefix_append u q
                have h2 : c' j = T.leaf j := by simp [c', contract, hpj]
                exact h2 ▸ h1.trans hpref
              exact hnot_u_of_not_ua j hpj hupref
          · have hc'i : c' i = T.leaf i := by simp [c', contract, hpi]
            by_cases hpj : u ++ [a₀] <+: T.leaf j
            · obtain ⟨s, hs⟩ := hpj
              have hc'j : c' j = u ++ s := by
                simp only [c', contract, ← hs, List.prefix_append, ↓reduceIte]
                have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
                rw [← hlen, List.drop_left]
              rw [hc'i, hc'j] at hpref
              rcases List.prefix_or_prefix_of_prefix hpref (List.prefix_append u s) with h | h
              · exfalso
                obtain ⟨t, ht⟩ := h
                cases t with
                | nil => exact hleaf_ne_u i (by simpa using ht)
                | cons d dq =>
                  exact (T.leaf_isLeaf i).2 d (T.prefix_closed hu_mem
                    ⟨dq, by simp [← ht, List.append_assoc]⟩)
              · exact False.elim (hnot_u_of_not_ua i hpi h)
            · have hc'j : c' j = T.leaf j := by simp [c', contract, hpj]
              rw [hc'i, hc'j] at hpref
              exact hpfT hpref
        have hn1 : 1 ≤ n := by
          obtain ⟨i, _⟩ := T.exists_leaf_prefix hu_mem
          exact Fin.pos i
        let T₁ := CodeTree.ofPrefixFreeCode hn1 c' hc'_pf
        have hT₁_sub : T₁.nodes ⊆ (T.nodes \ {u}).image contract := by
          intro w hw
          rw [CodeTree.mem_ofPrefixFreeCode_nodes] at hw
          obtain ⟨i, hpref⟩ := hw
          by_cases hpi : u ++ [a₀] <+: T.leaf i
          · obtain ⟨q, hq⟩ := hpi
            have hc'i : c' i = u ++ q := by
              simp only [c', contract, ← hq, List.prefix_append, ↓reduceIte]
              have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
              rw [← hlen, List.drop_left]
            rw [hc'i] at hpref
            rcases List.prefix_or_prefix_of_prefix hpref (List.prefix_append u q) with h | h
            · by_cases hwu : w = u
              · rw [hwu]
                refine Finset.mem_image.mpr ⟨u ++ [a₀], ?_, ?_⟩
                · rw [Finset.mem_sdiff, Finset.mem_singleton]
                  refine ⟨ha₀_mem, fun heq_u ↦ ?_⟩
                  have := congrArg List.length heq_u
                  simp at this
                · simp only [contract, List.prefix_refl, ↓reduceIte]
                  have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
                  rw [← hlen, List.drop_eq_nil_of_le le_rfl, List.append_nil]
              · refine Finset.mem_image.mpr ⟨w, ?_, ?_⟩
                · rw [Finset.mem_sdiff, Finset.mem_singleton]
                  exact ⟨T.prefix_closed hu_mem h, hwu⟩
                · simp only [contract, ite_eq_right_iff]
                  intro hp_ua
                  have hlen := hp_ua.length_le
                  have hlen' := h.length_le
                  simp at hlen
                  omega
            · obtain ⟨z, rfl⟩ := h
              obtain ⟨r, hr⟩ := hpref
              rw [List.append_assoc, List.append_cancel_left_eq] at hr
              subst hr
              refine Finset.mem_image.mpr ⟨(u ++ [a₀]) ++ z, ?_, ?_⟩
              · rw [Finset.mem_sdiff, Finset.mem_singleton]
                refine ⟨T.prefix_closed (T.leaf_isLeaf i).1
                  ⟨r, by simp [← hq, List.append_assoc]⟩, fun heq_u ↦ ?_⟩
                have := congrArg List.length heq_u
                simp at this
              · simp only [contract, List.prefix_append, ↓reduceIte]
                have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
                rw [← hlen, List.drop_left]
          · have hc'i : c' i = T.leaf i := by simp [c', contract, hpi]
            rw [hc'i] at hpref
            refine Finset.mem_image.mpr ⟨w, ?_, ?_⟩
            · rw [Finset.mem_sdiff, Finset.mem_singleton]
              refine ⟨T.prefix_closed (T.leaf_isLeaf i).1 hpref, fun heq_u ↦ ?_⟩
              subst heq_u
              exact hnot_u_of_not_ua i hpi hpref
            · simp only [contract, ite_eq_right_iff]
              intro hp_w
              exact False.elim (hpi (hp_w.trans hpref))
        have hT₁_card : T₁.nodes.card ≤ m := by
          have hlt1 : (T.nodes \ {u}).card < T.nodes.card :=
            Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦
              (Finset.mem_sdiff.mp (hsub hu_mem)).2 (Finset.mem_singleton.mpr rfl)⟩
          have hle2 : T₁.nodes.card ≤ (T.nodes \ {u}).card :=
            (Finset.card_le_card hT₁_sub).trans Finset.card_image_le
          omega
        have hT₁_exp : T₁.expectedLength P ≤ T.expectedLength P := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcontract_len i)) (P.nonneg i)
        obtain ⟨T', hT'_exp, hT'_len⟩ := ih T₁ hT₁_card
        exact ⟨T', hT'_exp.trans hT₁_exp, hT'_len⟩
  exact hind T.nodes.card T le_rfl

private lemma le_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [add_tsub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Attainment of the minimum expected length: for $D \ge 2$ and $n \ge 1$, every sorted PMF
`P : SortedProbDist n` admits an optimal `CodeTree D n`. -/
theorem exists_optimal_codeTree {D n : ℕ} (hD : 2 ≤ D) (hn : 1 ≤ n) (P : SortedProbDist n) :
    ∃ T : CodeTree D n, IsOptimalTree D P T := by
  classical
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hne_A : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  let validLens : Finset (Fin n → Fin n) :=
    Finset.univ.filter (fun ℓ : Fin n → Fin n ↦
      ∑ i : Fin n, (1 / (Fintype.card (Fin D) : ℝ)) ^ (ℓ i : ℕ) ≤ 1)
  have hvalid_ne : validLens.Nonempty := by
    let ℓ₀ : Fin n → Fin n := fun _ ↦ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    refine ⟨ℓ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hsum_eq : ∑ i : Fin n, (1 / (Fintype.card (Fin D) : ℝ)) ^ (ℓ₀ i : ℕ) =
        ∑ _i : Fin n, (1 / (D : ℝ)) ^ (n - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ℓ₀]
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_div_pow, mul_one_div, div_le_one (pow_pos hD_pos (n - 1))]
    exact_mod_cast (le_two_pow_sub_one hn).trans (Nat.pow_le_pow_left hD (n - 1))
  let obj : (Fin n → Fin n) → ℝ :=
    fun ℓ ↦ expectedCodeLength P.toPMF (fun i ↦ (ℓ i : ℕ))
  obtain ⟨ℓ_opt, hℓ_opt_mem, hℓ_opt_min⟩ := validLens.exists_min_image obj hvalid_ne
  have hKraft_opt : ∑ i : Fin n, (1 / (Fintype.card (Fin D) : ℝ)) ^ (ℓ_opt i : ℕ) ≤ 1 :=
    (Finset.mem_filter.mp hℓ_opt_mem).2
  obtain ⟨c_opt, hc_opt_pf, hc_opt_len⟩ :=
    @exists_isPrefixFreeCode_of_sum_le_one (Fin n) (Fin D) _ _ hne_A
      (fun i ↦ (ℓ_opt i : ℕ)) hKraft_opt
  let T_opt := CodeTree.ofPrefixFreeCode hn c_opt hc_opt_pf
  refine ⟨T_opt, le_antisymm ?_ (minExpectedLength_le_expectedLength T_opt P)⟩
  rw [minExpectedLength_def]
  refine le_csInf (achievableExpectedLengths_nonempty hD P) ?_
  rintro L ⟨c, hc_pf, rfl⟩
  let Tc := CodeTree.ofPrefixFreeCode hn c hc_pf
  obtain ⟨Tb, hTb_exp, hTb_len⟩ := exists_bounded_length_codeTree Tc P
  let ℓb : Fin n → Fin n := fun i ↦ ⟨(Tb.leaf i).length, Nat.lt_of_le_of_lt (hTb_len i)
    (Nat.sub_lt hn Nat.one_pos)⟩
  have hℓb_mem : ℓb ∈ validLens := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact @IsPrefixFreeCode.sum_one_div_card_pow_length_le_one (Fin n) (Fin D) _ _ hne_A
      Tb.leaf Tb.isPrefixFreeCode_leaf
  have h1 : T_opt.expectedLength P = obj ℓ_opt := by
    rw [T_opt.expectedLength_eq_expectedCodeLength]
    simp [obj, T_opt, hc_opt_len]
  have h2 : obj ℓ_opt ≤ obj ℓb := hℓ_opt_min ℓb hℓb_mem
  have h3 : obj ℓb = Tb.expectedLength P := by
    rw [Tb.expectedLength_eq_expectedCodeLength]
  have h4 : Tc.expectedLength P = expectedCodeLength P.toPMF (fun i ↦ (c i).length) :=
    Tc.expectedLength_eq_expectedCodeLength P
  linarith

end Papers.arxiv_1903_03755
