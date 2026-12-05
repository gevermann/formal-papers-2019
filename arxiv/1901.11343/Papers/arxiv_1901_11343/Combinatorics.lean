module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Clemens Heuberger,
   Daniel Krenn, "Algorithmic counting of nonequivalent compact Huffman codes", arXiv:1901.11343
   (v4), https://arxiv.org/abs/1901.11343, DOI: https://doi.org/10.1007/s00200-022-00593-0.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_11343.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Sort
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-Way Combinatorial Equivalences (`Abstract` & `Section 1`)

This module formalizes the combinatorial foundations of Elsholtz, Heuberger, and Krenn,
`arXiv:1901.11343v4`, proving under standard Lean axioms that all five counting problems in the
Abstract and Section 1 (`unit-fractions-calc-time.tex:112-127, 174-198`) yield the exact same
integer `f_t(r)`:

* `card_nonequivCompactHuffmanCode_eq_fSeq`: nonequivalent compact Huffman codes of length `r`
  over an alphabet of `t` letters equal `f_t(r)`.
* `card_nonequivCompleteTAryTree_eq_fSeq`: nonequivalent complete rooted `t`-ary trees
  (level-greedy trees) with `r` leaves equal `f_t(r)`.
* `ncard_properWordSet_eq_fSeq`: proper words (Even–Lempel 1972) equal `f_t(r)`.
* `ncard_boundedDegreeSeqSet_eq_fSeq`: bounded degree sequences (Komlós–Moser–Nemetz 1984) equal
  `f_t(r)`.
* `five_counting_problems_eq`: combined five-way equality theorem.
-/

public section

namespace Papers.arxiv_1901_11343

open PaperLib

/-! ### 1. Hub multiset characterization and finiteness of `UnitFractionPartitionSet` -/

/-- Multisets of `r` nonnegative integers whose `t`-adic unit fractions sum to `1`. -/
def KraftMultisetSet (t r : ℕ) : Set (Multiset ℕ) :=
  { M : Multiset ℕ |
    Multiset.card M = r ∧ (M.map fun k : ℕ ↦ (1 : ℚ) / (t : ℚ) ^ k).sum = 1 }

private lemma zpow_natCast_eq_pow (t : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    (t : ℚ) ^ z = (t : ℚ) ^ z.toNat := by
  have hz' : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
  conv_lhs => rw [hz', zpow_natCast]

/-- Bijection between `UnitFractionPartitionSet t r` and `KraftMultisetSet t r`. -/
noncomputable def unitFractionEquivKraftMultiset (t r : ℕ) :
    UnitFractionPartitionSet t r ≃ KraftMultisetSet t r where
  toFun x := ⟨(List.ofFn fun i : Fin r ↦ (x.1 i).toNat : Multiset ℕ), by
    rcases x with ⟨x, hx0, _, hxsum⟩
    dsimp only
    refine ⟨by simp only [Multiset.coe_card, List.length_ofFn], Eq.trans ?_ hxsum⟩
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [zpow_natCast_eq_pow t (hx0 i)]⟩
  invFun M := ⟨fun i : Fin r ↦
      ((M.1.sort (· ≤ ·))[i.val]'(by rw [Multiset.length_sort, M.2.1]; exact i.isLt) : ℤ), by
    rcases M with ⟨M, hcard, hsum⟩
    dsimp only
    have hlen : (M.sort (· ≤ ·)).length = r := by rw [Multiset.length_sort, hcard]
    have hpw : (M.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort M (· ≤ ·)
    refine ⟨fun i ↦ Nat.cast_nonneg _, fun i j hij ↦ ?_, Eq.trans ?_ hsum⟩
    · rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp hij) with heq | hlt
      · have hij_eq : i = j := Fin.ext heq
        rw [hij_eq]
      · dsimp only
        exact_mod_cast List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt
    · have hperm : (M.sort (· ≤ ·) : Multiset ℕ) = M := Multiset.sort_eq M (· ≤ ·)
      have hlist_eq : M.sort (· ≤ ·) =
          List.ofFn (fun i : Fin r ↦ (M.sort (· ≤ ·))[i.val]'(by omega)) := by
        apply List.ext_getElem
        · simp only [hlen, List.length_ofFn]
        · intro i hi₁ hi₂
          simp only [List.getElem_ofFn]
      symm
      conv_lhs => rw [← hperm, Multiset.map_coe, Multiset.sum_coe, hlist_eq, List.map_ofFn,
        List.sum_ofFn]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [zpow_natCast]⟩
  left_inv x := by
    rcases x with ⟨x, hx0, hmono, _⟩
    ext i
    dsimp only
    let l : List ℕ := List.ofFn fun j : Fin r ↦ (x j).toNat
    have hl_pw : l.Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [l, List.length_ofFn] at ha hb
      simp only [l, List.getElem_ofFn]
      exact Int.toNat_le_toNat (hmono (Fin.mk_le_mk.mpr (le_of_lt hab)))
    have hsort_eq : (l : Multiset ℕ).sort (· ≤ ·) = l := by
      apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hl_pw
      exact Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≤ ·))
    change (((l : Multiset ℕ).sort (· ≤ ·))[i.val]'_ : ℤ) = x i
    have hget : ((l : Multiset ℕ).sort (· ≤ ·))[i.val]'(by
        rw [Multiset.length_sort, Multiset.coe_card, List.length_ofFn]; exact i.isLt) =
        l[i.val]'(by rw [List.length_ofFn]; exact i.isLt) := by
      congr 1
    rw [hget]
    simp only [l, List.getElem_ofFn, Int.toNat_of_nonneg (hx0 i)]
  right_inv M := by
    rcases M with ⟨M, hcard, _⟩
    ext
    dsimp only
    have hlen : (M.sort (· ≤ ·)).length = r := by rw [Multiset.length_sort, hcard]
    have hofFn : (List.ofFn fun i : Fin r ↦
        ((M.sort (· ≤ ·))[i.val]'(by omega) : ℤ).toNat) = M.sort (· ≤ ·) := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, hlen]
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn, Int.toNat_natCast]
    rw [hofFn, Multiset.sort_eq]

/-! ### 2. Proper words (Even–Lempel 1972) and bounded degree sequences (KMN 1984) -/

/-- Weighted rational sum `∑_{k=0}^{|w|-1} w[k] / t^k` of a level-multiplicity word `w`. -/
def wordKraftSum (t : ℕ) : List ℕ → ℚ
  | [] => 0
  | a :: rest => (a : ℚ) + (wordKraftSum t rest) / (t : ℚ)

private lemma wordKraftSum_nonneg (t : ℕ) (w : List ℕ) : 0 ≤ wordKraftSum t w := by
  induction w with
  | nil => simp only [wordKraftSum, le_refl]
  | cons a rest ih =>
    unfold wordKraftSum
    positivity

/-- Exact characterization of Even–Lempel's top-down budget recurrence: for `2 ≤ t`,
`properWordRemainder t u w = some 0` if and only if `wordKraftSum t w = (u : ℚ)`. -/
theorem properWordRemainder_eq_some_zero_iff {t : ℕ} (ht : 2 ≤ t) (u : ℕ) (w : List ℕ) :
    properWordRemainder t u w = some 0 ↔ wordKraftSum t w = (u : ℚ) := by
  induction w generalizing u with
  | nil =>
    simp only [properWordRemainder_nil, Option.some.injEq, wordKraftSum]
    constructor
    · rintro rfl; simp
    · intro h; exact_mod_cast h.symm
  | cons a rest ih =>
    have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
    have ht_ne : (t : ℚ) ≠ 0 := ne_of_gt ht_pos
    rw [properWordRemainder_cons]
    unfold wordKraftSum
    by_cases hau : a ≤ u
    · rw [ite_eq_left hau, ih (t * (u - a))]
      push_cast [Nat.cast_sub hau]
      constructor
      · intro h
        rw [h, mul_div_cancel_left₀ _ ht_ne]
        ring
      · intro h
        have hsub : wordKraftSum t rest / (t : ℚ) = (u : ℚ) - (a : ℚ) := by linarith
        rw [← hsub, mul_div_cancel₀ _ ht_ne]
    · rw [ite_eq_right hau]
      simp only [reduceCtorEq, false_iff]
      intro heq
      have hnn : 0 ≤ wordKraftSum t rest / (t : ℚ) := div_nonneg (wordKraftSum_nonneg t rest)
        (le_of_lt ht_pos)
      have ha_le_u : (a : ℚ) ≤ (u : ℚ) := by linarith
      exact hau (by exact_mod_cast ha_le_u)

/-- Multiset of depths represented by a level-multiplicity word `w = [a₀, a₁, …, a_m]`. -/
def multisetOfLevelWord : List ℕ → Multiset ℕ
  | [] => 0
  | a :: rest => Multiset.replicate a 0 + (multisetOfLevelWord rest).map Nat.succ

private lemma card_multisetOfLevelWord (w : List ℕ) :
    Multiset.card (multisetOfLevelWord w) = w.sum := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [multisetOfLevelWord, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_map, ih, List.sum_cons]

private lemma kraftSum_multisetOfLevelWord {t : ℕ} (ht : 2 ≤ t) (w : List ℕ) :
    ((multisetOfLevelWord w).map fun k : ℕ ↦ (1 : ℚ) / (t : ℚ) ^ k).sum = wordKraftSum t w := by
  have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  induction w with
  | nil => simp only [multisetOfLevelWord, Multiset.map_zero, Multiset.sum_zero, wordKraftSum]
  | cons a rest ih =>
    simp only [multisetOfLevelWord, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      pow_zero, div_one, Multiset.sum_replicate, nsmul_eq_mul, mul_one, Multiset.map_map,
      Function.comp_def, wordKraftSum, ← ih]
    congr 1
    have hfactor : ((multisetOfLevelWord rest).map fun x : ℕ ↦ (1 : ℚ) / (t : ℚ) ^ (x + 1)) =
        ((multisetOfLevelWord rest).map fun x : ℕ ↦
          ((1 : ℚ) / (t : ℚ) ^ x) * ((1 : ℚ) / (t : ℚ))) := by
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      rw [pow_succ, one_div_mul_one_div]
    rw [hfactor]
    generalize multisetOfLevelWord rest = M
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons x s ihM =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ihM]
      ring

private lemma count_zero_multisetOfLevelWord (a : ℕ) (rest : List ℕ) :
    Multiset.count 0 (multisetOfLevelWord (a :: rest)) = a := by
  simp only [multisetOfLevelWord, Multiset.count_add, Multiset.count_replicate_self,
    add_eq_left]
  rw [Multiset.count_eq_zero]
  intro hmem
  rcases Multiset.mem_map.mp hmem with ⟨k, _, hk⟩
  exact Nat.succ_ne_zero k hk

private lemma count_succ_multisetOfLevelWord (a k : ℕ) (rest : List ℕ) :
    Multiset.count (k + 1) (multisetOfLevelWord (a :: rest)) =
      Multiset.count k (multisetOfLevelWord rest) := by
  simp only [multisetOfLevelWord, Multiset.count_add]
  have h0 : Multiset.count (k + 1) (Multiset.replicate a 0) = 0 := by
    rw [Multiset.count_replicate, ite_eq_right (Nat.succ_ne_zero k).symm]
  rw [h0, zero_add, Multiset.count_map_eq_count' Nat.succ _ Nat.succ_injective]

/-- Canonical trailing-zero-free level-multiplicity word of a nonempty multiset `M : Multiset ℕ`. -/
noncomputable def levelWordOfMultiset (M : Multiset ℕ) : List ℕ :=
  if M = 0 then []
  else
    let H := M.toFinset.sup id
    List.ofFn fun k : Fin (H + 1) ↦ Multiset.count k.val M

private lemma multisetOfLevelWord_getElem (w : List ℕ) (k : ℕ) :
    Multiset.count k (multisetOfLevelWord w) = if h : k < w.length then w[k] else 0 := by
  induction w generalizing k with
  | nil => simp only [multisetOfLevelWord, Multiset.count_zero, List.length_nil, Nat.not_lt_zero,
      ↓reduceDIte]
  | cons a rest ih =>
    rcases k with _ | k
    · rw [count_zero_multisetOfLevelWord]
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    · rw [count_succ_multisetOfLevelWord, ih k]
      simp only [List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]

private lemma levelWordOfMultiset_multisetOfLevelWord {w : List ℕ} (hne : w ≠ [])
    (hlast : 0 < w.getLast hne) :
    levelWordOfMultiset (multisetOfLevelWord w) = w := by
  set M := multisetOfLevelWord w
  have hw_pos : 0 < w.length := List.length_pos_iff.mpr hne
  have hcount_last : Multiset.count (w.length - 1) M = w.getLast hne := by
    rw [multisetOfLevelWord_getElem, dite_eq_left (by omega), List.getLast_eq_getElem]
  have hM_ne : M ≠ 0 := by
    intro h0
    rw [h0, Multiset.count_zero] at hcount_last
    omega
  have hH_eq : M.toFinset.sup id = w.length - 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun k hk ↦ ?_
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, multisetOfLevelWord_getElem] at hk
      by_cases hlt : k < w.length
      · dsimp only [id]; omega
      · rw [dite_eq_right hlt] at hk; omega
    · refine Finset.le_sup (f := id) ?_
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcount_last]
      exact hlast
  unfold levelWordOfMultiset
  rw [ite_eq_right hM_ne]
  dsimp only
  apply List.ext_getElem
  · rw [List.length_ofFn, hH_eq]; omega
  · intro k hk₁ hk₂
    rw [List.getElem_ofFn, multisetOfLevelWord_getElem, dite_eq_left hk₂]

private lemma multisetOfLevelWord_levelWordOfMultiset {M : Multiset ℕ} (hM : M ≠ 0) :
    multisetOfLevelWord (levelWordOfMultiset M) = M := by
  ext k
  have hlw : levelWordOfMultiset M =
      List.ofFn fun i : Fin (M.toFinset.sup id + 1) ↦ Multiset.count i.val M := by
    unfold levelWordOfMultiset
    exact ite_eq_right hM
  rw [hlw, multisetOfLevelWord_getElem]
  by_cases hk : k < (List.ofFn fun i : Fin (M.toFinset.sup id + 1) ↦
      Multiset.count i.val M).length
  · rw [dite_eq_left hk, List.getElem_ofFn]
  · rw [dite_eq_right hk, eq_comm, Multiset.count_eq_zero]
    rw [List.length_ofFn] at hk
    intro hmem
    have hle : k ≤ M.toFinset.sup id := Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hmem)
    omega

/-- Bijection between Even–Lempel `ProperWordSet t r` and `KraftMultisetSet t r` (for `2 ≤ t`). -/
noncomputable def properWordEquivKraftMultiset {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    ProperWordSet t r ≃ KraftMultisetSet t r where
  toFun w := ⟨multisetOfLevelWord w.1, by
    rcases w with ⟨w, hne, _, hsum, hrem⟩
    rw [properWordRemainder_eq_some_zero_iff ht 1 w, Nat.cast_one] at hrem
    exact ⟨(card_multisetOfLevelWord w).trans hsum, (kraftSum_multisetOfLevelWord ht w).trans hrem⟩⟩
  invFun M := ⟨levelWordOfMultiset M.1, by
    rcases M with ⟨M, hcard, hkraft⟩
    have hM_ne : M ≠ 0 := by
      intro h0
      rw [h0, Multiset.map_zero, Multiset.sum_zero] at hkraft
      norm_num at hkraft
    have hround : multisetOfLevelWord (levelWordOfMultiset M) = M :=
      multisetOfLevelWord_levelWordOfMultiset hM_ne
    have hlw : levelWordOfMultiset M =
        List.ofFn fun k : Fin (M.toFinset.sup id + 1) ↦ Multiset.count k.val M := by
      unfold levelWordOfMultiset
      exact ite_eq_right hM_ne
    have hne : levelWordOfMultiset M ≠ [] := by
      rw [hlw]
      simp only [ne_eq, List.ofFn_eq_nil_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true]
    refine ⟨hne, ?_, ?_, ?_⟩
    · have hget : (levelWordOfMultiset M).getLast hne =
          Multiset.count (M.toFinset.sup id) M := by
        revert hne
        rw [hlw]
        intro hne'
        rw [List.getLast_eq_getElem]
        simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
      rw [hget, Multiset.count_pos]
      obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image M.toFinset id
        (Multiset.toFinset_nonempty.mpr hM_ne)
      have hsup_eq : M.toFinset.sup id = m :=
        le_antisymm (Finset.sup_le fun x hx ↦ hm_max x hx) (Finset.le_sup (f := id) hm_mem)
      rw [hsup_eq]
      exact Multiset.mem_toFinset.mp hm_mem
    · rw [← card_multisetOfLevelWord, hround, hcard]
    · rw [properWordRemainder_eq_some_zero_iff ht 1, Nat.cast_one,
        ← kraftSum_multisetOfLevelWord ht, hround, hkraft]⟩
  left_inv w := by
    rcases w with ⟨w, hne, hlast, _, _⟩
    ext1
    exact levelWordOfMultiset_multisetOfLevelWord hne hlast
  right_inv M := by
    rcases M with ⟨M, _, hkraft⟩
    have hM_ne : M ≠ 0 := by
      intro h0
      rw [h0, Multiset.map_zero, Multiset.sum_zero] at hkraft
      norm_num at hkraft
    ext1
    exact multisetOfLevelWord_levelWordOfMultiset hM_ne

/-! ### 3. Bounded degree sequences (Komlós–Moser–Nemetz 1984) ↔ Proper words -/

private def wordOfDegreeChainAux (t : ℕ) : ℕ → List ℕ → List ℕ
  | u, [] => [u]
  | u, b :: rest => (u - b) :: wordOfDegreeChainAux t (t * b) rest

/-- Map a bounded degree sequence `b : List ℕ` to its Even–Lempel proper word. -/
def wordOfDegreeSeq (t : ℕ) (b : List ℕ) : List ℕ :=
  wordOfDegreeChainAux t 1 b

private def degreeChainOfWordAux (t : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | _, [_] => []
  | u, a :: a₂ :: rest => (u - a) :: degreeChainOfWordAux t (t * (u - a)) (a₂ :: rest)

/-- Map an Even–Lempel proper word `w : List ℕ` to its internal-node bounded degree sequence. -/
def degreeSeqOfWord (t : ℕ) (w : List ℕ) : List ℕ :=
  degreeChainOfWordAux t 1 w

private def IsUpperBoundedChain (t u : ℕ) : List ℕ → Prop
  | [] => True
  | b₀ :: rest => b₀ ≤ u ∧ List.IsChain (fun x y ↦ y ≤ t * x) (b₀ :: rest)

private lemma wordOfDegreeChainAux_spec {t : ℕ} (ht : 2 ≤ t) :
    ∀ (b : List ℕ) (u : ℕ), 1 ≤ u →
      (∀ x ∈ b, 1 ≤ x) →
      IsUpperBoundedChain t u b →
      ∃ hne : wordOfDegreeChainAux t u b ≠ [],
        0 < (wordOfDegreeChainAux t u b).getLast hne ∧
        (wordOfDegreeChainAux t u b).sum = u + b.sum * (t - 1) ∧
        properWordRemainder t u (wordOfDegreeChainAux t u b) = some 0 ∧
        degreeChainOfWordAux t u (wordOfDegreeChainAux t u b) = b
  | [], u, hu, _, _ => by
    refine ⟨List.cons_ne_nil u [],
      (by simp only [wordOfDegreeChainAux, List.getLast_singleton]; omega),
      (by simp only [wordOfDegreeChainAux, List.sum_singleton, List.sum_nil, zero_mul, add_zero]),
      (by simp only [wordOfDegreeChainAux, properWordRemainder_cons, properWordRemainder_nil,
        le_rfl, ↓reduceIte, tsub_self, mul_zero]),
      rfl⟩
  | b₀ :: rest, u, hu, hpos, hchain => by
    rcases hchain with ⟨hb₀_le, hch⟩
    have hb₀_pos : 1 ≤ b₀ := hpos b₀ List.mem_cons_self
    have htu_pos : 1 ≤ t * b₀ := by nlinarith
    have hpos_rest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem b₀ hx)
    have hchain_rest : IsUpperBoundedChain t (t * b₀) rest := by
      cases rest with
      | nil => trivial
      | cons b₁ rs =>
        rw [List.isChain_cons_cons] at hch
        exact hch
    rcases wordOfDegreeChainAux_spec ht rest (t * b₀) htu_pos hpos_rest hchain_rest with
      ⟨hne_r, hlast_r, hsum_r, hrem_r, hinv_r⟩
    have hne : wordOfDegreeChainAux t u (b₀ :: rest) ≠ [] := List.cons_ne_nil _ _
    refine ⟨hne, ?_, ?_, ?_, ?_⟩
    · simp only [wordOfDegreeChainAux]
      rw [List.getLast_cons hne_r]
      exact hlast_r
    · simp only [wordOfDegreeChainAux, List.sum_cons, hsum_r]
      have hsub1 : (u - b₀) + b₀ = u := Nat.sub_add_cancel hb₀_le
      have hsubt : 1 + (t - 1) = t := by omega
      calc (u - b₀) + (t * b₀ + rest.sum * (t - 1))
          = (u - b₀) + (1 + (t - 1)) * b₀ + rest.sum * (t - 1) := by rw [hsubt]; ring
        _ = ((u - b₀) + b₀) + (b₀ + rest.sum) * (t - 1) := by ring
        _ = u + (b₀ + rest.sum) * (t - 1) := by rw [hsub1]
    · simp only [wordOfDegreeChainAux, properWordRemainder_cons]
      have hle : u - b₀ ≤ u := Nat.sub_le u b₀
      have hdiff : u - (u - b₀) = b₀ := by omega
      rw [ite_eq_left hle, hdiff]
      exact hrem_r
    · simp only [wordOfDegreeChainAux]
      rcases htail_eq : wordOfDegreeChainAux t (t * b₀) rest with _ | ⟨c₁, cs⟩
      · exact absurd htail_eq hne_r
      · simp only [degreeChainOfWordAux]
        have hdiff : u - (u - b₀) = b₀ := by omega
        rw [hdiff, ← htail_eq, hinv_r]

private lemma wordKraftSum_pos_of_getLast_pos {t : ℕ} (ht : 2 ≤ t) :
    ∀ (l : List ℕ) (hne : l ≠ []), 0 < l.getLast hne → 0 < wordKraftSum t l
  | [], hne, _ => absurd rfl hne
  | [c], _, hlast => by
    simp only [List.getLast_singleton] at hlast
    simp only [wordKraftSum, zero_div, add_zero]
    exact_mod_cast hlast
  | c :: d :: ds, _, hlast => by
    unfold wordKraftSum
    have hih := wordKraftSum_pos_of_getLast_pos ht (d :: ds) (List.cons_ne_nil d ds)
      (by rw [List.getLast_cons (List.cons_ne_nil d ds)] at hlast; exact hlast)
    have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
    have hdiv_pos : 0 < wordKraftSum t (d :: ds) / (t : ℚ) := div_pos hih ht_pos
    have hc_nn : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg c
    linarith

private lemma degreeChainOfWordAux_spec {t : ℕ} (ht : 2 ≤ t) :
    ∀ (w : List ℕ) (u : ℕ) (hne : w ≠ []),
      0 < w.getLast hne →
      properWordRemainder t u w = some 0 →
      (∀ x ∈ degreeChainOfWordAux t u w, 1 ≤ x) ∧
      IsUpperBoundedChain t u (degreeChainOfWordAux t u w) ∧
      wordOfDegreeChainAux t u (degreeChainOfWordAux t u w) = w
  | [], _, hne, _, _ => absurd rfl hne
  | [a], u, _, hlast, hrem => by
    simp only [properWordRemainder_cons, properWordRemainder_nil] at hrem
    split_ifs at hrem with hau
    simp only [Option.some.injEq, mul_eq_zero] at hrem
    have hua : u = a := by omega
    subst hua
    exact ⟨fun _ hx ↦ (by simp only [degreeChainOfWordAux] at hx; nomatch hx), trivial, rfl⟩
  | a :: a₂ :: rest, u, _, hlast, hrem => by
    have hrem' := hrem
    rw [properWordRemainder_cons] at hrem'
    split_ifs at hrem' with hau
    set b₀ := u - a
    have hlast_tail : 0 < (a₂ :: rest).getLast (List.cons_ne_nil a₂ rest) := by
      rw [List.getLast_cons (List.cons_ne_nil a₂ rest)] at hlast
      exact hlast
    have hb₀_pos : 1 ≤ b₀ := by
      by_contra h0
      have hb0 : b₀ = 0 := by omega
      have htu0 : t * b₀ = 0 := by rw [hb0, mul_zero]
      rw [htu0, properWordRemainder_eq_some_zero_iff ht 0 (a₂ :: rest), Nat.cast_zero] at hrem'
      have hks_pos := wordKraftSum_pos_of_getLast_pos ht (a₂ :: rest) (List.cons_ne_nil a₂ rest)
        hlast_tail
      linarith
    rcases degreeChainOfWordAux_spec ht (a₂ :: rest) (t * b₀) (List.cons_ne_nil a₂ rest)
        hlast_tail hrem' with ⟨hpos_tail, hch_tail, hinv_tail⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [degreeChainOfWordAux, List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact hb₀_pos
      · exact hpos_tail x htail
    · simp only [degreeChainOfWordAux, IsUpperBoundedChain]
      refine ⟨Nat.sub_le u a, ?_⟩
      rcases hdeg_eq : degreeChainOfWordAux t (t * b₀) (a₂ :: rest) with _ | ⟨b₁, bs⟩
      · exact List.isChain_singleton _
      · rw [hdeg_eq] at hch_tail
        exact List.isChain_cons_cons.mpr hch_tail
    · simp only [degreeChainOfWordAux, wordOfDegreeChainAux]
      rw [hinv_tail, Nat.sub_sub_self hau]

/-- Bijection between `BoundedDegreeSeqSet t r` and `ProperWordSet t r` (for `2 ≤ t`). -/
def boundedDegreeSeqEquivProperWord {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    BoundedDegreeSeqSet t r ≃ ProperWordSet t r where
  toFun b := ⟨wordOfDegreeSeq t b.1, by
    rcases b with ⟨b, hchain, hsum⟩
    have hpos : ∀ x ∈ b, 1 ≤ x := by
      cases b with
      | nil => intro _ hx; cases hx
      | cons b₀ rest =>
        rcases hchain with ⟨rfl, hpr, _⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact le_rfl
        · exact hpr x hxr
    have hch : IsUpperBoundedChain t 1 b := by
      cases b with
      | nil => trivial
      | cons b₀ rest =>
        rcases hchain with ⟨rfl, _, hc⟩
        exact ⟨le_rfl, hc⟩
    rcases wordOfDegreeChainAux_spec ht b 1 le_rfl hpos hch with
      ⟨hne, hlast, hwsum, hrem, _⟩
    exact ⟨hne, hlast, hwsum.trans hsum, hrem⟩⟩
  invFun w := ⟨degreeSeqOfWord t w.1, by
    rcases w with ⟨w, hne, hlast, hwsum, hrem⟩
    rcases degreeChainOfWordAux_spec ht w 1 hne hlast hrem with ⟨hpos, hch, hinv⟩
    have hchain_full : IsBoundedDegreeChain t (degreeSeqOfWord t w) := by
      unfold degreeSeqOfWord
      cases hd : degreeChainOfWordAux t 1 w with
      | nil => trivial
      | cons b₀ rest =>
        rw [hd] at hpos hch
        have hb₀1 : 1 ≤ b₀ := hpos b₀ List.mem_cons_self
        have hb₀_eq : b₀ = 1 := le_antisymm hch.1 hb₀1
        exact ⟨hb₀_eq, fun x hx ↦ hpos x (List.mem_cons_of_mem b₀ hx), hch.2⟩
    rcases wordOfDegreeChainAux_spec ht (degreeSeqOfWord t w) 1 le_rfl hpos hch with
      ⟨_, _, hsum_back, _, _⟩
    change IsBoundedDegreeChain t (degreeSeqOfWord t w) ∧
      1 + (degreeSeqOfWord t w).sum * (t - 1) = r
    refine ⟨hchain_full, ?_⟩
    unfold degreeSeqOfWord at hsum_back ⊢
    rw [hinv] at hsum_back
    omega⟩
  left_inv b := by
    rcases b with ⟨b, hchain, _⟩
    ext1
    have hpos : ∀ x ∈ b, 1 ≤ x := by
      cases b with
      | nil => intro _ hx; cases hx
      | cons b₀ rest =>
        rcases hchain with ⟨rfl, hpr, _⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact le_rfl
        · exact hpr x hxr
    have hch : IsUpperBoundedChain t 1 b := by
      cases b with
      | nil => trivial
      | cons b₀ rest =>
        rcases hchain with ⟨rfl, _, hc⟩
        exact ⟨le_rfl, hc⟩
    exact (wordOfDegreeChainAux_spec ht b 1 le_rfl hpos hch).2.2.2.2
  right_inv w := by
    rcases w with ⟨w, hne, hlast, _, hrem⟩
    ext1
    exact (degreeChainOfWordAux_spec ht w 1 hne hlast hrem).2.2

/-! ### 4. Finiteness and five-way cardinality equivalences -/

private lemma boundedDegreeSeq_length_and_entry_le {t r : ℕ} (ht : 2 ≤ t) {b : List ℕ}
    (hb : b ∈ BoundedDegreeSeqSet t r) :
    b.length ≤ r ∧ ∀ x ∈ b, x ≤ r := by
  rcases hb with ⟨hchain, hsum⟩
  have hpos : ∀ x ∈ b, 1 ≤ x := by
    cases b with
    | nil => intro _ hx; cases hx
    | cons b₀ rest =>
      rcases hchain with ⟨rfl, hpr, _⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact le_rfl
      · exact hpr x hxr
  have hlen_le_sum : b.length ≤ b.sum := by
    clear hchain hsum
    induction b with
    | nil => simp
    | cons x xs ih =>
      have hx1 : 1 ≤ x := hpos x List.mem_cons_self
      have hih := ih (fun y hy ↦ hpos y (List.mem_cons_of_mem x hy))
      simp only [List.length_cons, List.sum_cons]
      omega
  have hsum_le_r : b.sum ≤ r := by
    have : 1 ≤ t - 1 := by omega
    nlinarith
  refine ⟨le_trans hlen_le_sum hsum_le_r, fun x hx ↦ le_trans (List.le_sum_of_mem hx) hsum_le_r⟩

/-- `BoundedDegreeSeqSet t r` is finite for every `t ≥ 2` and `r : ℕ`. -/
theorem finite_boundedDegreeSeqSet {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    (BoundedDegreeSeqSet t r).Finite := by
  let U : Set (List ℕ) :=
    ⋃ len ∈ Finset.range (r + 1),
      (Set.range fun f : Fin len → Fin (r + 1) ↦ List.ofFn fun i ↦ (f i).val)
  have hU_fin : U.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun len _ ↦ Set.finite_range _
  refine hU_fin.subset fun b hb ↦ ?_
  rcases boundedDegreeSeq_length_and_entry_le ht hb with ⟨hlen, hent⟩
  simp only [U, Set.mem_iUnion, Finset.mem_range, Set.mem_range]
  refine ⟨b.length, Nat.lt_succ_of_le hlen, fun i ↦ ⟨b[i.val]'(i.isLt),
    Nat.lt_succ_of_le (hent _ (List.getElem_mem i.isLt))⟩, ?_⟩
  apply List.ext_getElem
  · simp only [List.length_ofFn]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn]

/-- `UnitFractionPartitionSet t r`, `KraftMultisetSet t r`, and `ProperWordSet t r` are all finite
for `t ≥ 2`. -/
theorem finite_unitFractionPartitionSet {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    (UnitFractionPartitionSet t r).Finite := by
  have : Finite (BoundedDegreeSeqSet t r) := (finite_boundedDegreeSeqSet ht r).to_subtype
  have e : BoundedDegreeSeqSet t r ≃ UnitFractionPartitionSet t r :=
    ((boundedDegreeSeqEquivProperWord ht r).trans (properWordEquivKraftMultiset ht r)).trans
      (unitFractionEquivKraftMultiset t r).symm
  have : Finite (UnitFractionPartitionSet t r) := Finite.of_equiv _ e
  exact Set.toFinite _

/-- **Equivalence 3 & 4**: the number of Even–Lempel proper words and the number of
Komlós–Moser–Nemetz bounded degree sequences both equal `f_t(r)`. -/
theorem ncard_properWordSet_eq_fSeq {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    (ProperWordSet t r).ncard = fSeq t r := by
  rw [← ncard_unitFractionPartitionSet]
  have e : ProperWordSet t r ≃ UnitFractionPartitionSet t r :=
    (properWordEquivKraftMultiset ht r).trans (unitFractionEquivKraftMultiset t r).symm
  have : Finite (UnitFractionPartitionSet t r) :=
    (finite_unitFractionPartitionSet ht r).to_subtype
  have : Finite (ProperWordSet t r) := Finite.of_equiv _ e.symm
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

/-- **Equivalence 4**: the number of Komlós–Moser–Nemetz bounded degree sequences equals `f_t(r)`.
-/
theorem ncard_boundedDegreeSeqSet_eq_fSeq {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    (BoundedDegreeSeqSet t r).ncard = fSeq t r := by
  rw [← ncard_properWordSet_eq_fSeq ht r]
  have e := boundedDegreeSeqEquivProperWord ht r
  have : Finite (BoundedDegreeSeqSet t r) := (finite_boundedDegreeSeqSet ht r).to_subtype
  have : Finite (ProperWordSet t r) := Finite.of_equiv _ e
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

/-- `InternalDegreeSeqSet t n` has cardinality `g_t(n)` for `2 ≤ t`. -/
theorem ncard_internalDegreeSeqSet_eq_gSeq {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    (InternalDegreeSeqSet t n).ncard = gSeq t n := by
  rw [← fSeq_one_add_mul_sub_one, ← ncard_boundedDegreeSeqSet_eq_fSeq ht]
  congr 1
  ext b
  simp only [mem_internalDegreeSeqSet_iff, mem_boundedDegreeSeqSet_iff, and_congr_right_iff]
  intro _
  have : 0 < t - 1 := by omega
  constructor
  · rintro rfl; rfl
  · intro h; exact Nat.mul_right_cancel this (by omega)

/-- **Equivalence 1**: for any finite alphabet `α` of cardinality `t ≥ 2`, the number of
nonequivalent compact Huffman codes of length `r` over `α` equals `f_t(r)`
(`unit-fractions-calc-time.tex:115-116, 186-198`). -/
theorem card_nonequivCompactHuffmanCode_eq_fSeq {α : Type*} [Fintype α] {t : ℕ}
    (hcard_α : Fintype.card α = t) (ht : 2 ≤ t) (r : ℕ) :
    Nat.card (NonequivCompactHuffmanCode α r) = fSeq t r := by
  have hD : 2 ≤ Fintype.card α := hcard_α ▸ ht
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have htoKraft : ∀ C : CompactHuffmanCode α r, C.lengthMultiset ∈ KraftMultisetSet t r := by
    intro C
    refine ⟨C.card_lengthMultiset, ?_⟩
    have hreal :=
      (PaperLib.InformationTheory.isCompactPrefixFree_iff_kraft_eq_one.mp C.isCompact).2
    rw [hcard_α] at hreal
    have hrat_sum : ∀ s : Multiset ℚ, ((s.sum : ℚ) : ℝ) = (s.map fun q : ℚ ↦ (q : ℝ)).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons q s ihs => simp only [Multiset.sum_cons, Rat.cast_add, Multiset.map_cons, ihs]
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_one, ← hreal, hrat_sum, C.map_lengthMultiset, Finset.sum_eq_multiset_sum,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun c _ ↦ ?_
    simp only [Function.comp_apply, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast,
      one_div_pow]
  let toKraft : NonequivCompactHuffmanCode α r → KraftMultisetSet t r :=
    Quotient.lift (fun C ↦ ⟨C.lengthMultiset, htoKraft C⟩) fun C₁ C₂ hEq ↦ Subtype.ext hEq
  have hinj : Function.Injective toKraft := by
    intro q₁ q₂ hEq
    refine Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ h ↦ ?_) hEq
    exact Quotient.sound (congrArg Subtype.val h)
  have hsurj : Function.Surjective toKraft := by
    rintro ⟨M, hM_card, hM_kraft⟩
    let sorted := M.sort (· ≤ ·)
    have hsorted_len : sorted.length = r := by rw [Multiset.length_sort, hM_card]
    let ℓ : Fin r → ℕ := fun i ↦ sorted[i.val]'(by omega)
    have hkraft_real : (∑ i : Fin r, (1 / (Fintype.card α : ℝ)) ^ ℓ i) = 1 := by
      rw [hcard_α]
      have hperm : (sorted : Multiset ℕ) = M := Multiset.sort_eq M (· ≤ ·)
      have hlist_eq : sorted = List.ofFn ℓ := by
        apply List.ext_getElem
        · simp only [hsorted_len, List.length_ofFn]
        · intro i hi₁ hi₂; simp only [List.getElem_ofFn, ℓ]
      have hq : (∑ i : Fin r, (1 : ℚ) / (t : ℚ) ^ ℓ i) = 1 := by
        have hlhs : (∑ i : Fin r, (1 : ℚ) / (t : ℚ) ^ ℓ i) =
            (M.map fun k : ℕ ↦ (1 : ℚ) / (t : ℚ) ^ k).sum := by
          rw [← hperm, hlist_eq, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
          rfl
        rw [hlhs, hM_kraft]
      have hcast : ((∑ i : Fin r, (1 : ℚ) / (t : ℚ) ^ ℓ i : ℚ) : ℝ) = 1 := by exact_mod_cast hq
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast,
        one_div_pow] using hcast
    rcases (PaperLib.InformationTheory.exists_isCompactPrefixFree_iff_kraft_eq_one_of_two_le_card
        hD (Finset.univ : Finset (Fin r)) ℓ).mpr hkraft_real with ⟨code, hinj_c, hcomp, hlen_c⟩
    classical
    let cw : Finset (List α) := Finset.univ.image code
    have hcw_card : cw.card = r := by
      rw [Finset.card_image_of_injOn (by simpa only [Finset.coe_univ] using hinj_c),
        Finset.card_univ, Fintype.card_fin]
    have hcw_comp : PaperLib.InformationTheory.IsCompactPrefixFree (cw : Set (List α)) := by
      simpa only [cw, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hcomp
    let C : CompactHuffmanCode α r := ⟨cw, hcw_card, hcw_comp⟩
    refine ⟨Quotient.mk _ C, Subtype.ext ?_⟩
    dsimp only [toKraft, Quotient.lift_mk, C, cw]
    rw [CompactHuffmanCode.lengthMultiset_mk,
      Finset.image_val_of_injOn (by simpa only [Finset.coe_univ] using hinj_c),
      Multiset.map_map, Function.comp_def]
    have hmap_eq : (Finset.univ.val.map fun x : Fin r ↦ (code x).length) =
        (Finset.univ.val.map ℓ) :=
      Multiset.map_congr rfl fun x _ ↦ hlen_c x (Finset.mem_univ x)
    rw [hmap_eq]
    have hlist_eq : List.ofFn ℓ = sorted := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, hsorted_len]
      · intro i hi₁ hi₂; simp only [List.getElem_ofFn, ℓ]
    have hfin_eq : (List.finRange r).map ℓ = List.ofFn ℓ := by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_finRange, List.length_ofFn]
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn]
        congr 1
    have huniv_eq : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := by
      let F : Finset (Fin r) := ⟨(List.finRange r : Multiset (Fin r)), List.nodup_finRange r⟩
      have hF : (Finset.univ : Finset (Fin r)) = F := by
        ext i
        exact ⟨fun _ ↦ Finset.mem_def.mpr (Multiset.mem_coe.mpr (List.mem_finRange i)),
          fun _ ↦ Finset.mem_univ i⟩
      exact congrArg Finset.val hF
    have hval : (Finset.univ : Finset (Fin r)).val.map ℓ = (List.ofFn ℓ : Multiset ℕ) := by
      rw [huniv_eq, Multiset.map_coe, hfin_eq]
    rw [hval, hlist_eq]
    exact Multiset.sort_eq M (· ≤ ·)
  have e : NonequivCompactHuffmanCode α r ≃ UnitFractionPartitionSet t r :=
    (Equiv.ofBijective toKraft ⟨hinj, hsurj⟩).trans (unitFractionEquivKraftMultiset t r).symm
  have : Finite (UnitFractionPartitionSet t r) :=
    (finite_unitFractionPartitionSet ht r).to_subtype
  have : Finite (NonequivCompactHuffmanCode α r) := Finite.of_equiv _ e.symm
  rw [← ncard_unitFractionPartitionSet, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

/-! ### 5. Complete rooted `t`-ary trees / level-greedy trees (`Equivalence 2`) -/

private def treeMaxDepth {t : ℕ} : CompleteTAryTree t → ℕ
  | .leaf => 0
  | .node children => (Finset.univ.sup fun i : Fin t ↦ treeMaxDepth (children i)) + 1

private lemma leavesAtLevel_eq_zero_of_gt {t : ℕ} (T : CompleteTAryTree t) {d : ℕ}
    (hd : treeMaxDepth T < d) : T.leavesAtLevel d = 0 := by
  induction T generalizing d with
  | leaf =>
    rcases d with _ | d
    · omega
    · rfl
  | node children ih =>
    rcases d with _ | d
    · omega
    · simp only [treeMaxDepth, Nat.add_lt_add_iff_right] at hd
      rw [CompleteTAryTree.leavesAtLevel_node_succ]
      exact Finset.sum_eq_zero fun i _ ↦
        ih i (lt_of_le_of_lt (Finset.le_sup (f := fun j ↦ treeMaxDepth (children j))
          (Finset.mem_univ i)) hd)

private lemma sum_leavesAtLevel_eq_leafCount {t : ℕ} (T : CompleteTAryTree t) {D : ℕ}
    (hD : treeMaxDepth T ≤ D) :
    (∑ d ∈ Finset.range (D + 1), T.leavesAtLevel d) = T.leafCount := by
  induction T generalizing D with
  | leaf =>
    rw [Finset.sum_range_succ']
    simp only [CompleteTAryTree.leavesAtLevel_leaf_succ, CompleteTAryTree.leavesAtLevel_leaf_zero,
      Finset.sum_const_zero, zero_add, CompleteTAryTree.leafCount_leaf]
  | node children ih =>
    rcases D with _ | D
    · simp only [treeMaxDepth] at hD; omega
    · simp only [treeMaxDepth, Nat.add_le_add_iff_right] at hD
      rw [Finset.sum_range_succ']
      simp only [CompleteTAryTree.leavesAtLevel_node_succ,
        CompleteTAryTree.leavesAtLevel_node_zero, add_zero, CompleteTAryTree.leafCount_node]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact ih i (le_trans (Finset.le_sup (f := fun j ↦ treeMaxDepth (children j))
        (Finset.mem_univ i)) hD)

private lemma kraftSum_leavesAtLevel_eq_one {t : ℕ} (ht : 2 ≤ t) (T : CompleteTAryTree t) {D : ℕ}
    (hD : treeMaxDepth T ≤ D) :
    (∑ d ∈ Finset.range (D + 1), (T.leavesAtLevel d : ℚ) / (t : ℚ) ^ d) = 1 := by
  have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  induction T generalizing D with
  | leaf =>
    rw [Finset.sum_range_succ']
    simp only [CompleteTAryTree.leavesAtLevel_leaf_succ, CompleteTAryTree.leavesAtLevel_leaf_zero,
      Nat.cast_zero, zero_div, Finset.sum_const_zero, Nat.cast_one, pow_zero, div_one, zero_add]
  | node children ih =>
    rcases D with _ | D
    · simp only [treeMaxDepth] at hD; omega
    · simp only [treeMaxDepth, Nat.add_le_add_iff_right] at hD
      rw [Finset.sum_range_succ']
      simp only [CompleteTAryTree.leavesAtLevel_node_succ,
        CompleteTAryTree.leavesAtLevel_node_zero, Nat.cast_zero, zero_div, add_zero, Nat.cast_sum]
      have hpull : (∑ k ∈ Finset.range (D + 1),
          (∑ i : Fin t, ((children i).leavesAtLevel k : ℚ)) / (t : ℚ) ^ (k + 1)) =
          ((1 : ℚ) / (t : ℚ)) * ∑ i : Fin t,
            ∑ k ∈ Finset.range (D + 1), ((children i).leavesAtLevel k : ℚ) / (t : ℚ) ^ k := by
        symm
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← div_eq_mul_inv, div_mul_div_comm, one_mul, pow_succ']
      rw [hpull]
      have hall1 : (∑ i : Fin t,
          ∑ k ∈ Finset.range (D + 1), ((children i).leavesAtLevel k : ℚ) / (t : ℚ) ^ k) =
          (t : ℚ) := by
        calc (∑ i : Fin t,
                ∑ k ∈ Finset.range (D + 1), ((children i).leavesAtLevel k : ℚ) / (t : ℚ) ^ k)
            = ∑ _i : Fin t, (1 : ℚ) := Finset.sum_congr rfl fun i _ ↦
                ih i (le_trans (Finset.le_sup (f := fun j ↦ treeMaxDepth (children j))
                  (Finset.mem_univ i)) hD)
          _ = (t : ℚ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
      rw [hall1, one_div_mul_cancel ht_ne]

private lemma forest_child_lt {t b m c : ℕ} (hm : m < b) (hc : c < t) :
    m * t + c < t * b := by
  have h1 : (m + 1) * t ≤ b * t := Nat.mul_le_mul_right t hm
  nlinarith

private def buildLevelGreedyForest (t : ℕ) : (u : ℕ) → List ℕ → (Fin u → CompleteTAryTree t)
  | u, [] => fun _ ↦ .leaf
  | u, b :: rest =>
    let childForest := buildLevelGreedyForest t (t * b) rest
    fun idx ↦
      if h : idx.val < u - b then .leaf
      else
        .node fun c : Fin t ↦
          childForest ⟨(idx.val - (u - b)) * t + c.val, forest_child_lt (by omega) c.isLt⟩

private lemma sum_buildLevelGreedyForest_leavesAtLevel {t : ℕ} (ht : 1 ≤ t) :
    ∀ (bs : List ℕ) (u : ℕ),
      IsUpperBoundedChain t u bs →
      ∀ d : ℕ,
        (∑ idx : Fin u, (buildLevelGreedyForest t u bs idx).leavesAtLevel d) =
          if h : d < (wordOfDegreeChainAux t u bs).length then
            (wordOfDegreeChainAux t u bs)[d]
          else 0
  | [], u, _, d => by
    rcases d with _ | d
    · simp only [buildLevelGreedyForest, CompleteTAryTree.leavesAtLevel, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, wordOfDegreeChainAux,
        List.length_singleton, zero_lt_one, ↓reduceDIte, List.getElem_singleton]
    · simp only [buildLevelGreedyForest, CompleteTAryTree.leavesAtLevel, Finset.sum_const_zero,
        wordOfDegreeChainAux, List.length_singleton,
          Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le d)),
        ↓reduceDIte]
  | b :: rest, u, hch, d => by
    rcases hch with ⟨hb_le, hchain⟩
    have hch_rest : IsUpperBoundedChain t (t * b) rest := by
      cases rest with
      | nil => trivial
      | cons b₁ rs => exact List.isChain_cons_cons.mp hchain
    rcases d with _ | d
    · simp only [buildLevelGreedyForest, wordOfDegreeChainAux, List.length_cons,
        Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      have hcard_lt : (Finset.univ.filter fun idx : Fin u ↦ idx.val < u - b).card = u - b := by
        let emb : Fin (u - b) ↪ Fin u := ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦
          Fin.ext (Fin.mk.inj h)⟩
        have heq : (Finset.univ.filter fun idx : Fin u ↦ idx.val < u - b) =
            Finset.univ.map emb := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          exact ⟨fun h ↦ ⟨⟨idx.val, h⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.isLt⟩
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      calc (∑ idx : Fin u,
              (if h : idx.val < u - b then CompleteTAryTree.leaf
               else .node fun c : Fin t ↦ _).leavesAtLevel 0)
          = ∑ idx : Fin u, if idx.val < u - b then 1 else 0 := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            split_ifs <;> rfl
        _ = u - b := by rw [Finset.sum_boole, Nat.cast_id, hcard_lt]
    · have hrhs : (if h : d + 1 < (wordOfDegreeChainAux t u (b :: rest)).length then
          (wordOfDegreeChainAux t u (b :: rest))[d + 1] else 0) =
          if h : d < (wordOfDegreeChainAux t (t * b) rest).length then
            (wordOfDegreeChainAux t (t * b) rest)[d] else 0 := by
        by_cases hd : d < (wordOfDegreeChainAux t (t * b) rest).length
        · have hd1 : d + 1 < (wordOfDegreeChainAux t u (b :: rest)).length := by
            simp only [wordOfDegreeChainAux, List.length_cons]
            omega
          rw [dite_eq_left hd1, dite_eq_left hd]
          simp only [wordOfDegreeChainAux, List.getElem_cons_succ]
        · have hd1 : ¬ (d + 1 < (wordOfDegreeChainAux t u (b :: rest)).length) := by
            simp only [wordOfDegreeChainAux, List.length_cons]
            omega
          rw [dite_eq_right hd1, dite_eq_right hd]
      rw [hrhs, ← sum_buildLevelGreedyForest_leavesAtLevel ht rest (t * b) hch_rest d]
      simp only [buildLevelGreedyForest]
      set F := fun k : Fin (t * b) ↦ (buildLevelGreedyForest t (t * b) rest k).leavesAtLevel d
      have hsplit : (∑ idx : Fin u,
          (if h : idx.val < u - b then CompleteTAryTree.leaf
           else CompleteTAryTree.node fun c : Fin t ↦
             buildLevelGreedyForest t (t * b) rest
               ⟨(idx.val - (u - b)) * t + c.val, forest_child_lt (by omega) c.isLt⟩).leavesAtLevel
            (d + 1)) =
          ∑ j : Fin b, ∑ c : Fin t, F ⟨j.val * t + c.val, forest_child_lt j.isLt c.isLt⟩ := by
        have hzero_left : (∑ idx : Fin u,
            if h : idx.val < u - b then 0
            else ∑ c : Fin t,
              F ⟨(idx.val - (u - b)) * t + c.val, forest_child_lt (by omega) c.isLt⟩) =
            ∑ j : Fin b, ∑ c : Fin t, F ⟨j.val * t + c.val, forest_child_lt j.isLt c.isLt⟩ := by
          let embR : Fin b ↪ Fin u := ⟨fun j ↦ ⟨(u - b) + j.val, by omega⟩, fun i j h ↦
            Fin.ext (by have := Fin.mk.inj h; omega)⟩
          have hembR : ∀ j : Fin b, (embR j).val = (u - b) + j.val := fun _ ↦ rfl
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin u ↦ idx.val < u -
            b)]
          have h1 : (∑ x ∈ Finset.univ.filter (fun idx : Fin u ↦ idx.val < u - b),
              if h : x.val < u - b then 0
              else ∑ c : Fin t,
                F ⟨(x.val - (u - b)) * t + c.val, forest_child_lt (by omega) c.isLt⟩) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ dite_eq_left (Finset.mem_filter.mp hx).2
          rw [h1, zero_add]
          have hset : (Finset.univ.filter fun idx : Fin u ↦ ¬ idx.val < u - b) =
              Finset.univ.map embR := by
            ext idx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_map]
            exact ⟨fun h ↦ ⟨⟨idx.val - (u - b), by omega⟩,
                Fin.ext (by rw [hembR]; dsimp only; omega)⟩,
              by rintro ⟨j, rfl⟩; rw [hembR]; omega⟩
          rw [hset, Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnot : ¬ ((embR j).val < u - b) := by
            rw [hembR]; omega
          rw [dite_eq_right hnot]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hsub : (embR j).val - (u - b) = j.val := by
            rw [hembR]; omega
          congr 1
          ext
          dsimp only
          rw [hsub]
        rw [← hzero_left]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        split_ifs with h <;> rfl
      rw [hsplit]
      let prodEquiv : Fin b × Fin t ≃ Fin (t * b) := {
        toFun := fun ⟨j, c⟩ ↦ ⟨j.val * t + c.val, forest_child_lt j.isLt c.isLt⟩
        invFun := fun k ↦ (⟨k.val / t, by
          rw [Nat.div_lt_iff_lt_mul ht, mul_comm b t]; exact k.isLt⟩,
          ⟨k.val % t, Nat.mod_lt _ ht⟩)
        left_inv := fun ⟨j, c⟩ ↦ by
          ext
          · dsimp only
            rw [mul_comm j.val t, Nat.mul_add_div ht, Nat.div_eq_zero_iff.mpr (Or.inr c.isLt),
              add_zero]
          · dsimp only
            rw [mul_comm j.val t, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
        right_inv := fun k ↦ by
          ext
          dsimp only
          have := Nat.div_add_mod k.val t
          nlinarith
      }
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv prodEquiv (fun p ↦ F (prodEquiv p)) F fun _ ↦ rfl

/-- **Equivalence 2**: for `t ≥ 2`, the number of nonequivalent complete rooted `t`-ary trees
(level-greedy trees) with `r` leaves equals `f_t(r)` (`unit-fractions-calc-time.tex:117-118, 180`).
-/
theorem card_nonequivCompleteTAryTree_eq_fSeq {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    Nat.card (NonequivCompleteTAryTree t r) = fSeq t r := by
  have ht1 : 1 ≤ t := by omega
  let treeMultiset : CompleteTAryTree t → Multiset ℕ := fun T ↦
    multisetOfLevelWord (List.ofFn fun d : Fin (treeMaxDepth T + 1) ↦ T.leavesAtLevel d.val)
  have hcount_treeMultiset : ∀ (T : CompleteTAryTree t) (d : ℕ),
      Multiset.count d (treeMultiset T) = T.leavesAtLevel d := by
    intro T d
    dsimp only [treeMultiset]
    rw [multisetOfLevelWord_getElem]
    by_cases hd : d < (List.ofFn fun i : Fin (treeMaxDepth T + 1) ↦ T.leavesAtLevel i.val).length
    · rw [dite_eq_left hd, List.getElem_ofFn]
    · rw [dite_eq_right hd, eq_comm]
      rw [List.length_ofFn] at hd
      exact leavesAtLevel_eq_zero_of_gt T (by omega)
  have htoKraft : ∀ T : SizedCompleteTAryTree t r, treeMultiset T.tree ∈ KraftMultisetSet t r := by
    intro T
    refine ⟨?_, ?_⟩
    · dsimp only [treeMultiset]
      rw [card_multisetOfLevelWord, List.sum_ofFn, Fin.sum_univ_eq_sum_range,
        sum_leavesAtLevel_eq_leafCount T.tree le_rfl, T.leafCount_eq]
    · dsimp only [treeMultiset]
      rw [kraftSum_multisetOfLevelWord ht]
      set D := treeMaxDepth T.tree
      have hwk : ∀ m : ℕ, (f : ℕ → ℕ) →
          wordKraftSum t (List.ofFn fun i : Fin m ↦ f i.val) =
            ∑ k ∈ Finset.range m, (f k : ℚ) / (t : ℚ) ^ k := by
        intro m
        induction m with
        | zero => intro _; simp [wordKraftSum]
        | succ m ihm =>
          intro f
          rw [List.ofFn_succ, wordKraftSum]
          simp only [Fin.val_zero, Fin.val_succ]
          rw [ihm (fun k ↦ f (k + 1)), Finset.sum_range_succ',
            pow_zero, div_one, add_comm]
          congr 1
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← div_eq_mul_inv, div_div, ← pow_succ]
      rw [hwk (D + 1) T.tree.leavesAtLevel]
      exact kraftSum_leavesAtLevel_eq_one ht T.tree le_rfl
  let toKraft : NonequivCompleteTAryTree t r → KraftMultisetSet t r :=
    Quotient.lift (fun T ↦ ⟨treeMultiset T.tree, htoKraft T⟩) fun T₁ T₂ hEq ↦ by
      apply Subtype.ext
      ext d
      rw [hcount_treeMultiset, hcount_treeMultiset, hEq]
  have hinj : Function.Injective toKraft := by
    intro q₁ q₂ hEq
    refine Quotient.inductionOn₂ q₁ q₂ (fun T₁ T₂ h ↦ ?_) hEq
    apply Quotient.sound
    funext d
    have hcnt := congrArg (fun s ↦ Multiset.count d s.val) h
    dsimp only [toKraft, Quotient.lift_mk] at hcnt
    simpa only [hcount_treeMultiset] using hcnt
  have hsurj : Function.Surjective toKraft := by
    intro M
    let b := ((boundedDegreeSeqEquivProperWord ht r).symm
      ((properWordEquivKraftMultiset ht r).symm M))
    have hch : IsUpperBoundedChain t 1 b.1 := by
      rcases b with ⟨bs, hchain, _⟩
      cases bs with
      | nil => trivial
      | cons b₀ rest =>
        rcases hchain with ⟨rfl, _, hc⟩
        exact ⟨le_rfl, hc⟩
    let T₀ : CompleteTAryTree t := buildLevelGreedyForest t 1 b.1 0
    have hT₀_level : ∀ d : ℕ, T₀.leavesAtLevel d =
        if h : d < (wordOfDegreeSeq t b.1).length then (wordOfDegreeSeq t b.1)[d] else 0 := by
      intro d
      have hsum := sum_buildLevelGreedyForest_leavesAtLevel ht1 b.1 1 hch d
      rw [Fin.sum_univ_one] at hsum
      exact hsum
    have hT₀_leafCount : T₀.leafCount = r := by
      rw [← sum_leavesAtLevel_eq_leafCount T₀ (D :=
        max (treeMaxDepth T₀) (wordOfDegreeSeq t b.1).length)
        (le_max_left _ _)]
      set W := wordOfDegreeSeq t b.1
      have hW_len : W.length ≤ max (treeMaxDepth T₀) W.length + 1 :=
        Nat.le_succ_of_le (le_max_right _ _)
      rw [← Finset.sum_subset (Finset.range_mono hW_len)]
      · have hW_ofFn : W = List.ofFn (fun i : Fin W.length ↦ W[i.val]) := by
          apply List.ext_getElem
          · simp only [List.length_ofFn]
          · intro i hi₁ hi₂; simp only [List.getElem_ofFn]
        have hsum_W : (∑ x ∈ Finset.range W.length, T₀.leavesAtLevel x) = W.sum := by
          rw [← Fin.sum_univ_eq_sum_range T₀.leavesAtLevel]
          conv_rhs => rw [hW_ofFn, List.sum_ofFn]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hT₀_level i.val, dite_eq_left i.isLt]
        rw [hsum_W]
        rcases (boundedDegreeSeqEquivProperWord ht r b).2 with ⟨_, _, hWsum, _⟩
        exact hWsum
      · intro d _ hd_not
        rw [Finset.mem_range] at hd_not
        rw [hT₀_level d, dite_eq_right hd_not]
    refine ⟨Quotient.mk _ ⟨T₀, hT₀_leafCount⟩, Subtype.ext ?_⟩
    ext d
    dsimp only [toKraft, Quotient.lift_mk]
    rw [hcount_treeMultiset, hT₀_level]
    have hM_back : multisetOfLevelWord (wordOfDegreeSeq t b.1) = M.1 := by
      change ((properWordEquivKraftMultiset ht r) ((boundedDegreeSeqEquivProperWord ht r) b)).1 =
        M.1
      simp only [b, Equiv.apply_symm_apply]
    rw [← hM_back, multisetOfLevelWord_getElem]
  have e : NonequivCompleteTAryTree t r ≃ UnitFractionPartitionSet t r :=
    (Equiv.ofBijective toKraft ⟨hinj, hsurj⟩).trans (unitFractionEquivKraftMultiset t r).symm
  have : Finite (UnitFractionPartitionSet t r) :=
    (finite_unitFractionPartitionSet ht r).to_subtype
  have : Finite (NonequivCompleteTAryTree t r) := Finite.of_equiv _ e.symm
  rw [← ncard_unitFractionPartitionSet, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

/-- **Five-Way Combinatorial Equivalence Theorem (`Abstract` & `Section 1`,
`unit-fractions-calc-time.tex:112-127, 174-198`)**: for every alphabet `α` of size `t ≥ 2` and every
`r : ℕ`, all five counting problems yield the exact same integer `f_t(r)`. -/
theorem five_counting_problems_eq {α : Type*} [Fintype α] {t : ℕ}
    (hcard_α : Fintype.card α = t) (ht : 2 ≤ t) (r : ℕ) :
    Nat.card (NonequivCompactHuffmanCode α r) = fSeq t r ∧
    Nat.card (NonequivCompleteTAryTree t r) = fSeq t r ∧
    (ProperWordSet t r).ncard = fSeq t r ∧
    (BoundedDegreeSeqSet t r).ncard = fSeq t r ∧
    (UnitFractionPartitionSet t r).ncard = fSeq t r :=
  ⟨card_nonequivCompactHuffmanCode_eq_fSeq hcard_α ht r,
   card_nonequivCompleteTAryTree_eq_fSeq ht r,
   ncard_properWordSet_eq_fSeq ht r,
   ncard_boundedDegreeSeqSet_eq_fSeq ht r,
   ncard_unitFractionPartitionSet t r⟩

end Papers.arxiv_1901_11343
