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

public import Papers.arxiv_1903_03755.HuffmanProperties

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Full $D$-ary Tree $T_U(m)$, Lemma 1, and Remark 2

This module constructs the balanced full $D$-ary code tree $T_U(m)$ of depth $m$, proves
Lemma 1 characterizing when $T_U(m)$ is a Huffman tree for a
positive PMF $P \in \mathcal{P}_{D^m}$, establishes Hwang's majorization inequality
$\mathcal{L}_D(P) \le \mathcal{L}_D(Q)$ for $Q \preceq P$, and deduces Remark 2 of
`arXiv:1903.03755v1`.

## Main declarations

- `Papers.arxiv_1903_03755.CodeTree.relabelLeaves`: leaf-bijection relabeling of a `CodeTree`.
- `Papers.arxiv_1903_03755.baseDWord`, `Papers.arxiv_1903_03755.baseDVal`: base-$D$ word
  encoding and decoding on `Fin (D ^ m)`.
- `Papers.arxiv_1903_03755.fullCodeTree`: the balanced $D$-ary tree $T_U(m)$ with $D^m$ leaves
  at level $m$.
- `Papers.arxiv_1903_03755.exists_huffmanTree_fullCodeTree_iff`: Lemma 1.
- `Papers.arxiv_1903_03755.minExpectedLength_le_of_le`: Hwang's majorization inequality.
- `Papers.arxiv_1903_03755.isPointOfMax_of_pow_of_tail_ge`: Remark 2.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Lemma 1: `exists_huffmanTree_fullCodeTree_iff`.
- Remark 2: `isPointOfMax_of_pow_of_tail_ge`.
- Sections 1 and 3 majorization inequality (`\cite{Hwang}`): `minExpectedLength_le_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Leaf relabeling of a `CodeTree` -/

/-- Relabel the leaves of a `CodeTree D n` by a permutation `σ : Fin n ≃ Fin n`, keeping the
underlying node set unchanged. -/
def CodeTree.relabelLeaves {D n : ℕ} (T : CodeTree D n) (σ : Fin n ≃ Fin n) : CodeTree D n where
  nodes := T.nodes
  root_mem := T.root_mem
  prefix_closed := T.prefix_closed
  leaf := σ.toEmbedding.trans T.leaf
  leaf_isLeaf i := T.leaf_isLeaf (σ i)
  isLeaf_mem_range v hv hno := by
    obtain ⟨j, hj⟩ := T.isLeaf_mem_range v hv hno
    exact ⟨σ.symm j, by simp [hj]⟩

@[simp]
lemma CodeTree.relabelLeaves_nodes {D n : ℕ} (T : CodeTree D n) (σ : Fin n ≃ Fin n) :
    (T.relabelLeaves σ).nodes = T.nodes := rfl

@[simp]
lemma CodeTree.relabelLeaves_leaf {D n : ℕ} (T : CodeTree D n) (σ : Fin n ≃ Fin n) (i : Fin n) :
    (T.relabelLeaves σ).leaf i = T.leaf (σ i) := rfl

/-- Leaf relabeling preserves the children set of every node. -/
lemma CodeTree.relabelLeaves_children {D n : ℕ} (T : CodeTree D n) (σ : Fin n ≃ Fin n)
    (v : List (Fin D)) :
    (T.relabelLeaves σ).children v = T.children v := rfl

/-- Leaf relabeling preserves internal-node membership. -/
lemma CodeTree.relabelLeaves_isInternal {D n : ℕ} (T : CodeTree D n) (σ : Fin n ≃ Fin n)
    (v : List (Fin D)) :
    (T.relabelLeaves σ).isInternal v ↔ T.isInternal v := Iff.rfl

/-- Leaf relabeling preserves the nondecreasing codeword length sequence. -/
lemma CodeTree.relabelLeaves_lengthSeq {D n : ℕ} (T : CodeTree D n) (σ : Fin n ≃ Fin n) :
    (T.relabelLeaves σ).lengthSeq = T.lengthSeq := by
  ext idx
  let f : Fin n → ℕ := fun i ↦ (T.leaf i).length
  let g : Fin n → ℕ := fun i ↦ ((T.relabelLeaves σ).leaf i).length
  let τ : Equiv.Perm (Fin n) := (Tuple.sort g).trans σ
  have hcomp : f ∘ τ = g ∘ Tuple.sort g := rfl
  have hmono : Monotone (f ∘ τ) := by
    rw [hcomp]
    exact Tuple.monotone_sort g
  have huniq := Tuple.unique_monotone (f := f) (σ := τ) hmono (Tuple.monotone_sort f)
  have hval := congrFun (hcomp.symm.trans huniq) idx
  exact hval

/-! ### Base-$D$ full tree $T_U(m)$ -/

/-- Base-$D$ word of length `m` representing `k < D ^ m` from most significant to least significant
digit (left-to-right lexicographic order). -/
def baseDWord (D : ℕ) (hD : 2 ≤ D) : (m : ℕ) → Fin (D ^ m) → List (Fin D)
  | 0, _ => []
  | m + 1, k =>
    let q : Fin D := ⟨k.1 / D ^ m, Nat.div_lt_of_lt_mul (by simpa [pow_succ] using k.2)⟩
    let r : Fin (D ^ m) := ⟨k.1 % D ^ m, Nat.mod_lt _ (pow_pos (Nat.zero_lt_of_lt hD) m)⟩
    q :: baseDWord D hD m r

@[simp]
lemma baseDWord_length (D : ℕ) (hD : 2 ≤ D) :
    ∀ (m : ℕ) (k : Fin (D ^ m)), (baseDWord D hD m k).length = m
  | 0, _ => rfl
  | m + 1, k => by
    simp only [baseDWord, List.length_cons, baseDWord_length D hD m]

/-- Equality of `baseDWord` across equal bit-widths with matching values. -/
lemma baseDWord_eq_of_length_eq {D : ℕ} (hD : 2 ≤ D) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (k₁ : Fin (D ^ m₁)) (k₂ : Fin (D ^ m₂)) (hk : k₁.1 = k₂.1) :
    baseDWord D hD m₁ k₁ = baseDWord D hD m₂ k₂ := by
  subst hm
  congr 1
  exact Fin.ext hk

/-- Inverse of `baseDWord`: base-$D$ integer value of a word `w : List (Fin D)`. -/
def baseDVal (D : ℕ) : List (Fin D) → ℕ
  | [] => 0
  | a :: t => a.1 * D ^ t.length + baseDVal D t

/-- The base-$D$ value of any word `w` is strictly less than `D ^ w.length`. -/
lemma baseDVal_lt (D : ℕ) (hD : 2 ≤ D) :
    ∀ (w : List (Fin D)), baseDVal D w < D ^ w.length
  | [] => by simp [baseDVal]
  | a :: t => by
    simp only [baseDVal, List.length_cons, pow_succ']
    have ha : a.1 + 1 ≤ D := a.2
    have ht := baseDVal_lt D hD t
    have hmul : (a.1 + 1) * D ^ t.length ≤ D * D ^ t.length :=
      Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, one_mul] at hmul
    omega

/-- Decoding `baseDWord D hD m k` with `baseDVal` recovers `k.1`. -/
lemma baseDVal_baseDWord (D : ℕ) (hD : 2 ≤ D) :
    ∀ (m : ℕ) (k : Fin (D ^ m)), baseDVal D (baseDWord D hD m k) = k.1
  | 0, k => by
    have hk := k.2
    simp only [pow_zero] at hk
    simp only [baseDWord, baseDVal]
    omega
  | m + 1, k => by
    simp only [baseDWord, baseDVal, baseDWord_length, baseDVal_baseDWord D hD m]
    exact Nat.div_add_mod' k.1 (D ^ m)

/-- Encoding `baseDVal D w` at length `w.length` recovers `w`. -/
lemma baseDWord_baseDVal (D : ℕ) (hD : 2 ≤ D) :
    ∀ (w : List (Fin D)),
      baseDWord D hD w.length ⟨baseDVal D w, baseDVal_lt D hD w⟩ = w
  | [] => rfl
  | a :: t => by
    simp only [List.length_cons, baseDWord, baseDVal]
    have hdiv : (a.1 * D ^ t.length + baseDVal D t) / D ^ t.length = a.1 := by
      rw [Nat.mul_comm a.1, Nat.mul_add_div (pow_pos (Nat.zero_lt_of_lt hD) t.length),
        Nat.div_eq_of_lt (baseDVal_lt D hD t), add_zero]
    have hmod : (a.1 * D ^ t.length + baseDVal D t) % D ^ t.length = baseDVal D t := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (baseDVal_lt D hD t)]
    congr 1
    · exact Fin.ext hdiv
    · have hr : (⟨(a.1 * D ^ t.length + baseDVal D t) % D ^ t.length,
          Nat.mod_lt _ (pow_pos (Nat.zero_lt_of_lt hD) t.length)⟩ : Fin (D ^ t.length)) =
          ⟨baseDVal D t, baseDVal_lt D hD t⟩ := Fin.ext hmod
      rw [hr]
      exact baseDWord_baseDVal D hD t

/-- `baseDWord D hD m` is injective on `Fin (D ^ m)`. -/
lemma baseDWord_injective (D : ℕ) (hD : 2 ≤ D) (m : ℕ) :
    Function.Injective (baseDWord D hD m) := by
  intro k₁ k₂ h
  have h1 := congrArg (baseDVal D) h
  rw [baseDVal_baseDWord, baseDVal_baseDWord] at h1
  exact Fin.ext h1

/-- Multiplicative decomposition of `baseDVal` under word concatenation. -/
lemma baseDVal_append (D : ℕ) :
    ∀ (u t : List (Fin D)), baseDVal D (u ++ t) = baseDVal D u * D ^ t.length + baseDVal D t
  | [], t => by simp [baseDVal]
  | a :: u, t => by
    simp only [List.cons_append, baseDVal, List.length_append, baseDVal_append D u t, pow_add]
    ring

/-- Appending digit `a` shifts the `baseDWord` index by `u.1 * D + a.1`. -/
lemma baseDWord_append_singleton (D : ℕ) (hD : 2 ≤ D) (r : ℕ) (u : Fin (D ^ r)) (a : Fin D) :
    baseDWord D hD r u ++ [a] =
      baseDWord D hD (r + 1) ⟨u.1 * D + a.1, by
        have hu : u.1 + 1 ≤ D ^ r := u.2
        have ha : a.1 < D := a.2
        rw [pow_succ]
        have hmul : (u.1 + 1) * D ≤ D ^ r * D := Nat.mul_le_mul_right D hu
        rw [Nat.add_mul, one_mul] at hmul
        omega⟩ := by
  have hlen : (baseDWord D hD r u ++ [a]).length = r + 1 := by simp
  have hval : baseDVal D (baseDWord D hD r u ++ [a]) = u.1 * D + a.1 := by
    rw [baseDVal_append, baseDVal_baseDWord]
    simp [baseDVal]
  have hw := baseDWord_baseDVal D hD (baseDWord D hD r u ++ [a])
  have hcast := baseDWord_eq_of_length_eq hD hlen
    ⟨baseDVal D (baseDWord D hD r u ++ [a]), baseDVal_lt D hD _⟩
    ⟨u.1 * D + a.1, by
      have hu : u.1 + 1 ≤ D ^ r := u.2
      have ha : a.1 < D := a.2
      rw [pow_succ]
      have hmul : (u.1 + 1) * D ≤ D ^ r * D := Nat.mul_le_mul_right D hu
      rw [Nat.add_mul, one_mul] at hmul
      omega⟩ hval
  exact hw.symm.trans hcast

/-- Dropping the last digit of `baseDWord D hD (r + 1) k` gives
`baseDWord D hD r ⟨k.1 / D, _⟩`. -/
lemma baseDWord_dropLast (D : ℕ) (hD : 2 ≤ D) (r : ℕ) (k : Fin (D ^ (r + 1))) :
    (baseDWord D hD (r + 1) k).dropLast =
      baseDWord D hD r ⟨k.1 / D, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using k.2)⟩ := by
  let u : Fin (D ^ r) := ⟨k.1 / D, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using k.2)⟩
  let a : Fin D := ⟨k.1 % D, Nat.mod_lt _ (Nat.zero_lt_of_lt hD)⟩
  have hk_eq : (⟨u.1 * D + a.1, by
      have hu : u.1 + 1 ≤ D ^ r := u.2
      rw [pow_succ]
      have hmul : (u.1 + 1) * D ≤ D ^ r * D := Nat.mul_le_mul_right D hu
      rw [Nat.add_mul, one_mul] at hmul
      have ha := a.2
      omega⟩ : Fin (D ^ (r + 1))) = k := Fin.ext (Nat.div_add_mod' k.1 D)
  have happ := baseDWord_append_singleton D hD r u a
  rw [hk_eq] at happ
  simp [← happ]
  rfl

lemma baseDWord_prefix_iff (D : ℕ) (hD : 2 ≤ D) {r m : ℕ} (hrm : r ≤ m)
    (u : Fin (D ^ r)) (k : Fin (D ^ m)) :
    baseDWord D hD r u <+: baseDWord D hD m k ↔
      u.1 * D ^ (m - r) ≤ k.1 ∧ k.1 < (u.1 + 1) * D ^ (m - r) := by
  constructor
  · rintro ⟨t, ht⟩
    have ht_len : t.length = m - r := by
      have := congrArg List.length ht
      simp only [List.length_append, baseDWord_length] at this
      omega
    have hval := congrArg (baseDVal D) ht
    rw [baseDVal_append, baseDVal_baseDWord, baseDVal_baseDWord, ht_len] at hval
    have ht_lt := baseDVal_lt D hD t
    rw [ht_len] at ht_lt
    have hmul : (u.1 + 1) * D ^ (m - r) = u.1 * D ^ (m - r) + D ^ (m - r) := by ring
    omega
  · rintro ⟨hlo, hhi⟩
    have hdiff_lt : k.1 - u.1 * D ^ (m - r) < D ^ (m - r) := by
      have hmul : (u.1 + 1) * D ^ (m - r) = u.1 * D ^ (m - r) + D ^ (m - r) := by ring
      omega
    let t := baseDWord D hD (m - r) ⟨k.1 - u.1 * D ^ (m - r), hdiff_lt⟩
    refine ⟨t, ?_⟩
    have ht_len : t.length = m - r := baseDWord_length D hD (m - r) _
    have hlen_tot : (baseDWord D hD r u ++ t).length = m := by
      simp only [List.length_append, baseDWord_length, ht_len]; omega
    have hval_tot : baseDVal D (baseDWord D hD r u ++ t) = k.1 := by
      rw [baseDVal_append, baseDVal_baseDWord, ht_len]
      simp only [t, baseDVal_baseDWord]
      omega
    have hw := baseDWord_baseDVal D hD (baseDWord D hD r u ++ t)
    have hcast := baseDWord_eq_of_length_eq hD hlen_tot
      ⟨baseDVal D (baseDWord D hD r u ++ t), baseDVal_lt D hD _⟩ k hval_tot
    exact hw.symm.trans hcast

/-- The balanced $D$-ary code tree $T_U(m)$ with $D^m$ leaves at level $m$, where leaves are
assigned in non-decreasing probability order from left to right
(`leaf i = baseDWord D hD m i.rev`). -/
def fullCodeTree (D m : ℕ) (hD : 2 ≤ D) : CodeTree D (D ^ m) where
  nodes := (Finset.range (m + 1)).biUnion fun r ↦
    Finset.univ.image (baseDWord D hD r)
  root_mem := by
    rw [Finset.mem_biUnion]
    refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), Finset.mem_image.mpr ?_⟩
    let z : Fin (D ^ 0) := ⟨0, by simp⟩
    exact ⟨z, Finset.mem_univ z, rfl⟩
  prefix_closed := by
    intro u v hv huv
    rw [Finset.mem_biUnion] at hv ⊢
    obtain ⟨r, hr, hv_img⟩ := hv
    rw [Finset.mem_image] at hv_img
    obtain ⟨k, _, rfl⟩ := hv_img
    rw [Finset.mem_range] at hr
    have hu_le : u.length ≤ r := by
      have := huv.length_le
      rwa [baseDWord_length] at this
    refine ⟨u.length, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
    let ku : Fin (D ^ u.length) := ⟨baseDVal D u, baseDVal_lt D hD u⟩
    exact ⟨ku, Finset.mem_univ ku, baseDWord_baseDVal D hD u⟩
  leaf :=
    ⟨fun i ↦ baseDWord D hD m i.rev, fun i j h ↦ Fin.rev_injective (baseDWord_injective D hD m h)⟩
  leaf_isLeaf i := by
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_biUnion]
      exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m),
        Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ i.rev, rfl⟩⟩
    · intro a ha
      rw [Finset.mem_biUnion] at ha
      obtain ⟨r, hr, ha_img⟩ := ha
      rw [Finset.mem_image] at ha_img
      obtain ⟨k, _, hk⟩ := ha_img
      have hlen := congrArg List.length hk
      change (baseDWord D hD r k).length = (baseDWord D hD m i.rev ++ [a]).length at hlen
      simp only [List.length_append, List.length_singleton, baseDWord_length] at hlen
      rw [Finset.mem_range] at hr
      omega
  isLeaf_mem_range v hv hno := by
    rw [Finset.mem_biUnion] at hv
    obtain ⟨r, hr, hv_img⟩ := hv
    rw [Finset.mem_image] at hv_img
    obtain ⟨k, _, rfl⟩ := hv_img
    rw [Finset.mem_range] at hr
    by_cases hrm : r = m
    · subst hrm
      refine ⟨k.rev, ?_⟩
      change baseDWord D hD r k.rev.rev = baseDWord D hD r k
      rw [Fin.rev_rev]
    · exfalso
      let a₀ : Fin D := ⟨0, by omega⟩
      refine hno a₀ ?_
      rw [Finset.mem_biUnion]
      refine ⟨r + 1, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
      have hlen : (baseDWord D hD r k ++ [a₀]).length = r + 1 := by simp
      let knext : Fin (D ^ (r + 1)) :=
        ⟨baseDVal D (baseDWord D hD r k ++ [a₀]), hlen ▸ baseDVal_lt D hD _⟩
      refine ⟨knext, Finset.mem_univ knext, ?_⟩
      have hw := baseDWord_baseDVal D hD (baseDWord D hD r k ++ [a₀])
      have hcast := baseDWord_eq_of_length_eq hD hlen
        ⟨baseDVal D (baseDWord D hD r k ++ [a₀]), baseDVal_lt D hD _⟩ knext rfl
      exact hcast.symm.trans hw

@[simp]
lemma fullCodeTree_leaf (D m : ℕ) (hD : 2 ≤ D) (i : Fin (D ^ m)) :
    (fullCodeTree D m hD).leaf i = baseDWord D hD m i.rev := rfl

lemma mem_fullCodeTree_nodes_iff (D m : ℕ) (hD : 2 ≤ D) (w : List (Fin D)) :
    w ∈ (fullCodeTree D m hD).nodes ↔ w.length ≤ m := by
  change w ∈ (Finset.range (m + 1)).biUnion (fun r ↦ Finset.univ.image (baseDWord D hD r)) ↔ _
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨r, hr, hw⟩
    rw [Finset.mem_image] at hw
    obtain ⟨k, _, rfl⟩ := hw
    rw [baseDWord_length]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  · intro hlen
    refine ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), Finset.mem_image.mpr ?_⟩
    exact ⟨⟨baseDVal D w, baseDVal_lt D hD w⟩, Finset.mem_univ _, baseDWord_baseDVal D hD w⟩

/-- Every balanced full code tree `fullCodeTree D m hD` has maximum level `m`. -/
lemma fullCodeTree_maxLevel (D m : ℕ) (hD : 2 ≤ D) :
    (fullCodeTree D m hD).maxLevel = m := by
  refine le_antisymm (Finset.sup_le fun w hw ↦ (mem_fullCodeTree_nodes_iff D m hD w).mp hw) ?_
  calc
    m = ((fullCodeTree D m hD).leaf ⟨0, pow_pos (by omega) m⟩).length := by simp
    _ ≤ (fullCodeTree D m hD).maxLevel :=
      (fullCodeTree D m hD).length_le_maxLevel
        ((fullCodeTree D m hD).leaf_isLeaf ⟨0, pow_pos (by omega) m⟩).1

/-- At depth `r < m`, every node of `fullCodeTree D m hD` has all `D` extensions as children. -/
lemma fullCodeTree_children_eq (D m : ℕ) (hD : 2 ≤ D) {r : ℕ} (hrm : r < m) (u : Fin (D ^ r)) :
    (fullCodeTree D m hD).children (baseDWord D hD r u) =
      Finset.univ.image (fun a : Fin D ↦ baseDWord D hD r u ++ [a]) := by
  ext w
  rw [CodeTree.mem_children_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, a, rfl⟩
    exact ⟨a, Finset.mem_univ a, rfl⟩
  · rintro ⟨a, _, rfl⟩
    refine ⟨(mem_fullCodeTree_nodes_iff D m hD _).mpr ?_, a, rfl⟩
    simp only [List.length_append, List.length_singleton, baseDWord_length]
    omega

/-- Probability of node `baseDWord D hD r u` in `fullCodeTree D m hD`. -/
lemma fullCodeTree_nodeProb_baseDWord (D m : ℕ) (hD : 2 ≤ D) (P : SortedProbDist (D ^ m))
    {r : ℕ} (hrm : r ≤ m) (u : Fin (D ^ r)) :
    (fullCodeTree D m hD).nodeProb P (baseDWord D hD r u) =
      ∑ j ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦
        u.1 * D ^ (m - r) ≤ i.rev.1 ∧ i.rev.1 < (u.1 + 1) * D ^ (m - r)), P j := by
  rw [CodeTree.nodeProb_def]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter, fullCodeTree_leaf]
  exact and_congr_right fun _ ↦ baseDWord_prefix_iff D hD hrm u i.rev

/-- Left-to-right monotonicity of level-`r` node probabilities in `fullCodeTree D m hD`. -/
lemma fullCodeTree_nodeProb_monotone (D m : ℕ) (hD : 2 ≤ D) (P : SortedProbDist (D ^ m))
    {r : ℕ} (hrm : r ≤ m) {u₁ u₂ : Fin (D ^ r)} (hu : u₁ ≤ u₂) :
    (fullCodeTree D m hD).nodeProb P (baseDWord D hD r u₁) ≤
      (fullCodeTree D m hD).nodeProb P (baseDWord D hD r u₂) := by
  rw [fullCodeTree_nodeProb_baseDWord D m hD P hrm u₁,
    fullCodeTree_nodeProb_baseDWord D m hD P hrm u₂]
  let δ := (u₂.1 - u₁.1) * D ^ (m - r)
  have hpow_eq : D ^ r * D ^ (m - r) = D ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hrm]
  have hu₂_bound : (u₂.1 + 1) * D ^ (m - r) ≤ D ^ m := by
    calc
      (u₂.1 + 1) * D ^ (m - r) ≤ D ^ r * D ^ (m - r) := Nat.mul_le_mul_right _ u₂.2
      _ = D ^ m := hpow_eq
  have hδ_eq1 : u₁.1 * D ^ (m - r) + δ = u₂.1 * D ^ (m - r) := by
    dsimp only [δ]; rw [← Nat.add_mul, Nat.add_sub_of_le hu]
  have hδ_eq2 : (u₁.1 + 1) * D ^ (m - r) + δ = (u₂.1 + 1) * D ^ (m - r) := by
    calc
      (u₁.1 + 1) * D ^ (m - r) + δ = u₁.1 * D ^ (m - r) + δ + D ^ (m - r) := by ring
      _ = u₂.1 * D ^ (m - r) + D ^ (m - r) := by rw [hδ_eq1]
      _ = (u₂.1 + 1) * D ^ (m - r) := by ring
  let f : Fin (D ^ m) → Fin (D ^ m) := fun i ↦
    if h : i.rev.1 + δ < D ^ m then (⟨i.rev.1 + δ, h⟩ : Fin (D ^ m)).rev else i
  refine Finset.sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ ↦ P.nonneg _)
  · intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨_, hhi₁⟩ := (Finset.mem_filter.mp hi₁).2
    obtain ⟨_, hhi₂⟩ := (Finset.mem_filter.mp hi₂).2
    have hlt₁ : i₁.rev.1 + δ < D ^ m := by omega
    have hlt₂ : i₂.rev.1 + δ < D ^ m := by omega
    simp only [f, dite_eq_left hlt₁, dite_eq_left hlt₂] at heq
    have hval : i₁.rev.1 + δ = i₂.rev.1 + δ := congrArg Fin.val (Fin.rev_injective heq)
    exact Fin.rev_injective (Fin.ext (by omega))
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hi).2
    have hlt : i.rev.1 + δ < D ^ m := by omega
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [f, dite_eq_left hlt, Fin.rev_rev]
    omega
  · intro i hi
    obtain ⟨_, hhi⟩ := (Finset.mem_filter.mp hi).2
    have hlt : i.rev.1 + δ < D ^ m := by omega
    simp only [f, dite_eq_left hlt]
    refine P.antitone (Fin.rev_le_rev.mp ?_)
    rw [Fin.rev_rev]
    exact Fin.le_def.mpr (Nat.le_add_right _ _)

/-! ### Balanced full tree Huffman characterization -/

/-- For $n = D^m$ ($m \ge 1$, $D \ge 2$), if $P \in \mathcal{P}_n$ is strictly positive and
$\sum_{j = n - D}^{n - 1} P_j \ge P_0$, then `fullCodeTree D m hD` is a Huffman tree for $P$. -/
theorem fullCodeTree_isHuffmanTree_of_tail_ge {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    {P : SortedProbDist (D ^ m)} (hP_pos : ∀ i : Fin (D ^ m), 0 < P i)
    (htail : P ⟨0, pow_pos (by omega) m⟩ ≤
      ∑ j ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1), P j) :
    IsHuffmanTree (fullCodeTree D m hD) P := by
  let T := fullCodeTree D m hD
  have hn_ge2 : 2 ≤ D ^ m := by
    calc
      2 ≤ D := hD
      _ = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ m := Nat.pow_le_pow_right (by omega) hm
  have hmax : T.maxLevel = m := fullCodeTree_maxLevel D m hD
  have hstep_level : ∀ r < m,
      T.nodeProb P (baseDWord D hD (r + 1)
          ⟨D ^ (r + 1) - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩) ≤
        T.nodeProb P (baseDWord D hD r ⟨0, pow_pos (by omega) r⟩) := by
    intro r hrm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt hrm)
    induction d generalizing r with
    | zero =>
      have hrm1 : r = m - 1 := by omega
      subst hrm1
      have hr1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      have hleft_eq : baseDWord D hD (m - 1 + 1)
          ⟨D ^ (m - 1 + 1) - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩ =
          T.leaf ⟨0, pow_pos (by omega) m⟩ := by
        rw [fullCodeTree_leaf]
        refine baseDWord_eq_of_length_eq hD hr1 _ _ ?_
        simp [Fin.val_rev, hr1]
      rw [hleft_eq, T.nodeProb_leaf, fullCodeTree_nodeProb_baseDWord D m hD P (Nat.sub_le m 1)]
      have hsub_eq : Finset.univ.filter (fun i : Fin (D ^ m) ↦
          (⟨0, pow_pos (by omega) (m - 1)⟩ : Fin (D ^ (m - 1))).1 * D ^ (m - (m - 1)) ≤ i.rev.1 ∧
            i.rev.1 < ((⟨0, pow_pos (by omega) (m - 1)⟩ : Fin (D ^ (m - 1))).1 + 1) *
              D ^ (m - (m - 1))) =
          Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1) := by
        ext i
        have hpow1 : D ^ (m - (m - 1)) = D := by
          have : m - (m - 1) = 1 := by omega
          rw [this, pow_one]
        rw [Finset.mem_filter, Finset.mem_filter]
        refine and_congr_right fun _ ↦ ?_
        simp only [zero_mul, zero_add, one_mul, hpow1, Fin.val_rev]
        have hi := i.2
        omega
      rw [hsub_eq]
      exact htail
    | succ d ih =>
      have hr1_lt : r + 1 < m := by omega
      have ih_r1 := ih (r + 1) hr1_lt (by omega)
      let u₀ : Fin (D ^ r) := ⟨0, pow_pos (by omega) r⟩
      have hu₀_int : T.isInternal (baseDWord D hD r u₀) := by
        refine ⟨(mem_fullCodeTree_nodes_iff D m hD _).mpr ?_,
          ⟨0, by omega⟩, (mem_fullCodeTree_nodes_iff D m hD _).mpr ?_⟩
        · rw [baseDWord_length]; omega
        · simp only [List.length_append, List.length_singleton, baseDWord_length]; omega
      have hsum_u₀ : (D : ℝ) *
          T.nodeProb P (baseDWord D hD (r + 1) ⟨0, pow_pos (by omega) (r + 1)⟩) ≤
          T.nodeProb P (baseDWord D hD r u₀) := by
        rw [T.nodeProb_eq_sum_children P hu₀_int, fullCodeTree_children_eq D m hD hrm u₀,
          Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
        have hcard : (Finset.univ : Finset (Fin D)).card = D := Fintype.card_fin D
        calc
          (D : ℝ) * T.nodeProb P (baseDWord D hD (r + 1) ⟨0, pow_pos (by omega) (r + 1)⟩) =
              ∑ _a : Fin D,
                T.nodeProb P (baseDWord D hD (r + 1) ⟨0, pow_pos (by omega) (r + 1)⟩) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ a : Fin D, T.nodeProb P (baseDWord D hD r u₀ ++ [a]) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [baseDWord_append_singleton D hD r u₀ a]
            exact fullCodeTree_nodeProb_monotone D m hD P (by omega)
              (Fin.le_def.mpr (Nat.zero_le _))
      let w_max : Fin (D ^ (r + 1)) :=
        ⟨D ^ (r + 1) - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩
      have hw_int : T.isInternal (baseDWord D hD (r + 1) w_max) := by
        refine ⟨(mem_fullCodeTree_nodes_iff D m hD _).mpr ?_,
          ⟨0, by omega⟩, (mem_fullCodeTree_nodes_iff D m hD _).mpr ?_⟩
        · rw [baseDWord_length]; omega
        · simp only [List.length_append, List.length_singleton, baseDWord_length]; omega
      have hsum_w : T.nodeProb P (baseDWord D hD (r + 1) w_max) ≤
          (D : ℝ) * T.nodeProb P (baseDWord D hD (r + 1 + 1)
            ⟨D ^ (r + 1 + 1) - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩) := by
        rw [T.nodeProb_eq_sum_children P hw_int, fullCodeTree_children_eq D m hD hr1_lt w_max,
          Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
        have hcard : (Finset.univ : Finset (Fin D)).card = D := Fintype.card_fin D
        calc
          ∑ a : Fin D, T.nodeProb P (baseDWord D hD (r + 1) w_max ++ [a]) ≤
              ∑ _a : Fin D, T.nodeProb P (baseDWord D hD (r + 1 + 1)
                ⟨D ^ (r + 1 + 1) - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [baseDWord_append_singleton D hD (r + 1) w_max a]
            refine fullCodeTree_nodeProb_monotone D m hD P (by omega) (Fin.le_def.mpr ?_)
            dsimp [w_max]
            have hpow_s : D ^ (r + 1 + 1) = D ^ (r + 1) * D := pow_succ D (r + 1)
            have hpow_pos : 1 ≤ D ^ (r + 1) := Nat.one_le_pow (r + 1) D (by omega)
            have hD_le : D ≤ D ^ (r + 1 + 1) := by
              rw [hpow_s]
              exact Nat.le_mul_of_pos_left D (by omega)
            have hsub_mul : (D ^ (r + 1) - 1) * D = D ^ (r + 1 + 1) - D := by
              rw [Nat.sub_mul, one_mul, hpow_s]
            have ha := a.2
            omega
          _ = (D : ℝ) * T.nodeProb P (baseDWord D hD (r + 1 + 1)
                ⟨D ^ (r + 1 + 1) - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
      have hD_nonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have hmul_ih := mul_le_mul_of_nonneg_left ih_r1 hD_nonneg
      linarith
  have hP1 : HasLevelProperty T P := by
    intro v₁ hv₁ v₂ hv₂ hlt
    have hv₁_le : v₁.length ≤ m := (mem_fullCodeTree_nodes_iff D m hD v₁).mp hv₁
    have hv₂_le : v₂.length ≤ m := (mem_fullCodeTree_nodes_iff D m hD v₂).mp hv₂
    have hv₁_eq : v₁ = baseDWord D hD v₁.length ⟨baseDVal D v₁, baseDVal_lt D hD v₁⟩ :=
      (baseDWord_baseDVal D hD v₁).symm
    have hv₂_eq : v₂ = baseDWord D hD v₂.length ⟨baseDVal D v₂, baseDVal_lt D hD v₂⟩ :=
      (baseDWord_baseDVal D hD v₂).symm
    have h1_ge_min : T.nodeProb P (baseDWord D hD v₁.length ⟨0, pow_pos (by omega) _⟩) ≤
        T.nodeProb P v₁ := by
      conv_rhs => rw [hv₁_eq]
      exact fullCodeTree_nodeProb_monotone D m hD P hv₁_le (Fin.le_def.mpr (Nat.zero_le _))
    have h2_le_max : T.nodeProb P v₂ ≤
        T.nodeProb P (baseDWord D hD v₂.length
          ⟨D ^ v₂.length - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩) := by
      conv_lhs => rw [hv₂_eq]
      refine fullCodeTree_nodeProb_monotone D m hD P hv₂_le (Fin.le_def.mpr ?_)
      dsimp only
      have hlt_v := baseDVal_lt D hD v₂
      omega
    have hchain : ∀ {a b : ℕ}, a < b → b ≤ m →
        T.nodeProb P (baseDWord D hD b ⟨D ^ b - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩) ≤
          T.nodeProb P (baseDWord D hD a ⟨0, pow_pos (by omega) a⟩) := by
      intro a b hab hbm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
      induction k with
      | zero => exact hstep_level a (by omega)
      | succ k ihk =>
        have hk1 := ihk (by omega) (by omega)
        have hk2 := hstep_level (a + k + 1) (by omega)
        have hk3 : T.nodeProb P (baseDWord D hD (a + k + 1) ⟨0, pow_pos (by omega) _⟩) ≤
            T.nodeProb P (baseDWord D hD (a + k + 1)
              ⟨D ^ (a + k + 1) - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩) :=
          fullCodeTree_nodeProb_monotone D m hD P (by omega) (Fin.le_def.mpr (Nat.zero_le _))
        have hidx : a + (k + 1) + 1 = a + k + 1 + 1 := by omega
        have heq_end : baseDWord D hD (a + (k + 1) + 1)
            ⟨D ^ (a + (k + 1) + 1) - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩ =
            baseDWord D hD (a + k + 1 + 1)
              ⟨D ^ (a + k + 1 + 1) - 1, Nat.sub_lt (pow_pos (by omega) _) zero_lt_one⟩ :=
          baseDWord_eq_of_length_eq hD hidx _ _ (by simp [hidx])
        rw [heq_end]
        linarith
    linarith [hchain hlt hv₂_le]
  have hP2 : HasMaxLevelSiblingProperty T P := by
    let u₀ : Fin (D ^ (m - 1)) := ⟨0, pow_pos (by omega) (m - 1)⟩
    have hu₀_mem : baseDWord D hD (m - 1) u₀ ∈ T.nodes :=
      (mem_fullCodeTree_nodes_iff D m hD _).mpr (by rw [baseDWord_length]; omega)
    have hu₀_int : T.isInternal (baseDWord D hD (m - 1) u₀) :=
      ⟨hu₀_mem, ⟨0, by omega⟩, (mem_fullCodeTree_nodes_iff D m hD _).mpr
        (by simp only [List.length_append, List.length_singleton, baseDWord_length]; omega)⟩
    have hu₀_len : (baseDWord D hD (m - 1) u₀).length + 1 = T.maxLevel := by
      rw [baseDWord_length, hmax]
      omega
    have hu₀_ch := fullCodeTree_children_eq D m hD (by omega : m - 1 < m) u₀
    have hm_merge : huffmanFirstMergeSize D (D ^ m) = D := huffmanFirstMergeSize_pow hD hm
    refine ⟨baseDWord D hD (m - 1) u₀, hu₀_mem, hu₀_int, hu₀_len, ?_, ?_, ?_⟩
    · rw [hu₀_ch, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
        Finset.card_univ, Fintype.card_fin, hm_merge]
    · rw [hu₀_ch, Finset.image_val_of_injOn (fun a _ b _ h ↦ by simpa using h), Multiset.map_map,
        hm_merge]
      have ha_lt_pow : ∀ a : Fin D, a.1 < D ^ m := fun a ↦ by
        calc a.1 < D := a.2
          _ = D ^ 1 := (pow_one D).symm
          _ ≤ D ^ m := Nat.pow_le_pow_right (by omega) hm
      have hterm : (T.nodeProb P ∘ fun a : Fin D ↦ baseDWord D hD (m - 1) u₀ ++ [a]) =
          fun a : Fin D ↦ P ((⟨a.1, ha_lt_pow a⟩ : Fin (D ^ m)).rev) := by
        ext a
        simp only [Function.comp_def]
        have hr1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        have hword : baseDWord D hD (m - 1) u₀ ++ [a] =
            T.leaf (⟨a.1, ha_lt_pow a⟩ : Fin (D ^ m)).rev := by
          rw [baseDWord_append_singleton D hD (m - 1) u₀ a, fullCodeTree_leaf, Fin.rev_rev]
          refine baseDWord_eq_of_length_eq hD hr1 _ _ ?_
          simp [u₀]
        rw [hword, T.nodeProb_leaf]
      rw [hterm]
      have himg : (Finset.univ : Finset (Fin D)).image
          (fun a : Fin D ↦ (⟨a.1, ha_lt_pow a⟩ : Fin (D ^ m)).rev) =
          Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1) := by
        ext i
        rw [Finset.mem_filter]
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          have ha := a.2
          simp only [Fin.val_rev]
          omega
        · intro hi
          have hlt : D ^ m - 1 - i.1 < D := by omega
          refine ⟨⟨D ^ m - 1 - i.1, hlt⟩, ?_⟩
          ext
          simp only [Fin.val_rev]
          omega
      rw [← himg, Finset.image_val_of_injOn (fun a _ b _ h ↦ by
        have := congrArg Fin.val (Fin.rev_injective h)
        exact Fin.ext this), Multiset.map_map]
      rfl
    · intro v hv hint _
      have hv_lt : v.length < m := by
        obtain ⟨_, a, ha⟩ := hint
        have hle := (mem_fullCodeTree_nodes_iff D m hD _).mp ha
        simp only [List.length_append, List.length_singleton] at hle
        omega
      have hv_eq : v = baseDWord D hD v.length ⟨baseDVal D v, baseDVal_lt D hD v⟩ :=
        (baseDWord_baseDVal D hD v).symm
      rw [hv_eq, fullCodeTree_children_eq D m hD hv_lt,
        Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
        Finset.card_univ, Fintype.card_fin]
  have hP3 : HasSiblingProperty T P := by
    intro l
    by_cases hlm : l ≤ m
    · let L := (List.finRange (D ^ l)).map (baseDWord D hD l)
      have hpair_fin : List.Pairwise (· < ·) (List.finRange (D ^ l)) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simpa using hab
      refine ⟨L, (List.nodup_finRange _).map (baseDWord_injective D hD l), ?_, ?_, ?_⟩
      · intro w
        simp only [L, List.mem_map, List.mem_finRange, true_and]
        rw [mem_fullCodeTree_nodes_iff]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨by simp [hlm], baseDWord_length D hD l k⟩
        · rintro ⟨_, rfl⟩
          exact ⟨⟨baseDVal D w, baseDVal_lt D hD w⟩, baseDWord_baseDVal D hD w⟩
      · exact List.pairwise_map.mpr (hpair_fin.imp fun {a b} hab ↦
          fullCodeTree_nodeProb_monotone D m hD P hlm (Fin.le_def.mpr (Nat.le_of_lt hab)))
      · intro i j k hij hjk hik
        simp only [L, List.get_eq_getElem, List.getElem_map, List.getElem_finRange] at hik ⊢
        cases l with
        | zero =>
          have hi_lt : i.1 < L.length := i.2
          have hj_lt : j.1 < L.length := j.2
          simp only [L, List.length_map, List.length_finRange, pow_zero] at hi_lt hj_lt
          have hij_eq : j = i := Fin.ext (by omega)
          subst hij_eq
          rfl
        | succ l' =>
          rw [baseDWord_dropLast D hD l', baseDWord_dropLast D hD l'] at hik ⊢
          have hdiv_eq := congrArg Fin.val (baseDWord_injective D hD l' hik)
          dsimp at hdiv_eq
          have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
          have hjk' : j.1 ≤ k.1 := Fin.le_def.mp hjk
          have hdiv_j : j.1 / D = i.1 / D := by
            have h1 := Nat.div_le_div_right (c := D) hij'
            have h2 := Nat.div_le_div_right (c := D) hjk'
            omega
          congr 1
          exact Fin.ext hdiv_j
    · refine ⟨[], List.nodup_nil, ?_, List.Pairwise.nil, fun i ↦ Fin.elim0 i⟩
      intro w
      simp only [List.not_mem_nil, false_iff]
      rw [mem_fullCodeTree_nodes_iff]
      omega
  exact isHuffmanTree_of_properties hD hn_ge2 hP_pos hP1 hP2 hP3

/-- For $n = D^m$ ($m \ge 1$, $D \ge 2$), a positive sorted PMF $P \in \mathcal{P}_n$ has a
leaf-relabeling of `fullCodeTree D m hD` as a Huffman tree if and only if the sum of the lowest
$D$ probabilities of $P$ is at least its largest probability:
$\sum_{i = n - D + 1}^{n} p_i \ge p_1$. -/
theorem exists_huffmanTree_fullCodeTree_iff {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    {P : SortedProbDist (D ^ m)} (hP_pos : ∀ i : Fin (D ^ m), 0 < P i) :
    (∃ σ : Fin (D ^ m) ≃ Fin (D ^ m),
      IsHuffmanTree ((fullCodeTree D m hD).relabelLeaves σ) P) ↔
      P ⟨0, pow_pos (by omega) m⟩ ≤
        ∑ j ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1), P j := by
  have hn_ge2 : 2 ≤ D ^ m := by
    calc
      2 ≤ D := hD
      _ = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ m := Nat.pow_le_pow_right (by omega) hm
  constructor
  · rintro ⟨σ, hh⟩
    obtain ⟨hP1, hP2, _⟩ := (isHuffmanTree_iff_properties hD hn_ge2 hP_pos _).mp hh
    obtain ⟨u, hu_mem, hu_int, hu_len, _, hu_mult, _⟩ := hP2
    have hsum_mult := congrArg Multiset.sum hu_mult
    simp only [Finset.sum_map_val] at hsum_mult
    rw [← ((fullCodeTree D m hD).relabelLeaves σ).nodeProb_eq_sum_children P hu_int,
      huffmanFirstMergeSize_pow hD hm] at hsum_mult
    have hmax : ((fullCodeTree D m hD).relabelLeaves σ).maxLevel = m :=
      fullCodeTree_maxLevel D m hD
    have h0_mem : ((fullCodeTree D m hD).relabelLeaves σ).leaf ⟨0, pow_pos (by omega) m⟩ ∈
        ((fullCodeTree D m hD).relabelLeaves σ).nodes :=
      (((fullCodeTree D m hD).relabelLeaves σ).leaf_isLeaf _).1
    have h0_len : (((fullCodeTree D m hD).relabelLeaves σ).leaf ⟨0, pow_pos (by omega) m⟩).length =
        m := by simp
    have hlevel := hP1 u hu_mem _ h0_mem (by omega)
    rw [((fullCodeTree D m hD).relabelLeaves σ).nodeProb_leaf, hsum_mult] at hlevel
    exact hlevel
  · intro htail
    refine ⟨Equiv.refl _, ?_⟩
    have heq : (fullCodeTree D m hD).relabelLeaves (Equiv.refl _) = fullCodeTree D m hD := by
      ext <;> rfl
    rw [heq]
    exact fullCodeTree_isHuffmanTree_of_tail_ge hD hm hP_pos htail

/-! ### Abel summation, rearrangement, and majorization monotonicity of $\mathcal{L}_D$ -/

/-- Abel summation identity expressing $\sum_i f_i l_i$ via forward length differences and
suffix sums. -/
lemma sum_mul_eq_sum_diff_suffix {n : ℕ} (f : Fin n → ℝ) (l : Fin n → ℕ) :
    ∑ i : Fin n, f i * (l i : ℝ) =
      ∑ i : Fin n,
        ((l i : ℝ) - if h : 0 < i.1 then (l ⟨i.1 - 1, by omega⟩ : ℝ) else 0) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1), f j := by
  have hinner : ∀ i : Fin n,
      ((l i : ℝ) - if h : 0 < i.1 then (l ⟨i.1 - 1, by omega⟩ : ℝ) else 0) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1), f j =
        ∑ j : Fin n, if i.1 ≤ j.1 then
          ((l i : ℝ) - if h : 0 < i.1 then (l ⟨i.1 - 1, by omega⟩ : ℝ) else 0) * f j else 0 := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_filter]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htel : ∀ k : ℕ, ∀ (hk : k < n), k ≤ j.1 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ k),
        ((l i : ℝ) - if h : 0 < i.1 then (l ⟨i.1 - 1, by omega⟩ : ℝ) else 0) =
        (l ⟨k, hk⟩ : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro hkn _
      have hfilt0 : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ 0) = {⟨0, hkn⟩} := by
        ext i
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, Fin.ext_iff]
        omega
      rw [hfilt0, Finset.sum_singleton]
      simp
    | succ k ih =>
      intro hkn _hk
      have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ k + 1) =
          insert ⟨k + 1, hkn⟩ (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ k)) := by
        ext i
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Fin.ext_iff]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih (by omega) (by omega),
        dite_eq_left (Nat.zero_lt_succ k)]
      simp only [Nat.add_sub_cancel]
      ring
  have hfilt_j : ∑ i : Fin n, (if i.1 ≤ j.1 then
      ((l i : ℝ) - if h : 0 < i.1 then (l ⟨i.1 - 1, by omega⟩ : ℝ) else 0) * f j else 0) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1),
        ((l i : ℝ) - if h : 0 < i.1 then (l ⟨i.1 - 1, by omega⟩ : ℝ) else 0)) * f j := by
    rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hfilt_j, htel j.1 j.2 le_rfl, mul_comm]

/-- Rearrangement inequality: pairing antitone weights `a` with nondecreasing lengths minimizes
$\sum_i a_i b_i$. -/
lemma sum_mul_comp_sort_le :
    ∀ {n : ℕ} {a : Fin n → ℝ}, Antitone a → (b : Fin n → ℕ) →
      ∑ i : Fin n, a i * (b (Tuple.sort b i) : ℝ) ≤ ∑ i : Fin n, a i * (b i : ℝ)
  | 0, _, _, _ => by simp
  | n + 1, a, ha, b => by
    let σ := Tuple.sort b
    let b' : Fin (n + 1) → ℕ := b ∘ σ
    have hb'_mono : Monotone b' := Tuple.monotone_sort b
    let i₀ : Fin (n + 1) := σ 0
    have hmin_le : ∀ i : Fin (n + 1), b i₀ ≤ b i := fun i ↦ by
      have h1 : b' 0 ≤ b' (σ.symm i) := hb'_mono (Fin.zero_le _)
      simpa [b', i₀] using h1
    let b₁ : Fin (n + 1) → ℕ := b ∘ Equiv.swap 0 i₀
    have hstep1 : ∑ i : Fin (n + 1), a i * (b₁ i : ℝ) ≤ ∑ i : Fin (n + 1), a i * (b i : ℝ) := by
      by_cases hi₀ : i₀ = 0
      · simp [b₁, hi₀]
      · have hsum_b₁ : ∑ i : Fin (n + 1), a i * (b₁ i : ℝ) =
            a 0 * (b i₀ : ℝ) + a i₀ * (b 0 : ℝ) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0 ∧ i ≠ i₀),
                a i * (b i : ℝ) := by
          have h1 : ∑ i : Fin (n + 1), a i * (b₁ i : ℝ) =
              a 0 * (b₁ 0 : ℝ) + ∑ i ∈ Finset.univ.erase 0, a i * (b₁ i : ℝ) :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
          have hi₀_mem : i₀ ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
            Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩
          have h2 : ∑ i ∈ Finset.univ.erase 0, a i * (b₁ i : ℝ) =
              a i₀ * (b₁ i₀ : ℝ) +
                ∑ i ∈ (Finset.univ.erase 0).erase i₀, a i * (b₁ i : ℝ) :=
            (Finset.add_sum_erase _ _ hi₀_mem).symm
          have herase_eq : (Finset.univ.erase (0 : Fin (n + 1))).erase i₀ =
              Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0 ∧ i ≠ i₀) := by
            ext i
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter]
            simp only [Finset.mem_univ, and_true]
            tauto
          have hrest : ∑ i ∈ (Finset.univ.erase 0).erase i₀, a i * (b₁ i : ℝ) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0 ∧ i ≠ i₀),
                a i * (b i : ℝ) := by
            rw [herase_eq]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            obtain ⟨h1', h2'⟩ := (Finset.mem_filter.mp hi).2
            simp [b₁, Equiv.swap_apply_of_ne_of_ne h1' h2']
          rw [h1, h2, hrest]
          simp only [b₁, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
        have hsum_b : ∑ i : Fin (n + 1), a i * (b i : ℝ) =
            a 0 * (b 0 : ℝ) + a i₀ * (b i₀ : ℝ) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0 ∧ i ≠ i₀),
                a i * (b i : ℝ) := by
          have h1 : ∑ i : Fin (n + 1), a i * (b i : ℝ) =
              a 0 * (b 0 : ℝ) + ∑ i ∈ Finset.univ.erase 0, a i * (b i : ℝ) :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
          have hi₀_mem : i₀ ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
            Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩
          have h2 : ∑ i ∈ Finset.univ.erase 0, a i * (b i : ℝ) =
              a i₀ * (b i₀ : ℝ) +
                ∑ i ∈ (Finset.univ.erase 0).erase i₀, a i * (b i : ℝ) :=
            (Finset.add_sum_erase _ _ hi₀_mem).symm
          have herase_eq : (Finset.univ.erase (0 : Fin (n + 1))).erase i₀ =
              Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0 ∧ i ≠ i₀) := by
            ext i
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter]
            simp only [Finset.mem_univ, and_true]
            tauto
          rw [h1, h2, herase_eq]
          ring
        have ha_ge : a i₀ ≤ a 0 := ha (Fin.zero_le i₀)
        have hb_ge : (b i₀ : ℝ) ≤ (b 0 : ℝ) := Nat.cast_le.mpr (hmin_le 0)
        rw [hsum_b₁, hsum_b]
        nlinarith
    have hb₁_0 : b₁ 0 = b' 0 := by simp [b₁, b', i₀]
    let e_tail : Fin n ≃ Fin n :=
      { toFun := fun j ↦
          Fin.pred (Equiv.swap 0 i₀ (σ j.succ)) (by
            intro hzero
            have h1 : σ j.succ = i₀ := by
              simpa using congrArg (Equiv.swap 0 i₀) hzero
            have h2 := σ.injective h1
            exact Fin.succ_ne_zero j h2)
        invFun := fun k ↦
          Fin.pred (σ.symm (Equiv.swap 0 i₀ k.succ)) (by
            intro hzero
            have h1 : Equiv.swap 0 i₀ k.succ = i₀ := by
              have := congrArg σ hzero
              simpa [i₀] using this
            have h2 : k.succ = 0 := by
              have := congrArg (Equiv.swap 0 i₀) h1
              simp at this
            exact Fin.succ_ne_zero k h2)
        left_inv := fun j ↦ by
          apply Fin.succ_injective
          simp
        right_inv := fun k ↦ by
          apply Fin.succ_injective
          simp }
    have hb'_succ_eq : ∀ j : Fin n, b' j.succ = (b₁ ∘ Fin.succ) (e_tail j) := fun j ↦ by
      simp [b', b₁, e_tail]
    let τ_tail : Equiv.Perm (Fin n) := (Tuple.sort (b' ∘ Fin.succ)).trans e_tail
    have hsort_tail_fn : (b₁ ∘ Fin.succ) ∘ Tuple.sort (b₁ ∘ Fin.succ) =
        (b₁ ∘ Fin.succ) ∘ τ_tail := by
      have h1 : (b₁ ∘ Fin.succ) ∘ τ_tail = (b' ∘ Fin.succ) ∘ Tuple.sort (b' ∘ Fin.succ) := by
        ext j
        simp [τ_tail, hb'_succ_eq]
      have hmono1 : Monotone ((b₁ ∘ Fin.succ) ∘ τ_tail) := by
        rw [h1]
        exact Tuple.monotone_sort (b' ∘ Fin.succ)
      have h2 := Tuple.unique_monotone (f := b₁ ∘ Fin.succ) (σ := τ_tail)
        hmono1 (Tuple.monotone_sort (b₁ ∘ Fin.succ))
      exact h2.symm
    have htail_le : ∑ j : Fin n, a j.succ * (b' j.succ : ℝ) ≤
        ∑ j : Fin n, a j.succ * (b₁ j.succ : ℝ) := by
      have ha_succ : Antitone (a ∘ Fin.succ) := fun j₁ j₂ hj ↦
        ha (Fin.succ_le_succ_iff.mpr hj)
      have ih := sum_mul_comp_sort_le ha_succ (b₁ ∘ Fin.succ)
      have hcomp_eq : ∀ j : Fin n,
          (b₁ ∘ Fin.succ) (Tuple.sort (b₁ ∘ Fin.succ) j) = b' j.succ := by
        intro j
        have h0 := congrFun hsort_tail_fn j
        dsimp only [Function.comp_apply] at h0
        change (b₁ ∘ Fin.succ) (Tuple.sort (b₁ ∘ Fin.succ) j) = b' j.succ
        rw [Function.comp_apply, h0]
        change (b₁ ∘ Fin.succ) (e_tail (Tuple.sort (b' ∘ Fin.succ) j)) = b' j.succ
        rw [← hb'_succ_eq]
        have hmono2 : Monotone (b' ∘ Fin.succ) := fun j₁ j₂ hj ↦
          hb'_mono (Fin.succ_le_succ_iff.mpr hj)
        have h3 := Tuple.unique_monotone (f := b' ∘ Fin.succ) (σ := Equiv.refl _)
          hmono2 (Tuple.monotone_sort (b' ∘ Fin.succ))
        exact (congrFun h3 j).symm
      simp_rw [hcomp_eq] at ih
      simpa only [Function.comp_apply] using ih
    have hsum_b' : ∑ i : Fin (n + 1), a i * (b' i : ℝ) ≤
        ∑ i : Fin (n + 1), a i * (b₁ i : ℝ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hb₁_0]
      linarith
    exact hsum_b'.trans hstep1

/-- Majorization `Q ≤ P` reverses suffix sums: $\sum_{j \ge k} P_j \le \sum_{j \ge k} Q_j$. -/
lemma suffixSum_le_of_le {n : ℕ} {P Q : SortedProbDist n} (hQP : Q ≤ P) (k : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1), P j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1), Q j := by
  rw [SortedProbDist.le_def] at hQP
  have hpref : TauCeti.prefixSum k (Q : Fin n → ℝ) ≤ TauCeti.prefixSum k (P : Fin n → ℝ) := hQP k
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def] at hpref
  have hpartP := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun j : Fin n ↦ j.1 < k) (P : Fin n → ℝ)
  have hpartQ := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun j : Fin n ↦ j.1 < k) (Q : Fin n → ℝ)
  have hnot_eq : Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k) =
      Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1) := by
    ext j; simp
  rw [hnot_eq, P.sum_eq_one] at hpartP
  rw [hnot_eq, Q.sum_eq_one] at hpartQ
  linarith

/-- Hwang's majorization inequality: if $P$ majorizes $Q$ (`Q ≤ P` in `SortedProbDist n`), then
$\mathcal{L}_D(P) \le \mathcal{L}_D(Q)$. -/
theorem minExpectedLength_le_of_le {D n : ℕ} (hD : 2 ≤ D) (hn : 1 ≤ n)
    {P Q : SortedProbDist n} (hQP : Q ≤ P) :
    minExpectedLength D P ≤ minExpectedLength D Q := by
  obtain ⟨T_Q, hT_Q⟩ := exists_optimal_codeTree hD hn Q
  let σ : Fin n ≃ Fin n := Tuple.sort (fun i ↦ (T_Q.leaf i).length)
  let T_sorted := T_Q.relabelLeaves σ
  have hmono : Monotone (fun i : Fin n ↦ (T_sorted.leaf i).length) :=
    Tuple.monotone_sort (fun i ↦ (T_Q.leaf i).length)
  have hT_sorted_le_Q : T_sorted.expectedLength Q ≤ T_Q.expectedLength Q := by
    rw [CodeTree.expectedLength_def, CodeTree.expectedLength_def]
    exact sum_mul_comp_sort_le Q.antitone (fun i ↦ (T_Q.leaf i).length)
  have hP_le_Q : T_sorted.expectedLength P ≤ T_sorted.expectedLength Q := by
    rw [CodeTree.expectedLength_def, CodeTree.expectedLength_def,
      sum_mul_eq_sum_diff_suffix (P : Fin n → ℝ) (fun i ↦ (T_sorted.leaf i).length),
      sum_mul_eq_sum_diff_suffix (Q : Fin n → ℝ) (fun i ↦ (T_sorted.leaf i).length)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff_nonneg :
        0 ≤ ((T_sorted.leaf i).length : ℝ) -
          if h : 0 < i.1 then ((T_sorted.leaf ⟨i.1 - 1, by omega⟩).length : ℝ) else 0 := by
      split_ifs with hi
      · exact sub_nonneg.mpr (Nat.cast_le.mpr (hmono (Fin.le_def.mpr (Nat.sub_le i.1 1))))
      · rw [sub_zero]; exact Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (suffixSum_le_of_le hQP i.1) hdiff_nonneg
  calc
    minExpectedLength D P ≤ T_sorted.expectedLength P := minExpectedLength_le_expectedLength _ P
    _ ≤ T_sorted.expectedLength Q := hP_le_Q
    _ ≤ T_Q.expectedLength Q := hT_sorted_le_Q
    _ = minExpectedLength D Q := hT_Q

/-! ### Balanced full tree points of maximum -/

/-- When $n = D^m$ ($m \ge 1$, $D \ge 2$), every positive sorted PMF $P \in \mathcal{P}_n$
satisfying $\sum_{i = n - D + 1}^n p_i \ge p_1$ attains $\mathcal{L}_D(P) = m =
\mathcal{L}_D(U_n)$ and is therefore a point of maximum. -/
theorem isPointOfMax_of_pow_of_tail_ge {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    {P : SortedProbDist (D ^ m)} (hP_pos : ∀ i : Fin (D ^ m), 0 < P i)
    (htail : P ⟨0, pow_pos (by omega) m⟩ ≤
      ∑ j ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1), P j) :
    IsPointOfMax D P := by
  have hn_pos : 0 < D ^ m := pow_pos (by omega) m
  have hn_ge2 : 2 ≤ D ^ m := by
    calc
      2 ≤ D := hD
      _ = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ m := Nat.pow_le_pow_right (by omega) hm
  have : NeZero (D ^ m) := ⟨Nat.ne_of_gt hn_pos⟩
  have hT_P : IsHuffmanTree (fullCodeTree D m hD) P :=
    fullCodeTree_isHuffmanTree_of_tail_ge hD hm hP_pos htail
  have hL_P : minExpectedLength D P = (m : ℝ) := by
    rw [← hT_P.isOptimal hD hn_ge2 hP_pos, CodeTree.expectedLength_def]
    simp only [fullCodeTree_leaf, baseDWord_length, ← Finset.sum_mul, P.sum_eq_one, one_mul]
  refine ⟨hP_pos, fun Q _ ↦ ?_⟩
  rw [hL_P]
  have hU_tail : (SortedProbDist.uniform (D ^ m)) ⟨0, hn_pos⟩ ≤
      ∑ j ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1),
        (SortedProbDist.uniform (D ^ m)) j := by
    simp only [SortedProbDist.uniform_apply]
    have hcard : (Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1)).card = D := by
      have hbij : Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1) =
          (Finset.range D).attach.image
            (fun k ↦ (⟨D ^ m - D + k.1, by
              have hk := Finset.mem_range.mp k.2
              have hle : D ≤ D ^ m := by
                calc
                  D = D ^ 1 := (pow_one D).symm
                  _ ≤ D ^ m := Nat.pow_le_pow_right (by omega) hm
              omega⟩ : Fin (D ^ m))) := by
        ext i
        have hi := i.2
        have hle : D ≤ D ^ m := by
          calc
            D = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ m := Nat.pow_le_pow_right (by omega) hm
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro h; exact ⟨i.1 - (D ^ m - D), by omega, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨r, hr, rfl⟩; dsimp; omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
        have := congrArg Fin.val h; dsimp at this; omega))]
      simp
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
    have hnonneg : (0 : ℝ) ≤ ((D ^ m : ℕ) : ℝ)⁻¹ := by positivity
    nlinarith
  have hT_U : IsHuffmanTree (fullCodeTree D m hD) (SortedProbDist.uniform (D ^ m)) :=
    fullCodeTree_isHuffmanTree_of_tail_ge hD hm (fun _ ↦ by
      simp only [SortedProbDist.uniform_apply]; positivity) hU_tail
  have hL_U : minExpectedLength D (SortedProbDist.uniform (D ^ m)) = (m : ℝ) := by
    rw [← hT_U.isOptimal hD hn_ge2 (fun _ ↦ by
      simp only [SortedProbDist.uniform_apply]; positivity), CodeTree.expectedLength_def]
    simp only [fullCodeTree_leaf, baseDWord_length, ← Finset.sum_mul,
      (SortedProbDist.uniform (D ^ m)).sum_eq_one, one_mul]
  rw [← hL_U]
  exact minExpectedLength_le_of_le hD hn_pos (SortedProbDist.uniform_le Q)

end Papers.arxiv_1903_03755
