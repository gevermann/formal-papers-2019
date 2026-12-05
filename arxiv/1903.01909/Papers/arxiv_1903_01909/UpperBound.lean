module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Daniel Valenzuela,
   Gonzalo Navarro, Simon J. Puglisi, "Lempel-Ziv-like Parsing in Small Space",
   arXiv:1903.01909, https://arxiv.org/abs/1903.01909. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_1903_01909.EntropyLemmas
public import Papers.arxiv_1903_01909.RelzPhraseBound

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Entropy Upper Bounds for Rightmost Encodings and ReLZ (Lemma 3 & Theorem 1)

This module proves **Lemma 3** (`lem:entropy`), the closest-preceding-equal-phrase remark
(`main.tex:388`), and **Theorem 1** (`thm:relz-entropy`) of Kosolobov, Valenzuela, Navarro,
and Puglisi, "Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`, Section 4):

- `sum_dist_eq_phrase_le`: telescoping distance sum `≤ n` over equal phrases for any distance
  assignment dominated by `phraseStart ws j - phraseStart ws i` on equal phrases (covering both
  `rightmostDist` and the closest-preceding-equal-phrase encoding `closestEqualDist`).
- `generalCostBound_finite_bound_small` & `generalCostBound_finite_bound_k0`: explicit
  non-asymptotic bit-cost upper bounds on `generalCostBound`.
- **Lemma 3** (`lem:entropy`): `rightmost_encoding_entropy_bound` (and `generalCostBound` version
  covering `closestEqualDist`).
- **Theorem 1** (`thm:relz-entropy`): `relz_rightmost_entropy_bound` and concrete lossless
  Elias-delta/gamma bit-length corollary `relz_encodeBitsRightmost_entropy_bound`.
-/

public section

namespace Papers.arxiv_1903_01909

open Filter Topology

/-! ## Distance telescoping and closest-preceding-equal-phrase encoding -/

section DistanceTelescoping

private theorem log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

variable {α : Type*}

/-- **Telescoping distance sum**: for any distance assignment `dist` satisfying
`dist i ≤ phraseStart ws i` and `dist j ≤ phraseStart ws j - phraseStart ws i` whenever
`i < j` and `ws[i] = ws[j]`, the sum of `dist i` over any set `S` of indices with equal phrases
is at most `ws.flatten.length`. -/
theorem sum_dist_eq_phrase_le (ws : List (List α)) (dist : Fin ws.length → ℕ)
    (hle : ∀ i, dist i ≤ phraseStart ws i.val)
    (hgap : ∀ i j : Fin ws.length, i.val < j.val → ws[i.val] = ws[j.val] →
      dist j ≤ phraseStart ws j.val - phraseStart ws i.val)
    (P : List α) (S : Finset (Fin ws.length)) (hS : ∀ i ∈ S, ws[i.val] = P) :
    ∑ i ∈ S, dist i ≤ ws.flatten.length := by
  suffices hstrong : ∀ (k : ℕ) (T : Finset (Fin ws.length)), T.card = k →
      (∀ i ∈ T, ws[i.val] = P) → (hT : T.Nonempty) →
      ∑ i ∈ T, dist i ≤ phraseStart ws (T.max' hT).val by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact (hstrong S.card S rfl hS hne).trans (phraseStart_le_flatten_length ws _)
  intro k
  induction k with
  | zero => intro T hcard _ hT; exact absurd hcard hT.card_pos.ne'
  | succ k ih =>
    intro T hcard hTP hT
    set m := T.max' hT
    have hm : m ∈ T := Finset.max'_mem T hT
    rw [← Finset.add_sum_erase T dist hm]
    set T' := T.erase m
    have hcard' : T'.card = k := by
      have h1 : T'.card = T.card - 1 := Finset.card_erase_of_mem hm
      omega
    rcases T'.eq_empty_or_nonempty with hemp | hT'
    · rw [hemp, Finset.sum_empty, add_zero]
      exact hle m
    · set m' := T'.max' hT'
      have hm'_mem : m' ∈ T' := Finset.max'_mem T' hT'
      have hm'_T : m' ∈ T := Finset.mem_of_mem_erase hm'_mem
      have hm'_ne : m' ≠ m := (Finset.mem_erase.1 hm'_mem).1
      have hm'_le : m' ≤ m := Finset.le_max' T m' hm'_T
      have hm'_lt : m'.val < m.val := lt_of_le_of_ne hm'_le (Fin.val_ne_of_ne hm'_ne)
      have hih : ∑ i ∈ T', dist i ≤ phraseStart ws m'.val :=
        ih T' hcard' (fun i hi => hTP i (Finset.mem_of_mem_erase hi)) hT'
      have hgap_m : dist m ≤ phraseStart ws m.val - phraseStart ws m'.val :=
        hgap m' m hm'_lt ((hTP m' hm'_T).trans (hTP m hm).symm)
      have hmono : phraseStart ws m'.val ≤ phraseStart ws m.val :=
        phraseStart_mono ws hm'_lt.le
      omega

/-- Closest-preceding-equal-phrase distance (`arXiv:1903.01909`, remark following Lemma 3,
`main.tex:388`): if there is a previous phrase `j < i` equal to `ws[i]`, point to the largest
such `j` (distance `phraseStart ws i - phraseStart ws j`); otherwise use `rightmostDist ws i`. -/
def closestEqualDist [DecidableEq α] (ws : List (List α)) (i : Fin ws.length) : ℕ :=
  let prev := Finset.univ.filter fun j : Fin ws.length => j.val < i.val ∧ ws[j.val] = ws[i.val]
  if h : prev.Nonempty then
    phraseStart ws i.val - phraseStart ws (prev.max' h).val
  else
    rightmostDist ws i.val

/-- `closestEqualDist ws i ≤ phraseStart ws i`. -/
theorem closestEqualDist_le_phraseStart [DecidableEq α] (ws : List (List α)) (i : Fin ws.length) :
    closestEqualDist ws i ≤ phraseStart ws i.val := by
  simp only [closestEqualDist]
  split_ifs with h
  · exact Nat.sub_le _ _
  · exact rightmostDist_le_phraseStart ws i

/-- `closestEqualDist ws j ≤ phraseStart ws j - phraseStart ws i` whenever `i < j` and
`ws[i] = ws[j]`. -/
theorem closestEqualDist_le_sub_of_eq [DecidableEq α] (ws : List (List α))
    {i j : Fin ws.length} (hij : i.val < j.val) (heq : ws[i.val] = ws[j.val]) :
    closestEqualDist ws j ≤ phraseStart ws j.val - phraseStart ws i.val := by
  simp only [closestEqualDist]
  have hi : i ∈ Finset.univ.filter fun r : Fin ws.length => r.val < j.val ∧ ws[r.val] = ws[j.val] :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hij, heq⟩
  have hne : (Finset.univ.filter fun r : Fin ws.length =>
      r.val < j.val ∧ ws[r.val] = ws[j.val]).Nonempty := ⟨i, hi⟩
  rw [dite_eq_left hne]
  have hle : i ≤ (Finset.univ.filter fun r : Fin ws.length =>
      r.val < j.val ∧ ws[r.val] = ws[j.val]).max' hne := Finset.le_max' _ i hi
  have hmono : phraseStart ws i.val ≤
      phraseStart ws ((Finset.univ.filter fun r : Fin ws.length =>
        r.val < j.val ∧ ws[r.val] = ws[j.val]).max' hne).val :=
    phraseStart_mono ws hle
  omega

/-- `closestEqualDist` has the exact same copying-phrase support as `rightmostDist`. -/
theorem closestEqualDist_pos_iff [DecidableEq α] {ws : List (List α)}
    (hws : IsLzLike [] ws) (i : Fin ws.length) :
    0 < closestEqualDist ws i ↔ 0 < rightmostDist ws i.val := by
  simp only [closestEqualDist]
  split_ifs with h
  · set m := (Finset.univ.filter fun j : Fin ws.length =>
      j.val < i.val ∧ ws[j.val] = ws[i.val]).max' h
    have hm := Finset.mem_filter.1 (Finset.max'_mem _ h)
    have hne : ∀ u ∈ ws, u ≠ [] := fun u hu => ne_nil_of_isLzLike hws u hu
    have hlen_lt : phraseStart ws m.val < phraseStart ws i.val :=
      phraseStart_lt_of_lt hne hm.2.1 i.isLt.le
    have hright_pos : 0 < rightmostDist ws i.val := by
      by_contra h0
      have h0' : rightmostDist ws i.val = 0 := by omega
      obtain ⟨a, ha, hnotmem⟩ := (rightmostDist_eq_zero_iff hws i.isLt).1 h0'
      have hma : ws[m.val] = [a] := hm.2.2.trans ha
      apply hnotmem
      refine List.mem_flatten.2 ⟨ws[m.val], ?_, by rw [hma]; simp⟩
      rw [List.mem_iff_getElem]
      exact ⟨m.val, by rw [List.length_take]; exact lt_min hm.2.1 m.isLt, List.getElem_take⟩
    exact ⟨fun _ => hright_pos, fun _ => by omega⟩
  · rfl

end DistanceTelescoping

/-! ## Non-asymptotic bit-cost upper bounds -/

section NonAsymptoticBounds

variable {α : Type*}

private theorem logb_two_le_two_div_log_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≤ (2 / Real.log 2) * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h1 : Real.logb 2 x = 2 * Real.logb 2 (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.logb_pow]
    norm_num
  rw [h1]
  have h2 : Real.logb 2 (Real.sqrt x) ≤ (Real.sqrt x - 1) / Real.log 2 :=
    logb_two_le_div_log_two hs
  have h3 : (Real.sqrt x - 1) / Real.log 2 ≤ Real.sqrt x / Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith) log_two_pos.le
  have h4 : 2 * Real.logb 2 (Real.sqrt x) ≤ 2 * (Real.sqrt x / Real.log 2) := by linarith
  linarith [show 2 * (Real.sqrt x / Real.log 2) = (2 / Real.log 2) * Real.sqrt x by ring]

private theorem logb_two_le_four_div_log_mul_fourth_root {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≤ (4 / Real.log 2) * Real.sqrt (Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 : Real.logb 2 x = 2 * Real.logb 2 (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.logb_pow]; norm_num
  rw [h1]
  have h2 := logb_two_le_two_div_log_mul_sqrt hs
  linarith [show 2 * ((2 / Real.log 2) * Real.sqrt (Real.sqrt x)) =
    (4 / Real.log 2) * Real.sqrt (Real.sqrt x) by ring]

private theorem count_eq_card_filter_phrases [DecidableEq α] (ws : List (List α)) (P : List α) :
    ws.count P = (Finset.univ.filter fun j : Fin ws.length => ws[j.val] = P).card := by
  rw [List.count_eq_length_filter]
  have hmap : ws = (List.finRange ws.length).map fun j : Fin ws.length => ws[j.val] :=
    List.ext_getElem (by simp) (by simp)
  conv_lhs => rw [hmap, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext j; simp [beq_iff_eq]

/-- Core information-theoretic bound combining the telescoping sum over copying phrases,
Lemma 1 (`exists_markovProcess_achieve_empiricalEntropy`), and Lemma 2 (`parsing_entropy_bound`). -/
private theorem copy_and_lit_log_sum_le [Fintype α] [DecidableEq α]
    {ws : List (List α)} (hws : IsLzLike [] ws) (hws_ne : ws ≠ [])
    (dist : Fin ws.length → ℕ)
    (hle : ∀ i, dist i ≤ phraseStart ws i.val)
    (hgap : ∀ i j : Fin ws.length, i.val < j.val → ws[i.val] = ws[j.val] →
      dist j ≤ phraseStart ws j.val - phraseStart ws i.val)
    (hpos_iff : ∀ i, 0 < dist i ↔ 0 < rightmostDist ws i.val)
    (k : ℕ) :
    let Copy := Finset.univ.filter fun i : Fin ws.length => 0 < dist i
    let Lit := Finset.univ.filter fun i : Fin ws.length => dist i = 0
    (∑ i ∈ Copy, Real.logb 2 (dist i : ℝ)) +
      (∑ i ∈ Lit, Real.logb 2 ((ws.flatten.length : ℝ) / (ws.count ws[i.val] : ℝ))) ≤
      (ws.flatten.length : ℝ) * empiricalEntropy k ws.flatten +
        2 * (ws.length : ℝ) * (k : ℝ) * Real.logb 2 (Fintype.card α) +
        2 * (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / ws.length) +
        2 * (ws.length : ℝ) / Real.log 2 := by
  intro Copy Lit
  have hne : ∀ P ∈ ws, P ≠ [] := fun P hP => ne_nil_of_isLzLike hws P hP
  have hc_pos : 0 < ws.length := List.length_pos_iff.2 hws_ne
  have hn_ge_c : ws.length ≤ ws.flatten.length := length_le_flatten_length hne
  have hn_pos : 0 < ws.flatten.length := lt_of_lt_of_le hc_pos hn_ge_c
  have hnonempty : Nonempty α := by
    have h0ne := hne ws[0] (List.getElem_mem hc_pos)
    cases h0 : ws[0] with
    | nil => exact absurd h0 h0ne
    | cons a _ => exact ⟨a⟩
  set c : ℝ := (ws.length : ℝ)
  set n : ℝ := (ws.flatten.length : ℝ)
  have hc_rpos : 0 < c := Nat.cast_pos.2 hc_pos
  have hn_rpos : 0 < n := Nat.cast_pos.2 hn_pos
  -- Step 1: Bound LHS by `∑ i, log₂(n / c_i) + Lit.card / log 2` grouping by phrase `P`.
  let phrSet : Finset (List α) := Finset.univ.image fun i : Fin ws.length => ws[i.val]
  have hstep1 : (∑ i ∈ Copy, Real.logb 2 (dist i : ℝ)) +
      (∑ i ∈ Lit, Real.logb 2 (n / (ws.count ws[i.val] : ℝ))) ≤
      (∑ i : Fin ws.length, Real.logb 2 (n / (ws.count ws[i.val] : ℝ))) +
        (Lit.card : ℝ) / Real.log 2 := by
    have hmap_all : ∀ i ∈ (Finset.univ : Finset (Fin ws.length)), ws[i.val] ∈ phrSet := fun i _ =>
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Copy) (t := phrSet)
        (fun i _ => hmap_all i (Finset.mem_univ i)),
      ← Finset.sum_fiberwise_of_maps_to (s := Lit) (t := phrSet)
        (fun i _ => hmap_all i (Finset.mem_univ i)),
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := phrSet) hmap_all,
      ← Finset.sum_add_distrib]
    have hlit_card_sum : (Lit.card : ℝ) / Real.log 2 =
        ∑ P ∈ phrSet, ((Lit.filter fun i => ws[i.val] = P).card : ℝ) / Real.log 2 := by
      rw [← Finset.sum_div]
      congr 1
      have hcard := Finset.sum_card_fiberwise_eq_card_filter Lit phrSet (fun i => ws[i.val])
      rw [Finset.filter_true_of_mem (fun i _ => hmap_all i (Finset.mem_univ i))] at hcard
      exact_mod_cast hcard.symm
    rw [hlit_card_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    set CopyP := Copy.filter fun i => ws[i.val] = P
    set LitP := Lit.filter fun i => ws[i.val] = P
    set AllP := Finset.univ.filter fun i : Fin ws.length => ws[i.val] = P
    have hdisj : Disjoint CopyP LitP := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [CopyP, LitP, Copy, Lit, Finset.mem_filter] at h1 h2; omega
    have hunion : CopyP ∪ LitP = AllP := by
      ext i
      simp only [CopyP, LitP, AllP, Copy, Lit, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; by_cases hd : 0 < dist i
        · exact Or.inl ⟨hd, h⟩
        · exact Or.inr ⟨by omega, h⟩
    have hcard_eq : CopyP.card + LitP.card = AllP.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hAll_eq : AllP.card = ws.count P := (count_eq_card_filter_phrases ws P).symm
    have hLitP_le1 : LitP.card ≤ 1 := by
      refine Finset.card_le_one.2 fun i₁ hi₁ i₂ hi₂ => ?_
      simp only [LitP, Lit, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hr₁ : rightmostDist ws i₁.val = 0 := by
        by_contra hne0
        have := (hpos_iff i₁).2 (Nat.pos_of_ne_zero hne0); omega
      have hr₂ : rightmostDist ws i₂.val = 0 := by
        by_contra hne0
        have := (hpos_iff i₂).2 (Nat.pos_of_ne_zero hne0); omega
      obtain ⟨a₁, ha₁, _⟩ := (rightmostDist_eq_zero_iff hws i₁.isLt).1 hr₁
      obtain ⟨a₂, ha₂, _⟩ := (rightmostDist_eq_zero_iff hws i₂.isLt).1 hr₂
      have haeq : a₁ = a₂ := by
        have h12 : [a₁] = [a₂] := ha₁.symm.trans (hi₁.2.trans (hi₂.2.symm.trans ha₂))
        simpa using h12
      subst haeq
      have hmem_flat : a₁ ∈ ws.flatten :=
        List.mem_flatten.2 ⟨ws[i₁.val], List.getElem_mem i₁.isLt, by rw [ha₁]; simp⟩
      obtain ⟨i₀, _, huniq⟩ := existsUnique_literal_of_mem_flatten hws hmem_flat
      exact (huniq i₁ ⟨hr₁, ha₁⟩).trans (huniq i₂ ⟨hr₂, ha₂⟩).symm
    -- Simplify `∑ i ∈ LitP` and `∑ i ∈ AllP`.
    have hsum_LitP : ∑ i ∈ LitP, Real.logb 2 (n / (ws.count ws[i.val] : ℝ)) =
        (LitP.card : ℝ) * Real.logb 2 (n / (AllP.card : ℝ)) := by
      have hcongr : ∑ i ∈ LitP, Real.logb 2 (n / (ws.count ws[i.val] : ℝ)) =
          ∑ _i ∈ LitP, Real.logb 2 (n / (AllP.card : ℝ)) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [LitP, Finset.mem_filter] at hi
          rw [hi.2, ← hAll_eq]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hsum_AllP : ∑ i ∈ AllP, Real.logb 2 (n / (ws.count ws[i.val] : ℝ)) =
        (AllP.card : ℝ) * Real.logb 2 (n / (AllP.card : ℝ)) := by
      have hcongr : ∑ i ∈ AllP, Real.logb 2 (n / (ws.count ws[i.val] : ℝ)) =
          ∑ _i ∈ AllP, Real.logb 2 (n / (AllP.card : ℝ)) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [AllP, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hi, ← hAll_eq]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_LitP, hsum_AllP]
    rcases CopyP.eq_empty_or_nonempty with hemp | hneC
    · have hEq : LitP.card = AllP.card := by
        rw [hemp, Finset.card_empty, zero_add] at hcard_eq
        exact hcard_eq
      rw [hemp, Finset.sum_empty, zero_add, hEq]
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) AllP.card) log_two_pos.le]
    · have hsum_d_le : ∑ i ∈ CopyP, (dist i : ℝ) ≤ n := by
        have hnat := sum_dist_eq_phrase_le ws dist hle hgap P CopyP fun i hi =>
          (Finset.mem_filter.1 hi).2
        change (∑ i ∈ CopyP, (dist i : ℝ)) ≤ (ws.flatten.length : ℝ)
        exact_mod_cast hnat
      have hjensen := sum_logb_two_le hneC (fun i => (dist i : ℝ)) fun i hi => by
        simp only [CopyP, Copy, Finset.mem_filter] at hi
        exact Nat.cast_pos.2 hi.1.2
      have hC_pos : (0 : ℝ) < (CopyP.card : ℝ) := Nat.cast_pos.2 hneC.card_pos
      have hcopy_le : ∑ i ∈ CopyP, Real.logb 2 (dist i : ℝ) ≤
          (CopyP.card : ℝ) * Real.logb 2 (n / (CopyP.card : ℝ)) := by
        refine hjensen.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
        refine Real.logb_le_logb_of_le (by norm_num) ?_
          (div_le_div_of_nonneg_right hsum_d_le hC_pos.le)
        exact div_pos (Finset.sum_pos (fun i hi => by
          simp only [CopyP, Copy, Finset.mem_filter] at hi
          exact Nat.cast_pos.2 hi.1.2) hneC) hC_pos
      have hLit_cases : LitP.card = 0 ∨ LitP.card = 1 := by omega
      rcases hLit_cases with hL0 | hL1
      · have hEq : CopyP.card = AllP.card := by omega
        rw [hL0, Nat.cast_zero, zero_mul, zero_div, add_zero, add_zero, ← hEq]
        exact hcopy_le
      · have hAll_eq_succ : (AllP.card : ℝ) = (CopyP.card : ℝ) + 1 := by
          exact_mod_cast (show AllP.card = CopyP.card + 1 by omega)
        have hAll_pos : (0 : ℝ) < (AllP.card : ℝ) := by linarith
        have hratio : n / (CopyP.card : ℝ) =
            (n / (AllP.card : ℝ)) * ((AllP.card : ℝ) / (CopyP.card : ℝ)) := by
          field_simp [hC_pos.ne', hAll_pos.ne']
        have hlog_split : Real.logb 2 (n / (CopyP.card : ℝ)) =
            Real.logb 2 (n / (AllP.card : ℝ)) +
              Real.logb 2 ((AllP.card : ℝ) / (CopyP.card : ℝ)) := by
          rw [hratio, Real.logb_mul (by positivity) (by positivity)]
        have hgap_log : (CopyP.card : ℝ) * Real.logb 2 ((AllP.card : ℝ) / (CopyP.card : ℝ)) ≤
            1 / Real.log 2 := by
          calc (CopyP.card : ℝ) * Real.logb 2 ((AllP.card : ℝ) / (CopyP.card : ℝ))
              ≤ (CopyP.card : ℝ) * (((AllP.card : ℝ) / (CopyP.card : ℝ) - 1) / Real.log 2) :=
                mul_le_mul_of_nonneg_left (logb_two_le_div_log_two (by positivity)) hC_pos.le
            _ = 1 / Real.log 2 := by
                rw [hAll_eq_succ]
                field_simp [hC_pos.ne', log_two_pos.ne']
                ring
        rw [hlog_split] at hcopy_le
        rw [hL1, Nat.cast_one, one_mul]
        linarith [show (AllP.card : ℝ) * Real.logb 2 (n / (AllP.card : ℝ)) =
          (CopyP.card : ℝ) * Real.logb 2 (n / (AllP.card : ℝ)) +
            Real.logb 2 (n / (AllP.card : ℝ)) by rw [hAll_eq_succ]; ring]
  -- Step 2: Split `log₂(n / c_i) = log₂(c / c_i) + log₂(n / c)` and apply Lemmas 1 and 2.
  have hsplit_nc : ∑ i : Fin ws.length, Real.logb 2 (n / (ws.count ws[i.val] : ℝ)) =
      (∑ i : Fin ws.length, Real.logb 2 (c / (ws.count ws[i.val] : ℝ))) +
        c * Real.logb 2 (n / c) := by
    have hterm : ∀ i : Fin ws.length,
        Real.logb 2 (n / (ws.count ws[i.val] : ℝ)) =
          Real.logb 2 (c / (ws.count ws[i.val] : ℝ)) + Real.logb 2 (n / c) := by
      intro i
      have hcnt : (0 : ℝ) < (ws.count ws[i.val] : ℝ) :=
        Nat.cast_pos.2 (List.count_pos_iff.2 (List.getElem_mem i.isLt))
      have heq : n / (ws.count ws[i.val] : ℝ) = (c / (ws.count ws[i.val] : ℝ)) * (n / c) := by
        field_simp [hc_rpos.ne', hcnt.ne']
      rw [heq, Real.logb_mul (by positivity) (by positivity)]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  obtain ⟨Q, hQ_pos, hQ_eq⟩ := exists_markovProcess_achieve_empiricalEntropy k ws.flatten
  have hlem2 := parsing_entropy_bound Q ws hne hQ_pos
  rw [hQ_eq] at hlem2
  have hLit_le_c : (Lit.card : ℝ) ≤ c := by
    have : Lit.card ≤ (Finset.univ : Finset (Fin ws.length)).card := Finset.card_le_univ _
    simpa [c] using (Nat.cast_le (α := ℝ)).2 this
  have hLit_div : (Lit.card : ℝ) / Real.log 2 ≤ c / Real.log 2 :=
    div_le_div_of_nonneg_right hLit_le_c log_two_pos.le
  dsimp only [c, n] at hstep1 hsplit_nc hLit_div ⊢
  have h2div : 2 * (ws.length : ℝ) / Real.log 2 =
      (ws.length : ℝ) / Real.log 2 + (ws.length : ℝ) / Real.log 2 := by ring
  have h2log : 2 * (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (ws.length : ℝ)) =
      (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (ws.length : ℝ)) +
        (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (ws.length : ℝ)) := by ring
  linarith

/-- Literal cardinality is at most `Fintype.card α`. -/
private theorem card_lit_le_card_alpha [Fintype α] [DecidableEq α]
    {ws : List (List α)} (hws : IsLzLike [] ws) (dist : Fin ws.length → ℕ)
    (hpos_iff : ∀ i, 0 < dist i ↔ 0 < rightmostDist ws i.val) :
    (Finset.univ.filter fun i : Fin ws.length => dist i = 0).card ≤ Fintype.card α := by
  let Lit := Finset.univ.filter fun i : Fin ws.length => dist i = 0
  have hne : ∀ P ∈ ws, P ≠ [] := fun P hP => ne_nil_of_isLzLike hws P hP
  let symOf : Fin ws.length → α := fun i =>
    ws[i.val][0]'(List.length_pos_of_ne_nil (hne _ (List.getElem_mem i.isLt)))
  have hinj : Set.InjOn symOf (Lit : Set (Fin ws.length)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, Lit, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hr₁ : rightmostDist ws i₁.val = 0 := by
      by_contra hne0; have := (hpos_iff i₁).2 (Nat.pos_of_ne_zero hne0); omega
    have hr₂ : rightmostDist ws i₂.val = 0 := by
      by_contra hne0; have := (hpos_iff i₂).2 (Nat.pos_of_ne_zero hne0); omega
    obtain ⟨a₁, ha₁, _⟩ := (rightmostDist_eq_zero_iff hws i₁.isLt).1 hr₁
    obtain ⟨a₂, ha₂, _⟩ := (rightmostDist_eq_zero_iff hws i₂.isLt).1 hr₂
    have hs₁ : symOf i₁ = a₁ := by simp [symOf, ha₁]
    have hs₂ : symOf i₂ = a₂ := by simp [symOf, ha₂]
    have haeq : a₁ = a₂ := hs₁.symm.trans (heq.trans hs₂)
    subst haeq
    have hmem : a₁ ∈ ws.flatten :=
      List.mem_flatten.2 ⟨ws[i₁.val], List.getElem_mem i₁.isLt, by rw [ha₁]; simp⟩
    obtain ⟨i₀, _, huniq⟩ := existsUnique_literal_of_mem_flatten hws hmem
    exact (huniq i₁ ⟨hr₁, ha₁⟩).trans (huniq i₂ ⟨hr₂, ha₂⟩).symm
  calc Lit.card = (Lit.image symOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card α := Finset.card_le_univ _

/-- Jensen lower bound for literal phrase frequencies (`main.tex:383`):
`|Lit| * log₂ |Lit| ≤ ∑_{i ∈ Lit} log₂(n / c_i)`. -/
private theorem lit_entropy_lower [DecidableEq α]
    {ws : List (List α)} (hws : IsLzLike [] ws) (dist : Fin ws.length → ℕ)
    (hpos_iff : ∀ i, 0 < dist i ↔ 0 < rightmostDist ws i.val) :
    let Lit := Finset.univ.filter fun i : Fin ws.length => dist i = 0
    (Lit.card : ℝ) * Real.logb 2 (Lit.card : ℝ) ≤
      ∑ i ∈ Lit, Real.logb 2 ((ws.flatten.length : ℝ) / (ws.count ws[i.val] : ℝ)) := by
  intro Lit
  rcases Lit.eq_empty_or_nonempty with hemp | hneL
  · simp [hemp]
  have hne : ∀ P ∈ ws, P ≠ [] := fun P hP => ne_nil_of_isLzLike hws P hP
  have hL_pos : (0 : ℝ) < (Lit.card : ℝ) := Nat.cast_pos.2 hneL.card_pos
  have hn_pos : (0 : ℝ) < (ws.flatten.length : ℝ) := by
    obtain ⟨i₀, _⟩ := hneL
    have hc : 0 < ws.length := Fin.pos i₀
    exact Nat.cast_pos.2 (lt_of_lt_of_le hc (length_le_flatten_length hne))
  -- All phrases at indices `i ∈ Lit` are pairwise distinct, so `∑_{i ∈ Lit} ws.count ws[i] ≤ n`.
  have hinj_phr : Set.InjOn (fun i : Fin ws.length => ws[i.val]) (Lit : Set (Fin ws.length)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, Lit, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hr₁ : rightmostDist ws i₁.val = 0 := by
      by_contra hne0; have := (hpos_iff i₁).2 (Nat.pos_of_ne_zero hne0); omega
    have hr₂ : rightmostDist ws i₂.val = 0 := by
      by_contra hne0; have := (hpos_iff i₂).2 (Nat.pos_of_ne_zero hne0); omega
    obtain ⟨a₁, ha₁, _⟩ := (rightmostDist_eq_zero_iff hws i₁.isLt).1 hr₁
    obtain ⟨a₂, ha₂, _⟩ := (rightmostDist_eq_zero_iff hws i₂.isLt).1 hr₂
    have haeq : a₁ = a₂ := by simpa using ha₁.symm.trans (heq.trans ha₂)
    subst haeq
    have hmem : a₁ ∈ ws.flatten :=
      List.mem_flatten.2 ⟨ws[i₁.val], List.getElem_mem i₁.isLt, by rw [ha₁]; simp⟩
    obtain ⟨i₀, _, huniq⟩ := existsUnique_literal_of_mem_flatten hws hmem
    exact (huniq i₁ ⟨hr₁, ha₁⟩).trans (huniq i₂ ⟨hr₂, ha₂⟩).symm
  have hsum_cnt_le : ∑ i ∈ Lit, (ws.count ws[i.val] : ℝ) ≤ (ws.flatten.length : ℝ) := by
    have hnat : ∑ i ∈ Lit, ws.count ws[i.val] ≤ ws.length := by
      have hcard_eq : ∑ i ∈ Lit, ws.count ws[i.val] =
          ∑ P ∈ Lit.image (fun i : Fin ws.length => ws[i.val]),
            (Finset.univ.filter fun j : Fin ws.length => ws[j.val] = P).card := by
        rw [Finset.sum_image (fun a ha b hb h => hinj_phr ha hb h)]
        refine Finset.sum_congr rfl fun i _ => count_eq_card_filter_phrases ws ws[i.val]
      rw [hcard_eq, Finset.sum_card_fiberwise_eq_card_filter]
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hnat.trans (length_le_flatten_length hne)
  have hcnt_pos : ∀ i ∈ Lit, (0 : ℝ) < (ws.count ws[i.val] : ℝ) := fun i _ =>
    Nat.cast_pos.2 (List.count_pos_iff.2 (List.getElem_mem i.isLt))
  have hjensen := sum_logb_two_le hneL (fun i => (ws.count ws[i.val] : ℝ)) hcnt_pos
  have havg_pos : 0 < (∑ i ∈ Lit, (ws.count ws[i.val] : ℝ)) / (Lit.card : ℝ) :=
    div_pos (Finset.sum_pos hcnt_pos hneL) hL_pos
  have hlog_le : ∑ i ∈ Lit, Real.logb 2 (ws.count ws[i.val] : ℝ) ≤
      (Lit.card : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (Lit.card : ℝ)) := by
    refine hjensen.trans (mul_le_mul_of_nonneg_left ?_ hL_pos.le)
    exact Real.logb_le_logb_of_le (by norm_num) havg_pos
      (div_le_div_of_nonneg_right hsum_cnt_le hL_pos.le)
  rw [Real.logb_div hn_pos.ne' hL_pos.ne', mul_sub] at hlog_le
  have hsplit : ∑ i ∈ Lit, Real.logb 2 ((ws.flatten.length : ℝ) / (ws.count ws[i.val] : ℝ)) =
      (Lit.card : ℝ) * Real.logb 2 (ws.flatten.length : ℝ) -
        ∑ i ∈ Lit, Real.logb 2 (ws.count ws[i.val] : ℝ) := by
    have hterm : ∀ i ∈ Lit,
        Real.logb 2 ((ws.flatten.length : ℝ) / (ws.count ws[i.val] : ℝ)) =
          Real.logb 2 (ws.flatten.length : ℝ) - Real.logb 2 (ws.count ws[i.val] : ℝ) := fun i hi =>
      Real.logb_div hn_pos.ne' (hcnt_pos i hi).ne'
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Non-asymptotic bit-cost bound (general `k`, small/moderate alphabet regime). -/
theorem generalCostBound_finite_bound_general [Fintype α] [DecidableEq α]
    {ws : List (List α)} (hws : IsLzLike [] ws) (hws_ne : ws ≠ [])
    (dist : Fin ws.length → ℕ)
    (hle : ∀ i, dist i ≤ phraseStart ws i.val)
    (hgap : ∀ i j : Fin ws.length, i.val < j.val → ws[i.val] = ws[j.val] →
      dist j ≤ phraseStart ws j.val - phraseStart ws i.val)
    (hpos_iff : ∀ i, 0 < dist i ↔ 0 < rightmostDist ws i.val)
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    let σ := Fintype.card α
    let c : ℝ := (ws.length : ℝ)
    let n : ℝ := (ws.flatten.length : ℝ)
    generalCostBound ws dist C σ ≤
      n * empiricalEntropy k ws.flatten +
        2 * c * (k : ℝ) * Real.logb 2 σ +
        (2 + C) * c * Real.logb 2 (n / c) +
        (2 / Real.log 2 + C) * c +
        C * c * Real.logb 2 (Real.logb 2 n + 1) +
        (σ : ℝ) * (Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) := by
  intro σ c n
  have hne : ∀ P ∈ ws, P ≠ [] := fun P hP => ne_nil_of_isLzLike hws P hP
  have hc_pos : 0 < ws.length := List.length_pos_iff.2 hws_ne
  have hn_pos : 0 < ws.flatten.length := lt_of_lt_of_le hc_pos (length_le_flatten_length hne)
  have hσ_pos : 0 < σ := by
    have h0ne := hne ws[0] (List.getElem_mem hc_pos)
    cases h0 : ws[0] with
    | nil => exact absurd h0 h0ne
    | cons a _ => exact Fintype.card_pos_iff.2 ⟨a⟩
  let Copy := Finset.univ.filter fun i : Fin ws.length => 0 < dist i
  let Lit := Finset.univ.filter fun i : Fin ws.length => dist i = 0
  have hsplit := generalCostBound_eq_copy_add_lit ws dist C σ
  dsimp only at hsplit
  rw [hsplit]
  -- Bound each piece cleanly.
  have hcore := copy_and_lit_log_sum_le hws hws_ne dist hle hgap hpos_iff k
  dsimp only at hcore
  have hlit_sum_nn : 0 ≤ ∑ i ∈ Lit, Real.logb 2 (n / (ws.count ws[i.val] : ℝ)) := by
    refine Finset.sum_nonneg fun i _ => Real.logb_nonneg (by norm_num) ?_
    have hcnt_pos : (0 : ℝ) < (ws.count ws[i.val] : ℝ) :=
      Nat.cast_pos.2 (List.count_pos_iff.2 (List.getElem_mem i.isLt))
    have hcnt_le : (ws.count ws[i.val] : ℝ) ≤ n := by
      change (ws.count ws[i.val] : ℝ) ≤ (ws.flatten.length : ℝ)
      exact_mod_cast (List.count_le_length.trans (length_le_flatten_length hne))
    exact (one_le_div hcnt_pos).2 hcnt_le
  have hcopy_card_le : (Copy.card : ℝ) ≤ c := by
    have : Copy.card ≤ (Finset.univ : Finset (Fin ws.length)).card := Finset.card_le_univ _
    simpa [c] using (Nat.cast_le (α := ℝ)).2 this
  have hloglog_le : ∑ i ∈ Copy, Real.logb 2 (Real.logb 2 (dist i : ℝ) + 1) ≤
      c * Real.logb 2 (Real.logb 2 n + 1) := by
    have h1 : ∑ i ∈ Copy, Real.logb 2 (Real.logb 2 (dist i : ℝ) + 1) ≤
        ∑ _i ∈ Copy, Real.logb 2 (Real.logb 2 n + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [Copy, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hd1 : (1 : ℝ) ≤ (dist i : ℝ) := Nat.one_le_cast.2 hi
      have hd_le_n : (dist i : ℝ) ≤ n := by
        change (dist i : ℝ) ≤ (ws.flatten.length : ℝ)
        exact_mod_cast (hle i).trans (phraseStart_le_flatten_length ws _)
      have hld_nn : 0 ≤ Real.logb 2 (dist i : ℝ) := Real.logb_nonneg (by norm_num) hd1
      have hld_le : Real.logb 2 (dist i : ℝ) ≤ Real.logb 2 n :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hd_le_n
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hln_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (Nat.one_le_cast.2 hn_pos)
    have hlln_nn : 0 ≤ Real.logb 2 (Real.logb 2 n + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right hcopy_card_le hlln_nn)
  have hlen_le : ∑ i ∈ Copy, Real.logb 2 (ws[i.val].length : ℝ) ≤ c * Real.logb 2 (n / c) := by
    have hsub : ∑ i ∈ Copy, Real.logb 2 (ws[i.val].length : ℝ) ≤
        ∑ i : Fin ws.length, Real.logb 2 (ws[i.val].length : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun i =>
        Real.logb_nonneg (by norm_num)
          (Nat.one_le_cast.2 (List.length_pos_of_ne_nil (hne _ (List.getElem_mem i.isLt))))
    have hneU : (Finset.univ : Finset (Fin ws.length)).Nonempty := ⟨⟨0, hc_pos⟩, Finset.mem_univ _⟩
    have hj := sum_logb_two_le hneU (fun i : Fin ws.length => (ws[i.val].length : ℝ)) fun i _ =>
      Nat.cast_pos.2 (List.length_pos_of_ne_nil (hne _ (List.getElem_mem i.isLt)))
    have hsum_len : ∑ i : Fin ws.length, (ws[i.val].length : ℝ) = n := by
      have hnat : ∑ i : Fin ws.length, ws[i.val].length = ws.flatten.length := by
        rw [List.length_flatten, ← List.sum_ofFn]; simp
      change (∑ i : Fin ws.length, (ws[i.val].length : ℝ)) = (ws.flatten.length : ℝ)
      exact_mod_cast hnat
    rw [Finset.card_univ, Fintype.card_fin, hsum_len] at hj
    exact hsub.trans hj
  have hlit_cost_le : (Lit.card : ℝ) * (Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) ≤
      (σ : ℝ) * (Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) := by
    have hL_le_σ : (Lit.card : ℝ) ≤ (σ : ℝ) :=
      Nat.cast_le.2 (card_lit_le_card_alpha hws dist hpos_iff)
    have hlogσ_nn : 0 ≤ Real.logb 2 (σ : ℝ) :=
      Real.logb_nonneg (by norm_num) (Nat.one_le_cast.2 hσ_pos)
    have hllσ_nn : 0 ≤ Real.logb 2 (Real.logb 2 (σ : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    exact mul_le_mul_of_nonneg_right hL_le_σ (by nlinarith)
  have hC_comb : C * ((Copy.card : ℝ) +
      (∑ i ∈ Copy, Real.logb 2 (Real.logb 2 (dist i : ℝ) + 1)) +
      (∑ i ∈ Copy, Real.logb 2 (ws[i.val].length : ℝ))) ≤
      C * (c + c * Real.logb 2 (Real.logb 2 n + 1) + c * Real.logb 2 (n / c)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  dsimp only [σ, c, n, Copy, Lit] at hlit_sum_nn hlit_cost_le hC_comb hcore ⊢
  have hring : (2 + C) * (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (ws.length : ℝ)) +
        (2 / Real.log 2 + C) * (ws.length : ℝ) +
        C * (ws.length : ℝ) * Real.logb 2 (Real.logb 2 (ws.flatten.length : ℝ) + 1) =
      2 * (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (ws.length : ℝ)) +
        2 * (ws.length : ℝ) / Real.log 2 +
        C * ((ws.length : ℝ) +
          (ws.length : ℝ) * Real.logb 2 (Real.logb 2 (ws.flatten.length : ℝ) + 1) +
          (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (ws.length : ℝ))) := by ring
  linarith

/-- Non-asymptotic bit-cost bound for `k = 0` (large alphabet regime `σ > 2^{√(log₂ n)}`). -/
theorem generalCostBound_finite_bound_k0 [Fintype α] [DecidableEq α]
    {ws : List (List α)} (hws : IsLzLike [] ws) (hws_ne : ws ≠ [])
    (dist : Fin ws.length → ℕ)
    (hle : ∀ i, dist i ≤ phraseStart ws i.val)
    (hgap : ∀ i j : Fin ws.length, i.val < j.val → ws[i.val] = ws[j.val] →
      dist j ≤ phraseStart ws j.val - phraseStart ws i.val)
    (hpos_iff : ∀ i, 0 < dist i ↔ 0 < rightmostDist ws i.val)
    {C : ℝ} (hC : 0 ≤ C) :
    let σ := Fintype.card α
    let c : ℝ := (ws.length : ℝ)
    let n : ℝ := (ws.flatten.length : ℝ)
    generalCostBound ws dist C σ ≤
      n * empiricalEntropy 0 ws.flatten +
        (2 + C) * c * Real.logb 2 (n / c) +
        (2 / Real.log 2 + C) * c +
        C * c * Real.logb 2 (Real.logb 2 n + 1) +
        (σ : ℝ) / Real.log 2 +
        C * n * (1 + Real.logb 2 (Real.logb 2 σ + 1)) := by
  intro σ c n
  have hne : ∀ P ∈ ws, P ≠ [] := fun P hP => ne_nil_of_isLzLike hws P hP
  have hc_pos : 0 < ws.length := List.length_pos_iff.2 hws_ne
  have hn_pos : 0 < ws.flatten.length := lt_of_lt_of_le hc_pos (length_le_flatten_length hne)
  have hσ_pos : 0 < σ := by
    have h0ne := hne ws[0] (List.getElem_mem hc_pos)
    cases h0 : ws[0] with
    | nil => exact absurd h0 h0ne
    | cons a _ => exact Fintype.card_pos_iff.2 ⟨a⟩
  let Copy := Finset.univ.filter fun i : Fin ws.length => 0 < dist i
  let Lit := Finset.univ.filter fun i : Fin ws.length => dist i = 0
  have hsplit := generalCostBound_eq_copy_add_lit ws dist C σ
  dsimp only at hsplit
  rw [hsplit, mul_add]
  have hcore := copy_and_lit_log_sum_le hws hws_ne dist hle hgap hpos_iff 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hcore
  have hlit_low := lit_entropy_lower hws dist hpos_iff
  dsimp only at hlit_low
  have hlit_σ_gap : (Lit.card : ℝ) * Real.logb 2 (σ : ℝ) ≤
      (Lit.card : ℝ) * Real.logb 2 (Lit.card : ℝ) + (σ : ℝ) / Real.log 2 := by
    rcases eq_or_ne Lit.card 0 with h0 | hne0
    · simp only [h0, Nat.cast_zero, zero_mul, zero_add]
      exact div_nonneg (Nat.cast_nonneg _) log_two_pos.le
    · have hLp : (0 : ℝ) < (Lit.card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hne0)
      have hσp : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.2 hσ_pos
      have hsplit : Real.logb 2 (σ : ℝ) =
          Real.logb 2 (Lit.card : ℝ) + Real.logb 2 ((σ : ℝ) / (Lit.card : ℝ)) := by
        rw [Real.logb_div hσp.ne' hLp.ne']; ring
      rw [hsplit, mul_add]
      have hgap_σ : (Lit.card : ℝ) * Real.logb 2 ((σ : ℝ) / (Lit.card : ℝ)) ≤
          (σ : ℝ) / Real.log 2 := by
        calc (Lit.card : ℝ) * Real.logb 2 ((σ : ℝ) / (Lit.card : ℝ))
            ≤ (Lit.card : ℝ) * (((σ : ℝ) / (Lit.card : ℝ) - 1) / Real.log 2) :=
              mul_le_mul_of_nonneg_left (logb_two_le_div_log_two (div_pos hσp hLp)) hLp.le
          _ = ((σ : ℝ) - (Lit.card : ℝ)) / Real.log 2 := by
              field_simp [hLp.ne', log_two_pos.ne']
          _ ≤ (σ : ℝ) / Real.log 2 :=
              div_le_div_of_nonneg_right (by linarith) log_two_pos.le
      linarith
  have hcopy_card_le : (Copy.card : ℝ) ≤ c := by
    have : Copy.card ≤ (Finset.univ : Finset (Fin ws.length)).card := Finset.card_le_univ _
    simpa [c] using (Nat.cast_le (α := ℝ)).2 this
  have hlit_le_n : (Lit.card : ℝ) ≤ n := by
    have h1 : Lit.card ≤ ws.length := by
      simpa using Finset.card_le_univ Lit
    change (Lit.card : ℝ) ≤ (ws.flatten.length : ℝ)
    exact_mod_cast h1.trans (length_le_flatten_length hne)
  have hlit_ovh : (Lit.card : ℝ) * (C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) ≤
      C * n * (1 + Real.logb 2 (Real.logb 2 σ + 1)) := by
    have hlogσ_nn : 0 ≤ Real.logb 2 (σ : ℝ) :=
      Real.logb_nonneg (by norm_num) (Nat.one_le_cast.2 hσ_pos)
    have hllσ_nn : 0 ≤ Real.logb 2 (Real.logb 2 (σ : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    calc (Lit.card : ℝ) * (C * (1 + Real.logb 2 (Real.logb 2 σ + 1)))
        ≤ n * (C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) :=
          mul_le_mul_of_nonneg_right hlit_le_n (by nlinarith)
      _ = C * n * (1 + Real.logb 2 (Real.logb 2 σ + 1)) := by ring
  have hloglog_le : ∑ i ∈ Copy, Real.logb 2 (Real.logb 2 (dist i : ℝ) + 1) ≤
      c * Real.logb 2 (Real.logb 2 n + 1) := by
    have h1 : ∑ i ∈ Copy, Real.logb 2 (Real.logb 2 (dist i : ℝ) + 1) ≤
        ∑ _i ∈ Copy, Real.logb 2 (Real.logb 2 n + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [Copy, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hd1 : (1 : ℝ) ≤ (dist i : ℝ) := Nat.one_le_cast.2 hi
      have hd_le_n : (dist i : ℝ) ≤ n := by
        change (dist i : ℝ) ≤ (ws.flatten.length : ℝ)
        exact_mod_cast (hle i).trans (phraseStart_le_flatten_length ws _)
      have hld_nn : 0 ≤ Real.logb 2 (dist i : ℝ) := Real.logb_nonneg (by norm_num) hd1
      have hld_le : Real.logb 2 (dist i : ℝ) ≤ Real.logb 2 n :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hd_le_n
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hln_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (Nat.one_le_cast.2 hn_pos)
    have hlln_nn : 0 ≤ Real.logb 2 (Real.logb 2 n + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right hcopy_card_le hlln_nn)
  have hlen_le : ∑ i ∈ Copy, Real.logb 2 (ws[i.val].length : ℝ) ≤ c * Real.logb 2 (n / c) := by
    have hsub : ∑ i ∈ Copy, Real.logb 2 (ws[i.val].length : ℝ) ≤
        ∑ i : Fin ws.length, Real.logb 2 (ws[i.val].length : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun i =>
        Real.logb_nonneg (by norm_num)
          (Nat.one_le_cast.2 (List.length_pos_of_ne_nil (hne _ (List.getElem_mem i.isLt))))
    have hneU : (Finset.univ : Finset (Fin ws.length)).Nonempty := ⟨⟨0, hc_pos⟩, Finset.mem_univ _⟩
    have hj := sum_logb_two_le hneU (fun i : Fin ws.length => (ws[i.val].length : ℝ)) fun i _ =>
      Nat.cast_pos.2 (List.length_pos_of_ne_nil (hne _ (List.getElem_mem i.isLt)))
    have hsum_len : ∑ i : Fin ws.length, (ws[i.val].length : ℝ) = n := by
      have hnat : ∑ i : Fin ws.length, ws[i.val].length = ws.flatten.length := by
        rw [List.length_flatten, ← List.sum_ofFn]; simp
      change (∑ i : Fin ws.length, (ws[i.val].length : ℝ)) = (ws.flatten.length : ℝ)
      exact_mod_cast hnat
    rw [Finset.card_univ, Fintype.card_fin, hsum_len] at hj
    exact hsub.trans hj
  have hC_comb : C * ((Copy.card : ℝ) +
      (∑ i ∈ Copy, Real.logb 2 (Real.logb 2 (dist i : ℝ) + 1)) +
      (∑ i ∈ Copy, Real.logb 2 (ws[i.val].length : ℝ))) ≤
      C * (c + c * Real.logb 2 (Real.logb 2 n + 1) + c * Real.logb 2 (n / c)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  dsimp only [σ, c, n, Copy, Lit] at hcore hlit_low hlit_σ_gap hlit_ovh hC_comb ⊢
  have hring : (2 + C) * (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (ws.length : ℝ)) +
        (2 / Real.log 2 + C) * (ws.length : ℝ) +
        C * (ws.length : ℝ) * Real.logb 2 (Real.logb 2 (ws.flatten.length : ℝ) + 1) =
      2 * (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (ws.length : ℝ)) +
        2 * (ws.length : ℝ) / Real.log 2 +
        C * ((ws.length : ℝ) +
          (ws.length : ℝ) * Real.logb 2 (Real.logb 2 (ws.flatten.length : ℝ) + 1) +
          (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / (ws.length : ℝ))) := by ring
  linarith

end NonAsymptoticBounds

/-! ## Lemma 3 (`lem:entropy`) and Theorem 1 (`thm:relz-entropy`) -/

section AsymptoticBounds

private theorem logb_base_change {a b : ℝ} (ha : 1 < a) :
    Real.logb a b = Real.logb 2 b / Real.logb 2 a := by
  have hlog2 : Real.log 2 ≠ 0 := log_two_pos.ne'
  have hloga : Real.log a ≠ 0 := (Real.log_pos ha).ne'
  simp only [Real.logb]
  field_simp [hlog2, hloga]

/-- Elementary threshold helper: for any `B > 0`, `Real.logb 2 n ≥ B` for all `n ≥ 2 ^ ⌈B⌉₊`. -/
private theorem logb_two_ge_of_ge_two_pow (B : ℝ) {n : ℕ} (hn : 2 ^ Nat.ceil B ≤ n) :
    B ≤ Real.logb 2 (n : ℝ) := by
  have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
  have h2 : (2 : ℝ) ^ Nat.ceil B ≤ (n : ℝ) := by exact_mod_cast hn
  have h3 : (Nat.ceil B : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (Nat.ceil B : ℝ)
        = (Nat.ceil B : ℝ) * Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num), mul_one]
      _ = Real.logb 2 ((2 : ℝ) ^ Nat.ceil B) := (Real.logb_pow 2 2 _).symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
  linarith

private theorem logb_two_le_self_of_ge16 {n : ℕ} (hn : 16 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hl2 : 0 < Real.log 2 := log_two_pos
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h; linarith
  have h4_le_sqrt : 4 ≤ Real.sqrt (n : ℝ) := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hsq4]
    exact Real.sqrt_le_sqrt h16
  have hsq : Real.logb 2 (n : ℝ) ≤ (2 / Real.log 2) * Real.sqrt (n : ℝ) :=
    logb_two_le_two_div_log_mul_sqrt hn_pos
  have h2div : 2 / Real.log 2 ≤ 4 := by rw [div_le_iff₀ hl2]; linarith
  calc Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) :=
        hsq.trans (mul_le_mul_of_nonneg_right h2div (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right h4_le_sqrt (Real.sqrt_nonneg _)
    _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le

private theorem mul_sqrt_div_eq_sqrt_mul {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    c * Real.sqrt (n / c) = Real.sqrt (c * n) := by
  rw [Real.sqrt_div hn.le, Real.sqrt_mul hc.le]
  have hs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  field_simp [hne]
  linarith [hs]

/-- Algebraic helper for Regime 1 (`k ≥ 1 ∨ log₂ σ ≤ √(log₂ n)`) of Lemma 3. -/
private theorem entropy_bound_regime1_arith {α_const C ε δ B_req : ℝ}
    (hα : 0 < α_const) (hC : 0 ≤ C) (hε : 0 < ε) (hB : 0 < B_req)
    {n σ c k : ℝ} (hn : 0 < n) (hc : 0 < c) (hlogn_pos : 0 < Real.logb 2 n)
    (hlogσ_ge1 : 1 ≤ Real.logb 2 σ) (hk_nn : 0 ≤ k)
    (hlogn_le_n : Real.logb 2 n ≤ n)
    (hc_bound : c ≤ α_const * n / (Real.logb 2 n / Real.logb 2 σ))
    (hlogσn_ge_B : B_req ≤ Real.logb 2 n / Real.logb 2 σ)
    (hσ_le_sqrtn : σ ≤ Real.sqrt n)
    (hk_lt_δ : k / (Real.logb 2 n / Real.logb 2 σ) ≤ δ)
    (hδ1 : δ ≤ ε / (10 * α_const))
    (hB2 : (5 * ((2 + C) * (2 / Real.log 2) * Real.sqrt α_const) / ε) ^ 2 ≤ B_req)
    (hL2a : 5 * ((2 / Real.log 2 + C) * α_const) / ε ≤ Real.logb 2 n)
    (hL3a : (5 * (1 + C * (1 + 1 / Real.log 2)) / ε) ^ 2 ≤ Real.logb 2 n)
    (hterm_loglog : C * c * Real.logb 2 (Real.logb 2 n + 1) ≤ (ε / 5) * (n * Real.logb 2 σ)) :
    2 * c * k * Real.logb 2 σ + (2 + C) * c * Real.logb 2 (n / c) +
        (2 / Real.log 2 + C) * c + C * c * Real.logb 2 (Real.logb 2 n + 1) +
        σ * (Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) ≤
      ε * (n * Real.logb 2 σ) := by
  have hl2 : 0 < Real.log 2 := log_two_pos
  have hlogσ_pos : 0 < Real.logb 2 σ := by linarith
  have hlogσn_pos : 0 < Real.logb 2 n / Real.logb 2 σ := div_pos hlogn_pos hlogσ_pos
  have hc_rw : c ≤ α_const * (n * Real.logb 2 σ) / Real.logb 2 n := by
    rw [div_div_eq_mul_div] at hc_bound
    linarith [show α_const * n * Real.logb 2 σ / Real.logb 2 n =
      α_const * (n * Real.logb 2 σ) / Real.logb 2 n by ring]
  -- Term 1: `2 c k log₂ σ ≤ (ε / 5) * (n * log₂ σ)`.
  have ht1 : 2 * c * k * Real.logb 2 σ ≤ (ε / 5) * (n * Real.logb 2 σ) := by
    have hck : c * k ≤ α_const * n * δ := by
      have h1 : c * k ≤ (α_const * n / (Real.logb 2 n / Real.logb 2 σ)) * k :=
        mul_le_mul_of_nonneg_right hc_bound hk_nn
      have h2 : (α_const * n / (Real.logb 2 n / Real.logb 2 σ)) * k =
          α_const * n * (k / (Real.logb 2 n / Real.logb 2 σ)) := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hk_lt_δ (by positivity))
    have h2ck : 2 * c * k ≤ (ε / 5) * n := by
      have hstep : 2 * (α_const * n * (ε / (10 * α_const))) = (ε / 5) * n := by
        field_simp [hα.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hδ1 (show 0 ≤ α_const * n by positivity)]
    calc 2 * c * k * Real.logb 2 σ ≤ ((ε / 5) * n) * Real.logb 2 σ :=
          mul_le_mul_of_nonneg_right h2ck hlogσ_pos.le
      _ = (ε / 5) * (n * Real.logb 2 σ) := by ring
  -- Term 2: `(2 + C) c log₂(n / c) ≤ (ε / 5) * (n * log₂ σ)`.
  have ht2 : (2 + C) * c * Real.logb 2 (n / c) ≤ (ε / 5) * (n * Real.logb 2 σ) := by
    set K_sqrt := (2 + C) * (2 / Real.log 2) * Real.sqrt α_const
    have h1 : c * Real.logb 2 (n / c) ≤ (2 / Real.log 2) * Real.sqrt (c * n) := by
      calc c * Real.logb 2 (n / c)
          ≤ c * ((2 / Real.log 2) * Real.sqrt (n / c)) :=
            mul_le_mul_of_nonneg_left (logb_two_le_two_div_log_mul_sqrt (div_pos hn hc)) hc.le
        _ = (2 / Real.log 2) * (c * Real.sqrt (n / c)) := by ring
        _ = (2 / Real.log 2) * Real.sqrt (c * n) := by rw [mul_sqrt_div_eq_sqrt_mul hc hn]
    have h2 : Real.sqrt (c * n) ≤ Real.sqrt (α_const / B_req) * n := by
      have hcB : c ≤ α_const * n / B_req :=
        hc_bound.trans (div_le_div_of_nonneg_left (by positivity) hB hlogσn_ge_B)
      have hprod : c * n ≤ (α_const / B_req) * n ^ 2 := by
        calc c * n ≤ (α_const * n / B_req) * n := mul_le_mul_of_nonneg_right hcB hn.le
          _ = (α_const / B_req) * n ^ 2 := by ring
      calc Real.sqrt (c * n) ≤ Real.sqrt ((α_const / B_req) * n ^ 2) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (α_const / B_req) * n := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
    have hK_div : K_sqrt / Real.sqrt B_req ≤ ε / 5 := by
      have hsqrtB : 5 * K_sqrt / ε ≤ Real.sqrt B_req := by
        calc 5 * K_sqrt / ε
            = Real.sqrt ((5 * K_sqrt / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt B_req := Real.sqrt_le_sqrt hB2
      rw [div_le_iff₀ (Real.sqrt_pos.2 hB)]
      have : 5 * K_sqrt ≤ ε * Real.sqrt B_req :=
        (div_le_iff₀ hε).1 hsqrtB |>.trans_eq (by ring)
      linarith
    calc (2 + C) * c * Real.logb 2 (n / c)
        = (2 + C) * (c * Real.logb 2 (n / c)) := by ring
      _ ≤ (2 + C) * ((2 / Real.log 2) * (Real.sqrt (α_const / B_req) * n)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (by linarith)
      _ = (K_sqrt / Real.sqrt B_req) * n := by simp only [K_sqrt, Real.sqrt_div hα.le]; ring
      _ ≤ (ε / 5) * n := mul_le_mul_of_nonneg_right hK_div hn.le
      _ ≤ (ε / 5) * (n * Real.logb 2 σ) := by
          have : n ≤ n * Real.logb 2 σ := le_mul_of_one_le_right hn.le hlogσ_ge1
          nlinarith
  -- Term 3: `(2 / log 2 + C) * c ≤ (ε / 5) * (n * log₂ σ)`.
  have ht3 : (2 / Real.log 2 + C) * c ≤ (ε / 5) * (n * Real.logb 2 σ) := by
    have hrat : (2 / Real.log 2 + C) * α_const / Real.logb 2 n ≤ ε / 5 := by
      rw [div_le_iff₀ hlogn_pos]
      have := (div_le_iff₀ hε).1 hL2a
      linarith
    calc (2 / Real.log 2 + C) * c
        ≤ (2 / Real.log 2 + C) * (α_const * (n * Real.logb 2 σ) / Real.logb 2 n) :=
          mul_le_mul_of_nonneg_left hc_rw (by positivity)
      _ = ((2 / Real.log 2 + C) * α_const / Real.logb 2 n) * (n * Real.logb 2 σ) := by ring
      _ ≤ (ε / 5) * (n * Real.logb 2 σ) := mul_le_mul_of_nonneg_right hrat (by positivity)
  -- Term 5: `σ * (log₂ σ + C * (1 + log₂(log₂ σ + 1))) ≤ (ε / 5) * (n * log₂ σ)`.
  have ht5 : σ * (Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) ≤
      (ε / 5) * (n * Real.logb 2 σ) := by
    set K_lit := 1 + C * (1 + 1 / Real.log 2)
    have hll_le : Real.logb 2 (Real.logb 2 σ + 1) ≤ Real.logb 2 σ / Real.log 2 := by
      have := logb_two_le_div_log_two (show 0 < Real.logb 2 σ + 1 by linarith)
      simpa using this
    have hbr : Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1)) ≤
        K_lit * Real.logb 2 σ := by
      simp only [K_lit]
      have h1 : 1 + Real.logb 2 (Real.logb 2 σ + 1) ≤ (1 + 1 / Real.log 2) * Real.logb 2 σ := by
        have hring : (1 + 1 / Real.log 2) * Real.logb 2 σ =
            Real.logb 2 σ + Real.logb 2 σ / Real.log 2 := by ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hC]
    have hKlit_le : K_lit / Real.sqrt n ≤ ε / 5 := by
      have hsq_le : (5 * K_lit / ε) ^ 2 ≤ n := hL3a.trans hlogn_le_n
      have hsqrt : 5 * K_lit / ε ≤ Real.sqrt n := by
        calc 5 * K_lit / ε = Real.sqrt ((5 * K_lit / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hsq_le
      rw [div_le_iff₀ (Real.sqrt_pos.2 hn)]
      have : 5 * K_lit ≤ ε * Real.sqrt n := (div_le_iff₀ hε).1 hsqrt |>.trans_eq (by ring)
      linarith
    have hllσ_nn : 0 ≤ Real.logb 2 (Real.logb 2 σ + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    calc σ * (Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1)))
        ≤ Real.sqrt n * (K_lit * Real.logb 2 σ) :=
          mul_le_mul hσ_le_sqrtn hbr (by nlinarith) (Real.sqrt_nonneg _)
      _ = (K_lit / Real.sqrt n) * (n * Real.logb 2 σ) := by
          have hs_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
          field_simp [hs_ne]
          rw [Real.sq_sqrt hn.le]; ring
      _ ≤ (ε / 5) * (n * Real.logb 2 σ) := mul_le_mul_of_nonneg_right hKlit_le (by positivity)
  linarith

/-- Algebraic helper for Regime 2 (`k = 0 ∧ √(log₂ n) < log₂ σ`) of Lemma 3. -/
private theorem entropy_bound_regime2_arith {M C ε : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hε : 0 < ε)
    {n σ c : ℝ} (hn : 0 < n) (hc : 0 < c) (hc_le : c ≤ n) (hσM : σ ≤ M * n) (hσ_pos : 0 < σ)
    (hlogn_pos : 0 < Real.logb 2 n) (hbigσ : Real.sqrt (Real.logb 2 n) < Real.logb 2 σ)
    (hL3b : (5 * ((2 + C) / Real.log 2 + (2 / Real.log 2 + C) + M / Real.log 2 + C) / ε) ^ 2 ≤
      Real.logb 2 n)
    (hL4a : Real.logb 2 M + 2 ≤ Real.logb 2 n)
    (hL4b : (5 * (C * (4 / Real.log 2) * 2) / ε) ^ 4 ≤ Real.logb 2 n)
    (hterm_loglog : C * c * Real.logb 2 (Real.logb 2 n + 1) ≤ (ε / 5) * (n * Real.logb 2 σ)) :
    (2 + C) * c * Real.logb 2 (n / c) + (2 / Real.log 2 + C) * c +
        C * c * Real.logb 2 (Real.logb 2 n + 1) + σ / Real.log 2 +
        C * n * (1 + Real.logb 2 (Real.logb 2 σ + 1)) ≤
      ε * (n * Real.logb 2 σ) := by
  have hl2 : 0 < Real.log 2 := log_two_pos
  have hlogσ_pos : 0 < Real.logb 2 σ := lt_trans (Real.sqrt_pos.2 hlogn_pos) hbigσ
  have hclog_le : c * Real.logb 2 (n / c) ≤ n / Real.log 2 := by
    calc c * Real.logb 2 (n / c)
        ≤ c * ((n / c - 1) / Real.log 2) :=
          mul_le_mul_of_nonneg_left (logb_two_le_div_log_two (div_pos hn hc)) hc.le
      _ = (n - c) / Real.log 2 := by field_simp [hc.ne', hl2.ne']
      _ ≤ n / Real.log 2 := div_le_div_of_nonneg_right (by linarith) hl2.le
  set K_k0 := (2 + C) / Real.log 2 + (2 / Real.log 2 + C) + M / Real.log 2 + C
  have hlin_terms :
      (2 + C) * c * Real.logb 2 (n / c) + (2 / Real.log 2 + C) * c + σ / Real.log 2 + C * n ≤
        K_k0 * n := by
    have h1 : (2 + C) * (c * Real.logb 2 (n / c)) ≤ ((2 + C) / Real.log 2) * n := by
      have := mul_le_mul_of_nonneg_left hclog_le (show 0 ≤ 2 + C by linarith)
      linarith [show (2 + C) * (n / Real.log 2) = ((2 + C) / Real.log 2) * n by ring]
    have h2 : (2 / Real.log 2 + C) * c ≤ (2 / Real.log 2 + C) * n :=
      mul_le_mul_of_nonneg_left hc_le (by positivity)
    have h3 : σ / Real.log 2 ≤ (M / Real.log 2) * n := by
      have := div_le_div_of_nonneg_right hσM hl2.le
      linarith [show M * n / Real.log 2 = (M / Real.log 2) * n by ring]
    simp only [K_k0]; linarith
  have hKk0_le : K_k0 * n ≤ (ε / 5) * (n * Real.logb 2 σ) := by
    have hsqrt : 5 * K_k0 / ε ≤ Real.sqrt (Real.logb 2 n) := by
      calc 5 * K_k0 / ε = Real.sqrt ((5 * K_k0 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (Real.logb 2 n) := Real.sqrt_le_sqrt hL3b
    have h5 : 5 * K_k0 ≤ ε * Real.logb 2 σ := by
      have : 5 * K_k0 ≤ ε * Real.sqrt (Real.logb 2 n) :=
        (div_le_iff₀ hε).1 hsqrt |>.trans_eq (by ring)
      nlinarith [hbigσ]
    nlinarith
  have hlit_loglog : C * n * Real.logb 2 (Real.logb 2 σ + 1) ≤ (ε / 5) * (n * Real.logb 2 σ) := by
    set K4 := C * (4 / Real.log 2) * 2
    have hlogσ_le : Real.logb 2 σ + 1 ≤ 2 * Real.logb 2 n := by
      have h1 : Real.logb 2 σ ≤ Real.logb 2 (M * n) :=
        Real.logb_le_logb_of_le (by norm_num) hσ_pos hσM
      rw [Real.logb_mul hM.ne' hn.ne'] at h1
      linarith
    have hll_le : Real.logb 2 (Real.logb 2 σ + 1) ≤
        (4 / Real.log 2) * (2 * Real.sqrt (Real.sqrt (Real.logb 2 n))) := by
      have h1 := logb_two_le_four_div_log_mul_fourth_root (show 0 < Real.logb 2 σ + 1 by linarith)
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsq16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 : Real.sqrt (Real.sqrt (Real.logb 2 σ + 1)) ≤
          2 * Real.sqrt (Real.sqrt (Real.logb 2 n)) := by
        have hsq1 : Real.sqrt (Real.logb 2 σ + 1) ≤ Real.sqrt (2 * Real.logb 2 n) :=
          Real.sqrt_le_sqrt hlogσ_le
        have hsq2 : Real.sqrt (2 * Real.logb 2 n) ≤ 4 * Real.sqrt (Real.logb 2 n) := by
          rw [Real.sqrt_mul (by norm_num)]
          have h2le4 : Real.sqrt 2 ≤ 4 := by
            rw [← hsq16]; exact Real.sqrt_le_sqrt (by norm_num)
          exact mul_le_mul_of_nonneg_right h2le4 (Real.sqrt_nonneg _)
        calc Real.sqrt (Real.sqrt (Real.logb 2 σ + 1))
            ≤ Real.sqrt (4 * Real.sqrt (Real.logb 2 n)) := Real.sqrt_le_sqrt (hsq1.trans hsq2)
          _ = 2 * Real.sqrt (Real.sqrt (Real.logb 2 n)) := by
              rw [Real.sqrt_mul (by norm_num), hsq4]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    set u := Real.sqrt (Real.sqrt (Real.logb 2 n))
    have hu_pos : 0 < u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hlogn_pos)
    have hu_sq : u ^ 2 = Real.sqrt (Real.logb 2 n) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hu_ge : 5 * K4 / ε ≤ u := by
      have hu4 : u ^ 4 = Real.logb 2 n := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (Real.logb 2 n)) ^ 2 := by rw [hu_sq]
          _ = Real.logb 2 n := Real.sq_sqrt hlogn_pos.le
      have h1 : (5 * K4 / ε) ^ 2 ≤ u ^ 2 := by
        have hsq : ((5 * K4 / ε) ^ 2) ^ 2 ≤ (u ^ 2) ^ 2 := by
          calc ((5 * K4 / ε) ^ 2) ^ 2 = (5 * K4 / ε) ^ 4 := by ring
            _ ≤ u ^ 4 := hu4 ▸ hL4b
            _ = (u ^ 2) ^ 2 := by ring
        calc (5 * K4 / ε) ^ 2 = Real.sqrt (((5 * K4 / ε) ^ 2) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((u ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = u ^ 2 := Real.sqrt_sq (by positivity)
      calc 5 * K4 / ε = Real.sqrt ((5 * K4 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt h1
        _ = u := Real.sqrt_sq hu_pos.le
    have hK4_u : K4 * u ≤ (ε / 5) * Real.sqrt (Real.logb 2 n) := by
      have h5 : 5 * K4 ≤ ε * u := (div_le_iff₀ hε).1 hu_ge |>.trans_eq (by ring)
      have hmul : 5 * K4 * u ≤ ε * u * u := mul_le_mul_of_nonneg_right h5 hu_pos.le
      have : u * u = Real.sqrt (Real.logb 2 n) := by rw [← sq, hu_sq]
      nlinarith
    calc C * n * Real.logb 2 (Real.logb 2 σ + 1)
        ≤ C * n * ((4 / Real.log 2) * (2 * u)) :=
          mul_le_mul_of_nonneg_left hll_le (by positivity)
      _ = (K4 * u) * n := by simp only [K4]; ring
      _ ≤ ((ε / 5) * Real.sqrt (Real.logb 2 n)) * n := mul_le_mul_of_nonneg_right hK4_u hn.le
      _ ≤ ((ε / 5) * Real.logb 2 σ) * n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbigσ.le (by positivity)) hn.le
      _ = (ε / 5) * (n * Real.logb 2 σ) := by ring
  have hε_nn : 0 ≤ ε * (n * Real.logb 2 σ) := by positivity
  linarith [show C * n * (1 + Real.logb 2 (Real.logb 2 σ + 1)) =
    C * n + C * n * Real.logb 2 (Real.logb 2 σ + 1) by ring]

/-- **Lemma 3** (`lem:entropy`, `arXiv:1903.01909`, Section 4) in generalized form (covering both
`rightmostDist` and the closest-preceding-equal-phrase encoding `closestEqualDist` from the
remark on `main.tex:388`):

Fix constants `α > 0`, `M > 0`, `C ≥ 0`, alphabet sizes `σ : ℕ → ℕ` with `2 ≤ σ n ≤ M n`, and
orders `k : ℕ → ℕ` with `k n = o(log_{σ n} n)`. For every `ε > 0`, there exists `N` such that
for all `n ≥ N`, every string `T : List (Fin (σ n))` of length `n`, every LZ-like parsing `ws`
of `T` with `|ws| ≤ α n / log_{σ n} n`, and every valid distance assignment `dist` dominated by
the distance to any preceding equal phrase, the encoded size is at most
`n H_{k n}(T) + ε · n log₂(σ n)`. -/
theorem generalCostBound_entropy_bound {α_const M C : ℝ} (hα : 0 < α_const)
    (hM : 0 < M) (hC : 0 ≤ C)
    (σ k : ℕ → ℕ) (hσ2 : ∀ n, 1 ≤ n → 2 ≤ σ n) (hσM : ∀ n, 1 ≤ n → (σ n : ℝ) ≤ M * (n : ℝ))
    (hk : Tendsto (fun n => (k n : ℝ) / Real.logb (σ n) n) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ (T : List (Fin (σ n))) (ws : List (List (Fin (σ n))))
        (dist : Fin ws.length → ℕ),
        T.length = n → ws.flatten = T → IsLzLike [] ws →
        (∀ i, dist i ≤ phraseStart ws i.val) →
        (∀ i j : Fin ws.length, i.val < j.val → ws[i.val] = ws[j.val] →
          dist j ≤ phraseStart ws j.val - phraseStart ws i.val) →
        (∀ i, 0 < dist i ↔ 0 < rightmostDist ws i.val) →
        (ws.length : ℝ) ≤ α_const * (n : ℝ) / Real.logb (σ n) n →
        generalCostBound ws dist C (σ n) ≤
          (n : ℝ) * empiricalEntropy (k n) T + ε * ((n : ℝ) * Real.logb 2 (σ n)) := by
  intro ε hε
  set K_sqrt := (2 + C) * (2 / Real.log 2) * Real.sqrt α_const
  set B_req := max 2 ((5 * K_sqrt / ε) ^ 2 + 1)
  have hB_pos : 0 < B_req := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set δ := min (ε / (10 * α_const)) (1 / B_req)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N_k, hN_k⟩ := (Metric.tendsto_atTop.1 hk) δ hδ_pos
  set K_lit := 1 + C * (1 + 1 / Real.log 2)
  set K_k0 := (2 + C) / Real.log 2 + (2 / Real.log 2 + C) + M / Real.log 2 + C
  set L1 := max 16 (B_req ^ 2)
  set L2 := max (5 * ((2 / Real.log 2 + C) * α_const) / ε + 1)
    ((5 * (C * α_const * (2 / Real.log 2) * 2) / ε) ^ 2 + 1)
  set L3 := max ((5 * K_lit / ε) ^ 2 + 1) ((5 * K_k0 / ε) ^ 2 + 1)
  set K4 := C * (4 / Real.log 2) * 2
  set L4 := max (Real.logb 2 M + 2) ((5 * K4 / ε) ^ 4 + 1)
  set L_req := max (max L1 L2) (max L3 L4)
  set N := max (max N_k 16) (2 ^ Nat.ceil L_req)
  refine ⟨N, fun n hn T ws dist hTlen hflat hws hle hgap hpos_iff hc_bound => ?_⟩
  have hn_ge_Nk : N_k ≤ n := (le_max_left N_k 16).trans ((le_max_left _ _).trans hn)
  have hn_ge_16 : 16 ≤ n := (le_max_right N_k 16).trans ((le_max_left _ _).trans hn)
  have hL_le : L_req ≤ Real.logb 2 (n : ℝ) :=
    logb_two_ge_of_ge_two_pow L_req ((le_max_right _ _).trans hn)
  have hL1 : L1 ≤ Real.logb 2 (n : ℝ) := (le_max_left L1 L2).trans ((le_max_left _ _).trans hL_le)
  have hL2 : L2 ≤ Real.logb 2 (n : ℝ) := (le_max_right L1 L2).trans ((le_max_left _ _).trans hL_le)
  have hL3 : L3 ≤ Real.logb 2 (n : ℝ) := (le_max_left L3 L4).trans ((le_max_right _ _).trans hL_le)
  have hL4 : L4 ≤ Real.logb 2 (n : ℝ) := (le_max_right L3 L4).trans ((le_max_right _ _).trans hL_le)
  have hlogn_ge16 : 16 ≤ Real.logb 2 (n : ℝ) := (le_max_left 16 _).trans hL1
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hσ_gt1 : (1 : ℝ) < (σ n : ℝ) := by
    exact_mod_cast (show 1 < σ n by have := hσ2 n (by omega); omega)
  have hσ_ge2 : (2 : ℝ) ≤ (σ n : ℝ) := by exact_mod_cast hσ2 n (by omega)
  have hlogσ_ge1 : 1 ≤ Real.logb 2 (σ n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (σ n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hσ_ge2
  have hlogσ_pos : 0 < Real.logb 2 (σ n : ℝ) := by linarith
  have hlog_σ_n : Real.logb (σ n : ℝ) (n : ℝ) = Real.logb 2 (n : ℝ) / Real.logb 2 (σ n : ℝ) :=
    logb_base_change hσ_gt1
  have hlog_σ_n_pos : 0 < Real.logb (σ n : ℝ) (n : ℝ) := by
    rw [hlog_σ_n]; exact div_pos hlogn_pos hlogσ_pos
  have hws_ne : ws ≠ [] := by
    intro hnil; rw [hnil, List.flatten_nil] at hflat
    have : T.length = 0 := by rw [← hflat]; rfl
    omega
  have hc_pos : (0 : ℝ) < (ws.length : ℝ) := Nat.cast_pos.2 (List.length_pos_iff.2 hws_ne)
  have hc_le_n : (ws.length : ℝ) ≤ (n : ℝ) := by
    have h1 := length_le_flatten_length (fun P hP => ne_nil_of_isLzLike hws P hP)
    rw [hflat, hTlen] at h1; exact_mod_cast h1
  have hcard_fin : Fintype.card (Fin (σ n)) = σ n := Fintype.card_fin (σ n)
  have hk_lt_δ : (k n : ℝ) / Real.logb (σ n : ℝ) (n : ℝ) < δ := by
    have hdist := hN_k n hn_ge_Nk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlog_σ_n_pos.le)]
      at hdist
    exact hdist
  -- Common bound on `C * c * log₂(log₂ n + 1) ≤ (ε / 5) * (n * log₂ σ)`.
  have hterm_loglog : C * (ws.length : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ) + 1) ≤
      (ε / 5) * ((n : ℝ) * Real.logb 2 (σ n : ℝ)) := by
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hll_le : Real.logb 2 (Real.logb 2 (n : ℝ) + 1) ≤
        (2 / Real.log 2) * (2 * Real.sqrt (Real.logb 2 (n : ℝ))) := by
      have h1 := logb_two_le_two_div_log_mul_sqrt (show 0 < Real.logb 2 (n : ℝ) + 1 by linarith)
      have h2 : Real.sqrt (Real.logb 2 (n : ℝ) + 1) ≤ 2 * Real.sqrt (Real.logb 2 (n : ℝ)) := by
        calc Real.sqrt (Real.logb 2 (n : ℝ) + 1)
            ≤ Real.sqrt (4 * Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt (Real.logb 2 (n : ℝ)) := by rw [Real.sqrt_mul (by norm_num), hsq4]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hc_rw : (ws.length : ℝ) ≤
        α_const * ((n : ℝ) * Real.logb 2 (σ n : ℝ)) / Real.logb 2 (n : ℝ) := by
      rw [hlog_σ_n, div_div_eq_mul_div] at hc_bound
      linarith [show α_const * (n : ℝ) * Real.logb 2 (σ n : ℝ) / Real.logb 2 (n : ℝ) =
        α_const * ((n : ℝ) * Real.logb 2 (σ n : ℝ)) / Real.logb 2 (n : ℝ) by ring]
    have hsqrt_ge : 5 * (C * α_const * (2 / Real.log 2) * 2) / ε ≤
        Real.sqrt (Real.logb 2 (n : ℝ)) := by
      have hL2b : (5 * (C * α_const * (2 / Real.log 2) * 2) / ε) ^ 2 ≤ Real.logb 2 (n : ℝ) := by
        have := (le_max_right _ _).trans hL2; linarith
      calc 5 * (C * α_const * (2 / Real.log 2) * 2) / ε
          = Real.sqrt ((5 * (C * α_const * (2 / Real.log 2) * 2) / ε) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt hL2b
    have hratio_le : C * α_const * (2 / Real.log 2) * 2 / Real.sqrt (Real.logb 2 (n : ℝ)) ≤
        ε / 5 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hlogn_pos)]
      have : 5 * (C * α_const * (2 / Real.log 2) * 2) ≤ ε * Real.sqrt (Real.logb 2 (n : ℝ)) :=
        (div_le_iff₀ hε).1 hsqrt_ge |>.trans_eq (by ring)
      linarith
    have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    calc C * (ws.length : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ) + 1)
        ≤ C * (α_const * ((n : ℝ) * Real.logb 2 (σ n : ℝ)) / Real.logb 2 (n : ℝ)) *
            ((2 / Real.log 2) * (2 * Real.sqrt (Real.logb 2 (n : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc_rw hC) hll_le hll_nn (by positivity)
      _ = (C * α_const * (2 / Real.log 2) * 2 / Real.sqrt (Real.logb 2 (n : ℝ))) *
            ((n : ℝ) * Real.logb 2 (σ n : ℝ)) := by
          have hsq := Real.mul_self_sqrt hlogn_pos.le
          have hs_ne : Real.sqrt (Real.logb 2 (n : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hlogn_pos).ne'
          field_simp [hlogn_pos.ne', hs_ne]; nlinarith [hsq]
      _ ≤ (ε / 5) * ((n : ℝ) * Real.logb 2 (σ n : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio_le (by positivity)
  by_cases hcase : 1 ≤ k n ∨ Real.logb 2 (σ n : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ))
  · have hlogσn_ge_B : B_req ≤ Real.logb (σ n : ℝ) (n : ℝ) := by
      rcases hcase with hk1 | hsmallσ
      · have hk1r : (1 : ℝ) ≤ (k n : ℝ) := Nat.one_le_cast.2 hk1
        have h1 : (1 : ℝ) / Real.logb (σ n : ℝ) (n : ℝ) < 1 / B_req := by
          calc (1 : ℝ) / Real.logb (σ n : ℝ) (n : ℝ)
              ≤ (k n : ℝ) / Real.logb (σ n : ℝ) (n : ℝ) :=
                div_le_div_of_nonneg_right hk1r hlog_σ_n_pos.le
            _ < δ := hk_lt_δ
            _ ≤ 1 / B_req := min_le_right _ _
        exact ((one_div_lt_one_div hlog_σ_n_pos hB_pos).1 h1).le
      · rw [hlog_σ_n]
        have hs_pos : 0 < Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_pos.2 hlogn_pos
        have hge_sqrt : Real.sqrt (Real.logb 2 (n : ℝ)) ≤
            Real.logb 2 (n : ℝ) / Real.logb 2 (σ n : ℝ) := by
          rw [le_div_iff₀ hlogσ_pos]
          calc Real.sqrt (Real.logb 2 (n : ℝ)) * Real.logb 2 (σ n : ℝ)
              ≤ Real.sqrt (Real.logb 2 (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hsmallσ hs_pos.le
            _ = Real.logb 2 (n : ℝ) := Real.mul_self_sqrt hlogn_pos.le
        have hB_le_sqrt : B_req ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
          have hBsq : B_req ^ 2 ≤ Real.logb 2 (n : ℝ) := (le_max_right 16 _).trans hL1
          calc B_req = Real.sqrt (B_req ^ 2) := (Real.sqrt_sq hB_pos.le).symm
            _ ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt hBsq
        exact hB_le_sqrt.trans hge_sqrt
    have hσ_le_sqrtn : (σ n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h2_le : (2 : ℝ) ≤ Real.logb (σ n : ℝ) (n : ℝ) := (le_max_left 2 _).trans hlogσn_ge_B
      rw [hlog_σ_n, le_div_iff₀ hlogσ_pos] at h2_le
      have hlog_sq : Real.logb 2 ((σ n : ℝ) ^ 2) ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb_pow]; push_cast; linarith
      have hsq_le : (σ n : ℝ) ^ 2 ≤ (n : ℝ) := by
        by_contra hgt; push Not at hgt
        linarith [Real.logb_lt_logb (b := 2) (by norm_num) hn_pos hgt]
      calc (σ n : ℝ) = Real.sqrt ((σ n : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq_le
    have hfin := generalCostBound_finite_bound_general hws hws_ne dist hle hgap hpos_iff hC (k n)
    dsimp only at hfin
    rw [hflat, hTlen, hcard_fin] at hfin
    have harith := entropy_bound_regime1_arith hα hC hε hB_pos hn_pos hc_pos hlogn_pos hlogσ_ge1
      (Nat.cast_nonneg (k n)) (logb_two_le_self_of_ge16 hn_ge_16)
      (hlog_σ_n ▸ hc_bound) (hlog_σ_n ▸ hlogσn_ge_B) hσ_le_sqrtn (hlog_σ_n ▸ hk_lt_δ).le
      (min_le_left _ _) (by have := le_max_right (2 : ℝ) ((5 * K_sqrt / ε) ^ 2 + 1); linarith)
      (by have := (le_max_left _ _).trans hL2; linarith)
      (by have := (le_max_left _ _).trans hL3; linarith) hterm_loglog
    linarith
  · push Not at hcase
    have hk0 : k n = 0 := by omega
    rw [hk0]
    have hfin := generalCostBound_finite_bound_k0 hws hws_ne dist hle hgap hpos_iff hC
    dsimp only at hfin
    rw [hflat, hTlen, hcard_fin] at hfin
    have harith := entropy_bound_regime2_arith hM hC hε hn_pos hc_pos hc_le_n (hσM n (by omega))
      (by positivity) hlogn_pos hcase.2
      (by have := (le_max_right _ _).trans hL3; linarith)
      ((le_max_left _ _).trans hL4)
      (by have := (le_max_right _ _).trans hL4; linarith) hterm_loglog
    linarith

/-- **Lemma 3** (`lem:entropy`, `arXiv:1903.01909`, Section 4):
any LZ-like parsing with `c ≤ α n / log_σ n` phrases encoded with the rightmost encoding
occupies at most `n H_k(T) + o(n log₂ σ)` bits for `σ = O(n)` and `k = o(log_σ n)`. -/
theorem rightmost_encoding_entropy_bound {α_const M C : ℝ} (hα : 0 < α_const)
    (hM : 0 < M) (hC : 0 ≤ C)
    (σ k : ℕ → ℕ) (hσ2 : ∀ n, 1 ≤ n → 2 ≤ σ n) (hσM : ∀ n, 1 ≤ n → (σ n : ℝ) ≤ M * (n : ℝ))
    (hk : Tendsto (fun n => (k n : ℝ) / Real.logb (σ n) n) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ (T : List (Fin (σ n))) (ws : List (List (Fin (σ n)))),
        T.length = n → ws.flatten = T → IsLzLike [] ws →
        (ws.length : ℝ) ≤ α_const * (n : ℝ) / Real.logb (σ n) n →
        rightmostCostBound C (σ n) ws ≤
          (n : ℝ) * empiricalEntropy (k n) T + ε * ((n : ℝ) * Real.logb 2 (σ n)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := generalCostBound_entropy_bound hα hM hC σ k hσ2 hσM hk ε hε
  refine ⟨N, fun n hn T ws hTlen hflat hws hc => ?_⟩
  rw [← generalCostBound_rightmostDist]
  exact hN n hn T ws (fun i => rightmostDist ws i.val) hTlen hflat hws
    (rightmostDist_le_phraseStart ws)
    (fun i j hij heq =>
      rightmostDist_le_sub_of_eq (fun u hu => ne_nil_of_isLzLike hws u hu) hij heq)
    (fun _ => Iff.rfl) hc

/-- **Remark following Lemma 3** (`main.tex:388`, `arXiv:1903.01909`, Section 4):
replacing the strict rightmost pointer with `closestEqualDist` (pointing to the closest preceding
equal phrase, or any valid source when none exists) achieves the exact same `n H_k(T) + o(n log₂ σ)`
bound. -/
theorem closestEqual_encoding_entropy_bound {α_const M C : ℝ} (hα : 0 < α_const)
    (hM : 0 < M) (hC : 0 ≤ C)
    (σ k : ℕ → ℕ) (hσ2 : ∀ n, 1 ≤ n → 2 ≤ σ n) (hσM : ∀ n, 1 ≤ n → (σ n : ℝ) ≤ M * (n : ℝ))
    (hk : Tendsto (fun n => (k n : ℝ) / Real.logb (σ n) n) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ (T : List (Fin (σ n))) (ws : List (List (Fin (σ n)))),
        T.length = n → ws.flatten = T → IsLzLike [] ws →
        (ws.length : ℝ) ≤ α_const * (n : ℝ) / Real.logb (σ n) n →
        generalCostBound ws (closestEqualDist ws) C (σ n) ≤
          (n : ℝ) * empiricalEntropy (k n) T + ε * ((n : ℝ) * Real.logb 2 (σ n)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := generalCostBound_entropy_bound hα hM hC σ k hσ2 hσM hk ε hε
  exact ⟨N, fun n hn T ws hTlen hflat hws hc =>
    hN n hn T ws (closestEqualDist ws) hTlen hflat hws
      (closestEqualDist_le_phraseStart ws)
      (fun i j hij heq => closestEqualDist_le_sub_of_eq ws hij heq)
      (closestEqualDist_pos_iff hws) hc⟩

/-- **Theorem 1** (`thm:relz-entropy`, `arXiv:1903.01909`, Section 4):
for any alphabet sizes `2 ≤ σ n ≤ M n` and orders `k n = o(log_{σ n} n)`, the rightmost encoding
of `relzParse ℓ T` (for any prefix parameter `ℓ : ℕ`) occupies at most
`n H_{k n}(T) + o(n log₂(σ n))` bits. -/
theorem relz_rightmost_entropy_bound {M C : ℝ} (hM : 0 < M) (hC : 0 ≤ C)
    (σ k : ℕ → ℕ) (hσ2 : ∀ n, 1 ≤ n → 2 ≤ σ n) (hσM : ∀ n, 1 ≤ n → (σ n : ℝ) ≤ M * (n : ℝ))
    (hk : Tendsto (fun n => (k n : ℝ) / Real.logb (σ n) n) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (ℓ : ℕ) (T : List (Fin (σ n))),
      T.length = n →
      rightmostCostBound C (σ n) (relzParse ℓ T) ≤
        (n : ℝ) * empiricalEntropy (k n) T + ε * ((n : ℝ) * Real.logb 2 (σ n)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := rightmost_encoding_entropy_bound (α_const := 9) (by norm_num) hM hC σ k hσ2
    hσM hk ε hε
  refine ⟨max N 2, fun n hn ℓ T hTlen => ?_⟩
  have h2 : 2 ≤ T.length := by have := le_max_right N 2; omega
  have hcard : 2 ≤ Fintype.card (Fin (σ n)) := by simpa using hσ2 n (by omega)
  have hlen := relzParse_length_le hcard ℓ T h2
  rw [Fintype.card_fin, hTlen] at hlen
  exact hN n ((le_max_left N 2).trans hn) T (relzParse ℓ T) hTlen
    (flatten_relzParse ℓ T) (isLzLike_relzParse ℓ T) hlen

/-- Concrete lossless Elias-delta/gamma corollary of **Theorem 1** (`thm:relz-entropy`):
the explicit prefix-free bit coder `encodeBitsRightmost` applied to `relzParse ℓ T` produces a
lossless bit string whose length is at most `n H_{k n}(T) + o(n log₂(σ n))` bits. -/
theorem relz_encodeBitsRightmost_entropy_bound {M : ℝ} (hM : 0 < M)
    (σ k : ℕ → ℕ) (hσ2 : ∀ n, 1 ≤ n → 2 ≤ σ n) (hσM : ∀ n, 1 ≤ n → (σ n : ℝ) ≤ M * (n : ℝ))
    (hk : Tendsto (fun n => (k n : ℝ) / Real.logb (σ n) n) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (ℓ : ℕ) (T : List (Fin (σ n))),
      T.length = n →
      ((encodeBitsRightmost (relzParse ℓ T)).length : ℝ) ≤
        (n : ℝ) * empiricalEntropy (k n) T + ε * ((n : ℝ) * Real.logb 2 (σ n)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := relz_rightmost_entropy_bound (C := 3) hM (by norm_num) σ k hσ2 hσM hk ε hε
  refine ⟨max N 1, fun n hn ℓ T hTlen => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hbits := length_encodeBitsRightmost_le (σ := σ n) (by have := hσ2 n hn1; omega)
    (isLzLike_relzParse ℓ T)
  exact hbits.trans (hN n ((le_max_left N 1).trans hn) ℓ T hTlen)

end AsymptoticBounds

end Papers.arxiv_1903_01909
