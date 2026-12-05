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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_1903_01909.BinaryBlocks

import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound `ẑ = Ω(z log n)` for ReLZ (Theorem 2)

This module proves **Theorem 2** of Kosolobov, Valenzuela, Navarro, and Puglisi,
"Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`, Section 5):

- `lowerBoundString` and `lowerBoundPrefixLen`: the Section 5 string family
  `T_m = A_{2m} S_1 S_2 ⋯ S_m` (`b = 2m`, `n_m = (2m² + 2m + 1) 2^{2m}`, `ℓ_m / n_m → 0`).
- `length_lzParse_lowerBoundString_le`: explicit LZ-like parsing proving `z_m ≤ 5 · 2^{2m}`.
- `length_relzParse_lowerBoundString_ge`: bitwise carry analysis proving `ẑ_m ≥ m · 2^{2m}`.
- `relz_lower_bound` and `relz_lower_bound_infinite_family`: **Theorem 2**
  (`ẑ_m ≥ (1/30) z_m log₂ n_m` for all `m ≥ 1`, with `ℓ_m / n_m → 0`).
-/

public section

namespace Papers.arxiv_1903_01909

open Filter Topology

private theorem testBit_eq_false_of_lt {x p : ℕ} (h : x < 2 ^ p) : x.testBit p = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl

private theorem div_mul_add {a b c : ℕ} (hc : 0 < c) (hb : b < c) : (a * c + b) / c = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mod_mul_add {a b c : ℕ} (hb : b < c) : (a * c + b) % c = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-! ## Theorem 2 string construction and `z = O(2^b)` upper bound -/

section Theorem2Construction

/-- Concatenation `S` of all `2^b` length-`b` binary strings in lexicographic order
(`arXiv:1903.01909`, Section 5). -/
@[expose] def lexConcat (b : ℕ) : List (Fin 3) :=
  ((List.range (2 ^ b)).map (binWord b)).flatten

/-- Exact length of `lexConcat b`: `b * 2^b`. -/
@[simp]
theorem length_lexConcat (b : ℕ) : (lexConcat b).length = b * 2 ^ b := by
  have h := length_flatten_const_len ((List.range (2 ^ b)).map (binWord b)) b
    (fun u hu => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hu; exact length_binWord b x)
  simpa [lexConcat, mul_comm] using h

/-- Cyclic left shift `S_i = S[i+1, |S|] · S[1, i]` (`arXiv:1903.01909`, Section 5). -/
@[expose] def rotatedLex (b i : ℕ) : List (Fin 3) :=
  (lexConcat b).drop i ++ (lexConcat b).take i

/-- Exact length of `rotatedLex b i` when `i ≤ b * 2^b`. -/
@[simp]
theorem length_rotatedLex {b i : ℕ} (hi : i ≤ b * 2 ^ b) :
    (rotatedLex b i).length = b * 2 ^ b := by
  simp only [rotatedLex, List.length_append, List.length_drop, List.length_take, length_lexConcat]
  omega

/-- The Section 5 lower-bound string `T_m = A_{2m} S_1 S_2 ⋯ S_m` (`b = 2m`, `m ≥ 1`). -/
@[expose] def lowerBoundString (m : ℕ) : List (Fin 3) :=
  refPrefix (2 * m) ++ ((List.range m).map fun r => rotatedLex (2 * m) (r + 1)).flatten

/-- Prefix parameter `ℓ_m = |A_{2m}| = (2m + 1) · 2^{2m}` for Theorem 2. -/
@[expose] def lowerBoundPrefixLen (m : ℕ) : ℕ :=
  (refPrefix (2 * m)).length

/-- Exact value of `lowerBoundPrefixLen m`: `(2m + 1) · 2^{2m}`. -/
theorem lowerBoundPrefixLen_eq (m : ℕ) :
    lowerBoundPrefixLen m = (2 * m + 1) * 2 ^ (2 * m) :=
  length_refPrefix (2 * m)

/-- Exact length of `lowerBoundString m`: `(2m² + 2m + 1) · 2^{2m}`. -/
theorem length_lowerBoundString (m : ℕ) :
    (lowerBoundString m).length = (2 * m ^ 2 + 2 * m + 1) * 2 ^ (2 * m) := by
  rw [lowerBoundString, List.length_append, length_refPrefix]
  have hrot_len := length_flatten_const_len
    ((List.range m).map fun r => rotatedLex (2 * m) (r + 1)) (2 * m * 2 ^ (2 * m))
    (fun u hu => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
      rw [List.mem_range] at hr
      have hpow : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      exact length_rotatedLex (by nlinarith))
  rw [hrot_len, List.length_map, List.length_range]
  ring

/-- The prefix parameter ratio satisfies `ℓ_m / n_m → 0` as `m → ∞` (`ℓ = o(n)`). -/
theorem tendsto_lowerBoundPrefixLen_div :
    Tendsto (fun m => (lowerBoundPrefixLen m : ℝ) / ((lowerBoundString m).length : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (1 / ε) + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hm1 : 1 ≤ m := by omega
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  have hratio : (lowerBoundPrefixLen m : ℝ) / ((lowerBoundString m).length : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) / ((2 * m ^ 2 + 2 * m + 1 : ℕ) : ℝ) := by
    rw [lowerBoundPrefixLen, length_refPrefix, length_lowerBoundString]
    push_cast
    rw [mul_div_mul_right _ _ hpow_pos.ne']
  rw [hratio, abs_of_nonneg (by positivity)]
  have hm_gt : 1 / ε < (m : ℝ) := by
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hle_inv : ((2 * m + 1 : ℕ) : ℝ) / ((2 * m ^ 2 + 2 * m + 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    push_cast; nlinarith
  have hinv_lt : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).1 hm_gt
    linarith
  exact lt_of_le_of_lt hle_inv hinv_lt

private theorem take_binWord_eq_drop_binWord_div_two {b k : ℕ} (hb : 2 ≤ b) :
    (binWord b k).take (b - 1) = (binWord b (k / 2)).drop 1 := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [List.length_take, length_binWord, Nat.min_eq_left (by omega)] at hj
  rw [List.getElem_take, List.getElem_drop, getElem_binWord (by omega), getElem_binWord (by omega)]
  have hsub : b - 1 - j = (b - 1 - (1 + j)) + 1 := by omega
  rw [hsub, Nat.testBit_div_two]

private theorem exists_lzLike_refPrefix_take (b : ℕ) (hb : 2 ≤ b) (K : ℕ) :
    ∃ ws : List (List (Fin 3)),
      IsLzLike [] ws ∧
      ws.flatten = ((List.range K).map fun x => binWord b x ++ [2]).flatten ∧
      ws.length = 3 * K := by
  induction K with
  | zero => exact ⟨[], isLzLike_nil [], rfl, rfl⟩
  | succ K ih =>
    obtain ⟨ws, hws_lz, hws_flat, hws_len⟩ := ih
    have hrange : ((List.range (K + 1)).map fun x => binWord b x ++ [2]).flatten =
        ((List.range K).map fun x => binWord b x ++ [2]).flatten ++ (binWord b K ++ [2]) := by
      rw [List.range_succ, List.map_append, List.flatten_append]; simp
    by_cases hK0 : K = 0
    · subst hK0
      have hws_nil : ws = [] := List.eq_nil_of_length_eq_zero hws_len
      subst hws_nil
      let p2 : List (Fin 3) := (binWord b 0).drop 1
      refine ⟨[[0], p2, [2]], ?_, ?_, rfl⟩
      · rw [isLzLike_cons]; refine ⟨by simp, Or.inl rfl, ?_⟩
        rw [List.nil_append, isLzLike_cons]
        have hp2_rep : p2 = List.replicate (b - 1) (0 : Fin 3) := by
          simp [p2, binWord_zero]
        refine ⟨by rw [hp2_rep]; simp; omega, Or.inr ?_, ?_⟩
        · rw [hasPrevOcc_iff]
          refine Or.inr ⟨1, by omega, le_rfl, ?_⟩
          rw [hp2_rep]
          refine ⟨[(0 : Fin 3)], ?_⟩
          simp only [List.length_singleton, Nat.sub_self, List.drop_zero, List.singleton_append]
          have h1 : (0 : Fin 3) :: List.replicate (b - 1) 0 = List.replicate b 0 := by
            conv_rhs => rw [show b = (b - 1) + 1 by omega, List.replicate_succ]
          have h2 : List.replicate (b - 1) (0 : Fin 3) ++ [0] = List.replicate b 0 := by
            conv_rhs => rw [show b = (b - 1) + 1 by omega, List.replicate_succ']
          rw [h1, h2]
        · rw [isLzLike_cons]; exact ⟨by simp, Or.inl rfl, isLzLike_nil _⟩
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hrange, List.range_zero,
          List.map_nil, List.nil_append]
        have h0 : (binWord b 0).take 1 = [0] := by
          rw [binWord_zero, List.take_replicate, Nat.min_eq_left (by omega)]; rfl
        have hsplit : [0] ++ p2 = binWord b 0 := by
          rw [← h0]; exact List.take_append_drop 1 (binWord b 0)
        rw [← List.append_assoc, hsplit]
    · have hhalf : K / 2 < K := Nat.div_lt_self (by omega) (by norm_num)
      let p1 := (binWord b K).take (b - 1)
      let c := (binWord b K)[b - 1]'(by rw [length_binWord]; omega)
      refine ⟨ws ++ [p1, [c], [2]], ?_, ?_, by simp [hws_len]; omega⟩
      · rw [isLzLike_append, List.nil_append, hws_flat]
        refine ⟨hws_lz, ?_⟩
        rw [isLzLike_cons]
        have hp1_ne : p1 ≠ [] := fun h => by
          have := congrArg List.length h; simp [p1] at this; omega
        have hp1_inf : p1 <:+: ((List.range K).map fun x => binWord b x ++ [2]).flatten := by
          rw [show p1 = (binWord b (K / 2)).drop 1 from take_binWord_eq_drop_binWord_div_two hb]
          have hmem : binWord b (K / 2) ++ [2] ∈
              (List.range K).map fun x => binWord b x ++ [2] :=
            List.mem_map.2 ⟨K / 2, List.mem_range.2 hhalf, rfl⟩
          obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
          refine ⟨l₁.flatten ++ (binWord b (K / 2)).take 1, [2] ++ l₂.flatten, ?_⟩
          rw [hl, List.flatten_append, List.flatten_cons]
          simp only [List.append_assoc]
          congr 1
          rw [← List.append_assoc, List.take_append_drop]
        refine ⟨hp1_ne, Or.inr (hasPrevOcc_of_infix hp1_inf), ?_⟩
        rw [isLzLike_cons]; refine ⟨by simp, Or.inl rfl, ?_⟩
        rw [isLzLike_cons]; exact ⟨by simp, Or.inl rfl, isLzLike_nil _⟩
      · rw [List.flatten_append, hws_flat, hrange]
        congr 1
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        have hsplit : p1 ++ [c] = binWord b K := by
          have h1 := List.take_append_drop (b - 1) (binWord b K)
          have hdrop : (binWord b K).drop (b - 1) = [c] := by
            rw [List.drop_eq_getElem_cons (by rw [length_binWord]; omega),
              List.drop_eq_nil_of_le (by rw [length_binWord]; omega)]
          rwa [hdrop] at h1
        rw [← List.append_assoc, hsplit]

/-- Upper bound on `|LZ(T_m)|`: `z_m ≤ 5 · 2^{2m}` for all `m ≥ 1` (`arXiv:1903.01909`,
Theorem 2). -/
theorem length_lzParse_lowerBoundString_le {m : ℕ} (hm : 1 ≤ m) :
    (lzParse (lowerBoundString m)).length ≤ 5 * 2 ^ (2 * m) := by
  set b := 2 * m
  have hb : 2 ≤ b := by omega
  obtain ⟨wsA, hwsA_lz, hwsA_flat, hwsA_len⟩ := exists_lzLike_refPrefix_take b hb (2 ^ b)
  have hwsA_ref : wsA.flatten = refPrefix b := hwsA_flat
  let wsS1 : List (List (Fin 3)) :=
    ((binWord b 0).drop 1) :: ((List.range (2 ^ b - 1)).map fun k => binWord b (k + 1)) ++ [[0]]
  have hwsS1_flat : wsS1.flatten = rotatedLex b 1 := by
    have hlex : lexConcat b = binWord b 0 ++
        ((List.range (2 ^ b - 1)).map fun k => binWord b (k + 1)).flatten := by
      have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      have hrange : List.range (2 ^ b) = 0 :: (List.range (2 ^ b - 1)).map (· + 1) := by
        have h1 : 2 ^ b = (2 ^ b - 1) + 1 := by omega
        conv_lhs => rw [h1, List.range_succ_eq_map]
      rw [lexConcat, hrange, List.map_cons, List.flatten_cons, List.map_map]
      rfl
    have hdrop1 : (lexConcat b).drop 1 = (binWord b 0).drop 1 ++
        ((List.range (2 ^ b - 1)).map fun k => binWord b (k + 1)).flatten := by
      rw [hlex, List.drop_append_of_le_length (by rw [length_binWord]; omega)]
    have htake1 : (lexConcat b).take 1 = [0] := by
      rw [hlex, List.take_append_of_le_length (by rw [length_binWord]; omega),
        binWord_zero, List.take_replicate, Nat.min_eq_left (by omega)]
      rfl
    rw [rotatedLex, hdrop1, htake1]
    simp [wsS1, List.append_assoc]
  have hgen_lz : ∀ (H : List (Fin 3)) (L : List (List (Fin 3))),
      (∀ w ∈ L, w ≠ [] ∧ (w.length = 1 ∨ w <:+: H)) → IsLzLike H L := by
    intro H L hL
    induction L generalizing H with
    | nil => exact isLzLike_nil H
    | cons w ws ih =>
      obtain ⟨hne, hstep⟩ := hL w (by simp)
      rw [isLzLike_cons]
      refine ⟨hne, hstep.imp id hasPrevOcc_of_infix, ih (H ++ w) fun u hu => ?_⟩
      obtain ⟨une, ustep⟩ := hL u (List.mem_cons_of_mem w hu)
      exact ⟨une, ustep.imp id fun hinf => hinf.trans (List.prefix_append H w).isInfix⟩
  have hwsS1_lz : IsLzLike (refPrefix b) wsS1 := by
    refine hgen_lz (refPrefix b) wsS1 fun w hw => ?_
    simp only [wsS1, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_range, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | ⟨k, hk, rfl⟩ | rfl
    · refine ⟨fun h => by have := congrArg List.length h; simp at this; omega, Or.inr ?_⟩
      obtain ⟨s, t, hst⟩ := binWord_isInfix_refPrefix (b := b) (x := 0) (by positivity)
      refine ⟨s ++ (binWord b 0).take 1, t, ?_⟩
      rw [← hst]; simp only [List.append_assoc]; congr 1
      rw [← List.append_assoc, List.take_append_drop]
    · refine ⟨fun h => by have := congrArg List.length h; simp at this; omega,
        Or.inr (binWord_isInfix_refPrefix (by omega))⟩
    · exact ⟨by simp, Or.inl rfl⟩
  have hwsS1_len : wsS1.length = 2 ^ b + 1 := by
    simp only [wsS1, List.cons_append, List.length_cons, List.length_append, List.length_map,
      List.length_range, List.length_nil]
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; omega
  let wsRest : List (List (Fin 3)) :=
    ((List.range (m - 1)).map fun j =>
      [(rotatedLex b 1).drop (j + 1), (rotatedLex b 1).take (j + 1)]).flatten
  have hrot_shift : ∀ j < m - 1,
      (rotatedLex b 1).drop (j + 1) ++ (rotatedLex b 1).take (j + 1) = rotatedLex b (j + 2) := by
    intro j hj
    have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hlen_lex : j + 2 ≤ (lexConcat b).length := by
      rw [length_lexConcat]; have := Nat.mul_le_mul_left b hpow; omega
    have hlen_drop : j + 1 ≤ ((lexConcat b).drop 1).length := by rw [List.length_drop]; omega
    rw [rotatedLex, rotatedLex, List.drop_append_of_le_length hlen_drop, List.drop_drop,
      List.take_append_of_le_length hlen_drop, List.append_assoc,
      show 1 + (j + 1) = j + 2 by omega]
    congr 1
    refine List.ext_getElem (by simp; omega) fun t ht _ => ?_
    simp only [List.length_append, List.length_take, List.length_drop] at ht
    by_cases ht0 : t = 0
    · subst ht0; rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left (show 1 ≤ (lexConcat b).length by omega),
        List.getElem_take, List.getElem_drop]
      congr 1; omega
  have hwsRest_flat : wsRest.flatten =
      ((List.range (m - 1)).map fun j => rotatedLex b (j + 2)).flatten := by
    dsimp only [wsRest]
    rw [← flatten_map_flatten_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    simpa using hrot_shift j hj
  have hwsRest_lz : IsLzLike (refPrefix b ++ rotatedLex b 1) wsRest := by
    refine hgen_lz _ wsRest fun w hw => ?_
    obtain ⟨pair, hpair, hwp⟩ := List.mem_flatten.1 hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpair
    rw [List.mem_range] at hj
    have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hlen1 : (rotatedLex b 1).length = b * 2 ^ b := length_rotatedLex (by nlinarith)
    have hj_lt : j + 1 < (rotatedLex b 1).length := by
      rw [hlen1]; have := Nat.mul_le_mul_left b hpow; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwp
    rcases hwp with rfl | rfl
    · refine ⟨fun h => by have := congrArg List.length h; simp at this; omega,
        Or.inr ⟨refPrefix b ++ (rotatedLex b 1).take (j + 1), [], by simp [List.append_assoc]⟩⟩
    · refine ⟨fun h => by
        have := congrArg List.length h
        rw [List.length_take, Nat.min_eq_left hj_lt.le] at this; simp at this,
        Or.inr ⟨refPrefix b, (rotatedLex b 1).drop (j + 1), by simp [List.append_assoc]⟩⟩
  have hwsRest_len : wsRest.length = 2 * (m - 1) := by
    have h := length_flatten_const_len ((List.range (m - 1)).map fun j =>
        [(rotatedLex b 1).drop (j + 1), (rotatedLex b 1).take (j + 1)]) 2
      (fun u hu => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 hu; rfl)
    simpa [wsRest, mul_comm] using h
  let wsAll := wsA ++ wsS1 ++ wsRest
  have hwsAll_lz : IsLzLike [] wsAll := by
    rw [isLzLike_append, List.nil_append, isLzLike_append, List.nil_append, hwsA_ref,
      List.flatten_append, hwsA_ref, hwsS1_flat]
    exact ⟨⟨hwsA_lz, hwsS1_lz⟩, hwsRest_lz⟩
  have hwsAll_flat : wsAll.flatten = lowerBoundString m := by
    rw [List.flatten_append, List.flatten_append, hwsA_ref, hwsS1_flat, hwsRest_flat,
      lowerBoundString, List.append_assoc]
    congr 1
    have hrange : List.range m = 0 :: (List.range (m - 1)).map (· + 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, List.range_succ_eq_map]
    conv_rhs => rw [hrange, List.map_cons, List.flatten_cons, List.map_map]
    rfl
  have hle := length_lzParse_le_of_isLzLike hwsAll_flat hwsAll_lz
  have hwsAll_len : wsAll.length = 4 * 2 ^ (2 * m) + 2 * (m - 1) + 1 := by
    simp only [wsAll, List.length_append, hwsA_len, hwsS1_len, hwsRest_len]; dsimp only [b]; omega
  have h2m_le : ∀ n : ℕ, 2 * n ≤ 2 ^ (2 * n) := fun n => by
    induction n with
    | zero => norm_num
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
        omega
  rw [hwsAll_len] at hle
  have h2m := h2m_le m
  have hm1 : 2 * (m - 1) + 1 ≤ 2 * m := by omega
  change (lzParse (lowerBoundString m)).length ≤ 5 * 2 ^ (2 * m)
  linarith

end Theorem2Construction

/-! ## Bitwise carry analysis and `ẑ = Ω(b 2^b)` lower bound (Theorem 2) -/

section Theorem2LowerBound

/-- The `k`-th length-`b` block of the `i`-th cyclic shift `S_i`:
`R_{i, k} = (binWord b k).drop i ++ (binWord b ((k + 1) % 2^b)).take i`. -/
@[expose] def rotBlock (b i k : ℕ) : List (Fin 3) :=
  (binWord b k).drop i ++ (binWord b ((k + 1) % 2 ^ b)).take i

/-- `rotBlock b i k` has length `b` whenever `i ≤ b`. -/
theorem length_rotBlock {b i k : ℕ} (hi : i ≤ b) : (rotBlock b i k).length = b := by
  simp only [rotBlock, List.length_append, List.length_drop, List.length_take, length_binWord]
  omega

/-- `rotBlock b i k` contains no separator symbol `2`. -/
theorem two_not_mem_rotBlock (b i k : ℕ) : (2 : Fin 3) ∉ rotBlock b i k := by
  intro hmem
  rcases List.mem_append.1 hmem with h1 | h2
  · exact two_not_mem_binWord b k (List.mem_of_mem_drop h1)
  · exact two_not_mem_binWord b ((k + 1) % 2 ^ b) (List.mem_of_mem_take h2)

/-- Character-by-character formula for `rotBlock b i k` (`i ≤ b`). -/
theorem getElem_rotBlock {b i k p : ℕ} (hi : i ≤ b) (hp : p < b) :
    (rotBlock b i k)[p]'(by rw [length_rotBlock hi]; exact hp) =
      if p < b - i then
        if k.testBit (b - 1 - (p + i)) then (1 : Fin 3) else 0
      else
        if ((k + 1) % 2 ^ b).testBit (b - 1 - (p - (b - i))) then (1 : Fin 3) else 0 := by
  have hlen : p < ((binWord b k).drop i ++ (binWord b ((k + 1) % 2 ^ b)).take i).length := by
    simp; omega
  change ((binWord b k).drop i ++ (binWord b ((k + 1) % 2 ^ b)).take i)[p]'hlen = _
  by_cases hlt : p < b - i
  · rw [ite_eq_left hlt, List.getElem_append_left (by simp; omega), List.getElem_drop,
      getElem_binWord (by omega)]
    have : i + p = p + i := Nat.add_comm i p
    rw [this]
  · rw [ite_eq_right hlt, List.getElem_append_right (by simp; omega), List.getElem_take]
    simp only [List.length_drop, length_binWord]
    exact getElem_binWord (by omega)

/-- For `1 ≤ i < b`, `rotBlock b i 0 = binWord b 0` (all zeros). -/
theorem rotBlock_zero {b i : ℕ} (hi : i < b) : rotBlock b i 0 = binWord b 0 := by
  refine List.ext_getElem (by rw [length_rotBlock hi.le, length_binWord]) fun p hp _ => ?_
  rw [length_rotBlock hi.le] at hp
  rw [getElem_rotBlock hi.le hp, getElem_binWord hp]
  simp only [Nat.zero_testBit]
  by_cases h1 : p < b - i
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    have hmod : (0 + 1) % 2 ^ b = 1 := Nat.mod_eq_of_lt (by
      have : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    have hbit_pos : 1 ≤ b - 1 - (p - (b - i)) := by omega
    have htb : (1 : ℕ).testBit (b - 1 - (p - (b - i))) = false :=
      testBit_eq_false_of_lt (by
        have : 2 ≤ 2 ^ (b - 1 - (p - (b - i))) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (b - 1 - (p - (b - i))) := Nat.pow_le_pow_right (by norm_num) hbit_pos
        omega)
    rw [hmod, htb]

/-- The concatenation of `rotBlock b i k` over `k = 0 .. 2^b - 1` equals `rotatedLex b i`. -/
theorem flatten_rotBlock_eq_rotatedLex {b i : ℕ} (hb : 1 ≤ b) (hi : i ≤ b) :
    ((List.range (2 ^ b)).map (rotBlock b i)).flatten = rotatedLex b i := by
  have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hblocks_c : ∀ u ∈ (List.range (2 ^ b)).map (rotBlock b i), u.length = b :=
    fun u hu => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hu; exact length_rotBlock hi
  have hlex_c : ∀ u ∈ (List.range (2 ^ b)).map (binWord b), u.length = b :=
    fun u hu => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hu; exact length_binWord b k
  have hlen_lhs : (((List.range (2 ^ b)).map (rotBlock b i)).flatten).length = b * 2 ^ b := by
    rw [length_flatten_const_len _ b hblocks_c]; simp [mul_comm]
  refine List.ext_getElem (by rw [hlen_lhs, length_rotatedLex (by nlinarith)]) fun idx hidx _ => ?_
  rw [getElem_flatten_const_len _ b hb hblocks_c idx hidx]
  simp only [List.getElem_map, List.getElem_range]
  set k := idx / b
  set p := idx % b
  have hp : p < b := Nat.mod_lt idx hb
  have hidx_b : idx < b * 2 ^ b := by rwa [← hlen_lhs]
  have hk : k < 2 ^ b := Nat.div_lt_of_lt_mul hidx_b
  have hidx_eq : idx = k * b + p := by
    have := Nat.div_add_mod idx b; dsimp only [k, p]; linarith
  rw [getElem_rotBlock hi hp]
  have hlen_lex : (lexConcat b).length = b * 2 ^ b := length_lexConcat b
  have hi_le_lex : i ≤ b * 2 ^ b := by
    have := Nat.mul_le_mul_left b hpow; rw [mul_one] at this; omega
  have hlen_rot : idx < ((lexConcat b).drop i ++ (lexConcat b).take i).length := by
    simp only [List.length_append, List.length_drop, List.length_take, hlen_lex,
      Nat.min_eq_left hi_le_lex]
    omega
  have hget_lex : ∀ (t : ℕ) (ht : t < (lexConcat b).length),
      (lexConcat b)[t]'ht =
        (binWord b (t / b))[t % b]'(by rw [length_binWord]; exact Nat.mod_lt t hb) :=
    fun t ht => by
      have ht' : t < ((List.range (2 ^ b)).map (binWord b)).flatten.length := ht
      change ((List.range (2 ^ b)).map (binWord b)).flatten[t]'ht' = _
      rw [getElem_flatten_const_len _ b hb hlex_c t ht']
      simp only [List.getElem_map, List.getElem_range]
  change _ = ((lexConcat b).drop i ++ (lexConcat b).take i)[idx]'hlen_rot
  by_cases hlt : p < b - i
  · rw [ite_eq_left hlt]
    have hkb : k * b + b ≤ b * 2 ^ b := by
      have : (k + 1) * b ≤ 2 ^ b * b := Nat.mul_le_mul_right b hk; nlinarith
    have hdrop_lt : idx < ((lexConcat b).drop i).length := by
      rw [List.length_drop, hlen_lex]; omega
    rw [List.getElem_append_left hdrop_lt, List.getElem_drop]
    have hlex_idx : i + idx < (lexConcat b).length := by rw [hlen_lex]; omega
    rw [hget_lex (i + idx) hlex_idx]
    have hsum : i + idx = k * b + (p + i) := by omega
    have hdiv : (i + idx) / b = k := by rw [hsum, div_mul_add hb (by omega)]
    have hmod : (i + idx) % b = p + i := by rw [hsum, mod_mul_add (by omega)]
    simp only [hdiv, hmod, getElem_binWord (show p + i < b by omega)]; rfl
  · rw [ite_eq_right hlt]
    by_cases hklast : k + 1 < 2 ^ b
    · have hkb2 : (k + 2) * b ≤ b * 2 ^ b := by
        have : (k + 2) * b ≤ 2 ^ b * b := Nat.mul_le_mul_right b hklast; nlinarith
      have hidx_plus_i : idx + i < (k + 2) * b := by nlinarith
      have hdrop_lt : idx < ((lexConcat b).drop i).length := by
        rw [List.length_drop, hlen_lex]; omega
      rw [List.getElem_append_left hdrop_lt, List.getElem_drop]
      have hlex_idx : i + idx < (lexConcat b).length := by rw [hlen_lex]; omega
      rw [hget_lex (i + idx) hlex_idx]
      have hsum : i + idx = (k + 1) * b + (p - (b - i)) := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hdiv : (i + idx) / b = (k + 1) % 2 ^ b := by
        rw [hsum, div_mul_add hb (by omega), Nat.mod_eq_of_lt hklast]
      have hmod : (i + idx) % b = p - (b - i) := by rw [hsum, mod_mul_add (by omega)]
      simp only [hdiv, hmod, getElem_binWord (show p - (b - i) < b by omega)]; rfl
    · have hkeq : k + 1 = 2 ^ b := by omega
      have hkb_eq : k * b + b = b * 2 ^ b := by nlinarith
      have hdrop_le : ((lexConcat b).drop i).length ≤ idx := by
        rw [List.length_drop, hlen_lex]; omega
      rw [List.getElem_append_right hdrop_le, List.getElem_take]
      have hlex_idx : idx - ((lexConcat b).drop i).length < (lexConcat b).length := by
        rw [List.length_drop, hlen_lex]; omega
      rw [hget_lex _ hlex_idx]
      have hsub_eq : idx - ((lexConcat b).drop i).length = p - (b - i) := by
        rw [List.length_drop, hlen_lex]; omega
      have hdiv : (idx - ((lexConcat b).drop i).length) / b = (k + 1) % 2 ^ b := by
        rw [hsub_eq, Nat.div_eq_of_lt (by omega), hkeq, Nat.mod_self]
      have hmod : (idx - ((lexConcat b).drop i).length) % b = p - (b - i) := by
        rw [hsub_eq, Nat.mod_eq_of_lt (by omega)]
      simp only [hdiv, hmod, getElem_binWord (show p - (b - i) < b by omega)]; rfl

/-- Carry lemma: if bit `t` flips from `x` to `x + 1`, then `x % 2^t = 2^t - 1`. -/
private theorem mod_two_pow_eq_sub_one_of_testBit_flip {x t : ℕ}
    (hflip : x.testBit t ≠ (x + 1).testBit t) : x % 2 ^ t = 2 ^ t - 1 := by
  have hlt := Nat.mod_lt x (show 0 < 2 ^ t by positivity)
  by_contra hne
  have hle : x % 2 ^ t + 1 < 2 ^ t := by omega
  have hdiv : (x + 1) / 2 ^ t = x / 2 ^ t := by
    have hx := (Nat.div_add_mod x (2 ^ t)).symm
    have h1 : x + 1 = (x / 2 ^ t) * 2 ^ t + (x % 2 ^ t + 1) := by linarith
    rw [h1, div_mul_add (by positivity) hle]
  apply hflip
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]

/-- From `x % 2^t = 2^t - 1`, every bit `s < t` is `true` in `x` and `false` in `x + 1`. -/
private theorem testBit_of_mod_two_pow_eq_sub_one {x t s : ℕ}
    (hmod : x % 2 ^ t = 2 ^ t - 1) (hs : s < t) :
    x.testBit s = true ∧ (x + 1).testBit s = false := by
  have hpos : 0 < 2 ^ t := by positivity
  have hge2 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx1_mod : (x + 1) % 2 ^ t = 0 := by
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (show 1 < 2 ^ t by omega),
      show 2 ^ t - 1 + 1 = 2 ^ t by omega, Nat.mod_self]
  have h1 : x.testBit s = (2 ^ t - 1).testBit s := by
    have := Nat.testBit_mod_two_pow x t s
    rw [hmod, decide_eq_true hs, Bool.true_and] at this
    exact this.symm
  have h2 : (x + 1).testBit s = false := by
    have := Nat.testBit_mod_two_pow (x + 1) t s
    rw [hx1_mod, Nat.zero_testBit, decide_eq_true hs, Bool.true_and] at this
    exact this.symm
  refine ⟨?_, h2⟩
  rw [h1, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (2 ^ t - 1) / 2 ^ s = 2 ^ (t - s) - 1 := by
    have hpow : 2 ^ t = 2 ^ s * 2 ^ (t - s) := by rw [← pow_add]; congr 1; omega
    have hge1 : 1 ≤ 2 ^ (t - s) := Nat.one_le_two_pow
    have hsub : 2 ^ t - 1 = (2 ^ (t - s) - 1) * 2 ^ s + (2 ^ s - 1) := by
      have hsplit : 2 ^ (t - s) = (2 ^ (t - s) - 1) + 1 := by omega
      have h1' : 2 ^ s * 2 ^ (t - s) = (2 ^ (t - s) - 1) * 2 ^ s + 2 ^ s := by
        conv_lhs => rw [hsplit]
        ring
      have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    rw [hsub, div_mul_add (by positivity) (by have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega)]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (t - s) := by
    rw [show t - s = (t - s - 1) + 1 by omega, pow_succ]; exact dvd_mul_left 2 _
  obtain ⟨u, hu⟩ := heven
  have hu_pos : 1 ≤ u := by
    have : 1 ≤ 2 ^ (t - s) := Nat.one_le_two_pow; omega
  have : (2 * u - 1) % 2 = 1 := by omega
  simp [hu, this]

/-- For fixed `1 ≤ i < b`, the map `k ↦ rotBlock b i k` is injective on `0 ≤ k < 2^b`. -/
theorem rotBlock_inj {b i k₁ k₂ : ℕ} (hi0 : 1 ≤ i) (hib : i < b)
    (hk₁ : k₁ < 2 ^ b) (hk₂ : k₂ < 2 ^ b) (heq : rotBlock b i k₁ = rotBlock b i k₂) :
    k₁ = k₂ := by
  have hlow : ∀ s < b - i, k₁.testBit s = k₂.testBit s := by
    intro s hs
    have hp : b - 1 - i - s < b := by omega
    have hget := congrArg (fun l => l[b - 1 - i - s]?) heq
    rw [List.getElem?_eq_getElem (by rw [length_rotBlock hib.le]; exact hp),
      List.getElem?_eq_getElem (by rw [length_rotBlock hib.le]; exact hp),
      getElem_rotBlock hib.le hp, getElem_rotBlock hib.le hp,
      ite_eq_left (show b - 1 - i - s < b - i by omega),
      ite_eq_left (show b - 1 - i - s < b - i by omega)] at hget
    have hidx : b - 1 - (b - 1 - i - s + i) = s := by omega
    rw [hidx] at hget
    have hinj := Option.some.inj hget
    cases h1 : k₁.testBit s <;> cases h2 : k₂.testBit s <;> simp_all
  have hhigh : ∀ s, b - i ≤ s → s < b →
      ((k₁ + 1) % 2 ^ b).testBit s = ((k₂ + 1) % 2 ^ b).testBit s := by
    intro s hs1 hs2
    have hp : 2 * b - 1 - i - s < b := by omega
    have hget := congrArg (fun l => l[2 * b - 1 - i - s]?) heq
    rw [List.getElem?_eq_getElem (by rw [length_rotBlock hib.le]; exact hp),
      List.getElem?_eq_getElem (by rw [length_rotBlock hib.le]; exact hp),
      getElem_rotBlock hib.le hp, getElem_rotBlock hib.le hp,
      ite_eq_right (show ¬ (2 * b - 1 - i - s < b - i) by omega),
      ite_eq_right (show ¬ (2 * b - 1 - i - s < b - i) by omega)] at hget
    have hidx : b - 1 - (2 * b - 1 - i - s - (b - i)) = s := by omega
    rw [hidx] at hget
    have hinj := Option.some.inj hget
    cases h1 : ((k₁ + 1) % 2 ^ b).testBit s <;> cases h2 : ((k₂ + 1) % 2 ^ b).testBit s <;> simp_all
  have hmod_eq : k₁ % 2 ^ (b - i) = k₂ % 2 ^ (b - i) := by
    apply Nat.eq_of_testBit_eq
    intro s
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hs : s < b - i
    · simp [hs, hlow s hs]
    · simp [hs]
  have hdiv_eq : ((k₁ + 1) % 2 ^ b) / 2 ^ (b - i) = ((k₂ + 1) % 2 ^ b) / 2 ^ (b - i) := by
    apply Nat.eq_of_testBit_eq
    intro s
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm s (b - i)]
    by_cases hs : b - i + s < b
    · exact hhigh (b - i + s) (by omega) hs
    · have h1 : (k₁ + 1) % 2 ^ b < 2 ^ (b - i + s) :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : (k₂ + 1) % 2 ^ b < 2 ^ (b - i + s) :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
  set L := 2 ^ (b - i)
  set H := 2 ^ i
  have hL_pos : 0 < L := by positivity
  have hLH : L * H = 2 ^ b := by rw [← pow_add]; congr 1; omega
  have hq₁_lt : k₁ / L < H := Nat.div_lt_of_lt_mul (by rwa [hLH])
  have hq₂_lt : k₂ / L < H := Nat.div_lt_of_lt_mul (by rwa [hLH])
  have hr_lt : k₁ % L < L := Nat.mod_lt k₁ hL_pos
  have hk₁_decomp : k₁ = (k₁ / L) * L + k₁ % L := by
    have := Nat.div_add_mod k₁ L; linarith
  have hk₂_decomp : k₂ = (k₂ / L) * L + k₁ % L := by
    have := Nat.div_add_mod k₂ L; rw [← hmod_eq] at this; linarith
  have hq_eq : k₁ / L = k₂ / L := by
    by_cases hcarry : k₁ % L + 1 < L
    · have h1 : ((k₁ + 1) % 2 ^ b) / L = k₁ / L := by
        have hlt1 : k₁ + 1 < 2 ^ b := by nlinarith
        rw [Nat.mod_eq_of_lt hlt1, show k₁ + 1 = (k₁ / L) * L + (k₁ % L + 1) by omega,
          div_mul_add hL_pos hcarry]
      have h2 : ((k₂ + 1) % 2 ^ b) / L = k₂ / L := by
        have hlt2 : k₂ + 1 < 2 ^ b := by nlinarith
        rw [Nat.mod_eq_of_lt hlt2, show k₂ + 1 = (k₂ / L) * L + (k₁ % L + 1) by omega,
          div_mul_add hL_pos hcarry]
      rwa [h1, h2] at hdiv_eq
    · have hrem : k₁ % L + 1 = L := by omega
      have hcalc : ∀ q < H, ((q * L + k₁ % L + 1) % 2 ^ b) / L = (q + 1) % H := by
        intro q hq
        have h1 : q * L + k₁ % L + 1 = (q + 1) * L := by nlinarith
        rw [h1, ← hLH]
        by_cases hql : q + 1 < H
        · rw [Nat.mod_eq_of_lt (by nlinarith), Nat.mul_div_cancel _ hL_pos, Nat.mod_eq_of_lt hql]
        · have hqeq : q + 1 = H := by omega
          rw [hqeq, mul_comm H L, Nat.mod_self, Nat.zero_div, Nat.mod_self]
      have h1 : ((k₁ + 1) % 2 ^ b) / L = (k₁ / L + 1) % H := by
        have := hcalc (k₁ / L) hq₁_lt
        rwa [← hk₁_decomp] at this
      have h2 : ((k₂ + 1) % 2 ^ b) / L = (k₂ / L + 1) % H := by
        have := hcalc (k₂ / L) hq₂_lt
        rwa [← hk₂_decomp] at this
      rw [h1, h2] at hdiv_eq
      by_cases h1l : k₁ / L + 1 < H
      · by_cases h2l : k₂ / L + 1 < H
        · rw [Nat.mod_eq_of_lt h1l, Nat.mod_eq_of_lt h2l] at hdiv_eq; omega
        · have h2eq : k₂ / L + 1 = H := by omega
          rw [Nat.mod_eq_of_lt h1l, h2eq, Nat.mod_self] at hdiv_eq
          exact absurd hdiv_eq (Nat.succ_ne_zero _)
      · by_cases h2l : k₂ / L + 1 < H
        · have h1eq : k₁ / L + 1 = H := by omega
          rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt h2l] at hdiv_eq
          exact absurd hdiv_eq.symm (Nat.succ_ne_zero _)
        · omega
  rw [hk₁_decomp, hk₂_decomp, hq_eq]

/-- Key pairwise comparison (`arXiv:1903.01909`, Theorem 2 proof): for `1 ≤ i₁ < i₂ ≤ m`, `b = 2m`,
two consecutive blocks from `S_{i₁}` and `S_{i₂}` cannot both coincide. -/
private theorem rotBlock_pair_ne {m i₁ i₂ k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hi₁ : 1 ≤ i₁) (hi12 : i₁ < i₂) (hi₂ : i₂ ≤ m)
    (hk₁ : k₁ < 2 ^ (2 * m)) (hk₂ : k₂ < 2 ^ (2 * m))
    (heq : rotBlock (2 * m) i₁ k₁ = rotBlock (2 * m) i₂ k₂)
    (hnext : (if k₁ + 1 < 2 ^ (2 * m) then rotBlock (2 * m) i₁ (k₁ + 1) else binWord (2 * m) 0) =
      (if k₂ + 1 < 2 ^ (2 * m) then rotBlock (2 * m) i₂ (k₂ + 1) else binWord (2 * m) 0)) :
    False := by
  set b := 2 * m
  have hi₁b : i₁ ≤ b := by omega
  have hi₂b : i₂ ≤ b := by omega
  have extract_eq : ∀ (p : ℕ) (hp : p < b),
      (rotBlock b i₁ k₁)[p]'(by rw [length_rotBlock hi₁b]; exact hp) =
        (rotBlock b i₂ k₂)[p]'(by rw [length_rotBlock hi₂b]; exact hp) := fun p hp => by
    have := congrArg (fun l => l[p]?) heq
    rw [List.getElem?_eq_getElem (by rw [length_rotBlock hi₁b]; exact hp),
      List.getElem?_eq_getElem (by rw [length_rotBlock hi₂b]; exact hp)] at this
    exact Option.some.inj this
  by_cases h1last : k₁ + 1 = 2 ^ b
  · have h1_all1 : ∀ s < b, k₁.testBit s = true := fun s hs =>
      (testBit_of_mod_two_pow_eq_sub_one (x := k₁) (t := b)
        (by rw [Nat.mod_eq_of_lt hk₁]; omega) hs).1
    have hpos_bi2 := extract_eq (b - i₂) (by omega)
    rw [getElem_rotBlock hi₁b (by omega), getElem_rotBlock hi₂b (by omega),
      ite_eq_left (show b - i₂ < b - i₁ by omega),
      ite_eq_right (show ¬ (b - i₂ < b - i₂) by omega),
      h1_all1 _ (by omega), Nat.sub_self, Nat.sub_zero] at hpos_bi2
    have hk2_top : ((k₂ + 1) % 2 ^ b).testBit (b - 1) = true := by
      cases h : ((k₂ + 1) % 2 ^ b).testBit (b - 1)
      · simp [h] at hpos_bi2
      · rfl
    have hk2_not_last : k₂ + 1 < 2 ^ b := by
      by_contra hge
      have hkeq : k₂ + 1 = 2 ^ b := by omega
      rw [hkeq, Nat.mod_self, Nat.zero_testBit] at hk2_top
      cases hk2_top
    rw [Nat.mod_eq_of_lt hk2_not_last] at hk2_top
    have hpos_low := extract_eq (b - 1 - i₂) (by omega)
    rw [getElem_rotBlock hi₁b (by omega), getElem_rotBlock hi₂b (by omega),
      ite_eq_left (show b - 1 - i₂ < b - i₁ by omega),
      ite_eq_left (show b - 1 - i₂ < b - i₂ by omega),
      h1_all1 _ (by omega)] at hpos_low
    have hk2_bit0 : k₂.testBit 0 = true := by
      have hsub : b - 1 - (b - 1 - i₂ + i₂) = 0 := by omega
      rw [hsub] at hpos_low
      cases h : k₂.testBit 0
      · simp [h] at hpos_low
      · rfl
    have hk2_even : (k₂ + 1) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hk2_bit0
      simp at hk2_bit0; omega
    have hk2_2_lt : k₂ + 2 < 2 ^ b := by
      have heven2b : 2 ^ b % 2 = 0 := by
        rw [show b = (b - 1) + 1 by omega, pow_succ]; omega
      omega
    have hk2_2_top : ((k₂ + 1 + 1) % 2 ^ b).testBit (b - 1) = true := by
      rw [Nat.mod_eq_of_lt (show k₂ + 1 + 1 < 2 ^ b by omega)]
      by_contra hne
      have hflip : (k₂ + 1).testBit (b - 1) ≠ (k₂ + 1 + 1).testBit (b - 1) := by
        rw [hk2_top]; intro h; exact hne h.symm
      have hmod := mod_two_pow_eq_sub_one_of_testBit_flip hflip
      have hb0 := (testBit_of_mod_two_pow_eq_sub_one hmod (show 0 < b - 1 by omega)).1
      rw [Nat.testBit_eq_decide_div_mod_eq] at hb0
      simp [hk2_even] at hb0
    rw [ite_eq_right (show ¬ (k₁ + 1 < 2 ^ b) by omega), ite_eq_left hk2_not_last] at hnext
    have hget := congrArg (fun l => l[b - i₂]?) hnext
    rw [List.getElem?_eq_getElem (by rw [length_binWord]; omega),
      List.getElem?_eq_getElem (by rw [length_rotBlock hi₂b]; omega),
      getElem_binWord (by omega), Nat.zero_testBit,
      getElem_rotBlock hi₂b (by omega), ite_eq_right (show ¬ (b - i₂ < b - i₂) by omega),
      Nat.sub_self, Nat.sub_zero, hk2_2_top] at hget
    exact absurd (Option.some.inj hget) (by decide)
  by_cases h2last : k₂ + 1 = 2 ^ b
  · have hpos_i1 := extract_eq (b - 1 - i₁) (by omega)
    rw [getElem_rotBlock hi₁b (by omega), getElem_rotBlock hi₂b (by omega),
      ite_eq_left (show b - 1 - i₁ < b - i₁ by omega),
      ite_eq_right (show ¬ (b - 1 - i₁ < b - i₂) by omega),
      h2last, Nat.mod_self, Nat.zero_testBit] at hpos_i1
    have hsub : b - 1 - (b - 1 - i₁ + i₁) = 0 := by omega
    rw [hsub] at hpos_i1
    have hk1_bit0 : k₁.testBit 0 = false := by
      cases h : k₁.testBit 0
      · rfl
      · simp [h] at hpos_i1
    have hk1_1_bit0 : (k₁ + 1).testBit 0 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hk1_bit0 ⊢
      simp at hk1_bit0 ⊢; omega
    rw [ite_eq_left (show k₁ + 1 < 2 ^ b by omega),
      ite_eq_right (show ¬ (k₂ + 1 < 2 ^ b) by omega)] at hnext
    have hget := congrArg (fun l => l[b - 1 - i₁]?) hnext
    rw [List.getElem?_eq_getElem (by rw [length_rotBlock hi₁b]; omega),
      List.getElem?_eq_getElem (by rw [length_binWord]; omega),
      getElem_rotBlock hi₁b (by omega), ite_eq_left (show b - 1 - i₁ < b - i₁ by omega),
      hsub, hk1_1_bit0, getElem_binWord (by omega), Nat.zero_testBit] at hget
    exact absurd (Option.some.inj hget) (by decide)
  · have hk1_lt : k₁ + 1 < 2 ^ b := by omega
    have hk2_lt : k₂ + 1 < 2 ^ b := by omega
    rw [ite_eq_left hk1_lt, ite_eq_left hk2_lt] at hnext
    have extract_next : ∀ (p : ℕ) (hp : p < b),
        (rotBlock b i₁ (k₁ + 1))[p]'(by rw [length_rotBlock hi₁b]; exact hp) =
          (rotBlock b i₂ (k₂ + 1))[p]'(by rw [length_rotBlock hi₂b]; exact hp) := fun p hp => by
      have := congrArg (fun l => l[p]?) hnext
      rw [List.getElem?_eq_getElem (by rw [length_rotBlock hi₁b]; exact hp),
        List.getElem?_eq_getElem (by rw [length_rotBlock hi₂b]; exact hp)] at this
      exact Option.some.inj this
    have hflip_k1 : k₁.testBit 0 ≠ (k₁ + 1).testBit 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      simp; omega
    have hp1_cur := extract_eq (b - 1 - i₁) (by omega)
    have hp1_nxt := extract_next (b - 1 - i₁) (by omega)
    rw [getElem_rotBlock hi₁b (by omega), getElem_rotBlock hi₂b (by omega),
      ite_eq_left (show b - 1 - i₁ < b - i₁ by omega),
      ite_eq_right (show ¬ (b - 1 - i₁ < b - i₂) by omega)] at hp1_cur hp1_nxt
    have hsub1 : b - 1 - (b - 1 - i₁ + i₁) = 0 := by omega
    have hsub2 : b - 1 - (b - 1 - i₁ - (b - i₂)) = b - i₂ + i₁ := by omega
    rw [hsub1, hsub2] at hp1_cur hp1_nxt
    have hflip_k2_mod :
        ((k₂ + 1) % 2 ^ b).testBit (b - i₂ + i₁) ≠
          ((k₂ + 1 + 1) % 2 ^ b).testBit (b - i₂ + i₁) := by
      intro heq_bit
      rw [heq_bit] at hp1_cur
      have hsame := hp1_cur.trans hp1_nxt.symm
      cases h1 : k₁.testBit 0 <;> cases h2 : (k₁ + 1).testBit 0 <;> simp_all
    have hmod_tb : ∀ (x s : ℕ), s < b → (x % 2 ^ b).testBit s = x.testBit s := fun x s hs => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hs, Bool.true_and]
    rw [hmod_tb _ _ (by omega), hmod_tb _ _ (by omega)] at hflip_k2_mod
    have hcarry_k2 := mod_two_pow_eq_sub_one_of_testBit_flip hflip_k2_mod
    have hk2_1_bit0 :=
      (testBit_of_mod_two_pow_eq_sub_one hcarry_k2 (show 0 < b - i₂ + i₁ by omega)).1
    have hk2_bit0 : k₂.testBit 0 = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hk2_1_bit0 ⊢
      simp at hk2_1_bit0 ⊢; omega
    have hp2_cur := extract_eq (b - 1 - i₂) (by omega)
    rw [getElem_rotBlock hi₁b (by omega), getElem_rotBlock hi₂b (by omega),
      ite_eq_left (show b - 1 - i₂ < b - i₁ by omega),
      ite_eq_left (show b - 1 - i₂ < b - i₂ by omega)] at hp2_cur
    have hsub3 : b - 1 - (b - 1 - i₂ + i₂) = 0 := by omega
    have hsub4 : b - 1 - (b - 1 - i₂ + i₁) = i₂ - i₁ := by omega
    rw [hsub3, hsub4, hk2_bit0] at hp2_cur
    have hk1_false : k₁.testBit (i₂ - i₁) = false := by
      cases h : k₁.testBit (i₂ - i₁)
      · rfl
      · simp [h] at hp2_cur
    have hbi2_bits :=
      testBit_of_mod_two_pow_eq_sub_one hcarry_k2 (show b - i₂ < b - i₂ + i₁ by omega)
    have hp3_cur := extract_eq (b - 1) (by omega)
    have hp3_nxt := extract_next (b - 1) (by omega)
    rw [getElem_rotBlock hi₁b (by omega), getElem_rotBlock hi₂b (by omega),
      ite_eq_right (show ¬ (b - 1 < b - i₁) by omega),
      ite_eq_right (show ¬ (b - 1 < b - i₂) by omega)] at hp3_cur hp3_nxt
    have hsub5 : b - 1 - (b - 1 - (b - i₁)) = b - i₁ := by omega
    have hsub6 : b - 1 - (b - 1 - (b - i₂)) = b - i₂ := by omega
    rw [hsub5, hsub6, hmod_tb _ _ (by omega), hmod_tb _ _ (by omega), hbi2_bits.1] at hp3_cur
    rw [hsub5, hsub6, hmod_tb _ _ (by omega), hmod_tb _ _ (by omega), hbi2_bits.2] at hp3_nxt
    have hflip_k1_high : (k₁ + 1).testBit (b - i₁) ≠ (k₁ + 1 + 1).testBit (b - i₁) := by
      intro heq_bit
      rw [heq_bit] at hp3_cur
      have h10 : (1 : Fin 3) = 0 := hp3_cur.symm.trans hp3_nxt
      exact absurd h10 (by decide)
    have hcarry_k1 := mod_two_pow_eq_sub_one_of_testBit_flip hflip_k1_high
    have hk1_1_s := (testBit_of_mod_two_pow_eq_sub_one hcarry_k1 (show i₂ - i₁ < b - i₁ by omega)).1
    have hk1_1_0 := (testBit_of_mod_two_pow_eq_sub_one hcarry_k1 (show 0 < b - i₁ by omega)).1
    have hk1_div2 : k₁ / 2 = (k₁ + 1) / 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hk1_1_0
      simp at hk1_1_0; omega
    have hk1_true : k₁.testBit (i₂ - i₁) = true := by
      rw [show i₂ - i₁ = (i₂ - i₁ - 1) + 1 by omega, ← Nat.testBit_div_two, hk1_div2,
        Nat.testBit_div_two, show i₂ - i₁ - 1 + 1 = i₂ - i₁ by omega]
      exact hk1_1_s
    rw [hk1_false] at hk1_true
    cases hk1_true

/-- Lower bound on `|ReLZ(T_m, ℓ_m)|`: `ẑ_m ≥ m · 2^{2m}` for all `m ≥ 1`
(`arXiv:1903.01909`, Theorem 2). -/
theorem length_relzParse_lowerBoundString_ge {m : ℕ} (hm : 1 ≤ m) :
    m * 2 ^ (2 * m) ≤ (relzParse (lowerBoundPrefixLen m) (lowerBoundString m)).length := by
  set b := 2 * m
  have hb : 1 ≤ b := by omega
  let rows : List (List (List (Fin 3))) :=
    (List.range m).map fun r => (List.range (2 ^ b)).map (rotBlock b (r + 1))
  let blocks : List (List (Fin 3)) := rows.flatten
  have hrows_c : ∀ u ∈ rows, u.length = 2 ^ b := fun u hu => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hu; simp
  have hblocks_len : blocks.length = m * 2 ^ b := by
    rw [length_flatten_const_len rows (2 ^ b) hrows_c]; simp [rows]
  have hblocks_get : ∀ (idx : ℕ) (hidx : idx < blocks.length),
      blocks[idx]'hidx = rotBlock b (idx / 2 ^ b + 1) (idx % 2 ^ b) := fun idx hidx => by
    rw [getElem_flatten_const_len rows (2 ^ b) (by positivity) hrows_c idx hidx]
    simp only [rows, List.getElem_map, List.getElem_range]
  have hblocks_flat : blocks.flatten =
      ((List.range m).map fun r => rotatedLex b (r + 1)).flatten := by
    dsimp only [blocks, rows]
    rw [← flatten_map_flatten_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    rw [List.mem_range] at hr
    exact flatten_rotBlock_eq_rotatedLex hb (by omega)
  have hblocks_prop : ∀ w ∈ blocks, w.length = b ∧ (2 : Fin 3) ∉ w := by
    intro w hw
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hw
    rw [hblocks_get idx hidx]
    have hdiv : idx / 2 ^ b < m := by
      rw [hblocks_len] at hidx
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    exact ⟨length_rotBlock (by omega), two_not_mem_rotBlock _ _ _⟩
  have hblocks_first : ∀ h : 0 < blocks.length, blocks[0]'h = binWord b 0 := fun h => by
    rw [hblocks_get 0 h]
    simp only [Nat.zero_div, Nat.zero_add, Nat.zero_mod]
    exact rotBlock_zero (by omega)
  have hblocks_nodup : ∀ (i j : ℕ) (hij : i < j) (hj : j + 1 < blocks.length),
      blocks[i]'(by omega) = blocks[j]'(by omega) →
        blocks[i + 1]'(by omega) ≠ blocks[j + 1]'hj := by
    intro idx₁ idx₂ h12 h2lt heq hnext
    rw [hblocks_get idx₁ (by omega), hblocks_get idx₂ (by omega)] at heq
    rw [hblocks_get (idx₁ + 1) (by omega), hblocks_get (idx₂ + 1) h2lt] at hnext
    set r₁ := idx₁ / 2 ^ b; set k₁ := idx₁ % 2 ^ b
    set r₂ := idx₂ / 2 ^ b; set k₂ := idx₂ % 2 ^ b
    have hr₁ : r₁ < m := by
      rw [hblocks_len] at h2lt; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hr₂ : r₂ < m := by
      rw [hblocks_len] at h2lt; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hk₁ : k₁ < 2 ^ b := Nat.mod_lt _ (by positivity)
    have hk₂ : k₂ < 2 ^ b := Nat.mod_lt _ (by positivity)
    have hr_le : r₁ ≤ r₂ := Nat.div_le_div_right h12.le
    by_cases hr_eq : r₁ = r₂
    · rw [hr_eq] at heq
      have hr₂b : r₂ + 1 < b := by omega
      have hkeq := rotBlock_inj (Nat.succ_pos r₂) hr₂b hk₁ hk₂ heq
      have h1 := Nat.div_add_mod idx₁ (2 ^ b)
      have h2 := Nat.div_add_mod idx₂ (2 ^ b)
      have hidx_eq : idx₁ = idx₂ := by
        calc idx₁ = 2 ^ b * r₁ + k₁ := h1.symm
          _ = 2 ^ b * r₂ + k₂ := by rw [hr_eq, hkeq]
          _ = idx₂ := h2
      omega
    · have hnext_eq : ∀ (idx : ℕ) (hidx1 : idx + 1 < blocks.length),
          rotBlock b ((idx + 1) / 2 ^ b + 1) ((idx + 1) % 2 ^ b) =
            if idx % 2 ^ b + 1 < 2 ^ b then rotBlock b (idx / 2 ^ b + 1) (idx % 2 ^ b + 1)
            else binWord b 0 := by
        intro idx hidx1
        have hidx_eq := (Nat.div_add_mod idx (2 ^ b)).symm
        by_cases hc : idx % 2 ^ b + 1 < 2 ^ b
        · rw [ite_eq_left hc]
          have hsum : idx + 1 = (idx / 2 ^ b) * 2 ^ b + (idx % 2 ^ b + 1) := by linarith
          have hdiv : (idx + 1) / 2 ^ b = idx / 2 ^ b := by
            rw [hsum, div_mul_add (by positivity) hc]
          have hmod : (idx + 1) % 2 ^ b = idx % 2 ^ b + 1 := by
            rw [hsum, mod_mul_add hc]
          rw [hdiv, hmod]
        · rw [ite_eq_right hc]
          have hrem : idx % 2 ^ b + 1 = 2 ^ b := by
            have := Nat.mod_lt idx (show 0 < 2 ^ b by positivity); omega
          have hsum : idx + 1 = (idx / 2 ^ b + 1) * 2 ^ b := by nlinarith
          have hdiv : (idx + 1) / 2 ^ b = idx / 2 ^ b + 1 := by
            rw [hsum, Nat.mul_div_cancel _ (by positivity)]
          have hmod : (idx + 1) % 2 ^ b = 0 := by
            rw [hsum, Nat.mul_mod_left]
          have hr_next : idx / 2 ^ b + 1 < m := by
            rw [hblocks_len] at hidx1
            have : (idx / 2 ^ b + 1) * 2 ^ b < m * 2 ^ b := by linarith
            exact Nat.lt_of_mul_lt_mul_right this
          rw [hdiv, hmod]
          exact rotBlock_zero (by omega)
      rw [hnext_eq idx₁ (by omega), hnext_eq idx₂ h2lt] at hnext
      exact rotBlock_pair_ne hm (Nat.succ_pos r₁)
        (Nat.succ_lt_succ (lt_of_le_of_ne hr_le hr_eq)) hr₂ hk₁ hk₂ heq hnext
  have hrelz : relzParse (lowerBoundPrefixLen m) (lowerBoundString m) =
      lzParse (refPrefix b) ++ blocks := by
    rw [lowerBoundPrefixLen, lowerBoundString, ← hblocks_flat]
    exact relzParse_refPrefix_append_eq hb blocks hblocks_prop hblocks_first hblocks_nodup
  rw [hrelz, List.length_append, hblocks_len]
  omega

private theorem poly_le_two_pow_four (m : ℕ) (hm : 1 ≤ m) :
    2 * m ^ 2 + 2 * m + 1 ≤ 2 ^ (4 * m) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · have hih := ih (by omega)
      have hpow : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
        rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add]; norm_num; ring
      have hstep : 2 * (k + 1) ^ 2 + 2 * (k + 1) + 1 ≤ 16 * (2 * k ^ 2 + 2 * k + 1) := by
        nlinarith
      omega

/-- **Theorem 2** (`arXiv:1903.01909`, Section 5):
for every `m ≥ 1`, the ternary string `T_m = lowerBoundString m` with prefix parameter
`ℓ_m = lowerBoundPrefixLen m` (`ℓ_m / n_m → 0`) satisfies
`ẑ_m ≥ (1 / 30) · z_m · log₂ n_m` (where `ẑ_m = |ReLZ(T_m, ℓ_m)|` and `z_m = |LZ(T_m)|`). -/
theorem relz_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    (1 / 30 : ℝ) * ((lzParse (lowerBoundString m)).length : ℝ) *
        Real.logb 2 ((lowerBoundString m).length : ℝ) ≤
      ((relzParse (lowerBoundPrefixLen m) (lowerBoundString m)).length : ℝ) := by
  have hz_le : ((lzParse (lowerBoundString m)).length : ℝ) ≤ 5 * (2 : ℝ) ^ (2 * m) := by
    exact_mod_cast length_lzParse_lowerBoundString_le hm
  have hzhat_ge : (m : ℝ) * (2 : ℝ) ^ (2 * m) ≤
      ((relzParse (lowerBoundPrefixLen m) (lowerBoundString m)).length : ℝ) := by
    exact_mod_cast length_relzParse_lowerBoundString_ge hm
  have hn_le : ((lowerBoundString m).length : ℝ) ≤ (2 : ℝ) ^ (6 * m) := by
    rw [length_lowerBoundString, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpoly : ((2 * m ^ 2 + 2 * m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * m) := by
      exact_mod_cast poly_le_two_pow_four m hm
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by positivity
    calc ((2 * m ^ 2 + 2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m)
        ≤ (2 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_right hpoly hpos
      _ = (2 : ℝ) ^ (6 * m) := by rw [← pow_add]; congr 1; omega
  have hn_pos : (0 : ℝ) < ((lowerBoundString m).length : ℝ) := by
    rw [length_lowerBoundString]; positivity
  have hlog_le : Real.logb 2 ((lowerBoundString m).length : ℝ) ≤ 6 * (m : ℝ) := by
    calc Real.logb 2 ((lowerBoundString m).length : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (6 * m)) :=
          Real.logb_le_logb_of_le (by norm_num) hn_pos hn_le
      _ = (6 * m : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ = 6 * (m : ℝ) := by push_cast; ring
  have hlog_nn : 0 ≤ Real.logb 2 ((lowerBoundString m).length : ℝ) := by
    apply Real.logb_nonneg (by norm_num)
    rw [length_lowerBoundString]
    have h1 : 1 ≤ (2 * m ^ 2 + 2 * m + 1) * 2 ^ (2 * m) :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast h1
  calc (1 / 30 : ℝ) * ((lzParse (lowerBoundString m)).length : ℝ) *
        Real.logb 2 ((lowerBoundString m).length : ℝ)
      ≤ (1 / 30 : ℝ) * (5 * (2 : ℝ) ^ (2 * m)) * (6 * (m : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hz_le hlog_nn
        have h2 := mul_le_mul_of_nonneg_left hlog_le
          (show (0 : ℝ) ≤ 5 * (2 : ℝ) ^ (2 * m) by positivity)
        have h3 := h1.trans h2
        linarith
    _ = (m : ℝ) * (2 : ℝ) ^ (2 * m) := by ring
    _ ≤ ((relzParse (lowerBoundPrefixLen m) (lowerBoundString m)).length : ℝ) := hzhat_ge

/-- Infinite-family formulation of **Theorem 2** (`arXiv:1903.01909`, Section 5):
there is a constant `c > 0` (`c = 1/30`) and a sequence of ternary strings `T_m` with lengths
`n_m → ∞` and prefix parameters `ℓ_m` satisfying `ℓ_m / n_m → 0` such that
`|ReLZ(T_m, ℓ_m)| ≥ c · |LZ(T_m)| · log₂ |T_m|` for all `m ≥ 1`. -/
theorem relz_lower_bound_infinite_family :
    ∃ (c : ℝ) (T : ℕ → List (Fin 3)) (ℓ : ℕ → ℕ),
      0 < c ∧
      Tendsto (fun m => ((T m).length : ℝ)) atTop atTop ∧
      Tendsto (fun m => (ℓ m : ℝ) / ((T m).length : ℝ)) atTop (𝓝 0) ∧
      ∀ m ≥ 1, c * ((lzParse (T m)).length : ℝ) * Real.logb 2 ((T m).length : ℝ) ≤
        ((relzParse (ℓ m) (T m)).length : ℝ) := by
  refine ⟨1 / 30, lowerBoundString, lowerBoundPrefixLen, by norm_num, ?_,
    tendsto_lowerBoundPrefixLen_div, fun m hm => relz_lower_bound hm⟩
  refine tendsto_atTop_atTop.2 fun B => ⟨Nat.ceil (max B 0) + 1, fun m hm => ?_⟩
  rw [length_lowerBoundString]
  have hm1 : (m : ℝ) ≤ ((2 * m ^ 2 + 2 * m + 1) * 2 ^ (2 * m) : ℕ) := by
    have : m ≤ (2 * m ^ 2 + 2 * m + 1) * 2 ^ (2 * m) := by
      have : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow; nlinarith
    exact_mod_cast this
  have hB : B ≤ (m : ℝ) := by
    have h1 : B ≤ max B 0 := le_max_left B 0
    have h2 : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max B 0) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  exact hB.trans hm1

end Theorem2LowerBound

end Papers.arxiv_1903_01909
