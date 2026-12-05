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

public import Papers.arxiv_1903_01909.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Block Encoding and Reference-Prefix ReLZ Characterization

This module provides the shared binary-block and reference-prefix ReLZ parsing machinery used in
both Example 1 (Section 4) and Theorem 2 (Section 5) of Kosolobov, Valenzuela, Navarro, and
Puglisi, "Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`):

- `binWord`, `refPrefix`: length-`b` binary words over `{0, 1} ⊂ Fin 3` and the reference prefix
  `A_b = a_0 2 a_1 2 ⋯ a_{2^b - 1} 2` of length `(b + 1) * 2^b`.
- `length_flatten_const_len` and `getElem_flatten_const_len`: length and indexing into flattened
  constant-length block lists.
- `rlzParse_refPrefix_eq_blocks` and `relzParse_refPrefix_append_eq`: exact characterization of
  RLZ and ReLZ on `A_b ++ blocks.flatten` when `blocks` consists of `2`-free length-`b` blocks
  starting with `0^b` and having no repeated consecutive pair.
-/

public section

namespace Papers.arxiv_1903_01909

section BinaryBlockTools

private theorem testBit_eq_false_of_lt {x p : ℕ} (h : x < 2 ^ p) : x.testBit p = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl

private theorem div_mul_add {a b c : ℕ} (hc : 0 < c) (hb : b < c) : (a * c + b) / c = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mod_mul_add {a b c : ℕ} (hb : b < c) : (a * c + b) % c = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Length-`b` MSB-first binary encoding of `x` over `Fin 3` (using only symbols `0` and `1`). -/
@[expose] def binWord (b x : ℕ) : List (Fin 3) :=
  List.ofFn fun j : Fin b => if x.testBit (b - 1 - j.val) then (1 : Fin 3) else 0

/-- `binWord b x` has length `b`. -/
@[simp]
theorem length_binWord (b x : ℕ) : (binWord b x).length = b := by
  simp [binWord]

/-- The `j`-th symbol of `binWord b x` is bit `b - 1 - j` of `x`. -/
theorem getElem_binWord {b x j : ℕ} (hj : j < b) :
    (binWord b x)[j]'(by simp [hj]) = if x.testBit (b - 1 - j) then (1 : Fin 3) else 0 := by
  simp [binWord]

/-- `binWord b x` never contains the separator symbol `2 : Fin 3`. -/
theorem two_not_mem_binWord (b x : ℕ) : (2 : Fin 3) ∉ binWord b x := by
  intro hmem
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hmem
  rw [length_binWord] at hj
  rw [getElem_binWord hj] at hget
  split_ifs at hget <;> exact absurd hget (by decide)

/-- `binWord b 0` is the all-zeros word `List.replicate b 0`. -/
theorem binWord_zero (b : ℕ) : binWord b 0 = List.replicate b (0 : Fin 3) := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [length_binWord] at hj
  rw [getElem_binWord hj, List.getElem_replicate, Nat.zero_testBit]
  rfl

/-- `binWord b` is injective on `{0, ..., 2^b - 1}`. -/
theorem binWord_inj {b x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (h : binWord b x = binWord b y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < b
  · have hget := congrArg (fun l => l[b - 1 - p]?) h
    rw [List.getElem?_eq_getElem (by rw [length_binWord]; omega),
      List.getElem?_eq_getElem (by rw [length_binWord]; omega),
      getElem_binWord (by omega), getElem_binWord (by omega)] at hget
    have hsub : b - 1 - (b - 1 - p) = p := by omega
    rw [hsub] at hget
    have hinj := Option.some.inj hget
    cases hx' : x.testBit p <;> cases hy' : y.testBit p <;> simp_all
  · have hpx : x < 2 ^ p := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpy : y < 2 ^ p := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [testBit_eq_false_of_lt hpx, testBit_eq_false_of_lt hpy]

/-- Every `2`-free string of length `b` over `Fin 3` equals `binWord b x` for some `x < 2^b`. -/
theorem exists_binWord_of_no_two {b : ℕ} {w : List (Fin 3)}
    (hlen : w.length = b) (hno2 : (2 : Fin 3) ∉ w) : ∃ x < 2 ^ b, binWord b x = w := by
  induction b generalizing w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw; exact ⟨0, by norm_num, rfl⟩
  | succ b ih =>
    cases w with
    | nil => simp at hlen
    | cons a ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ha_ne2 : a ≠ 2 := fun h => hno2 (by simp [h])
      have hws_no2 : (2 : Fin 3) ∉ ws := fun h => hno2 (List.mem_cons_of_mem a h)
      obtain ⟨y, hy, hyw⟩ := ih hlen hws_no2
      let x := (if a = 1 then 2 ^ b else 0) + y
      have hx_lt : x < 2 ^ (b + 1) := by
        dsimp only [x]; rw [pow_succ]; split_ifs <;> omega
      refine ⟨x, hx_lt, ?_⟩
      refine List.ext_getElem (by simp [hlen]) fun j hj _ => ?_
      rw [length_binWord] at hj
      rw [getElem_binWord hj]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
        have htb : x.testBit b = decide (a = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          dsimp only [x]
          split_ifs with ha1
          · have hdiv : (2 ^ b + y) / 2 ^ b = 1 := by
              have h1 : 2 ^ b + y = 1 * 2 ^ b + y := by ring
              rw [h1, div_mul_add (by positivity) hy]
            simp [hdiv, ha1]
          · have hdiv : y / 2 ^ b = 0 := Nat.div_eq_of_lt hy
            simp [hdiv, ha1]
        rw [htb]
        have ha_lt := a.isLt
        have ha_ne2' : a.val ≠ 2 := fun h => ha_ne2 (Fin.ext h)
        apply Fin.ext
        split_ifs with h1
        · exact (congrArg Fin.val (of_decide_eq_true h1)).symm
        · have ha_ne1 : a.val ≠ 1 := fun h => h1 (decide_eq_true (Fin.ext h))
          omega
      · have hj1 : j - 1 < b := by omega
        have hidx : b + 1 - 1 - j = b - 1 - (j - 1) := by omega
        have htb : x.testBit (b + 1 - 1 - j) = y.testBit (b - 1 - (j - 1)) := by
          rw [hidx, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          dsimp only [x]
          split_ifs with ha1
          · set s := b - 1 - (j - 1)
            have hs_lt : s < b := by omega
            have hpow : 2 ^ b = 2 * 2 ^ (b - s - 1) * 2 ^ s := by
              rw [mul_assoc, ← pow_add, ← pow_succ']
              congr 1; omega
            have hdiv : (2 ^ b + y) / 2 ^ s = 2 * 2 ^ (b - s - 1) + y / 2 ^ s := by
              rw [hpow, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]
            rw [hdiv, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
          · simp
        rw [htb]
        have hget_ws : (a :: ws)[j]'(by simp [hlen]; omega) = ws[j - 1]'(by omega) := by
          cases j with | zero => exact absurd rfl hj0 | succ j' => rfl
        rw [hget_ws]
        have hget_y := congrArg (fun l => l[j - 1]?) hyw
        rw [List.getElem?_eq_getElem (by rw [length_binWord]; exact hj1),
          List.getElem?_eq_getElem (by omega), getElem_binWord hj1] at hget_y
        exact Option.some.inj hget_y

/-- Exact length of `L.flatten` when every element of `L` has length `c`. -/
theorem length_flatten_const_len {α : Type*} (L : List (List α)) (c : ℕ)
    (hL : ∀ u ∈ L, u.length = c) : L.flatten.length = L.length * c := by
  rw [List.length_flatten]
  have hmap : L.map List.length = List.replicate L.length c :=
    List.ext_getElem (by simp) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_replicate]
      exact hL _ (List.getElem_mem _)
  rw [hmap, List.sum_replicate]; simp

/-- Indexing into the flatten of a list of constant-length lists. -/
theorem getElem_flatten_const_len {α : Type*} (L : List (List α)) (c : ℕ) (hc : 0 < c)
    (hL : ∀ u ∈ L, u.length = c) (idx : ℕ) (hidx : idx < L.flatten.length) :
    L.flatten[idx]'hidx =
      (L[idx / c]'(by
        have hfl := length_flatten_const_len L c hL
        rw [hfl] at hidx; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])))[idx % c]'(by
        have hdiv : idx / c < L.length := by
          have hfl := length_flatten_const_len L c hL
          rw [hfl] at hidx; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        rw [hL _ (List.getElem_mem hdiv)]; exact Nat.mod_lt idx hc) := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons u L ih =>
    have hu : u.length = c := hL u (by simp)
    have hL' : ∀ w ∈ L, w.length = c := fun w hw => hL w (List.mem_cons_of_mem u hw)
    simp only [List.flatten_cons]
    by_cases hlt : idx < c
    · rw [List.getElem_append_left (by omega)]
      have hdiv : idx / c = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % c = idx := Nat.mod_eq_of_lt hlt
      simp only [hdiv, List.getElem_cons_zero, hmod]
    · rw [List.getElem_append_right (by omega)]
      simp only [hu]
      have hsub_lt : idx - c < L.flatten.length := by
        simp only [List.flatten_cons, List.length_append, hu] at hidx; omega
      rw [ih hL' (idx - c) hsub_lt]
      have hdiv : idx / c = (idx - c) / c + 1 := Nat.div_eq_sub_div hc (by omega)
      have hmod : idx % c = (idx - c) % c := Nat.mod_eq_sub_mod (by omega)
      simp only [hdiv, List.getElem_cons_succ, hmod]

/-- The reference prefix `A_b = a_0 2 a_1 2 ⋯ a_{2^b - 1} 2` of length `(b + 1) * 2^b`
(`arXiv:1903.01909`, Example 1 & Theorem 2). -/
@[expose] def refPrefix (b : ℕ) : List (Fin 3) :=
  ((List.range (2 ^ b)).map fun x => binWord b x ++ [2]).flatten

/-- Exact length of `refPrefix b`: `(b + 1) * 2^b`. -/
@[simp]
theorem length_refPrefix (b : ℕ) : (refPrefix b).length = (b + 1) * 2 ^ b := by
  have h := length_flatten_const_len ((List.range (2 ^ b)).map fun x => binWord b x ++ [2]) (b + 1)
    (fun u hu => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hu; simp)
  simpa [refPrefix, mul_comm] using h

/-- Character-by-character formula for `refPrefix b`. -/
theorem getElem_refPrefix (b : ℕ) {idx : ℕ} (hidx : idx < (refPrefix b).length) :
    (refPrefix b)[idx]'hidx =
      if idx % (b + 1) = b then (2 : Fin 3)
      else if (idx / (b + 1)).testBit (b - 1 - idx % (b + 1)) then (1 : Fin 3) else 0 := by
  have hget := getElem_flatten_const_len ((List.range (2 ^ b)).map fun x => binWord b x ++ [2])
    (b + 1) (Nat.succ_pos b)
    (fun u hu => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hu; simp) idx hidx
  dsimp only [refPrefix] at hget ⊢
  rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  have hmod_lt : idx % (b + 1) < b + 1 := Nat.mod_lt idx (Nat.succ_pos b)
  by_cases hm : idx % (b + 1) = b
  · rw [ite_eq_left hm, List.getElem_append_right (by rw [length_binWord]; omega)]
    simp [hm]
  · rw [ite_eq_right hm, List.getElem_append_left (by rw [length_binWord]; omega),
      getElem_binWord (by omega)]

/-- Exact count of separator symbol `2` in `refPrefix b` is `2^b`. -/
theorem count_two_refPrefix (b : ℕ) : (refPrefix b).count (2 : Fin 3) = 2 ^ b := by
  have hflat : ∀ (L : List (List (Fin 3))), L.flatten.count (2 : Fin 3) =
      (L.map (List.count (2 : Fin 3))).sum := by
    intro L; induction L with | nil => rfl | cons u L ih => simp [List.count_append, ih]
  rw [refPrefix, hflat, List.map_map]
  have hmap : (List.range (2 ^ b)).map (List.count (2 : Fin 3) ∘ fun x => binWord b x ++ [2]) =
      List.replicate (2 ^ b) 1 := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, Function.comp_apply, List.getElem_range, List.getElem_replicate,
      List.count_append, List.count_eq_zero.2 (two_not_mem_binWord b i), Nat.zero_add]
    rfl
  rw [hmap, List.sum_replicate]; simp

/-- Every `binWord b x` (`x < 2^b`) is a contiguous infix of `refPrefix b`. -/
theorem binWord_isInfix_refPrefix {b x : ℕ} (hx : x < 2 ^ b) :
    binWord b x <:+: refPrefix b := by
  have hmem : binWord b x ++ [2] ∈ (List.range (2 ^ b)).map fun y => binWord b y ++ [2] :=
    List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  refine ⟨l₁.flatten, [2] ++ l₂.flatten, ?_⟩
  dsimp only [refPrefix]
  rw [hl, List.flatten_append, List.flatten_cons, List.append_assoc, List.append_assoc]

/-- Any `2`-free contiguous infix of `refPrefix b` has length at most `b`. -/
theorem no_two_length_le_of_isInfix_refPrefix {b : ℕ} {u : List (Fin 3)}
    (hin : u <:+: refPrefix b) (hno2 : (2 : Fin 3) ∉ u) : u.length ≤ b := by
  by_contra hgt
  push Not at hgt
  obtain ⟨s, t, hst⟩ := hin
  rw [List.append_assoc] at hst
  let j := b - s.length % (b + 1)
  have hj_lt : j < u.length := by have := Nat.mod_lt s.length (Nat.succ_pos b); omega
  have hidx_lt : s.length + j < (refPrefix b).length := by
    rw [← hst]; simp only [List.length_append]; omega
  have hmod : (s.length + j) % (b + 1) = b := by
    have h1 : s.length % (b + 1) < b + 1 := Nat.mod_lt s.length (Nat.succ_pos b)
    have h2 : s.length + j = (s.length / (b + 1)) * (b + 1) + b := by
      have hdm := Nat.div_add_mod s.length (b + 1)
      have hsub : s.length % (b + 1) + (b - s.length % (b + 1)) = b := by omega
      calc s.length + j
          = ((b + 1) * (s.length / (b + 1)) + s.length % (b + 1)) + (b - s.length % (b + 1)) := by
            rw [hdm]
        _ = (s.length / (b + 1)) * (b + 1) + (s.length % (b + 1) + (b - s.length % (b + 1))) := by
            rw [Nat.mul_comm (b + 1), Nat.add_assoc]
        _ = (s.length / (b + 1)) * (b + 1) + b := by rw [hsub]
    rw [h2, mod_mul_add (Nat.lt_succ_self b)]
  have hget_ref : (refPrefix b)[s.length + j]'hidx_lt = 2 := by
    rw [getElem_refPrefix b hidx_lt, ite_eq_left hmod]
  have hget_u : u[j]'hj_lt = (refPrefix b)[s.length + j]'hidx_lt := by
    have := congrArg (fun l => l[s.length + j]?) hst
    rw [List.getElem?_eq_getElem hidx_lt, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hj_lt,
      List.getElem?_eq_getElem hj_lt] at this
    exact Option.some.inj this
  exact hno2 (hget_ref ▸ hget_u ▸ List.getElem_mem hj_lt)

/-- `[2] ++ binWord b 0` never occurs as a contiguous infix of `refPrefix b` (`b ≥ 1`). -/
theorem not_two_cons_binWord_zero_isInfix_refPrefix {b : ℕ} (hb : 1 ≤ b) :
    ¬ ((2 : Fin 3) :: binWord b 0 <:+: refPrefix b) := by
  rintro ⟨s, t, hst⟩
  rw [List.append_assoc] at hst
  have hlen_ref : s.length + (b + 1) ≤ (refPrefix b).length := by
    have := congrArg List.length hst
    simp only [List.length_append, List.length_cons, length_binWord] at this; omega
  have h0_lt : s.length < (refPrefix b).length := by omega
  have h0_eq : (refPrefix b)[s.length]'h0_lt = 2 := by
    have := congrArg (fun l => l[s.length]?) hst
    rw [List.getElem?_eq_getElem h0_lt, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_append_left (by simp), List.getElem?_cons_zero] at this
    exact (Option.some.inj this).symm
  have hmod_b : s.length % (b + 1) = b := by
    by_contra hne
    rw [getElem_refPrefix b h0_lt, ite_eq_right hne] at h0_eq
    split_ifs at h0_eq <;> exact absurd h0_eq (by decide)
  set q := s.length / (b + 1)
  have hs_eq : s.length = q * (b + 1) + b := by
    have := Nat.div_add_mod s.length (b + 1); rw [hmod_b] at this; dsimp only [q]; linarith
  have hq1_lt : q + 1 < 2 ^ b := by
    rw [length_refPrefix] at hlen_ref
    have hmul : (q + 1) * (b + 1) < 2 ^ b * (b + 1) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hbw_eq : binWord b (q + 1) = binWord b 0 := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    rw [length_binWord] at hj
    have hidx_lt : s.length + 1 + j < (refPrefix b).length := by omega
    have hget_hst : (refPrefix b)[s.length + 1 + j]'hidx_lt = (binWord b 0)[j]'(by simp [hj]) := by
      have := congrArg (fun l => l[s.length + 1 + j]?) hst
      rw [List.getElem?_eq_getElem hidx_lt, List.getElem?_append_right (by omega),
        show s.length + 1 + j - s.length = j + 1 by omega,
        List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ,
        List.getElem?_eq_getElem (by simp [hj])] at this
      exact (Option.some.inj this).symm
    have hidx_eq : s.length + 1 + j = (q + 1) * (b + 1) + j := by nlinarith
    have hdiv : (s.length + 1 + j) / (b + 1) = q + 1 := by
      rw [hidx_eq, div_mul_add (Nat.succ_pos b) (by omega)]
    have hmod : (s.length + 1 + j) % (b + 1) = j := by
      rw [hidx_eq, mod_mul_add (by omega)]
    rw [getElem_refPrefix b hidx_lt, hmod, hdiv, ite_eq_right (show j ≠ b by omega)] at hget_hst
    rw [getElem_binWord hj, hget_hst]
  exact Nat.succ_ne_zero q (binWord_inj hq1_lt (by positivity) hbw_eq)

/-- Exact RLZ parse of a concatenation of `2`-free length-`b` blocks with reference
`refPrefix b`. -/
theorem rlzParse_refPrefix_eq_blocks {b : ℕ} (hb : 1 ≤ b) (blocks : List (List (Fin 3)))
    (hblocks : ∀ w ∈ blocks, w.length = b ∧ (2 : Fin 3) ∉ w) :
    rlzParse (refPrefix b) blocks.flatten = blocks := by
  have haux : ∀ (n : ℕ) (bs : List (List (Fin 3))), bs.flatten.length ≤ n →
      (∀ w ∈ bs, w.length = b ∧ (2 : Fin 3) ∉ w) →
      rlzParseAux (refPrefix b) n bs.flatten = bs := by
    intro n
    induction n with
    | zero =>
      intro bs hlen hbs
      cases bs with
      | nil => rfl
      | cons w ws =>
        have hw := (hbs w (by simp)).1
        simp only [List.flatten_cons, List.length_append, hw] at hlen; omega
    | succ n ih =>
      intro bs hlen hbs
      cases bs with
      | nil => rfl
      | cons w ws =>
        obtain ⟨hw_len, hw_no2⟩ := hbs w (by simp)
        have hws : ∀ u ∈ ws, u.length = b ∧ (2 : Fin 3) ∉ u :=
          fun u hu => hbs u (List.mem_cons_of_mem w hu)
        have hflat_no2 : (2 : Fin 3) ∉ w ++ ws.flatten := by
          intro hmem
          rcases List.mem_append.1 hmem with hw' | hws'
          · exact hw_no2 hw'
          · obtain ⟨u, hu, h2u⟩ := List.mem_flatten.1 hws'
            exact (hws u hu).2 h2u
        have hw_inf : w <:+: refPrefix b := by
          obtain ⟨x, hx, rfl⟩ := exists_binWord_of_no_two hw_len hw_no2
          exact binWord_isInfix_refPrefix hx
        have hml_ge : b ≤ rlzMatchLen (refPrefix b) (w ++ ws.flatten) := by
          have := le_rlzMatchLen hw_inf (List.prefix_append w ws.flatten)
          rwa [hw_len] at this
        have hml_le : rlzMatchLen (refPrefix b) (w ++ ws.flatten) ≤ b := by
          have hinf := take_rlzMatchLen_infix (refPrefix b) (w ++ ws.flatten)
          have hno2_take : (2 : Fin 3) ∉ (w ++ ws.flatten).take
              (rlzMatchLen (refPrefix b) (w ++ ws.flatten)) :=
            fun h => hflat_no2 (List.mem_of_mem_take h)
          have hle := no_two_length_le_of_isInfix_refPrefix hinf hno2_take
          rw [List.length_take, Nat.min_eq_left (rlzMatchLen_le_length _ _)] at hle
          exact hle
        have hstep : rlzStepLen (refPrefix b) (w ++ ws.flatten) = b := by
          rw [rlzStepLen_eq_of_pos (by omega)]; omega
        have hne : w ++ ws.flatten ≠ [] := fun h => by
          have := congrArg List.length h
          simp only [List.length_append, List.length_nil, hw_len] at this; omega
        rw [List.flatten_cons, rlzParseAux_eq_cons_of_ne_nil (refPrefix b) n hne, hstep]
        have htake : (w ++ ws.flatten).take b = w := by
          rw [List.take_append_of_le_length hw_len.ge, ← hw_len, List.take_length]
        have hdrop : (w ++ ws.flatten).drop b = ws.flatten := by
          rw [List.drop_append_of_le_length hw_len.ge, ← hw_len, List.drop_length,
            List.nil_append]
        rw [htake, hdrop]
        congr 1
        exact ih ws (by
          simp only [List.flatten_cons, List.length_append, hw_len] at hlen; omega) hws
  exact haux blocks.flatten.length blocks le_rfl hblocks

private theorem eq_map_singleton_of_flatten_eq_of_length_eq {β : Type*}
    {qs : List (List β)} {ws : List β}
    (hne : ∀ q ∈ qs, q ≠ []) (hflat : qs.flatten = ws) (hlen : qs.length = ws.length) :
    qs = ws.map (fun x => [x]) := by
  induction qs generalizing ws with
  | nil => subst hflat; rfl
  | cons q qs ih =>
    have hq_pos : 1 ≤ q.length := List.length_pos_of_ne_nil (hne q (by simp))
    have hqs_le : qs.length ≤ qs.flatten.length :=
      length_le_flatten_length (fun u hu => hne u (List.mem_cons_of_mem q hu))
    have hflat_len : q.length + qs.flatten.length = ws.length := by
      rw [← hflat, List.flatten_cons, List.length_append]
    have hq1 : q.length = 1 := by simp only [List.length_cons] at hlen; omega
    cases q with
    | nil => simp at hq1
    | cons a rest =>
      simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hq1
      subst hq1; subst hflat
      simp only [List.flatten_cons, List.singleton_append, List.map_cons]
      congr 1
      exact ih (fun u hu => hne u (List.mem_cons_of_mem _ hu)) rfl
        (by simp only [List.length_cons, List.flatten_cons, List.length_append] at hlen; omega)

private theorem getElem_append_succ_isInfix_flatten {α : Type*} (L : List (List α))
    {i : ℕ} (hi : i + 1 < L.length) : L[i]'(by omega) ++ L[i + 1]'hi <:+: L.flatten := by
  refine ⟨(L.take i).flatten, (L.drop (i + 2)).flatten, ?_⟩
  have hsplit : L = L.take i ++ [L[i]'(by omega), L[i + 1]'hi] ++ L.drop (i + 2) := by
    have h1 := (List.take_append_drop i L).symm
    have hdrop1 : L.drop i = L[i]'(by omega) :: L.drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hdrop2 : L.drop (i + 1) = L[i + 1]'hi :: L.drop (i + 2) := List.drop_eq_getElem_cons hi
    rw [hdrop1, hdrop2] at h1
    simp [List.append_assoc]
  conv_rhs => rw [hsplit]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

private theorem last_phrase_ends_with_two (b : ℕ) :
    ∃ p : List (Fin 3),
      (lzParse (refPrefix b))[(lzParse (refPrefix b)).length - 1]'(by
        have hpos_ref : 0 < (refPrefix b).length := by rw [length_refPrefix]; positivity
        have hpos : 0 < (lzParse (refPrefix b)).length := by
          by_contra h0
          have hnil :=
            List.eq_nil_of_length_eq_zero (show (lzParse (refPrefix b)).length = 0 by omega)
          have hfl := flatten_lzParse (refPrefix b)
          rw [hnil] at hfl; rw [← hfl] at hpos_ref; simp at hpos_ref
        omega) = p ++ [2] := by
  set L := lzParse (refPrefix b)
  have href_pos : 0 < (refPrefix b).length := by rw [length_refPrefix]; positivity
  have hL_pos : 0 < L.length := by
    by_contra h0
    have hnil := List.eq_nil_of_length_eq_zero (show L.length = 0 by omega)
    have hfl := flatten_lzParse (refPrefix b)
    change L.flatten = refPrefix b at hfl
    rw [hnil] at hfl; rw [← hfl] at href_pos; simp at href_pos
  have hlast_ne : L[L.length - 1]'(by omega) ≠ [] :=
    ne_nil_of_mem_lzParse (List.getElem_mem _)
  let p := (L[L.length - 1]'(by omega)).dropLast
  let a := (L[L.length - 1]'(by omega)).getLast hlast_ne
  have hpa : L[L.length - 1]'(by omega) = p ++ [a] := (List.dropLast_append_getLast hlast_ne).symm
  have hflat : (L.take (L.length - 1)).flatten ++ p ++ [a] = refPrefix b := by
    have hsplit : L = L.take (L.length - 1) ++ [L[L.length - 1]'(by omega)] := by
      have h1 := (List.take_append_drop (L.length - 1) L).symm
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)] at h1
      exact h1
    have hfl : L.flatten = refPrefix b := flatten_lzParse (refPrefix b)
    rw [← hfl]
    conv_rhs => rw [hsplit]
    simp [List.flatten_append, hpa, List.append_assoc]
  have ha2 : a = 2 := by
    have hlast_ref : (refPrefix b)[(refPrefix b).length - 1]'(by omega) = 2 := by
      rw [getElem_refPrefix b (by omega), ite_eq_left]
      rw [length_refPrefix]
      have hsub : (b + 1) * 2 ^ b - 1 = (2 ^ b - 1) * (b + 1) + b := by
        have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        have : 2 ^ b = (2 ^ b - 1) + 1 := by omega
        calc (b + 1) * 2 ^ b - 1 = (b + 1) * ((2 ^ b - 1) + 1) - 1 := by rw [← this]
          _ = (2 ^ b - 1) * (b + 1) + b := by ring_nf; omega
      rw [hsub, mod_mul_add (Nat.lt_succ_self b)]
    have hlen_eq : ((L.take (L.length - 1)).flatten ++ p).length = (refPrefix b).length - 1 := by
      have := congrArg List.length hflat
      rw [List.length_append, List.length_singleton] at this; omega
    have hlast_lhs : ((L.take (L.length - 1)).flatten ++ p ++ [a])[(refPrefix b).length - 1]'(by
        rw [hflat]; omega) = a := by
      rw [List.getElem_append_right (by omega)]
      simp [hlen_eq]
    rw [← hlast_lhs, ← hlast_ref]
    have hg := congrArg (fun l => l[(refPrefix b).length - 1]?) hflat
    rw [List.getElem?_eq_getElem (by rw [hflat]; omega),
      List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  exact ⟨p, ha2 ▸ hpa⟩

/-- **Exact ReLZ characterization on `refPrefix b ++ blocks.flatten`**:
if `blocks` consists of `2`-free length-`b` blocks starting with `binWord b 0` and having no
repeated consecutive pair, then `relzParse (refPrefix b).length (refPrefix b ++ blocks.flatten)`
equals `lzParse (refPrefix b) ++ blocks` literally (zero merges in the second phase). -/
theorem relzParse_refPrefix_append_eq {b : ℕ} (hb : 1 ≤ b) (blocks : List (List (Fin 3)))
    (hblocks : ∀ w ∈ blocks, w.length = b ∧ (2 : Fin 3) ∉ w)
    (hfirst : ∀ h : 0 < blocks.length, blocks[0]'h = binWord b 0)
    (hnodup : ∀ (i j : ℕ) (hij : i < j) (hj : j + 1 < blocks.length),
      blocks[i]'(by omega) = blocks[j]'(by omega) →
        blocks[i + 1]'(by omega) ≠ blocks[j + 1]'hj) :
    relzParse (refPrefix b).length (refPrefix b ++ blocks.flatten) =
      lzParse (refPrefix b) ++ blocks := by
  have hpref : rlzPrefParse (refPrefix b).length (refPrefix b ++ blocks.flatten) =
      lzParse (refPrefix b) ++ blocks := by
    rw [rlzPrefParse_append_left, rlzParse_refPrefix_eq_blocks hb blocks hblocks]
  set L := lzParse (refPrefix b)
  have hnodup_all : ∀ (i j : ℕ) (hij : i < j) (hj : j + 1 < (L ++ blocks).length),
      (L ++ blocks)[i]'(by omega) = (L ++ blocks)[j]'(by omega) →
        (L ++ blocks)[i + 1]'(by omega) ≠ (L ++ blocks)[j + 1]'hj := by
    intro i j hij hj heq hnext
    by_cases hjp : j + 1 < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at heq
      rw [List.getElem_append_left (by omega), List.getElem_append_left hjp] at hnext
      have hne : L[j + 1]'hjp ≠ [] := ne_nil_of_mem_lzParse (List.getElem_mem _)
      cases h : L[j + 1]'hjp with
      | nil => exact absurd h hne
      | cons a rest =>
        exact lzParse_ne_next_of_eq hij hjp heq (a := a) (b := a)
          (by rw [hnext, h]; rfl) (by rw [h]; rfl) rfl
    by_cases hip : L.length ≤ i
    · rw [List.getElem_append_right hip, List.getElem_append_right (by omega)] at heq
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hnext
      have hj' : j - L.length + 1 < blocks.length := by
        rw [List.length_append] at hj; omega
      have h1 : i + 1 - L.length = i - L.length + 1 := by omega
      have h2 : j + 1 - L.length = j - L.length + 1 := by omega
      simp only [h1, h2] at hnext
      exact hnodup (i - L.length) (j - L.length) (by omega) hj' heq hnext
    by_cases hjb : L.length ≤ j
    · by_cases hi1 : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right hjb] at heq
        rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)] at hnext
        have hinf : L[i]'(by omega) ++ L[i + 1]'hi1 <:+: refPrefix b := by
          rw [← flatten_lzParse (refPrefix b)]
          exact getElem_append_succ_isInfix_flatten L hi1
        have hw1 := hblocks (blocks[j - L.length]'(by rw [List.length_append] at hj; omega))
          (List.getElem_mem _)
        have hw2 := hblocks (blocks[j + 1 - L.length]'(by rw [List.length_append] at hj; omega))
          (List.getElem_mem _)
        rw [heq, hnext] at hinf
        have hno2 : (2 : Fin 3) ∉ blocks[j - L.length]'(by rw [List.length_append] at hj; omega) ++
            blocks[j + 1 - L.length]'(by rw [List.length_append] at hj; omega) :=
          fun h => (List.mem_append.1 h).elim hw1.2 hw2.2
        have hle := no_two_length_le_of_isInfix_refPrefix hinf hno2
        rw [List.length_append, hw1.1, hw2.1] at hle; omega
      · have hilast : i = L.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right hjb] at heq
        obtain ⟨p, hp⟩ := last_phrase_ends_with_two b
        have h2mem : (2 : Fin 3) ∈ L[i]'(by omega) := by
          have : L[i]'(by omega) = p ++ [2] := by simpa [hilast] using hp
          rw [this]; simp
        rw [heq] at h2mem
        exact (hblocks _ (List.getElem_mem _)).2 h2mem
    · have hjlast : j = L.length - 1 := by omega
      have hi1 : i + 1 < L.length := by omega
      have hblocks_pos : 0 < blocks.length := by rw [List.length_append] at hj; omega
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at heq
      rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)] at hnext
      have hj1_zero : j + 1 - L.length = 0 := by omega
      simp only [hj1_zero, hfirst hblocks_pos] at hnext
      obtain ⟨p, hp⟩ := last_phrase_ends_with_two b
      have hLi : L[i]'(by omega) = p ++ [2] := by rw [heq]; simpa [hjlast] using hp
      have hinf : L[i]'(by omega) ++ L[i + 1]'hi1 <:+: refPrefix b := by
        rw [← flatten_lzParse (refPrefix b)]
        exact getElem_append_succ_isInfix_flatten L hi1
      rw [hLi, hnext, List.append_assoc] at hinf
      obtain ⟨s, t, hst⟩ := hinf
      exact not_two_cons_binWord_zero_isInfix_refPrefix hb
        ⟨s ++ p, t, by simpa [List.append_assoc] using hst⟩
  have hlen_lz := length_lzParse_eq_of_no_dup_pair (L ++ blocks) hnodup_all
  have hmap := eq_map_singleton_of_flatten_eq_of_length_eq
    (fun q hq => ne_nil_of_mem_lzParse hq) (flatten_lzParse (L ++ blocks)) hlen_lz
  exact relzParse_eq_of_lzParse_eq_singletons hpref hmap

end BinaryBlockTools

end Papers.arxiv_1903_01909
