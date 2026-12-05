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

public import CslibFrontier.Algorithms.Lean.LempelZiv.LZ77
public import Mathlib.Data.Nat.Find

import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for LZ, RLZ, `RLZ_pref`, and `ReLZ` Parsing

This module formalizes the string-parsing definitions and foundational properties of
Kosolobov, Valenzuela, Navarro, and Puglisi, "Lempel--Ziv-like Parsing in Small Space"
(`arXiv:1903.01909`, Sections 2--3 & 5):

- Unbounded-window reproduction (`HasPrevOcc`), rightmost distance `bestDist` (reused from
  `Cslib.Algorithms.Lean.LempelZiv.LZ77`), and LZ-like parsings (`IsLzLike`).
- Greedy LZ77 parsing without trailing mismatch character (`lzParse`), its greedy optimality
  (`length_lzParse_le_of_isLzLike`, citing Lempel--Ziv 1976, Theorem 1), and maximality
  (`lzParse_ne_next_of_eq`).
- Relative Lempel--Ziv (`rlzParse`), prefix-reference RLZ (`rlzPrefParse`), and `ReLZ`
  (`relzParse`), including LZ-like validity, greedy slice determinism
  (`rlzParse_slice_eq_of_flatten_eq`), and boundary cases `ℓ = 0`, `ℓ = n`.
-/

public section

namespace Papers.arxiv_1903_01909

open Cslib.Algorithms.Lean.LempelZiv.LZ77

/-! ## Unbounded-window reproduction and rightmost distance -/

section Reproduction

variable {α : Type*}

/-- A phrase `u` has a previous occurrence starting strictly before it in the text after history
`h` (possibly self-overlapping, as in Lempel--Ziv 1976 and `arXiv:1903.01909`, Section 2). -/
def HasPrevOcc (h u : List α) : Prop :=
  u = [] ∨ ∃ d, 0 < d ∧ d ≤ h.length ∧ u <+: (h ++ u).drop (h.length - d)

/-- Characterization of `HasPrevOcc`. -/
theorem hasPrevOcc_iff {h u : List α} :
    HasPrevOcc h u ↔
      u = [] ∨ ∃ d, 0 < d ∧ d ≤ h.length ∧ u <+: (h ++ u).drop (h.length - d) :=
  Iff.rfl

instance instDecidableHasPrevOcc [DecidableEq α] (h u : List α) : Decidable (HasPrevOcc h u) :=
  decidable_of_iff (u = [] ∨ ∃ d ∈ List.range' 1 h.length, u <+: (h ++ u).drop (h.length - d))
    (by
      rw [hasPrevOcc_iff]
      refine or_congr Iff.rfl ⟨fun ⟨d, hd, hu⟩ => ?_, fun ⟨d, h0, hh, hu⟩ => ?_⟩
      · rw [List.mem_range'_1] at hd
        exact ⟨d, by omega, by omega, hu⟩
      · exact ⟨d, List.mem_range'_1.2 (by omega), hu⟩)

/-- The empty phrase trivially has a previous occurrence. -/
theorem hasPrevOcc_nil (h : List α) : HasPrevOcc h [] := Or.inl rfl

/-- `HasPrevOcc` is closed under prefixes. -/
theorem HasPrevOcc.of_prefix {h u v : List α} (hu : HasPrevOcc h u) (hvu : v <+: u) :
    HasPrevOcc h v := by
  rcases hu with rfl | ⟨d, hd0, hdh, hpre⟩
  · exact Or.inl (List.prefix_nil.1 hvu)
  · refine Or.inr ⟨d, hd0, hdh, ?_⟩
    rw [List.drop_append_of_le_length (Nat.sub_le _ _)] at hpre ⊢
    exact List.prefix_of_prefix_length_le (hvu.trans hpre)
      ((List.prefix_append_right_inj _).2 hvu) (by simp)

/-- Moving the first `k` symbols of a reproducible phrase into the history keeps the remainder
reproducible. -/
theorem HasPrevOcc.drop {h v : List α} (hv : HasPrevOcc h v) (k : ℕ) :
    HasPrevOcc (h ++ v.take k) (v.drop k) := by
  rcases hv with rfl | ⟨d, hd0, hdh, hpre⟩
  · exact Or.inl (by simp)
  · refine Or.inr ⟨d, hd0, by rw [List.length_append]; omega, ?_⟩
    have hlen : (h ++ v.take k).length - d = h.length - d + (v.take k).length := by
      rw [List.length_append, Nat.sub_add_comm hdh]
    have hdk : v.drop (v.take k).length = v.drop k := by
      rw [List.length_take, List.drop_eq_drop_iff, Nat.min_assoc, Nat.min_self]
    rw [List.append_assoc, List.take_append_drop, hlen, ← List.drop_drop, ← hdk]
    exact hpre.drop _

/-- Every substring (infix) of `h` has a previous occurrence in `h`. -/
theorem hasPrevOcc_of_infix {h u : List α} (hu : u <:+: h) : HasPrevOcc h u := by
  rcases u with _ | ⟨a, u⟩
  · exact hasPrevOcc_nil h
  · obtain ⟨s, t, rfl⟩ := hu
    refine Or.inr ⟨(a :: u ++ t).length, by simp, by simp [List.append_assoc], ?_⟩
    rw [List.append_assoc s, List.length_append, Nat.add_sub_cancel, List.append_assoc,
      List.drop_left, List.append_assoc]
    exact List.prefix_append _ _

/-- Prepending text on the left of `h` preserves `HasPrevOcc`. -/
theorem HasPrevOcc.append_left (h₀ : List α) {h u : List α} (hrep : HasPrevOcc h u) :
    HasPrevOcc (h₀ ++ h) u := by
  rcases hrep with rfl | ⟨d, hd0, hdh, hpre⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨d, hd0, by rw [List.length_append]; omega, ?_⟩
    have hsub : (h₀ ++ h).length - d = h₀.length + (h.length - d) := by
      rw [List.length_append, Nat.add_sub_assoc hdh]
    rw [hsub, List.append_assoc, ← List.drop_drop, List.drop_left]
    exact hpre

/-- A single-symbol phrase `[a]` has a previous occurrence in `h` iff `a ∈ h`. -/
theorem hasPrevOcc_singleton_iff {h : List α} {a : α} :
    HasPrevOcc h [a] ↔ a ∈ h := by
  constructor
  · rintro (h0 | ⟨d, hd0, hdh, hpre⟩)
    · cases h0
    · have hlt : h.length - d < h.length := by omega
      rw [List.drop_append_of_le_length hlt.le, List.drop_eq_getElem_cons hlt,
        List.cons_append, List.cons_prefix_cons] at hpre
      exact hpre.1 ▸ List.getElem_mem hlt
  · intro ha
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    exact hasPrevOcc_of_infix ⟨s, t, by simp⟩

/-- `bestDist` (from `Cslib.Algorithms.Lean.LempelZiv.LZ77`) returns a distance no larger than
any valid reproducing distance within `W`. -/
theorem bestDist_le_of_prefix [DecidableEq α] {W : ℕ} {h u : List α} {d : ℕ}
    (h0 : 0 < d) (hW : d ≤ W) (hh : d ≤ h.length)
    (hu : u <+: (h ++ u).drop (h.length - d)) :
    bestDist W h u ≤ d := by
  rcases eq_or_ne u [] with rfl | hne
  · simp [bestDist]
  rw [bestDist, ite_eq_right hne]
  cases hf : (List.range' 1 (min W h.length)).find?
      (fun e => decide (u <+: (h ++ u).drop (h.length - e))) with
  | none =>
    simp
  | some e =>
    dsimp only [Option.getD_some]
    by_contra hlt
    push Not at hlt
    have hidx : d - 1 < (List.range' 1 (min W h.length)).length := by
      rw [List.length_range']; omega
    have hget : (List.range' 1 (min W h.length))[d - 1]'hidx = d := by
      rw [List.getElem_range']; omega
    rw [List.find?_eq_some_iff_getElem] at hf
    obtain ⟨_, i, hi, hgi, hbefore⟩ := hf
    rw [List.getElem_range'] at hgi
    have hdi : d - 1 < i := by omega
    have hfalse := hbefore (d - 1) hdi
    rw [hget] at hfalse
    have htrue : decide (u <+: (h ++ u).drop (h.length - d)) = true := decide_eq_true hu
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- `bestDist h.length h u` is positive iff `u` is nonempty and `HasPrevOcc h u`. -/
theorem bestDist_pos_iff_hasPrevOcc [DecidableEq α] {h u : List α} :
    0 < bestDist h.length h u ↔ u ≠ [] ∧ HasPrevOcc h u := by
  constructor
  · intro hpos
    have hne : u ≠ [] := by
      rintro rfl
      simp [bestDist] at hpos
    rw [bestDist, ite_eq_right hne, Nat.min_self] at hpos
    cases hf : (List.range' 1 h.length).find?
        (fun e => decide (u <+: (h ++ u).drop (h.length - e))) with
    | none => rw [hf] at hpos; simp at hpos
    | some e =>
      rw [hf] at hpos
      dsimp only [Option.getD_some] at hpos
      have hmem := List.mem_range'_1.1 (List.mem_of_find?_eq_some hf)
      have hpre : u <+: (h ++ u).drop (h.length - e) :=
        of_decide_eq_true (List.find?_some hf :)
      exact ⟨hne, Or.inr ⟨e, hpos, by omega, hpre⟩⟩
  · rintro ⟨hne, hrep⟩
    rcases hrep with rfl | ⟨d, hd0, hdh, hpre⟩
    · exact absurd rfl hne
    · rcases bestDist_spec hd0 hdh hdh hpre with rfl | ⟨hpos, _, _⟩
      · exact absurd rfl hne
      · exact hpos

/-- `bestDist h.length h u` never exceeds `h.length`. -/
theorem bestDist_le_length [DecidableEq α] (h u : List α) :
    bestDist h.length h u ≤ h.length := by
  by_cases hpos : 0 < bestDist h.length h u
  · obtain ⟨hne, hrep⟩ := bestDist_pos_iff_hasPrevOcc.1 hpos
    rcases hrep with rfl | ⟨d, hd0, hdh, hpre⟩
    · exact absurd rfl hne
    · exact (bestDist_le_of_prefix hd0 hdh hdh hpre).trans hdh
  · omega

end Reproduction

/-! ## LZ-like parsings and greedy LZ parsing (without trailing mismatch character) -/

section LzParsing

variable {α : Type*}

/-- A sequence of phrases `ws` is an *LZ-like parsing* after history `h` if every phrase `u` is
nonempty and is either a single literal symbol (`u.length = 1`) or has a previous occurrence
starting strictly before `u` (`HasPrevOcc h u`). -/
def IsLzLike : List α → List (List α) → Prop
  | _, [] => True
  | h, u :: ws => u ≠ [] ∧ (u.length = 1 ∨ HasPrevOcc h u) ∧ IsLzLike (h ++ u) ws

@[simp]
theorem isLzLike_nil (h : List α) : IsLzLike h [] := trivial

theorem isLzLike_cons (h u : List α) (ws : List (List α)) :
    IsLzLike h (u :: ws) ↔
      u ≠ [] ∧ (u.length = 1 ∨ HasPrevOcc h u) ∧ IsLzLike (h ++ u) ws :=
  Iff.rfl

/-- Concatenation of two LZ-like parsings. -/
theorem isLzLike_append {h : List α} {ws₁ ws₂ : List (List α)} :
    IsLzLike h (ws₁ ++ ws₂) ↔ IsLzLike h ws₁ ∧ IsLzLike (h ++ ws₁.flatten) ws₂ := by
  induction ws₁ generalizing h with
  | nil => simp
  | cons u ws₁ ih =>
    simp only [List.cons_append, isLzLike_cons, List.flatten_cons, ← List.append_assoc, ih]
    tauto

/-- Every phrase in an LZ-like parsing is nonempty. -/
theorem ne_nil_of_isLzLike {h : List α} {ws : List (List α)}
    (hws : IsLzLike h ws) : ∀ u ∈ ws, u ≠ [] := by
  induction ws generalizing h with
  | nil => intro u hu; cases hu
  | cons u ws ih =>
    obtain ⟨hne, _, hrest⟩ := hws
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hne
    · exact ih hrest v hv

/-- Prepending text on the left of the history preserves `IsLzLike`. -/
theorem isLzLike_append_left (h₀ : List α) {h : List α} {ws : List (List α)}
    (hws : IsLzLike h ws) : IsLzLike (h₀ ++ h) ws := by
  induction ws generalizing h with
  | nil => trivial
  | cons u ws ih =>
    obtain ⟨hne, hstep, hrest⟩ := hws
    refine ⟨hne, hstep.imp id (HasPrevOcc.append_left h₀), ?_⟩
    rw [List.append_assoc]
    exact ih hrest

/-- The number of phrases in any parsing into nonempty phrases is at most the text length. -/
theorem length_le_flatten_length {ws : List (List α)} (hne : ∀ u ∈ ws, u ≠ []) :
    ws.length ≤ ws.flatten.length := by
  induction ws with
  | nil => simp
  | cons u ws ih =>
    have hu : 1 ≤ u.length := List.length_pos_iff.2 (hne u (by simp))
    have hrest := ih (fun v hv => hne v (List.mem_cons_of_mem u hv))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- Flattening a list of lists of lists commutes with `List.map List.flatten`. -/
theorem flatten_map_flatten_eq (qs : List (List (List α))) :
    (qs.map List.flatten).flatten = qs.flatten.flatten := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ih]

section DecidableEq

variable [DecidableEq α]

/-- Longest prefix length of `r` having a previous occurrence after history `h`. -/
@[expose] def lzCopyLen (h r : List α) : ℕ :=
  Nat.findGreatest (fun ℓ => HasPrevOcc h (r.take ℓ)) r.length

theorem lzCopyLen_le_length (h r : List α) : lzCopyLen h r ≤ r.length :=
  Nat.findGreatest_le _

theorem hasPrevOcc_take_lzCopyLen (h r : List α) : HasPrevOcc h (r.take (lzCopyLen h r)) :=
  Nat.findGreatest_spec (P := fun ℓ => HasPrevOcc h (r.take ℓ)) (Nat.zero_le _) (hasPrevOcc_nil h)

theorem le_lzCopyLen {h r u : List α} (hu : HasPrevOcc h u) (hur : u <+: r) :
    u.length ≤ lzCopyLen h r :=
  Nat.le_findGreatest hur.length_le (List.prefix_iff_eq_take.1 hur ▸ hu)

/-- Length of the next greedy LZ phrase for nonempty suffix `r` after history `h`:
the longest reproducible prefix length if positive, or `1` for a literal phrase. -/
@[expose] def lzStepLen (h r : List α) : ℕ :=
  max (lzCopyLen h r) 1

theorem lzStepLen_pos (h r : List α) : 0 < lzStepLen h r := by
  simp [lzStepLen]

theorem lzStepLen_le_length {h r : List α} (hr : r ≠ []) : lzStepLen h r ≤ r.length :=
  max_le (lzCopyLen_le_length h r) (List.length_pos_iff.2 hr)

/-- If the longest reproducible prefix has length at most `1`, the greedy LZ step has length `1`. -/
theorem lzStepLen_eq_one_of_le {h r : List α} (h1 : lzCopyLen h r ≤ 1) : lzStepLen h r = 1 := by
  unfold lzStepLen; omega

/-- Auxiliary fuel-bounded greedy LZ parser (without trailing mismatch character). -/
@[expose] def lzParseAux : ℕ → List α → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, h, a :: r =>
    let len := lzStepLen h (a :: r)
    (a :: r).take len :: lzParseAux n (h ++ (a :: r).take len) ((a :: r).drop len)

/-- One-step recurrence for `lzParseAux` on a nonempty remaining suffix. -/
theorem lzParseAux_cons_succ (n : ℕ) (h : List α) (a : α) (r : List α) :
    lzParseAux (n + 1) h (a :: r) =
      (a :: r).take (lzStepLen h (a :: r)) ::
        lzParseAux n (h ++ (a :: r).take (lzStepLen h (a :: r)))
          ((a :: r).drop (lzStepLen h (a :: r))) :=
  rfl

/-- The greedy LZ parsing of `T` (`arXiv:1903.01909`, Section 2): at each step, take the longest
prefix of the remaining text having a previous occurrence starting before the current position,
or a single literal symbol if that longest prefix is empty. -/
@[expose] def lzParse (T : List α) : List (List α) :=
  lzParseAux T.length [] T

private theorem lzParseAux_nil (n : ℕ) (h : List α) : lzParseAux n h [] = [] := by
  cases n <;> rfl

private theorem flatten_lzParseAux :
    ∀ (n : ℕ) (h r : List α), r.length ≤ n → (lzParseAux n h r).flatten = r
  | 0, _, r, hr => by
    simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hr), lzParseAux]
  | _ + 1, _, [], _ => rfl
  | n + 1, h, a :: r, hr => by
    have hpos : 0 < lzStepLen h (a :: r) := lzStepLen_pos h (a :: r)
    rw [lzParseAux, List.flatten_cons,
      flatten_lzParseAux n _ _ (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega),
      List.take_append_drop]

/-- The phrases of `lzParse T` concatenate to `T`. -/
@[simp]
theorem flatten_lzParse (T : List α) : (lzParse T).flatten = T :=
  flatten_lzParseAux T.length [] T le_rfl

@[simp]
theorem lzParse_nil : lzParse ([] : List α) = [] := rfl

private theorem isLzLike_lzParseAux :
    ∀ (n : ℕ) (h r : List α), IsLzLike h (lzParseAux n h r)
  | 0, _, _ => trivial
  | _ + 1, _, [] => trivial
  | n + 1, h, a :: r => by
    rw [lzParseAux, isLzLike_cons]
    have hpos : 0 < lzStepLen h (a :: r) := lzStepLen_pos h (a :: r)
    refine ⟨by simp [List.take_eq_nil_iff, hpos.ne'], ?_, isLzLike_lzParseAux n _ _⟩
    by_cases hc : lzCopyLen h (a :: r) = 0
    · left
      simp [lzStepLen, hc]
    · right
      have hmax : lzStepLen h (a :: r) = lzCopyLen h (a :: r) := by
        simp [lzStepLen]; omega
      rw [hmax]
      exact hasPrevOcc_take_lzCopyLen h (a :: r)

/-- The greedy LZ parse is an LZ-like parsing of `T`. -/
theorem isLzLike_lzParse (T : List α) : IsLzLike [] (lzParse T) :=
  isLzLike_lzParseAux T.length [] T

/-- Every phrase of `lzParse T` is nonempty. -/
theorem ne_nil_of_mem_lzParse {T u : List α} (hu : u ∈ lzParse T) : u ≠ [] :=
  ne_nil_of_isLzLike (isLzLike_lzParse T) u hu

/-- `lzParseAux` is independent of fuel once `r.length ≤ n`. -/
theorem lzParseAux_eq_of_le {n m : ℕ} {h r : List α} (hn : r.length ≤ n) (hm : r.length ≤ m) :
    lzParseAux n h r = lzParseAux m h r := by
  induction n generalizing m h r with
  | zero =>
    have hr : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    subst hr; rw [lzParseAux, lzParseAux_nil]
  | succ n ih =>
    cases m with
    | zero =>
      have hr : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hm)
      subst hr; rw [lzParseAux, lzParseAux_nil]
    | succ m =>
      cases r with
      | nil => rfl
      | cons a r =>
        have hpos : 0 < lzStepLen h (a :: r) := lzStepLen_pos h (a :: r)
        simp only [lzParseAux]
        congr 1
        exact ih (by simp only [List.length_drop, List.length_cons] at hn ⊢; omega)
          (by simp only [List.length_drop, List.length_cons] at hm ⊢; omega)

/-- `lzParse T` coincides with `lzParseAux n [] T` for any fuel `n ≥ T.length`. -/
theorem lzParse_eq_lzParseAux_of_le (T : List α) {n : ℕ} (hn : T.length ≤ n) :
    lzParse T = lzParseAux n [] T :=
  lzParseAux_eq_of_le le_rfl hn

/-- One step of the exchange argument for no-trailing-char LZ optimality. -/
private theorem lz_exchange_step {h h' r u s : List α}
    (heq : h ++ r = h' ++ (u ++ s)) (hh : h'.length ≤ h.length)
    (hu : u.length = 1 ∨ HasPrevOcc h' u) :
    h'.length + u.length ≤ h.length + lzStepLen h r := by
  have hlen := congrArg List.length heq
  simp only [List.length_append] at hlen
  obtain hle | hlt := le_or_gt (h'.length + u.length) h.length
  · omega
  generalize hk : h.length - h'.length = k
  have hku : k < u.length := by omega
  obtain ⟨rfl, rfl⟩ : h = h' ++ u.take k ∧ r = u.drop k ++ s := by
    rw [← List.take_append_drop k u, List.append_assoc (u.take k), ← List.append_assoc h'] at heq
    exact List.append_inj heq (by simp only [List.length_append, List.length_take]; omega)
  rcases hu with hu1 | hrep
  · have hk0 : k = 0 := by omega
    have hpos : 1 ≤ lzStepLen (h' ++ u.take k) (u.drop k ++ s) := lzStepLen_pos _ _
    omega
  · have hdrop : HasPrevOcc (h' ++ u.take k) (u.drop k) := hrep.drop k
    have hle_copy : (u.drop k).length ≤ lzCopyLen (h' ++ u.take k) (u.drop k ++ s) :=
      le_lzCopyLen hdrop (List.prefix_append _ _)
    have hle_step : (u.drop k).length ≤ lzStepLen (h' ++ u.take k) (u.drop k ++ s) :=
      hle_copy.trans (le_max_left _ _)
    simp only [List.length_append, List.length_take, List.length_drop] at hle_step ⊢
    omega

private theorem length_lzParseAux_le_of_isLzLike :
    ∀ (ws : List (List α)) (n : ℕ) (h h' r : List α),
      r.length ≤ n → h ++ r = h' ++ ws.flatten → h'.length ≤ h.length → IsLzLike h' ws →
      (lzParseAux n h r).length ≤ ws.length
  | [], n, h, h', r, _, heq, hh, _ => by
    have hlen := congrArg List.length heq
    simp only [List.flatten_nil, List.append_nil, List.length_append] at hlen
    have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr; rw [lzParseAux_nil]
  | u :: ws, n, h, h', r, hrn, heq, hh, ⟨_, hu, hws⟩ => by
    rcases r with _ | ⟨a, r⟩
    · rw [lzParseAux_nil]; exact Nat.zero_le _
    cases n with
    | zero => simp at hrn
    | succ n =>
      rw [lzParseAux, List.length_cons, List.length_cons]
      have hstep_le : h'.length + u.length ≤ h.length + lzStepLen h (a :: r) :=
        lz_exchange_step (by simpa [List.flatten_cons] using heq) hh hu
      have hlen_step : lzStepLen h (a :: r) ≤ (a :: r).length := lzStepLen_le_length (by simp)
      have hpos : 0 < lzStepLen h (a :: r) := lzStepLen_pos h (a :: r)
      refine Nat.succ_le_succ (length_lzParseAux_le_of_isLzLike ws n
        (h ++ (a :: r).take (lzStepLen h (a :: r))) (h' ++ u)
        ((a :: r).drop (lzStepLen h (a :: r)))
        (by simp only [List.length_drop, List.length_cons] at hrn ⊢; omega)
        (by rw [List.append_assoc, List.take_append_drop, heq, List.flatten_cons,
          List.append_assoc])
        (by simp only [List.length_append, List.length_take]; omega)
        hws)

/-- **Greedy optimality of LZ parsing** (Lempel--Ziv 1976, Theorem 1; `arXiv:1903.01909`,
Section 2 & Section 5): `lzParse T` has the smallest number of phrases among all LZ-like
parsings of `T`. -/
theorem length_lzParse_le_of_isLzLike {T : List α} {ws : List (List α)}
    (hflat : ws.flatten = T) (hws : IsLzLike [] ws) :
    (lzParse T).length ≤ ws.length :=
  length_lzParseAux_le_of_isLzLike ws T.length [] [] T le_rfl (by simpa using hflat.symm)
    le_rfl hws

/-- Every phrase of `lzParseAux` except possibly the last cannot be extended by the next symbol
and remain reproducible from the preceding history. -/
private theorem lzParseAux_not_hasPrevOcc_extend :
    ∀ (n : ℕ) (h r : List α), r.length ≤ n →
      ∀ (i : ℕ) (hi : i + 1 < (lzParseAux n h r).length) (a : α),
        ((lzParseAux n h r)[i + 1]'hi).head? = some a →
        ¬ HasPrevOcc (h ++ ((lzParseAux n h r).take i).flatten)
          ((lzParseAux n h r)[i]'(by omega) ++ [a])
  | 0, _, r, hr, _, hi, _, _ => by
    have := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hr)
    subst this; simp [lzParseAux] at hi
  | _ + 1, _, [], _, _, hi, _, _ => by simp [lzParseAux] at hi
  | n + 1, h, b :: r, hr, 0, hi, a, ha => by
    intro hrep
    have hpos : 0 < lzStepLen h (b :: r) := lzStepLen_pos h (b :: r)
    have hlen_step : lzStepLen h (b :: r) ≤ (b :: r).length := lzStepLen_le_length (by simp)
    have hflat_tail : (lzParseAux n (h ++ (b :: r).take (lzStepLen h (b :: r)))
        ((b :: r).drop (lzStepLen h (b :: r)))).flatten =
        (b :: r).drop (lzStepLen h (b :: r)) :=
      flatten_lzParseAux n _ _ (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega)
    set v := (lzParseAux (n + 1) h (b :: r))[1]'hi
    have hv_pref : v <+: (b :: r).drop (lzStepLen h (b :: r)) := by
      rw [← hflat_tail]
      cases htail : lzParseAux n (h ++ (b :: r).take (lzStepLen h (b :: r)))
          ((b :: r).drop (lzStepLen h (b :: r))) with
      | nil => simp [lzParseAux, htail] at hi
      | cons w ws' =>
        have hvw : v = w := by simp [v, lzParseAux, htail]
        rw [hvw, List.flatten_cons]
        exact List.prefix_append _ _
    have ha_pref : [a] <+: (b :: r).drop (lzStepLen h (b :: r)) := by
      cases hv : v with
      | nil => simp [hv] at ha
      | cons x xs =>
        rw [hv, List.head?_cons, Option.some.injEq] at ha
        subst ha
        exact (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩).trans (hv ▸ hv_pref)
    have hu_eq : (lzParseAux (n + 1) h (b :: r))[0]'(by omega) =
        (b :: r).take (lzStepLen h (b :: r)) := rfl
    have hua_pref : (b :: r).take (lzStepLen h (b :: r)) ++ [a] <+: b :: r := by
      conv_rhs => rw [← List.take_append_drop (lzStepLen h (b :: r)) (b :: r)]
      exact (List.prefix_append_right_inj _).2 ha_pref
    simp only [List.take_zero, List.flatten_nil, List.append_nil, hu_eq] at hrep
    have hle := le_lzCopyLen hrep hua_pref
    have hulen : ((b :: r).take (lzStepLen h (b :: r))).length = lzStepLen h (b :: r) := by
      rw [List.length_take]; exact Nat.min_eq_left hlen_step
    have hle_max : lzCopyLen h (b :: r) ≤ lzStepLen h (b :: r) := le_max_left _ _
    rw [List.length_append, List.length_singleton, hulen] at hle
    omega
  | n + 1, h, b :: r, hr, i + 1, hi, a, ha => by
    have hpos : 0 < lzStepLen h (b :: r) := lzStepLen_pos h (b :: r)
    have hih := lzParseAux_not_hasPrevOcc_extend n
      (h ++ (b :: r).take (lzStepLen h (b :: r)))
      ((b :: r).drop (lzStepLen h (b :: r)))
      (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega)
      i (by simpa [lzParseAux] using hi) a (by simpa [lzParseAux] using ha)
    simpa [lzParseAux, List.take_succ_cons, List.flatten_cons, List.append_assoc] using hih

/-- In `lzParse T`, no non-final phrase `P_i` followed by the first symbol of `P_{i+1}` has a
previous occurrence starting before `P_i`. -/
theorem lzParse_not_hasPrevOcc_append_next (T : List α) {i : ℕ}
    (hi : i + 1 < (lzParse T).length) {a : α}
    (ha : ((lzParse T)[i + 1]'hi).head? = some a) :
    ¬ HasPrevOcc ((lzParse T).take i).flatten ((lzParse T)[i]'(by omega) ++ [a]) := by
  simpa [lzParse] using lzParseAux_not_hasPrevOcc_extend T.length [] T le_rfl i hi a ha

/-- Helper: splitting `ws.take j` at `i < j`. -/
private theorem take_split_at {β : Type*} (ws : List β) {i j : ℕ} (hij : i < j)
    (hj : j ≤ ws.length) :
    ws.take j = ws.take i ++ ws[i]'(by omega) :: (ws.take j).drop (i + 1) := by
  have hi_lt : i < (ws.take j).length := by rw [List.length_take]; omega
  conv_lhs => rw [← List.take_append_drop i (ws.take j)]
  rw [List.take_take, Nat.min_eq_left hij.le,
    List.drop_eq_getElem_cons hi_lt, List.getElem_take]

/-- In `lzParse T`, no two non-final phrases can be both equal and followed by the same symbol. -/
theorem lzParse_ne_next_of_eq {T : List α} {i j : ℕ} (hij : i < j)
    (hj : j + 1 < (lzParse T).length)
    (heq : (lzParse T)[i]'(by omega) = (lzParse T)[j]'(by omega))
    {a b : α} (ha : ((lzParse T)[i + 1]'(by omega)).head? = some a)
    (hb : ((lzParse T)[j + 1]'hj).head? = some b) : a ≠ b := by
  intro hab
  subst hab
  apply lzParse_not_hasPrevOcc_append_next T hj hb
  set ws := lzParse T
  set pref := (ws.take j).flatten
  set pref_i := (ws.take i).flatten
  have htake := take_split_at ws hij (by omega)
  have hpi_lt : pref_i.length < pref.length := by
    have hne : ws[i]'(by omega) ≠ [] := ne_nil_of_mem_lzParse (List.getElem_mem _)
    have hpos : 0 < (ws[i]'(by omega)).length := List.length_pos_iff.2 hne
    simp only [pref, pref_i]
    rw [htake, List.flatten_append, List.flatten_cons, List.length_append, List.length_append]
    omega
  refine Or.inr ⟨pref.length - pref_i.length, by omega, by omega, ?_⟩
  have hsub : pref.length - (pref.length - pref_i.length) = pref_i.length := by omega
  rw [hsub]
  -- Show `(ws[j] ++ [a]) <+: (pref ++ (ws[j] ++ [a])).drop pref_i.length`
  have hdrop : (pref ++ (ws[j]'(by omega) ++ [a])).drop pref_i.length =
      ws[i]'(by omega) ++ (((ws.take j).drop (i + 1)).flatten ++ (ws[j]'(by omega) ++ [a])) := by
    simp only [pref, pref_i]
    conv_lhs => rw [htake]
    rw [List.flatten_append, List.flatten_cons, List.append_assoc, List.append_assoc,
      List.drop_left]
  rw [hdrop, heq]
  apply (List.prefix_append_right_inj _).2
  have hfirst : [a] <+: (((ws.take j).drop (i + 1)).flatten ++ ws[j]'(by omega)) := by
    by_cases hij1 : i + 1 < j
    · have hlt : i + 1 < (ws.take j).length := by rw [List.length_take]; omega
      rw [List.drop_eq_getElem_cons hlt, List.getElem_take, List.flatten_cons, List.append_assoc]
      have ha_ws : (ws[i + 1]'(by omega)).head? = some a := ha
      cases hw : ws[i + 1]'(by omega) with
      | nil => simp [hw] at ha_ws
      | cons x xs =>
        rw [hw, List.head?_cons, Option.some.injEq] at ha_ws
        subst ha_ws
        exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
    · have hjeq : j = i + 1 := by omega
      have hdrop_nil : (ws.take j).drop (i + 1) = [] :=
        List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
      rw [hdrop_nil, List.flatten_nil, List.nil_append]
      have ha' : (ws[j]'(by omega)).head? = some a := by
        have hget : ws[j]'(by omega) = ws[i + 1]'(by omega) := by congr 1
        rw [hget]; exact ha
      cases hw : ws[j]'(by omega) with
      | nil => simp [hw] at ha'
      | cons x xs =>
        rw [hw, List.head?_cons, Option.some.injEq] at ha'
        subst ha'
        exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
  rw [← List.append_assoc]
  exact hfirst.trans (List.prefix_append _ _)

/-- Injective relabeling of symbols commutes with `lzParse`. -/
theorem lzParse_map {β : Type*} [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (T : List α) : lzParse (T.map f) = (lzParse T).map (List.map f) := by
  have hrep : ∀ (h u : List α), HasPrevOcc (h.map f) (u.map f) ↔ HasPrevOcc h u := by
    intro h u
    constructor
    · rintro (h0 | ⟨d, hd0, hdh, hpre⟩)
      · exact Or.inl (List.map_eq_nil_iff.1 h0)
      · rw [List.length_map] at hdh hpre
        refine Or.inr ⟨d, hd0, hdh, ?_⟩
        rw [← List.map_append, ← List.map_drop] at hpre
        rw [List.prefix_iff_eq_take] at hpre ⊢
        rw [List.length_map, ← List.map_take] at hpre
        exact List.map_injective_iff.2 hf hpre
    · rintro (rfl | ⟨d, hd0, hdh, hpre⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨d, hd0, by simpa using hdh, ?_⟩
        rw [List.length_map, ← List.map_append, ← List.map_drop]
        exact hpre.map f
  have hcopy : ∀ (h r : List α), lzCopyLen (h.map f) (r.map f) = lzCopyLen h r := by
    intro h r
    apply le_antisymm
    · have h1 := hasPrevOcc_take_lzCopyLen (h.map f) (r.map f)
      rw [← List.map_take, hrep] at h1
      have hle := le_lzCopyLen h1 (List.take_prefix _ r)
      have hbd : lzCopyLen (h.map f) (r.map f) ≤ r.length := by
        simpa using lzCopyLen_le_length (h.map f) (r.map f)
      rwa [List.length_take, Nat.min_eq_left hbd] at hle
    · have h1 := (hrep h (r.take (lzCopyLen h r))).2 (hasPrevOcc_take_lzCopyLen h r)
      rw [List.map_take] at h1
      have hle := le_lzCopyLen h1 (List.take_prefix _ (r.map f))
      have hbd : lzCopyLen h r ≤ r.length := lzCopyLen_le_length h r
      rwa [List.length_take, List.length_map, Nat.min_eq_left hbd] at hle
  have haux : ∀ (n : ℕ) (h r : List α),
      lzParseAux n (h.map f) (r.map f) = (lzParseAux n h r).map (List.map f) := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro h r
      cases r with
      | nil => rfl
      | cons a r =>
        have hstep : lzStepLen (h.map f) (f a :: r.map f) = lzStepLen h (a :: r) := by
          simpa [lzStepLen, List.map_cons] using congrArg (max · 1) (hcopy h (a :: r))
        rw [List.map_cons, lzParseAux, lzParseAux, List.map_cons, hstep]
        congr 1
        · rw [← List.map_cons, List.map_take]
        · rw [← List.map_cons, ← List.map_take, ← List.map_append, ← List.map_drop]
          exact ih _ _
  simpa [lzParse] using haux T.length [] T

end DecidableEq

end LzParsing

/-! ## RLZ, `RLZ_pref`, and `ReLZ` parsing -/

section RelzParsing

variable {α : Type*} [DecidableEq α]

/-- Longest prefix length of `r` occurring as a substring (infix) of reference `R`. -/
@[expose] def rlzMatchLen (R r : List α) : ℕ :=
  Nat.findGreatest (fun k => r.take k <:+: R) r.length

theorem rlzMatchLen_le_length (R r : List α) : rlzMatchLen R r ≤ r.length :=
  Nat.findGreatest_le _

theorem take_rlzMatchLen_infix (R r : List α) : r.take (rlzMatchLen R r) <:+: R :=
  Nat.findGreatest_spec (P := fun k => r.take k <:+: R) (Nat.zero_le _) List.nil_infix

theorem le_rlzMatchLen {R r u : List α} (hu : u <:+: R) (hur : u <+: r) :
    u.length ≤ rlzMatchLen R r :=
  Nat.le_findGreatest hur.length_le (List.prefix_iff_eq_take.1 hur ▸ hu)

/-- Length of the next greedy RLZ phrase for nonempty suffix `r` with reference `R`. -/
@[expose] def rlzStepLen (R r : List α) : ℕ :=
  max (rlzMatchLen R r) 1

theorem rlzStepLen_pos (R r : List α) : 0 < rlzStepLen R r := by
  simp [rlzStepLen]

theorem rlzStepLen_le_length {R r : List α} (hr : r ≠ []) : rlzStepLen R r ≤ r.length :=
  max_le (rlzMatchLen_le_length R r) (List.length_pos_iff.2 hr)

/-- Whenever `rlzMatchLen R r > 0`, `rlzStepLen R r` equals `rlzMatchLen R r`. -/
theorem rlzStepLen_eq_of_pos {R r : List α} (hpos : 0 < rlzMatchLen R r) :
    rlzStepLen R r = rlzMatchLen R r := by
  unfold rlzStepLen; omega

/-- Auxiliary fuel-bounded RLZ parser. -/
@[expose] def rlzParseAux (R : List α) : ℕ → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: r =>
    let len := rlzStepLen R (a :: r)
    (a :: r).take len :: rlzParseAux R n ((a :: r).drop len)

/-- One-step recurrence for `rlzParseAux` on any nonempty suffix `r`. -/
theorem rlzParseAux_eq_cons_of_ne_nil (R : List α) (n : ℕ) {r : List α} (hr : r ≠ []) :
    rlzParseAux R (n + 1) r =
      r.take (rlzStepLen R r) :: rlzParseAux R n (r.drop (rlzStepLen R r)) := by
  cases r with
  | nil => exact absurd rfl hr
  | cons a rest => rfl

/-- The Relative Lempel--Ziv (RLZ) parsing of `T` with respect to reference `R`
(`arXiv:1903.01909`, Section 2). -/
@[expose] def rlzParse (R T : List α) : List (List α) :=
  rlzParseAux R T.length T

private theorem rlzParseAux_nil (R : List α) (n : ℕ) : rlzParseAux R n [] = [] := by
  cases n <;> rfl

theorem rlzParseAux_eq_of_le (R : List α) {n m : ℕ} {r : List α}
    (hn : r.length ≤ n) (hm : r.length ≤ m) :
    rlzParseAux R n r = rlzParseAux R m r := by
  induction n generalizing m r with
  | zero =>
    have hr : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    subst hr; rw [rlzParseAux, rlzParseAux_nil]
  | succ n ih =>
    cases m with
    | zero =>
      have hr : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hm)
      subst hr; rw [rlzParseAux, rlzParseAux_nil]
    | succ m =>
      cases r with
      | nil => rfl
      | cons a r =>
        have hpos : 0 < rlzStepLen R (a :: r) := rlzStepLen_pos R (a :: r)
        simp only [rlzParseAux]
        congr 1
        exact ih (by simp only [List.length_drop, List.length_cons] at hn ⊢; omega)
          (by simp only [List.length_drop, List.length_cons] at hm ⊢; omega)

private theorem flatten_rlzParseAux (R : List α) :
    ∀ (n : ℕ) (r : List α), r.length ≤ n → (rlzParseAux R n r).flatten = r
  | 0, r, hr => by
    simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hr), rlzParseAux]
  | _ + 1, [], _ => rfl
  | n + 1, a :: r, hr => by
    have hpos : 0 < rlzStepLen R (a :: r) := rlzStepLen_pos R (a :: r)
    rw [rlzParseAux, List.flatten_cons,
      flatten_rlzParseAux R n _ (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega),
      List.take_append_drop]

/-- The phrases of `rlzParse R T` concatenate to `T`. -/
@[simp]
theorem flatten_rlzParse (R T : List α) : (rlzParse R T).flatten = T :=
  flatten_rlzParseAux R T.length T le_rfl

@[simp]
theorem rlzParse_nil (R : List α) : rlzParse R [] = [] := rfl

private theorem mem_rlzParseAux_spec (R : List α) :
    ∀ (n : ℕ) (r : List α), ∀ u ∈ rlzParseAux R n r, u ≠ [] ∧ (u.length = 1 ∨ u <:+: R)
  | 0, _, _, hu => nomatch hu
  | _ + 1, [], _, hu => nomatch hu
  | n + 1, a :: r, u, hu => by
    rw [rlzParseAux, List.mem_cons] at hu
    rcases hu with rfl | hu
    · have hpos : 0 < rlzStepLen R (a :: r) := rlzStepLen_pos R (a :: r)
      refine ⟨by simp [List.take_eq_nil_iff, hpos.ne'], ?_⟩
      by_cases hm : rlzMatchLen R (a :: r) = 0
      · left; simp [rlzStepLen, hm]
      · right
        have hmax : rlzStepLen R (a :: r) = rlzMatchLen R (a :: r) := by
          simp [rlzStepLen]; omega
        rw [hmax]
        exact take_rlzMatchLen_infix R (a :: r)
    · exact mem_rlzParseAux_spec R n _ u hu

/-- Every phrase of `rlzParse R T` is nonempty and is either length `1` or an infix of `R`. -/
theorem mem_rlzParse_spec {R T u : List α} (hu : u ∈ rlzParse R T) :
    u ≠ [] ∧ (u.length = 1 ∨ u <:+: R) :=
  mem_rlzParseAux_spec R T.length T u hu

/-- Every phrase of `rlzParse R T` is nonempty. -/
theorem ne_nil_of_mem_rlzParse {R T u : List α} (hu : u ∈ rlzParse R T) : u ≠ [] :=
  (mem_rlzParse_spec hu).1

/-- RLZ parsing with an empty reference splits `T` into single-symbol phrases. -/
theorem rlzParse_empty_ref (T : List α) : rlzParse [] T = T.map (fun a => [a]) := by
  have haux : ∀ (n : ℕ) (r : List α), r.length ≤ n →
      rlzParseAux ([] : List α) n r = r.map (fun a => [a]) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hr)
      subst this; rfl
    | succ n ih =>
      intro r hr
      cases r with
      | nil => rfl
      | cons a r =>
        have hm0 : rlzMatchLen ([] : List α) (a :: r) = 0 := by
          apply Nat.eq_zero_of_le_zero
          by_contra hpos
          have hinf := take_rlzMatchLen_infix ([] : List α) (a :: r)
          have hlen := hinf.length_le
          simp only [List.length_take, List.length_nil, List.length_cons] at hlen
          omega
        simp only [rlzParseAux, rlzStepLen, hm0, max_eq_right (Nat.zero_le 1),
          List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.map_cons]
        congr 1
        exact ih r (by simpa using hr)
  exact haux T.length T le_rfl

/-- If `R` is a prefix of `h`, then `rlzParse R T` is an LZ-like parsing after `h`. -/
theorem isLzLike_rlzParse_of_prefix {R h T : List α} (hRh : R <+: h) :
    IsLzLike h (rlzParse R T) := by
  have hgen : ∀ (ws : List (List α)) (h : List α), R <+: h →
      (∀ u ∈ ws, u ≠ [] ∧ (u.length = 1 ∨ u <:+: R)) → IsLzLike h ws := by
    intro ws
    induction ws with
    | nil => intro _ _ _; trivial
    | cons u ws ih =>
      intro h hRh hspec
      obtain ⟨hne, hu⟩ := hspec u (by simp)
      refine ⟨hne, hu.imp id (fun hinf => hasPrevOcc_of_infix (hinf.trans hRh.isInfix)),
        ih (h ++ u) (hRh.trans (List.prefix_append h u))
          (fun v hv => hspec v (List.mem_cons_of_mem u hv))⟩
  exact hgen (rlzParse R T) h hRh (fun _ hu => mem_rlzParse_spec hu)

/-- Greedy determinism of `rlzParse`: two prefixes of `rlzParseAux` with identical flattened
text must be identical phrase lists. -/
theorem rlzParseAux_eq_of_flatten_prefix_eq (R : List α) :
    ∀ (n₁ n₂ : ℕ) (r₁ r₂ : List α) (ws₁ ws₂ : List (List α)),
      r₁.length ≤ n₁ → r₂.length ≤ n₂ →
      ws₁ <+: rlzParseAux R n₁ r₁ → ws₂ <+: rlzParseAux R n₂ r₂ →
      ws₁.flatten = ws₂.flatten → ws₁ = ws₂ := by
  intro n₁ n₂ r₁ r₂ ws₁ ws₂
  induction ws₁ generalizing n₁ n₂ r₁ r₂ ws₂ with
  | nil =>
    intro _ _ _ hpre₂ hflat
    cases ws₂ with
    | nil => rfl
    | cons w₂ ws₂' =>
      have hw₂_mem : w₂ ∈ rlzParseAux R n₂ r₂ := hpre₂.subset (by simp)
      have hw₂_ne : w₂ ≠ [] := (mem_rlzParseAux_spec R n₂ r₂ w₂ hw₂_mem).1
      simp only [List.flatten_nil, List.flatten_cons, List.nil_eq, List.append_eq_nil_iff] at hflat
      exact absurd hflat.1 hw₂_ne
  | cons w₁ ws₁' ih =>
    intro hn₁ hn₂ hpre₁ hpre₂ hflat
    cases ws₂ with
    | nil =>
      have hw₁_mem : w₁ ∈ rlzParseAux R n₁ r₁ := hpre₁.subset (by simp)
      have hw₁_ne : w₁ ≠ [] := (mem_rlzParseAux_spec R n₁ r₁ w₁ hw₁_mem).1
      simp only [List.flatten_cons, List.flatten_nil, List.append_eq_nil_iff] at hflat
      exact absurd hflat.1 hw₁_ne
    | cons w₂ ws₂' =>
      cases n₁ with
      | zero => simp [rlzParseAux] at hpre₁
      | succ n₁ =>
        cases n₂ with
        | zero => simp [rlzParseAux] at hpre₂
        | succ n₂ =>
          cases r₁ with
          | nil => simp [rlzParseAux] at hpre₁
          | cons a₁ r₁' =>
            cases r₂ with
            | nil => simp [rlzParseAux] at hpre₂
            | cons a₂ r₂' =>
              rw [rlzParseAux, List.cons_prefix_cons] at hpre₁
              rw [rlzParseAux, List.cons_prefix_cons] at hpre₂
              obtain ⟨hw₁_eq, hpre₁'⟩ := hpre₁
              obtain ⟨hw₂_eq, hpre₂'⟩ := hpre₂
              have hw₁_pre_u : w₁ <+: (w₁ :: ws₁').flatten := by
                rw [List.flatten_cons]; exact List.prefix_append _ _
              have hw₂_pre_u : w₂ <+: (w₁ :: ws₁').flatten := by
                rw [hflat, List.flatten_cons]; exact List.prefix_append _ _
              have hu_pre_r₁ : (w₁ :: ws₁').flatten <+: a₁ :: r₁' := by
                rw [← flatten_rlzParseAux R (n₁ + 1) (a₁ :: r₁') hn₁]
                exact (List.cons_prefix_cons.2 ⟨hw₁_eq, hpre₁'⟩).flatten
              have hu_pre_r₂ : (w₂ :: ws₂').flatten <+: a₂ :: r₂' := by
                rw [← flatten_rlzParseAux R (n₂ + 1) (a₂ :: r₂') hn₂]
                exact (List.cons_prefix_cons.2 ⟨hw₂_eq, hpre₂'⟩).flatten
              have hw₂_pre_r₁ : w₂ <+: a₁ :: r₁' := hw₂_pre_u.trans hu_pre_r₁
              have hw₁_pre_r₂ : w₁ <+: a₂ :: r₂' := (hflat ▸ hw₁_pre_u).trans hu_pre_r₂
              have hlen_w₁ : w₁.length = rlzStepLen R (a₁ :: r₁') := by
                rw [hw₁_eq, List.length_take]
                exact Nat.min_eq_left (rlzStepLen_le_length (by simp))
              have hlen_w₂ : w₂.length = rlzStepLen R (a₂ :: r₂') := by
                rw [hw₂_eq, List.length_take]
                exact Nat.min_eq_left (rlzStepLen_le_length (by simp))
              have hle₁₂ : w₂.length ≤ w₁.length := by
                have hspec := mem_rlzParseAux_spec R (n₂ + 1) (a₂ :: r₂') w₂
                  (by rw [rlzParseAux]; exact hw₂_eq ▸ List.mem_cons_self)
                rcases hspec.2 with h1 | hinf
                · rw [h1, hlen_w₁]; exact rlzStepLen_pos R _
                · rw [hlen_w₁]
                  exact (le_rlzMatchLen hinf hw₂_pre_r₁).trans (le_max_left _ _)
              have hle₂₁ : w₁.length ≤ w₂.length := by
                have hspec := mem_rlzParseAux_spec R (n₁ + 1) (a₁ :: r₁') w₁
                  (by rw [rlzParseAux]; exact hw₁_eq ▸ List.mem_cons_self)
                rcases hspec.2 with h1 | hinf
                · rw [h1, hlen_w₂]; exact rlzStepLen_pos R _
                · rw [hlen_w₂]
                  exact (le_rlzMatchLen hinf hw₁_pre_r₂).trans (le_max_left _ _)
              have hw_eq : w₁ = w₂ := by
                have hlen_eq : w₁.length = w₂.length := le_antisymm hle₂₁ hle₁₂
                rw [List.flatten_cons, List.flatten_cons] at hflat
                exact (List.append_inj hflat hlen_eq).1
              have hflat' : ws₁'.flatten = ws₂'.flatten := by
                rw [List.flatten_cons, List.flatten_cons, hw_eq] at hflat
                exact List.append_cancel_left hflat
              have hpos₁ : 0 < rlzStepLen R (a₁ :: r₁') := rlzStepLen_pos R _
              have hpos₂ : 0 < rlzStepLen R (a₂ :: r₂') := rlzStepLen_pos R _
              rw [hw_eq]
              congr 1
              exact ih n₁ n₂ ((a₁ :: r₁').drop (rlzStepLen R (a₁ :: r₁')))
                ((a₂ :: r₂').drop (rlzStepLen R (a₂ :: r₂'))) ws₂'
                (by simp only [List.length_drop, List.length_cons] at hn₁ ⊢; omega)
                (by simp only [List.length_drop, List.length_cons] at hn₂ ⊢; omega)
                hpre₁' hpre₂' hflat'

/-- Taking a suffix of `rlzParseAux` from phrase index `k` equals `rlzParseAux` of the flattened
suffix. -/
theorem rlzParseAux_drop (R : List α) :
    ∀ (n : ℕ) (r : List α) (k : ℕ), r.length ≤ n →
      (rlzParseAux R n r).drop k =
        rlzParseAux R n (r.drop ((rlzParseAux R n r).take k).flatten.length)
  | 0, r, _, hr => by
    have := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hr)
    subst this; simp [rlzParseAux]
  | _ + 1, [], _, _ => by simp [rlzParseAux, rlzParseAux_nil]
  | _ + 1, _ :: _, 0, _ => by simp
  | n + 1, a :: r, k + 1, hr => by
    have hpos : 0 < rlzStepLen R (a :: r) := rlzStepLen_pos R _
    have hlen : rlzStepLen R (a :: r) ≤ (a :: r).length := rlzStepLen_le_length (by simp)
    simp only [rlzParseAux, List.drop_succ_cons, List.take_succ_cons, List.flatten_cons,
      List.length_append, List.length_take, Nat.min_eq_left hlen]
    rw [rlzParseAux_drop R n _ k (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega),
      List.drop_drop, Nat.add_comm]
    exact rlzParseAux_eq_of_le R
      (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega)
      (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega)

/-- Any two boundary-aligned contiguous segments of `rlzParse R T` having the same flattened
string must be identical phrase lists (used in `arXiv:1903.01909`, Lemma 4). -/
theorem rlzParse_slice_eq_of_flatten_eq (R T : List α) {k₁ k₂ m₁ m₂ : ℕ}
    (hflat : (((rlzParse R T).drop k₁).take m₁).flatten =
      (((rlzParse R T).drop k₂).take m₂).flatten) :
    ((rlzParse R T).drop k₁).take m₁ = ((rlzParse R T).drop k₂).take m₂ := by
  have hd₁ := rlzParseAux_drop R T.length T k₁ le_rfl
  have hd₂ := rlzParseAux_drop R T.length T k₂ le_rfl
  refine rlzParseAux_eq_of_flatten_prefix_eq R T.length T.length
    (T.drop ((rlzParseAux R T.length T).take k₁).flatten.length)
    (T.drop ((rlzParseAux R T.length T).take k₂).flatten.length)
    (((rlzParse R T).drop k₁).take m₁) (((rlzParse R T).drop k₂).take m₂)
    (by rw [List.length_drop]; exact Nat.sub_le _ _)
    (by rw [List.length_drop]; exact Nat.sub_le _ _) ?_ ?_ hflat
  · rw [← hd₁]; exact List.take_prefix _ _
  · rw [← hd₂]; exact List.take_prefix _ _

/-- The `RLZ_pref` parsing of `T` with prefix parameter `ℓ` (`arXiv:1903.01909`, Section 3):
`LZ(T[1..ℓ]) · RLZ(T[ℓ+1..n], T[1..ℓ])`. -/
@[expose] def rlzPrefParse (ℓ : ℕ) (T : List α) : List (List α) :=
  lzParse (T.take ℓ) ++ rlzParse (T.take ℓ) (T.drop ℓ)

/-- The phrases of `rlzPrefParse ℓ T` concatenate to `T`. -/
@[simp]
theorem flatten_rlzPrefParse (ℓ : ℕ) (T : List α) : (rlzPrefParse ℓ T).flatten = T := by
  simp [rlzPrefParse]

/-- `rlzPrefParse ℓ T` is an LZ-like parsing of `T`. -/
theorem isLzLike_rlzPrefParse (ℓ : ℕ) (T : List α) : IsLzLike [] (rlzPrefParse ℓ T) := by
  rw [rlzPrefParse, isLzLike_append]
  refine ⟨isLzLike_lzParse (T.take ℓ), ?_⟩
  rw [List.nil_append, flatten_lzParse]
  exact isLzLike_rlzParse_of_prefix List.prefix_rfl

/-- Every phrase of `rlzPrefParse ℓ T` is nonempty. -/
theorem ne_nil_of_mem_rlzPrefParse {ℓ : ℕ} {T u : List α} (hu : u ∈ rlzPrefParse ℓ T) :
    u ≠ [] :=
  ne_nil_of_isLzLike (isLzLike_rlzPrefParse ℓ T) u hu

/-- `rlzPrefParse A.length (A ++ B)` splits cleanly into `lzParse A ++ rlzParse A B`. -/
theorem rlzPrefParse_append_left (A B : List α) :
    rlzPrefParse A.length (A ++ B) = lzParse A ++ rlzParse A B := by
  rw [rlzPrefParse, List.take_left, List.drop_left]

/-- The `ReLZ` parsing of `T` with prefix parameter `ℓ` (`arXiv:1903.01909`, Section 3):
compute `T' = rlzPrefParse ℓ T`, apply `lzParse` to the sequence of metasymbols `T'`, and
remap each metasymbol phrase back to its concatenated substring of `T`. -/
@[expose] def relzParse (ℓ : ℕ) (T : List α) : List (List α) :=
  (lzParse (rlzPrefParse ℓ T)).map List.flatten

/-- The number of phrases of `relzParse ℓ T` equals the number of metasymbol phrases in
`lzParse (rlzPrefParse ℓ T)`. -/
theorem length_relzParse (ℓ : ℕ) (T : List α) :
    (relzParse ℓ T).length = (lzParse (rlzPrefParse ℓ T)).length := by
  simp [relzParse]

/-- The `j`-th phrase of `relzParse ℓ T` is the flattening of the `j`-th metasymbol phrase of
`lzParse (rlzPrefParse ℓ T)`. -/
theorem getElem_relzParse (ℓ : ℕ) (T : List α) {j : ℕ} (hj : j < (relzParse ℓ T).length) :
    (relzParse ℓ T)[j]'hj =
      ((lzParse (rlzPrefParse ℓ T))[j]'(by rwa [← length_relzParse])).flatten := by
  simp [relzParse]

/-- If the second-phase LZ parse of `rlzPrefParse ℓ T = ws` makes no merges (every metasymbol
phrase is a singleton), then `relzParse ℓ T = ws`. -/
theorem relzParse_eq_of_lzParse_eq_singletons {ℓ : ℕ} {T : List α} {ws : List (List α)}
    (hpref : rlzPrefParse ℓ T = ws) (hqs : lzParse ws = ws.map (fun u => [u])) :
    relzParse ℓ T = ws := by
  rw [relzParse, hpref, hqs, List.map_map]
  have hfun : (List.flatten ∘ fun x : List α => [x]) = id := by funext x; simp
  rw [hfun, List.map_id]

/-- The phrases of `relzParse ℓ T` concatenate to `T`. -/
@[simp]
theorem flatten_relzParse (ℓ : ℕ) (T : List α) : (relzParse ℓ T).flatten = T := by
  rw [relzParse, flatten_map_flatten_eq, flatten_lzParse, flatten_rlzPrefParse]

omit [DecidableEq α] in
/-- Flattening preserves `HasPrevOcc` when every metasymbol in `H` is nonempty. -/
theorem hasPrevOcc_flatten {H q : List (List α)}
    (hH : ∀ w ∈ H, w ≠ []) (hrep : HasPrevOcc H q) :
    HasPrevOcc H.flatten q.flatten := by
  rcases hrep with rfl | ⟨d, hd0, hdh, hpre⟩
  · exact Or.inl rfl
  · set H_take := H.take (H.length - d)
    set H_drop := H.drop (H.length - d)
    have hsplit : H = H_take ++ H_drop := (List.take_append_drop _ _).symm
    have hdrop_ne : H_drop ≠ [] := by
      simp [H_drop, List.drop_eq_nil_iff]; omega
    have hdrop_pos : 0 < H_drop.flatten.length := by
      cases hd_eq : H_drop with
      | nil => exact absurd hd_eq hdrop_ne
      | cons w ws =>
        have hw_mem : w ∈ H := by
          rw [hsplit]; exact List.mem_append_right _ (by rw [hd_eq]; simp)
        have hw_pos : 0 < w.length := List.length_pos_iff.2 (hH w hw_mem)
        simp only [List.flatten_cons, List.length_append]; omega
    have hH_len : H.flatten.length = H_take.flatten.length + H_drop.flatten.length := by
      conv_lhs => rw [hsplit, List.flatten_append, List.length_append]
    refine Or.inr ⟨H_drop.flatten.length, hdrop_pos, by omega, ?_⟩
    have hsub : H.flatten.length - H_drop.flatten.length = H_take.flatten.length := by omega
    rw [hsub]
    have hdrop_flat : (H.flatten ++ q.flatten).drop H_take.flatten.length =
        ((H ++ q).drop (H.length - d)).flatten := by
      conv_lhs => rw [hsplit, List.flatten_append, List.append_assoc, List.drop_left]
      rw [List.drop_append_of_le_length (Nat.sub_le _ _), List.flatten_append]
    rw [hdrop_flat]
    exact hpre.flatten

/-- `relzParse ℓ T` is an LZ-like parsing of `T`. -/
theorem isLzLike_relzParse (ℓ : ℕ) (T : List α) : IsLzLike [] (relzParse ℓ T) := by
  have hgen : ∀ (qs : List (List (List α))) (H : List (List α)),
      IsLzLike H.flatten qs.flatten → IsLzLike H qs →
      (∀ w ∈ H, w ≠ []) → (∀ q ∈ qs, ∀ w ∈ q, w ≠ []) →
      IsLzLike H.flatten (qs.map List.flatten) := by
    intro qs
    induction qs with
    | nil => intro _ _ _ _ _; trivial
    | cons q qs ih =>
      intro H hbase hmeta hH hqs
      obtain ⟨hq_ne, hq_step, hmeta'⟩ := hmeta
      rw [List.flatten_cons, isLzLike_append] at hbase
      rw [List.map_cons, isLzLike_cons]
      have hqf_ne : q.flatten ≠ [] := by
        cases q with
        | nil => exact absurd rfl hq_ne
        | cons w ws =>
          have hw := hqs (w :: ws) (by simp) w (by simp)
          simp [List.flatten_cons, hw]
      refine ⟨hqf_ne, ?_, ?_⟩
      · rcases hq_step with hq1 | hqrep
        · cases q with
          | nil => simp at hq1
          | cons w ws =>
            simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hq1
            subst hq1
            simpa [List.flatten_cons] using hbase.1.2.1
        · exact Or.inr (hasPrevOcc_flatten hH hqrep)
      · rw [← List.flatten_append]
        exact ih (H ++ q)
          (by rw [List.flatten_append]; exact hbase.2)
          hmeta'
          (fun w hw => (List.mem_append.1 hw).elim (hH w) (hqs q (by simp) w))
          (fun q' hq' w hw => hqs q' (List.mem_cons_of_mem q hq') w hw)
  have hbase : IsLzLike ([] : List (List α)).flatten (lzParse (rlzPrefParse ℓ T)).flatten := by
    rw [flatten_lzParse]; exact isLzLike_rlzPrefParse ℓ T
  exact hgen (lzParse (rlzPrefParse ℓ T)) [] hbase (isLzLike_lzParse _)
    (fun _ h => nomatch h)
    (fun q hq w hw => ne_nil_of_mem_rlzPrefParse (by
      rw [← flatten_lzParse (rlzPrefParse ℓ T)]
      exact List.mem_flatten.2 ⟨q, hq, hw⟩))

/-- Every phrase of `relzParse ℓ T` is nonempty. -/
theorem ne_nil_of_mem_relzParse {ℓ : ℕ} {T u : List α} (hu : u ∈ relzParse ℓ T) : u ≠ [] :=
  ne_nil_of_isLzLike (isLzLike_relzParse ℓ T) u hu

/-- The number of phrases in `relzParse ℓ T` is at most `T.length`. -/
theorem length_relzParse_le_length (ℓ : ℕ) (T : List α) :
    (relzParse ℓ T).length ≤ T.length := by
  simpa [flatten_relzParse] using length_le_flatten_length (fun _ hu => ne_nil_of_mem_relzParse hu)

/-- Extreme case `ℓ = 0` (`arXiv:1903.01909`, Section 5): `|ReLZ(T, 0)| = |LZ(T)|`. -/
theorem length_relzParse_zero (T : List α) : (relzParse 0 T).length = (lzParse T).length := by
  have hpref : rlzPrefParse 0 T = T.map (fun a => [a]) := by
    simp [rlzPrefParse, rlzParse_empty_ref]
  rw [relzParse, List.length_map, hpref, lzParse_map (fun a : α => [a])
    (fun a b h => by simpa using h) T, List.length_map]

/-- If no consecutive pair `(ws[i], ws[i+1])` repeats earlier in `ws`, then `lzParse ws` leaves
every symbol as a length-`1` phrase, so `(lzParse ws).length = ws.length`. -/
theorem length_lzParse_eq_of_no_dup_pair {β : Type*} [DecidableEq β] (ws : List β)
    (hnodup : ∀ (i j : ℕ) (hij : i < j) (hj : j + 1 < ws.length),
      ws[i]'(by omega) = ws[j]'(by omega) → ws[i + 1]'(by omega) ≠ ws[j + 1]'hj) :
    (lzParse ws).length = ws.length := by
  have haux : ∀ (n : ℕ) (h r : List β), r.length ≤ n → h ++ r = ws →
      (lzParseAux n h r).length = r.length := by
    intro n
    induction n with
    | zero =>
      intro h r hr _
      have := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hr)
      subst this; rfl
    | succ n ih =>
      intro h r hr hhr
      cases r with
      | nil => rfl
      | cons a r =>
        have hstep1 : lzStepLen h (a :: r) = 1 := by
          simp only [lzStepLen]
          suffices hc : lzCopyLen h (a :: r) ≤ 1 by omega
          by_contra hgt
          push Not at hgt
          have h2 : 2 ≤ lzCopyLen h (a :: r) := hgt
          have hlen2 : 2 ≤ (a :: r).length := h2.trans (lzCopyLen_le_length _ _)
          cases r with
          | nil => simp at hlen2
          | cons b r' =>
            have hrep2 : HasPrevOcc h [a, b] :=
              (hasPrevOcc_take_lzCopyLen h (a :: b :: r')).of_prefix
                (by rw [List.prefix_iff_eq_take]; simp [List.take_take, Nat.min_eq_left h2])
            rcases hrep2 with h0 | ⟨d, hd0, hdh, hpre⟩
            · cases h0
            · subst hhr
              have hi_lt : h.length - d < h.length := by omega
              have hj_lt : h.length + 1 < (h ++ a :: b :: r').length := by
                rw [List.length_append]; simp
              obtain ⟨tail, htail⟩ := hpre
              have h0eq : a = ((h ++ [a, b]).drop (h.length - d))[0]'(by
                  rw [List.length_drop, List.length_append]; simp; omega) := by
                have := congrArg (fun l => l[0]?) htail
                simp only [List.cons_append, List.getElem?_cons_zero,
                  List.getElem?_eq_getElem (show 0 < ((h ++ [a, b]).drop (h.length - d)).length by
                    rw [List.length_drop, List.length_append]; simp; omega)] at this
                exact Option.some.inj this
              have h1eq : b = ((h ++ [a, b]).drop (h.length - d))[1]'(by
                  rw [List.length_drop, List.length_append]; simp; omega) := by
                have := congrArg (fun l => l[1]?) htail
                simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  List.getElem?_eq_getElem (show 1 < ((h ++ [a, b]).drop (h.length - d)).length by
                    rw [List.length_drop, List.length_append]; simp; omega)] at this
                exact Option.some.inj this
              simp only [List.getElem_drop, Nat.add_zero, List.getElem_append_left hi_lt] at h0eq
              simp only [List.getElem_drop] at h1eq
              have hws_i : (h ++ a :: b :: r')[h.length - d]'(by omega) = a := by
                rw [List.getElem_append_left hi_lt, ← h0eq]
              have hws_j : (h ++ a :: b :: r')[h.length]'(by omega) = a := by
                rw [List.getElem_append_right le_rfl]; simp
              have hws_j1 : (h ++ a :: b :: r')[h.length + 1]'hj_lt = b := by
                rw [List.getElem_append_right (by omega)]; simp
              have hws_i1 : (h ++ a :: b :: r')[h.length - d + 1]'(by omega) = b := by
                by_cases hd1 : d = 1
                · have heq_idx : h.length - d + 1 = h.length := by omega
                  rw [List.getElem_append_right (by omega)] at h1eq
                  have h0z : h.length - d + 1 - h.length = 0 := by omega
                  simp only [h0z, List.getElem_cons_zero] at h1eq
                  simp only [heq_idx, h1eq]
                  rw [List.getElem_append_right le_rfl]; simp
                · have hi1_lt : h.length - d + 1 < h.length := by omega
                  rw [List.getElem_append_left hi1_lt] at h1eq
                  rw [List.getElem_append_left hi1_lt, ← h1eq]
              exact hnodup (h.length - d) h.length hi_lt hj_lt
                (by rw [hws_i, hws_j]) (by rw [hws_i1, hws_j1])
        simp only [lzParseAux, hstep1, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, List.length_cons]
        congr 1
        exact ih (h ++ [a]) r (by simpa using hr) (by simpa [List.append_assoc] using hhr)
  exact haux ws.length [] ws le_rfl rfl

/-- Extreme case `ℓ = n` (`arXiv:1903.01909`, Section 5): `|ReLZ(T, |T|)| = |LZ(T)|`. -/
theorem length_relzParse_length (T : List α) :
    (relzParse T.length T).length = (lzParse T).length := by
  have hpref : rlzPrefParse T.length T = lzParse T := by
    simp [rlzPrefParse]
  rw [relzParse, List.length_map, hpref]
  refine length_lzParse_eq_of_no_dup_pair (lzParse T) fun i j hij hj heq hnext => ?_
  have hne : (lzParse T)[j + 1]'hj ≠ [] := ne_nil_of_mem_lzParse (List.getElem_mem _)
  cases h : (lzParse T)[j + 1]'hj with
  | nil => exact absurd h hne
  | cons a rest =>
    have hb : ((lzParse T)[j + 1]'hj).head? = some a := by simp [h]
    have ha : ((lzParse T)[i + 1]'(by omega)).head? = some a := by rw [hnext, h]; simp
    exact lzParse_ne_next_of_eq hij hj heq ha hb rfl

end RelzParsing

end Papers.arxiv_1903_01909
