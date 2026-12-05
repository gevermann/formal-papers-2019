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

public import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1903_01909.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rightmost Encodings, Abstract Bit-Cost Model, and Lossless Elias-Delta Coding

This module formalizes phrase encodings for LZ-like parsings from Kosolobov, Valenzuela,
Navarro, and Puglisi, "Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`,
Sections 2 & 4):

- `phrasePrefix`, `phraseStart`, and `rightmostDist` (backed by `LZ77.bestDist`).
- `rightmostDist_eq_zero_iff` and `existsUnique_literal_of_mem_flatten`: in any LZ-like parsing,
  literal phrases are precisely the leftmost occurrences of the symbols appearing in `T`.
- `rightmostCostBound`: the abstract bit-cost upper bound from Lemma 3 and Theorem 1.
- Concrete lossless token encoding (`LzToken`, `encodeRightmost`, `decodeTokens`) and prefix-free
  Elias-delta / Elias-gamma bit encoding (`eliasDelta`, `encodeBitsRightmost`) built on
  `Cslib.BitString.eliasGamma`, together with `length_encodeBitsRightmost_le`.
-/

public section

namespace Papers.arxiv_1903_01909

open Cslib.Algorithms.Lean.LempelZiv.LZ77
open Cslib.BitString

section RightmostEncoding

variable {α : Type*}

/-- The prefix of `T` strictly preceding phrase index `i` of `ws`. -/
@[expose] def phrasePrefix (ws : List (List α)) (i : ℕ) : List α :=
  (ws.take i).flatten

/-- The 0-indexed starting position of phrase `i` in `ws.flatten`. -/
@[expose] def phraseStart (ws : List (List α)) (i : ℕ) : ℕ :=
  (phrasePrefix ws i).length

/-- The rightmost backward distance `d_i` of phrase `i` in `ws` (`0` if `i` is a literal phrase
having no previous occurrence). -/
@[expose] def rightmostDist [DecidableEq α] (ws : List (List α)) (i : ℕ) : ℕ :=
  match ws[i]? with
  | none => 0
  | some u => bestDist (phrasePrefix ws i).length (phrasePrefix ws i) u

/-- Predicate asserting that phrase `i` is a copying phrase (has a previous occurrence). -/
def IsCopyingIdx [DecidableEq α] (ws : List (List α)) (i : ℕ) : Prop :=
  0 < rightmostDist ws i

instance instDecidableIsCopyingIdx [DecidableEq α] (ws : List (List α)) (i : ℕ) :
    Decidable (IsCopyingIdx ws i) :=
  inferInstanceAs (Decidable (0 < rightmostDist ws i))

/-- Helper: extracting the `IsLzLike` condition at phrase index `i`. -/
theorem isLzLike_getElem {ws : List (List α)} (hws : IsLzLike [] ws)
    {i : ℕ} (hi : i < ws.length) :
    ws[i]'hi ≠ [] ∧ ((ws[i]'hi).length = 1 ∨ HasPrevOcc (phrasePrefix ws i) (ws[i]'hi)) := by
  have hsplit : ws = ws.take i ++ ws[i]'hi :: ws.drop (i + 1) := by
    have h1 := (List.take_append_drop i ws).symm
    rwa [List.drop_eq_getElem_cons hi] at h1
  have h := hws
  rw [hsplit, isLzLike_append, List.nil_append, isLzLike_cons] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-- In any LZ-like parsing, a phrase `ws[i]` is literal (`rightmostDist ws i = 0`) iff it is
a single symbol `[a]` that has not occurred in `phrasePrefix ws i`. -/
theorem rightmostDist_eq_zero_iff [DecidableEq α] {ws : List (List α)} (hws : IsLzLike [] ws)
    {i : ℕ} (hi : i < ws.length) :
    rightmostDist ws i = 0 ↔ ∃ a, ws[i]'hi = [a] ∧ a ∉ phrasePrefix ws i := by
  have hstep := isLzLike_getElem hws hi
  rw [rightmostDist, List.getElem?_eq_getElem hi]
  dsimp only
  constructor
  · intro h0
    have hnot : ¬ HasPrevOcc (phrasePrefix ws i) (ws[i]'hi) := by
      intro hrep
      have hpos := bestDist_pos_iff_hasPrevOcc.2 ⟨hstep.1, hrep⟩
      omega
    have hlen1 : (ws[i]'hi).length = 1 := hstep.2.resolve_right hnot
    cases hu : ws[i]'hi with
    | nil => simp [hu] at hlen1
    | cons a rest =>
      simp only [hu, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen1
      subst hlen1
      refine ⟨a, rfl, fun hmem => hnot ?_⟩
      rw [hu]
      exact hasPrevOcc_singleton_iff.2 hmem
  · rintro ⟨a, hua, hnotmem⟩
    by_contra hne0
    have hpos : 0 < bestDist (phrasePrefix ws i).length (phrasePrefix ws i) (ws[i]'hi) := by omega
    have hrep := (bestDist_pos_iff_hasPrevOcc.1 hpos).2
    rw [hua, hasPrevOcc_singleton_iff] at hrep
    exact hnotmem hrep

/-- In an LZ-like parsing, every symbol `a ∈ ws.flatten` has a unique literal phrase index `i`
(its first occurrence in `ws.flatten`). -/
theorem existsUnique_literal_of_mem_flatten [DecidableEq α] {ws : List (List α)}
    (hws : IsLzLike [] ws) {a : α} (ha : a ∈ ws.flatten) :
    ∃! i : Fin ws.length, rightmostDist ws i.val = 0 ∧ ws[i.val] = [a] := by
  have hex : ∃ i : Fin ws.length, a ∈ ws[i.val] := by
    obtain ⟨u, hu, hau⟩ := List.mem_flatten.1 ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    exact ⟨⟨i, hi⟩, hau⟩
  classical
  let P : ℕ → Prop := fun i => ∃ hi : i < ws.length, a ∈ ws[i]'hi
  have hP : ∃ i, P i := let ⟨i, hi⟩ := hex; ⟨i.val, i.isLt, hi⟩
  let i₀ := Nat.find hP
  obtain ⟨hi₀, ha₀⟩ := Nat.find_spec hP
  have hnot_pref : a ∉ phrasePrefix ws i₀ := by
    intro hmem
    obtain ⟨u, hu, hau⟩ := List.mem_flatten.1 hmem
    obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.1 hu
    rw [List.length_take] at hj
    have hj_lt : j < i₀ := by omega
    rw [List.getElem_take] at hju
    exact Nat.find_min hP hj_lt ⟨by omega, hju ▸ hau⟩
  have hstep := isLzLike_getElem hws hi₀
  have hnot_rep : ¬ HasPrevOcc (phrasePrefix ws i₀) (ws[i₀]'hi₀) := by
    intro hrep
    rcases hasPrevOcc_iff.1 hrep with h0 | ⟨d, hd0, hdh, hpre⟩
    · exact hstep.1 h0
    · let Q : ℕ → Prop := fun k => ∃ hk : k < (ws[i₀]'hi₀).length, (ws[i₀]'hi₀)[k]'hk = a
      have hQ : ∃ k, Q k := by
        obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.1 ha₀
        exact ⟨k, hk, hka⟩
      let k₀ := Nat.find hQ
      obtain ⟨hk₀, hka₀⟩ := Nat.find_spec hQ
      obtain ⟨tail, htail⟩ := hpre
      have hget : (ws[i₀]'hi₀)[k₀]'hk₀ =
          ((phrasePrefix ws i₀ ++ ws[i₀]'hi₀).drop ((phrasePrefix ws i₀).length - d))[k₀]'(by
            rw [List.length_drop, List.length_append]; omega) := by
        have := congrArg (fun l => l[k₀]?) htail
        rw [List.getElem?_append_left hk₀, List.getElem?_eq_getElem hk₀,
          List.getElem?_eq_getElem (show k₀ < ((phrasePrefix ws i₀ ++ ws[i₀]'hi₀).drop
            ((phrasePrefix ws i₀).length - d)).length by
            rw [List.length_drop, List.length_append]; omega)] at this
        exact Option.some.inj this
      rw [List.getElem_drop] at hget
      by_cases hlt : (phrasePrefix ws i₀).length - d + k₀ < (phrasePrefix ws i₀).length
      · rw [List.getElem_append_left hlt] at hget
        exact hnot_pref (hka₀ ▸ hget ▸ List.getElem_mem hlt)
      · rw [List.getElem_append_right (by omega)] at hget
        have hk' : (phrasePrefix ws i₀).length - d + k₀ - (phrasePrefix ws i₀).length < k₀ := by
          omega
        exact Nat.find_min hQ hk' ⟨by omega, hget.symm.trans hka₀⟩
  have hlen1 : (ws[i₀]'hi₀).length = 1 := hstep.2.resolve_right hnot_rep
  have hw₀ : ws[i₀]'hi₀ = [a] := by
    cases hu : ws[i₀]'hi₀ with
    | nil => simp [hu] at hlen1
    | cons x xs =>
      simp only [hu, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen1
      subst hlen1
      rw [hu, List.mem_singleton] at ha₀
      rw [ha₀]
  refine ⟨⟨i₀, hi₀⟩, ⟨(rightmostDist_eq_zero_iff hws hi₀).2 ⟨a, hw₀, hnot_pref⟩, hw₀⟩, ?_⟩
  rintro ⟨j, hj⟩ ⟨hj0, hja⟩
  ext
  dsimp only
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.find_min hP hlt ⟨hj, by rw [hja]; simp⟩
  · obtain ⟨b, hjb, hbnot⟩ := (rightmostDist_eq_zero_iff hws hj).1 hj0
    have hba : b = a := by
      have : [b] = [a] := hjb.symm.trans hja
      simpa using this
    subst hba
    apply hbnot
    refine List.mem_flatten.2 ⟨ws[i₀]'hi₀, ?_, ha₀⟩
    rw [List.mem_iff_getElem]
    exact ⟨i₀, by rw [List.length_take]; exact lt_min hgt hi₀, List.getElem_take⟩

/-- Upper-bound bit cost of a rightmost encoding with overhead constant `C ≥ 0` over an alphabet
of size `σ` (`arXiv:1903.01909`, Lemma 3 & Theorem 1):
- each copying phrase `(d_j, ℓ_j)` takes at most `log₂ d_j + C (1 + log₂(log₂ d_j + 1) + log₂ ℓ_j)`
  bits;
- each literal phrase `(a, 0)` takes at most `log₂ σ + C (1 + log₂(log₂ σ + 1))` bits. -/
@[expose] noncomputable def rightmostCostBound [DecidableEq α] (C : ℝ) (σ : ℕ)
    (ws : List (List α)) : ℝ :=
  ∑ i : Fin ws.length,
    let d := rightmostDist ws i.val
    if 0 < d then
      Real.logb 2 d + C * (1 + Real.logb 2 (Real.logb 2 d + 1) + Real.logb 2 ws[i.val].length)
    else
      Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))

/-! ## Concrete lossless token & Elias-delta/gamma bit encoding -/

/-- A phrase token in an LZ-like encoding (`arXiv:1903.01909`, Section 2): either a copying phrase
`(d, ℓ)` with distance `d` and length `ℓ`, or a literal symbol `a`. -/
inductive LzToken (α : Type*) where
  | copy (dist len : ℕ) : LzToken α
  | lit (sym : α) : LzToken α
  deriving DecidableEq

/-- Decode a single `LzToken` onto the already-decoded prefix `h`, reusing
`Cslib.Algorithms.Lean.LempelZiv.LZ77.copyStep`. -/
@[expose] def decodeTokenStep (h : List α) : LzToken α → List α
  | .copy d ℓ => (copyStep d)^[ℓ] h
  | .lit a => h ++ [a]

/-- Decode a sequence of `LzToken`s back to a string. -/
@[expose] def decodeTokens (ts : List (LzToken α)) : List α :=
  ts.foldl decodeTokenStep []

/-- Encode a single phrase `u` after history `h` as a rightmost `LzToken`. -/
@[expose] def encodeToken [DecidableEq α] (h u : List α) : LzToken α :=
  let d := bestDist h.length h u
  if 0 < d then LzToken.copy d u.length
  else match u with
    | a :: _ => LzToken.lit a
    | [] => LzToken.copy 0 0

/-- Rightmost token encoder for an LZ-like parsing `ws`. -/
@[expose] def encodeRightmostAux [DecidableEq α] : List α → List (List α) → List (LzToken α)
  | _, [] => []
  | h, u :: ws => encodeToken h u :: encodeRightmostAux (h ++ u) ws

/-- Rightmost token encoding of an LZ-like parsing `ws`. -/
@[expose] def encodeRightmost [DecidableEq α] (ws : List (List α)) : List (LzToken α) :=
  encodeRightmostAux [] ws

/-- **Losslessness of rightmost token encoding**: decoding `encodeRightmost ws` recovers
`ws.flatten` for every LZ-like parsing `ws`. -/
theorem decodeTokens_encodeRightmost [DecidableEq α] {ws : List (List α)}
    (hws : IsLzLike [] ws) : decodeTokens (encodeRightmost ws) = ws.flatten := by
  have haux : ∀ (h : List α) (ws : List (List α)), IsLzLike h ws →
      (encodeRightmostAux h ws).foldl decodeTokenStep h = h ++ ws.flatten := by
    intro h ws
    induction ws generalizing h with
    | nil => intro _; simp [encodeRightmostAux]
    | cons u ws ih =>
      intro hcons
      obtain ⟨hne, hstep, hrest⟩ := (isLzLike_cons _ _ _).1 hcons
      simp only [encodeRightmostAux, List.foldl_cons]
      have hdec : decodeTokenStep h (encodeToken h u) = h ++ u := by
        simp only [encodeToken]
        split_ifs with hpos
        · obtain ⟨_, hrep⟩ := bestDist_pos_iff_hasPrevOcc.1 hpos
          rcases hasPrevOcc_iff.1 hrep with rfl | ⟨d, hd0, hdh, hpre⟩
          · exact absurd rfl hne
          · rcases bestDist_spec hd0 hdh hdh hpre with rfl | ⟨hb0, hble, hbpre⟩
            · exact absurd rfl hne
            · exact iterate_copyStep hb0 h u hble hbpre
        · have hnot : ¬ HasPrevOcc h u := fun hrep =>
            hpos (bestDist_pos_iff_hasPrevOcc.2 ⟨hne, hrep⟩)
          have hlen1 : u.length = 1 := hstep.resolve_right hnot
          cases u with
          | nil => exact absurd rfl hne
          | cons a rest =>
            simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen1
            subst hlen1
            rfl
      rw [hdec, ih (h ++ u) hrest, List.flatten_cons, List.append_assoc]
  simpa [decodeTokens, encodeRightmost] using haux [] ws hws

/-- Peter Elias's delta universal code for positive integers `m ≥ 1`, built directly on
`Cslib.BitString.eliasGamma`: writes `eliasGamma (⌊log₂ m⌋ + 1)` followed by the `⌊log₂ m⌋`
low-order bits of `m`. Its bit length is `⌊log₂ m⌋ + 2 ⌊log₂(⌊log₂ m⌋ + 1)⌋ + 1`. -/
@[expose] def eliasDelta (m : ℕ) : List Bool :=
  let k := Nat.log 2 m
  eliasGamma (k + 1) ++ lowBits k m

/-- Exact bit length of `eliasDelta m`. -/
@[simp]
theorem length_eliasDelta (m : ℕ) :
    (eliasDelta m).length = Nat.log 2 m + 2 * Nat.log 2 (Nat.log 2 m + 1) + 1 := by
  simp only [eliasDelta, List.length_append, length_eliasGamma, length_lowBits]
  omega

/-- Analytic upper bound on the bit length of `eliasDelta m` for `m ≥ 1`:
`|eliasDelta m| ≤ log₂ m + 2 log₂(log₂ m + 1) + 1`. -/
theorem length_eliasDelta_le {m : ℕ} (hm : 1 ≤ m) :
    ((eliasDelta m).length : ℝ) ≤ Real.logb 2 m + 2 * Real.logb 2 (Real.logb 2 m + 1) + 1 := by
  rw [length_eliasDelta]
  have h1 : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (Nat.log 2 (Nat.log 2 m + 1) : ℝ) ≤ Real.logb 2 (Nat.log 2 m + 1 : ℕ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h3 : Real.logb 2 (Nat.log 2 m + 1 : ℕ) ≤ Real.logb 2 (Real.logb 2 m + 1) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    push_cast
    linarith
  push_cast
  linarith

/-- Analytic upper bound on `eliasGamma m` for `m ≥ 1`: `|eliasGamma m| ≤ 2 log₂ m + 1`. -/
theorem length_eliasGamma_le {m : ℕ} (hm : 1 ≤ m) :
    ((eliasGamma m).length : ℝ) ≤ 2 * Real.logb 2 m + 1 := by
  rw [length_eliasGamma]
  have h1 : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  push_cast
  linarith

/-- Prefix-free bit encoding of an `LzToken (Fin σ)`:
- copying phrase `(d, ℓ)`: flag `true` + `eliasDelta d` + `eliasGamma ℓ`;
- literal phrase `a`: flag `false` + `eliasDelta (a.val + 1)`. -/
@[expose] def encodeTokenBits {σ : ℕ} : LzToken (Fin σ) → List Bool
  | .copy d ℓ => true :: (eliasDelta d ++ eliasGamma ℓ)
  | .lit a => false :: eliasDelta (a.val + 1)

/-- Concrete bit-level rightmost encoder of an LZ-like parsing `ws` over `Fin σ`. -/
@[expose] def encodeBitsRightmost {σ : ℕ} (ws : List (List (Fin σ))) : List Bool :=
  ((encodeRightmost ws).map encodeTokenBits).flatten

/-- The concrete Elias-delta/gamma rightmost bit encoding satisfies `rightmostCostBound 3 σ ws`
for every LZ-like parsing `ws` over `Fin σ` (`σ ≥ 1`). -/
theorem length_encodeBitsRightmost_le {σ : ℕ} (hσ : 1 ≤ σ) {ws : List (List (Fin σ))}
    (hws : IsLzLike [] ws) :
    ((encodeBitsRightmost ws).length : ℝ) ≤ rightmostCostBound 3 σ ws := by
  have hlen_eq : ∀ (h : List (Fin σ)) (ws' : List (List (Fin σ))),
      IsLzLike h ws' →
      (((encodeRightmostAux h ws').map encodeTokenBits).flatten.length : ℝ) ≤
      ∑ i : Fin ws'.length,
        let pref := h ++ (ws'.take i.val).flatten
        let d := bestDist pref.length pref ws'[i.val]
        if 0 < d then
          Real.logb 2 d +
            3 * (1 + Real.logb 2 (Real.logb 2 d + 1) + Real.logb 2 ws'[i.val].length)
        else
          Real.logb 2 σ + 3 * (1 + Real.logb 2 (Real.logb 2 σ + 1)) := by
    intro h ws'
    induction ws' generalizing h with
    | nil => intro _; simp [encodeRightmostAux]
    | cons u ws' ih =>
      intro hcons
      obtain ⟨hne, _, hrest⟩ := (isLzLike_cons _ _ _).1 hcons
      simp only [encodeRightmostAux, List.map_cons, List.flatten_cons, List.length_append,
        Nat.cast_add, List.length_cons, Fin.sum_univ_succ]
      refine add_le_add ?_ ?_
      · simp only [Fin.val_zero, List.take_zero, List.flatten_nil, List.append_nil,
          List.length_nil, Nat.add_zero, List.getElem_cons_zero, encodeToken]
        split_ifs with hpos
        · simp only [encodeTokenBits, List.length_cons, List.length_append, Nat.cast_add,
            Nat.cast_one]
          have hd1 : 1 ≤ bestDist h.length h u := hpos
          have hu1 : 1 ≤ u.length := List.length_pos_iff.2 hne
          have h1 := length_eliasDelta_le hd1
          have h2 := length_eliasGamma_le hu1
          have hlogd : 0 ≤ Real.logb 2 (bestDist h.length h u : ℕ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast hd1)
          have hloglog : 0 ≤ Real.logb 2 (Real.logb 2 (bestDist h.length h u : ℕ) + 1) :=
            Real.logb_nonneg (by norm_num) (by linarith)
          have hlogu : 0 ≤ Real.logb 2 (u.length : ℕ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast hu1)
          linarith
        · cases u with
          | nil => exact absurd rfl hne
          | cons a rest =>
            simp only [encodeTokenBits, List.length_cons, Nat.cast_add, Nat.cast_one]
            have ha1 : 1 ≤ a.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
            have haσ : a.val + 1 ≤ σ := a.isLt
            have h1 := length_eliasDelta_le ha1
            have hlog_le : Real.logb 2 (a.val + 1 : ℕ) ≤ Real.logb 2 (σ : ℕ) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast haσ)
            have hlogσ : 0 ≤ Real.logb 2 (σ : ℕ) :=
              Real.logb_nonneg (by norm_num) (by exact_mod_cast hσ)
            have hloglog_le :
                Real.logb 2 (Real.logb 2 (a.val + 1 : ℕ) + 1) ≤
                  Real.logb 2 (Real.logb 2 (σ : ℕ) + 1) := by
              apply Real.logb_le_logb_of_le (by norm_num)
              · have : 0 ≤ Real.logb 2 (a.val + 1 : ℕ) :=
                  Real.logb_nonneg (by norm_num) (by exact_mod_cast ha1)
                linarith
              · linarith
            have hloglogσ : 0 ≤ Real.logb 2 (Real.logb 2 (σ : ℕ) + 1) :=
              Real.logb_nonneg (by norm_num) (by linarith)
            linarith
      · refine (ih (h ++ u) hrest).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [List.take_succ_cons, List.flatten_cons, List.append_assoc]
  refine (hlen_eq [] ws hws).trans (le_of_eq ?_)
  rw [rightmostCostBound]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [rightmostDist, phrasePrefix]

/-- Prefix `phrasePrefix ws i ++ ws[i]` is a prefix of `ws.flatten`. -/
theorem phrasePrefix_append_getElem_prefix (ws : List (List α)) (i : Fin ws.length) :
    phrasePrefix ws i.val ++ ws[i.val] <+: ws.flatten := by
  refine ⟨(ws.drop (i.val + 1)).flatten, ?_⟩
  have hsingle : ws[i.val] = [ws[i.val]].flatten := by simp
  rw [phrasePrefix, hsingle, ← List.flatten_append, ← List.flatten_append]
  congr 1
  have h1 : ws.take i.val ++ [ws[i.val]] = ws.take (i.val + 1) := by
    rw [List.take_succ_eq_append_getElem i.isLt]
  rw [h1]
  exact List.take_append_drop (i.val + 1) ws

/-- Appending phrases after index `i` leaves `phrasePrefix` unchanged. -/
theorem phrasePrefix_append_of_le (ws₁ ws₂ : List (List α)) {i : ℕ} (hi : i ≤ ws₁.length) :
    phrasePrefix (ws₁ ++ ws₂) i = phrasePrefix ws₁ i := by
  simp only [phrasePrefix, List.take_append_of_le_length hi]

/-- At the boundary `ws₁.length`, `phrasePrefix (ws₁ ++ ws₂) ws₁.length = ws₁.flatten`. -/
theorem phrasePrefix_append_length (ws₁ ws₂ : List (List α)) :
    phrasePrefix (ws₁ ++ ws₂) ws₁.length = ws₁.flatten := by
  simp [phrasePrefix]

/-- Starting position of phrase `ws₁.length + j` in `ws₁ ++ ws₂`. -/
theorem phraseStart_append_add (ws₁ ws₂ : List (List α)) (j : ℕ) :
    phraseStart (ws₁ ++ ws₂) (ws₁.length + j) =
      ws₁.flatten.length + (ws₂.take j).flatten.length := by
  rw [phraseStart, phrasePrefix, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.flatten_append, List.length_append]

/-- `phraseStart ws i ≤ phraseStart ws j` whenever `i ≤ j`. -/
theorem phraseStart_mono (ws : List (List α)) {i j : ℕ} (hij : i ≤ j) :
    phraseStart ws i ≤ phraseStart ws j := by
  simp only [phraseStart, phrasePrefix]
  have hpre : ws.take i <+: ws.take j := by
    refine ⟨(ws.take j).drop i, ?_⟩
    have ht : (ws.take j).take i = ws.take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    rw [← ht, List.take_append_drop]
  exact hpre.flatten.length_le

/-- `phraseStart ws i ≤ ws.flatten.length` for every `i`. -/
theorem phraseStart_le_flatten_length (ws : List (List α)) (i : ℕ) :
    phraseStart ws i ≤ ws.flatten.length := by
  simp only [phraseStart, phrasePrefix]
  exact (List.take_prefix i ws).flatten.length_le

/-- Strict monotonicity of `phraseStart` for parsings with nonempty phrases. -/
theorem phraseStart_lt_of_lt {ws : List (List α)} (hne : ∀ u ∈ ws, u ≠ [])
    {i j : ℕ} (hij : i < j) (hj : j ≤ ws.length) :
    phraseStart ws i < phraseStart ws j := by
  have hi : i < ws.length := lt_of_lt_of_le hij hj
  have hpos_i : 0 < ws[i].length := List.length_pos_iff.2 (hne _ (List.getElem_mem hi))
  have htake_pre : ws.take i ++ [ws[i]] <+: ws.take j := by
    rw [← List.take_succ_eq_append_getElem hi]
    refine ⟨(ws.take j).drop (i + 1), ?_⟩
    have ht : (ws.take j).take (i + 1) = ws.take (i + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← ht, List.take_append_drop]
  have hle := htake_pre.flatten.length_le
  simp only [List.flatten_append, List.flatten_singleton, List.length_append] at hle
  simp only [phraseStart, phrasePrefix]
  omega

/-- `rightmostDist ws i ≤ phraseStart ws i` for every `i < ws.length`. -/
theorem rightmostDist_le_phraseStart [DecidableEq α] (ws : List (List α)) (i : Fin ws.length) :
    rightmostDist ws i.val ≤ phraseStart ws i.val := by
  simp only [rightmostDist, List.getElem?_eq_getElem i.isLt, phraseStart]
  exact bestDist_le_length _ _

/-- If `i < j < ws.length` and `ws[i] = ws[j]`, then `phraseStart ws i < phraseStart ws j` when
`ws[i] ≠ []`, and `rightmostDist ws j ≤ phraseStart ws j - phraseStart ws i`. -/
theorem rightmostDist_le_sub_of_eq [DecidableEq α] {ws : List (List α)}
    (hne : ∀ u ∈ ws, u ≠ []) {i j : Fin ws.length} (hij : i.val < j.val)
    (heq : ws[i.val] = ws[j.val]) :
    rightmostDist ws j.val ≤ phraseStart ws j.val - phraseStart ws i.val := by
  have htake_pre : ws.take i.val ++ [ws[i.val]] <+: ws.take j.val := by
    rw [← List.take_succ_eq_append_getElem i.isLt]
    refine ⟨(ws.take j.val).drop (i.val + 1), ?_⟩
    have ht : (ws.take j.val).take (i.val + 1) = ws.take (i.val + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← ht, List.take_append_drop]
  obtain ⟨mid, hmid⟩ := htake_pre.flatten
  have hne_i : ws[i.val] ≠ [] := hne _ (List.getElem_mem i.isLt)
  have hpos_i : 0 < ws[i.val].length := List.length_pos_iff.2 hne_i
  have hpref_j : phrasePrefix ws j.val = phrasePrefix ws i.val ++ ws[i.val] ++ mid := by
    rw [List.flatten_append, List.flatten_singleton] at hmid
    simpa [phrasePrefix, List.append_assoc] using hmid.symm
  have hlen_j : (phrasePrefix ws j.val).length =
      (phrasePrefix ws i.val).length + ws[i.val].length + mid.length := by
    simp only [hpref_j, List.length_append]
  set d := phraseStart ws j.val - phraseStart ws i.val
  have hd_eq : d = (phrasePrefix ws j.val).length - (phrasePrefix ws i.val).length := rfl
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ (phrasePrefix ws j.val).length := by omega
  have hsub : (phrasePrefix ws j.val).length - d = (phrasePrefix ws i.val).length := by omega
  have hpre : ws[j.val] <+: (phrasePrefix ws j.val ++ ws[j.val]).drop
      ((phrasePrefix ws j.val).length - d) := by
    rw [hsub, hpref_j]
    simp only [List.append_assoc, List.drop_left, heq]
    exact List.prefix_append _ _
  simp only [rightmostDist, List.getElem?_eq_getElem j.isLt]
  exact bestDist_le_of_prefix hd_pos hd_le hd_le hpre

/-- Generalized bit-cost upper bound for an LZ-like parsing `ws` under an arbitrary distance
assignment `dist : Fin ws.length → ℕ` (with `dist i = 0` denoting a literal phrase). -/
noncomputable def generalCostBound (ws : List (List α)) (dist : Fin ws.length → ℕ)
    (C : ℝ) (σ : ℕ) : ℝ :=
  ∑ i : Fin ws.length,
    let d := dist i
    if 0 < d then
      Real.logb 2 d + C * (1 + Real.logb 2 (Real.logb 2 d + 1) + Real.logb 2 ws[i.val].length)
    else
      Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))

/-- `generalCostBound` specialized to `rightmostDist` coincides with `rightmostCostBound`. -/
theorem generalCostBound_rightmostDist [DecidableEq α] (ws : List (List α)) (C : ℝ) (σ : ℕ) :
    generalCostBound ws (fun i => rightmostDist ws i.val) C σ = rightmostCostBound C σ ws := by
  rw [generalCostBound, rightmostCostBound]

/-- Splitting `generalCostBound` into copying (`0 < dist i`) and literal (`dist i = 0`) terms. -/
theorem generalCostBound_eq_copy_add_lit (ws : List (List α)) (dist : Fin ws.length → ℕ)
    (C : ℝ) (σ : ℕ) :
    let Copy := Finset.univ.filter fun i : Fin ws.length => 0 < dist i
    let Lit := Finset.univ.filter fun i : Fin ws.length => dist i = 0
    generalCostBound ws dist C σ =
      ((∑ i ∈ Copy, Real.logb 2 (dist i : ℝ)) +
        C * ((Copy.card : ℝ) +
          (∑ i ∈ Copy, Real.logb 2 (Real.logb 2 (dist i : ℝ) + 1)) +
          (∑ i ∈ Copy, Real.logb 2 (ws[i.val].length : ℝ)))) +
        (Lit.card : ℝ) * (Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) := by
  intro Copy Lit
  have hdisj : Disjoint Copy Lit := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Copy, Lit, Finset.mem_filter] at h1 h2; omega
  have hunion : Copy ∪ Lit = Finset.univ := by
    ext i; simp only [Copy, Lit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  rw [generalCostBound, ← hunion, Finset.sum_union hdisj]
  have hcopy_eq : ∑ i ∈ Copy, (let d := dist i
      if 0 < d then Real.logb 2 d + C * (1 + Real.logb 2 (Real.logb 2 d + 1) +
        Real.logb 2 ws[i.val].length)
      else Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) =
      (∑ i ∈ Copy, Real.logb 2 (dist i : ℝ)) +
        C * ((Copy.card : ℝ) +
          (∑ i ∈ Copy, Real.logb 2 (Real.logb 2 (dist i : ℝ) + 1)) +
          (∑ i ∈ Copy, Real.logb 2 (ws[i.val].length : ℝ))) := by
    have hcongr : ∑ i ∈ Copy, (let d := dist i
        if 0 < d then Real.logb 2 d + C * (1 + Real.logb 2 (Real.logb 2 d + 1) +
          Real.logb 2 ws[i.val].length)
        else Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) =
        ∑ i ∈ Copy, (Real.logb 2 (dist i : ℝ) +
          C * (1 + Real.logb 2 (Real.logb 2 (dist i : ℝ) + 1) +
            Real.logb 2 (ws[i.val].length : ℝ))) :=
      Finset.sum_congr rfl fun i hi => by
        simp only [Copy, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hlit_eq : ∑ i ∈ Lit, (let d := dist i
      if 0 < d then Real.logb 2 d + C * (1 + Real.logb 2 (Real.logb 2 d + 1) +
        Real.logb 2 ws[i.val].length)
      else Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) =
      (Lit.card : ℝ) * (Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) := by
    have hcongr : ∑ i ∈ Lit, (let d := dist i
        if 0 < d then Real.logb 2 d + C * (1 + Real.logb 2 (Real.logb 2 d + 1) +
          Real.logb 2 ws[i.val].length)
        else Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) =
        ∑ _i ∈ Lit, (Real.logb 2 σ + C * (1 + Real.logb 2 (Real.logb 2 σ + 1))) :=
      Finset.sum_congr rfl fun i hi => by
        simp only [Lit, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hcopy_eq, hlit_eq]

end RightmostEncoding

end Papers.arxiv_1903_01909
