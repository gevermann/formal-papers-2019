module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Window-Count Theorems for Two-Sided Amplification

Proves the three combinatorial counting bounds underlying Theorem 1(i) and Theorem 1(ii):

* `Papers.«lipics-icalp-2019-96».odd_k_odd_q_window_count`: odd `k`, odd `q` (`γ`-marks; covers
  Theorem 1(i) and Case 1 of Theorem 1(ii) for odd `q`).
* `Papers.«lipics-icalp-2019-96».even_k_even_q_window_count`: even `k`, even `q` (`ζ`-marks;
  covers Theorem 1(ii) for even `q`).
* `Papers.«lipics-icalp-2019-96».even_k_odd_q_close_window_count`: even `k`, odd `q`, and
  `0 ≤ α - β < Δ` (cross-wrapped `(ζ, η)` windows; covers Case 2 of Theorem 1(ii) for odd `q`).

## Main definitions

* `Papers.«lipics-icalp-2019-96».altType`: mark type at position `s` in an alternating window.
* `Papers.«lipics-icalp-2019-96».altEval`: truth table for an alternating `q`-query window.
* `Papers.«lipics-icalp-2019-96».cyclicWinIdx`: sorted `1`-indexed cyclic window in `{1, ..., k}`.
* `Papers.«lipics-icalp-2019-96».crossWinEntry`, `crossWinIsA`: sorted cross-wrapped `(ζ, η)`
  window entries and mark types.
-/

public section

namespace Papers.lipics_icalp_2019_96

/-! ### Alternating-Mark Window Evaluation -/

/-- Type of mark at position `s` in an alternating window starting with type `t₀` (`true` for
`a`-marks, `false` for `b`-marks). -/
def altType (t₀ : Bool) (s : ℕ) : Bool :=
  if s % 2 = 0 then t₀ else !t₀

/-- Truth table for a `q`-query alternating window starting with mark type `t₀`: finds the
greatest index `s : Fin q` with `ans s = true` and outputs `altType t₀ s.val`, defaulting to `!t₀`
when all answers are `false`. -/
def altEval {q : ℕ} (t₀ : Bool) (ans : Fin q → Bool) : Bool :=
  match (List.finRange q).reverse.find? (fun s => ans s) with
  | some s => altType t₀ s.val
  | none => !t₀

private theorem altEval_eq_of_hit {q : ℕ} (t₀ : Bool) (ans : Fin q → Bool) (target : Bool)
    (s₀ : Fin q) (htype : altType t₀ s₀.val = target) (hs₀ : ans s₀ = true)
    (habove : ∀ s : Fin q, s₀.val < s.val → altType t₀ s.val = !target → ans s = false) :
    altEval t₀ ans = target := by
  unfold altEval
  cases hfind : (List.finRange q).reverse.find? (fun s => ans s) with
  | none =>
    have hall := List.find?_eq_none.mp hfind s₀
      (List.mem_reverse.mpr (List.mem_finRange s₀))
    simp [hs₀] at hall
  | some s =>
    have hs_true : ans s = true := List.find?_some hfind
    have hge : s₀.val ≤ s.val := by
      by_contra hlt
      push Not at hlt
      obtain ⟨_, idx, hidx_lt, hget, hprev⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hidx_eq : idx = q - 1 - s.val := by
        have hget' : (List.finRange q).reverse[idx] = ⟨q - 1 - idx, by
            simp only [List.length_reverse, List.length_finRange] at hidx_lt; omega⟩ := by
          rw [List.getElem_reverse]
          simp only [List.length_finRange, List.getElem_finRange]
          ext; simp
        have hval := congrArg Fin.val (hget'.symm.trans hget)
        dsimp only at hval
        simp only [List.length_reverse, List.length_finRange] at hidx_lt
        omega
      let idx₀ : ℕ := q - 1 - s₀.val
      have hidx₀_lt : idx₀ < idx := by omega
      have hget₀ : (List.finRange q).reverse[idx₀]'(by
          simp only [List.length_reverse, List.length_finRange]; omega) = s₀ := by
        rw [List.getElem_reverse]
        ext
        simp only [List.length_finRange, List.getElem_finRange, idx₀, Fin.val_cast]
        omega
      have hfalse := hprev idx₀ hidx₀_lt
      rw [hget₀] at hfalse
      simp [hs₀] at hfalse
    dsimp only
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq, htype]
    · cases hts : altType t₀ s.val == target with
      | true => exact eq_of_beq hts
      | false =>
        have hne : altType t₀ s.val = !target := by
          cases altType t₀ s.val <;> cases target <;> simp_all
        have := habove s hgt hne
        simp [hs_true] at this

private theorem altEval_eq_of_no_opp {q : ℕ} (t₀ : Bool) (ans : Fin q → Bool) (target : Bool)
    (ht₀ : t₀ = !target)
    (hno : ∀ s : Fin q, altType t₀ s.val = !target → ans s = false) :
    altEval t₀ ans = target := by
  unfold altEval
  cases hfind : (List.finRange q).reverse.find? (fun s => ans s) with
  | none => rw [ht₀, Bool.not_not]
  | some s =>
    have hs_true : ans s = true := List.find?_some hfind
    cases hts : altType t₀ s.val == target with
    | true => exact eq_of_beq hts
    | false =>
      have hne : altType t₀ s.val = !target := by
        cases altType t₀ s.val <;> cases target <;> simp_all
      have := hno s hne
      simp [hs_true] at this

/-! ### Cyclic Window Indexing and Cardinality Helpers -/

/-- Index `s : Fin q` inside the cyclic `q`-window starting at `i ∈ {1, ..., k}`, returned in
strictly increasing order (`1`-indexed in `{1, ..., k}`). -/
def cyclicWinIdx (k q i s : ℕ) : ℕ :=
  if i + q - 1 ≤ k then
    i + s
  else if s < i + q - 1 - k then
    s + 1
  else
    i + (s - (i + q - 1 - k))

private theorem cyclicWinIdx_range {k q i s : ℕ} (hqk : q ≤ k)
    (hi1 : 1 ≤ i) (hs : s < q) :
    1 ≤ cyclicWinIdx k q i s ∧ cyclicWinIdx k q i s ≤ k := by
  unfold cyclicWinIdx
  split_ifs <;> omega

private theorem cyclicWinIdx_strictMono {k q i s₁ s₂ : ℕ} (hqk : q ≤ k)
    (hi1 : 1 ≤ i) (hlt : s₁ < s₂) :
    cyclicWinIdx k q i s₁ < cyclicWinIdx k q i s₂ := by
  unfold cyclicWinIdx
  split_ifs <;> omega

private theorem mem_cyclicWin_iff {k q i t : ℕ} (hq : 1 ≤ q)
    (hi1 : 1 ≤ i) (hik : i ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k) :
    (∃ s : Fin q, cyclicWinIdx k q i s.val = t) ↔
      (if i + q - 1 ≤ k then i ≤ t ∧ t ≤ i + q - 1
       else t ≤ i + q - 1 - k ∨ i ≤ t) := by
  unfold cyclicWinIdx
  split_ifs with hwrap
  · constructor
    · rintro ⟨s, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨t - i, by omega⟩, by dsimp only; omega⟩
  · constructor
    · rintro ⟨s, hs⟩; split_ifs at hs <;> omega
    · rintro (h1 | h2)
      · exact ⟨⟨t - 1, by omega⟩, by
          dsimp only; simp only [show t - 1 < i + q - 1 - k by omega, ↓reduceIte]; omega⟩
      · exact ⟨⟨(i + q - 1 - k) + (t - i), by omega⟩, by
          dsimp only
          simp only [show ¬ ((i + q - 1 - k) + (t - i) < i + q - 1 - k) by omega, ↓reduceIte]
          omega⟩

private theorem altType_cyclicWinIdx_sameParity {k q i s : ℕ}
    (hpar : (k + q) % 2 = 0) (hq : 1 ≤ q)
    (hi1 : 1 ≤ i) (hs : s < q) :
    altType (decide (cyclicWinIdx k q i 0 % 2 = 1)) s =
      decide (cyclicWinIdx k q i s % 2 = 1) := by
  unfold altType cyclicWinIdx
  by_cases hwrap : i + q - 1 ≤ k
  · simp only [hwrap, ↓reduceIte, add_zero]
    by_cases hs2 : s % 2 = 0 <;> by_cases hi2 : i % 2 = 1 <;>
      simp only [hs2, hi2, ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false] <;>
      (try exact (decide_eq_true (by omega)).symm) <;>
      exact (decide_eq_false (by omega)).symm
  · simp only [hwrap, ↓reduceIte, show 0 < i + q - 1 - k by omega, zero_add]
    by_cases hs2 : s % 2 = 0 <;> by_cases hsr : s < i + q - 1 - k <;>
      simp only [hs2, hsr, ↓reduceIte, decide_true, Bool.not_true] <;>
      (try exact (decide_eq_true (by omega)).symm) <;>
      exact (decide_eq_false (by omega)).symm

private theorem card_cyclic_contains (k q t : ℕ) (hq : 1 ≤ q) (hqk : q ≤ k)
    (ht1 : 1 ≤ t) (htk : t ≤ k) :
    (Finset.univ.filter fun i : Fin k =>
      ∃ s : Fin q, cyclicWinIdx k q (i.val + 1) s.val = t).card = q := by
  let f : Fin q → Fin k := fun d => ⟨(t - 1 + k - d.val) % k, Nat.mod_lt _ (by omega)⟩
  have hmod_val : ∀ d : Fin q,
      (f d).val = if d.val ≤ t - 1 then t - 1 - d.val else t - 1 + k - d.val := by
    intro d
    dsimp only [f]
    split_ifs with hd
    · rw [show t - 1 + k - d.val = k + (t - 1 - d.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  symm
  conv_lhs => rw [← Fintype.card_fin q]
  refine Finset.card_bij (fun d _ => f d) (fun d _ => ?_) (fun d₁ _ d₂ _ h => ?_) (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_cyclicWin_iff hq (by omega) (by omega) ht1 htk]
    have hm := hmod_val d
    split_ifs at hm ⊢ <;> omega
  · have hm1 := hmod_val d₁
    have hm2 := hmod_val d₂
    have hv : (f d₁).val = (f d₂).val := congrArg Fin.val h
    ext; split_ifs at hm1 hm2 <;> omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_cyclicWin_iff hq (by omega) (by omega) ht1 htk] at hi
    by_cases hle : i.val ≤ t - 1
    · refine ⟨⟨t - 1 - i.val, by split_ifs at hi <;> omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      rw [hmod_val]; dsimp only; split_ifs <;> omega
    · refine ⟨⟨t - 1 + k - i.val, by split_ifs at hi <;> omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      rw [hmod_val]; dsimp only; split_ifs <;> omega

/-- Universal counting lemma for cyclic windows on `{1, ..., k}` with `k + q` even: given a
boolean evaluation `val : ℕ → Bool` and cutoff `c ∈ {0, ..., k}` where target marks `≤ c` are
`true`, non-target marks `> c` are `false`, and mark `c + 1` has type `!target`, at least
`(k + q) / 2` cyclic `q`-windows output `target`. -/
private theorem cyclicWin_count_of_cutoff (k q c : ℕ) (target : Bool)
    (hpar : (k + q) % 2 = 0) (hq1 : 1 ≤ q) (hqk : q ≤ k) (hc_le : c ≤ k)
    (hc_par : decide ((c + 1) % 2 = 1) = !target)
    (val : ℕ → Bool)
    (hlo : ∀ t, 1 ≤ t → t ≤ c → decide (t % 2 = 1) = target → val t = true)
    (hhi : ∀ t, c < t → t ≤ k → decide (t % 2 = 1) = !target → val t = false) :
    (k + q) / 2 ≤ (Finset.univ.filter fun i : Fin k =>
      let t₀ := decide (cyclicWinIdx k q (i.val + 1) 0 % 2 = 1)
      altEval t₀ (fun s : Fin q => val (cyclicWinIdx k q (i.val + 1) s.val)) = target).card := by
  have hwin_eval : ∀ (i : Fin k) (s : Fin q),
      altType (decide (cyclicWinIdx k q (i.val + 1) 0 % 2 = 1)) s.val =
        decide (cyclicWinIdx k q (i.val + 1) s.val % 2 = 1) :=
    fun i s => altType_cyclicWinIdx_sameParity hpar hq1 (by omega) s.isLt
  by_cases hc0 : c = 0
  · -- Special case c = 0: every non-target mark in [1..k] is false, and 1 is non-target!
    have h1_nt : decide (1 % 2 = 1) = !target := by simpa [hc0] using hc_par
    have ht_false : target = false := by cases target <;> simp at h1_nt ⊢
    let G := Finset.univ.filter fun i : Fin k =>
      (i.val + 1 ≤ k - q + 1 ∧ (i.val + 1) % 2 = 1) ∨ k - q + 2 ≤ i.val + 1
    have hsub : G ⊆ Finset.univ.filter fun i : Fin k =>
        let t₀ := decide (cyclicWinIdx k q (i.val + 1) 0 % 2 = 1)
        altEval t₀ (fun s : Fin q => val (cyclicWinIdx k q (i.val + 1) s.val)) = target := by
      intro i hi
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine altEval_eq_of_no_opp _ _ target ?_ ?_
      · rw [ht_false]; simp only [Bool.not_false, cyclicWinIdx]
        rcases hi with ⟨hle, hodd⟩ | hgt
        · simp only [show i.val + 1 + q - 1 ≤ k by omega, ↓reduceIte, add_zero]
          exact decide_eq_true hodd
        · simp only [show ¬ (i.val + 1 + q - 1 ≤ k) by omega,
            show 0 < i.val + 1 + q - 1 - k by omega, ↓reduceIte, zero_add]
          decide
      · intro s hs_t
        rw [hwin_eval i s] at hs_t
        have hrng := cyclicWinIdx_range (i := i.val + 1) hqk (by omega) s.isLt
        exact hhi _ (by omega) hrng.2 hs_t
    have hcard : G.card = (k + q) / 2 := by
      let A := Finset.univ.filter fun i : Fin k =>
        i.val + 1 ≤ k - q + 1 ∧ (i.val + 1) % 2 = 1
      let B := Finset.univ.filter fun i : Fin k => k - q + 2 ≤ i.val + 1
      have hAB : G = A ∪ B := by ext i; simp [G, A, B]
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hAB, Finset.card_union_of_disjoint hdisj]
      have hcA : A.card = (k - q) / 2 + 1 := by
        let g : Fin ((k - q) / 2 + 1) → Fin k := fun a => ⟨2 * a.val, by omega⟩
        symm; rw [← Fintype.card_fin ((k - q) / 2 + 1)]
        refine Finset.card_bij (fun a _ => g a) (fun a _ => ?_)
          (fun a₁ _ a₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega))
          (fun i hi => ?_)
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, g]; omega
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [g]; omega)⟩
      have hcB : B.card = q - 1 := by
        let g : Fin (q - 1) → Fin k := fun a => ⟨k - q + 1 + a.val, by omega⟩
        symm; rw [← Fintype.card_fin (q - 1)]
        refine Finset.card_bij (fun a _ => g a) (fun a _ => ?_)
          (fun a₁ _ a₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega))
          (fun i hi => ?_)
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, g]; omega
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val - (k - q + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [g]; omega)⟩
      rw [hcA, hcB]; omega
    exact hcard.ge.trans (Finset.card_le_card hsub)
  · -- General case 1 ≤ c ≤ k: c has type target!
    have hc1 : 1 ≤ c := by omega
    have hc_type : decide (c % 2 = 1) = target := by
      cases target <;> simp only [Bool.not_false, Bool.not_true, decide_eq_true_eq,
        decide_eq_false_iff_not] at hc_par ⊢ <;> omega
    -- Good windows:
    -- T1: c ∈ I_i (q windows)
    -- T2: i + q - 1 < c ∧ (i + q - 1) has type target
    -- T3: c + 1 ≤ i ∧ (i + q - 1 ≤ k ∨ i + q - 1 - k < c) ∧ i has type !target
    let T1 := Finset.univ.filter fun i : Fin k =>
      ∃ s : Fin q, cyclicWinIdx k q (i.val + 1) s.val = c
    let T2 := Finset.univ.filter fun i : Fin k =>
      i.val + 1 + q - 1 < c ∧ decide ((i.val + 1 + q - 1) % 2 = 1) = target
    let T3 := Finset.univ.filter fun i : Fin k =>
      c + 1 ≤ i.val + 1 ∧ i.val + 1 + q - 1 < c + k ∧
        decide ((i.val + 1) % 2 = 1) = !target
    have hsub : T1 ∪ T2 ∪ T3 ⊆ Finset.univ.filter fun i : Fin k =>
        let t₀ := decide (cyclicWinIdx k q (i.val + 1) 0 % 2 = 1)
        altEval t₀ (fun s : Fin q => val (cyclicWinIdx k q (i.val + 1) s.val)) = target := by
      intro i hi
      simp only [Finset.mem_union, T1, T2, T3, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi ⊢
      rcases hi with (⟨s₀, hs₀⟩ | ⟨hlt, hty⟩) | ⟨hge, hlt, hty⟩
      · refine altEval_eq_of_hit _ _ target s₀ ?_ ?_ ?_
        · rw [hwin_eval i s₀, hs₀]; exact hc_type
        · rw [hs₀]; exact hlo c hc1 le_rfl hc_type
        · intro s hs_gt hs_t
          rw [hwin_eval i s] at hs_t
          have hgt : c < cyclicWinIdx k q (i.val + 1) s.val := by
            rw [← hs₀]
            exact cyclicWinIdx_strictMono (i := i.val + 1) hqk (by omega) hs_gt
          exact hhi _ hgt (cyclicWinIdx_range (i := i.val + 1) hqk (by omega) s.isLt).2 hs_t
      · let s₀ : Fin q := ⟨q - 1, by omega⟩
        have hidx : cyclicWinIdx k q (i.val + 1) s₀.val = i.val + 1 + q - 1 := by
          unfold cyclicWinIdx; simp only [show i.val + 1 + q - 1 ≤ k by omega, ↓reduceIte, s₀]
          omega
        refine altEval_eq_of_hit _ _ target s₀ ?_ ?_ ?_
        · rw [hwin_eval i s₀, hidx]; exact hty
        · rw [hidx]; exact hlo _ (by omega) (by omega) hty
        · intro s hs_gt; dsimp [s₀] at hs_gt; omega
      · by_cases hwrap : i.val + 1 + q - 1 ≤ k
        · refine altEval_eq_of_no_opp _ _ target ?_ ?_
          · unfold cyclicWinIdx; simp only [hwrap, ↓reduceIte, add_zero]; exact hty
          · intro s hs_t
            rw [hwin_eval i s] at hs_t
            have hgt : c < cyclicWinIdx k q (i.val + 1) s.val := by
              unfold cyclicWinIdx; simp only [hwrap, ↓reduceIte]; omega
            exact hhi _ hgt (cyclicWinIdx_range (i := i.val + 1) hqk (by omega) s.isLt).2 hs_t
        · have hr_type : decide ((i.val + 1 + q - 1 - k) % 2 = 1) = target := by
            have hr_opp : (i.val + 1 + q - 1 - k) % 2 ≠ (i.val + 1) % 2 := by omega
            cases target <;> simp only [Bool.not_false, Bool.not_true, decide_eq_true_eq,
              decide_eq_false_iff_not] at hty ⊢ <;> omega
          have hr1 : 1 ≤ i.val + 1 + q - 1 - k := by omega
          let s₀ : Fin q := ⟨i.val + 1 + q - 1 - k - 1, by omega⟩
          have hidx : cyclicWinIdx k q (i.val + 1) s₀.val = i.val + 1 + q - 1 - k := by
            unfold cyclicWinIdx
            simp only [hwrap, s₀, show i.val + 1 + q - 1 - k - 1 < i.val + 1 + q - 1 - k by omega,
              ↓reduceIte]; omega
          refine altEval_eq_of_hit _ _ target s₀ ?_ ?_ ?_
          · rw [hwin_eval i s₀, hidx]; exact hr_type
          · rw [hidx]; exact hlo _ hr1 (by omega) hr_type
          · intro s hs_gt hs_t
            rw [hwin_eval i s] at hs_t
            have hgt : c < cyclicWinIdx k q (i.val + 1) s.val := by
              unfold cyclicWinIdx
              have hnsr : ¬ (s.val < i.val + 1 + q - 1 - k) := by dsimp [s₀] at hs_gt; omega
              simp only [hwrap, hnsr, ↓reduceIte]; omega
            exact hhi _ hgt (cyclicWinIdx_range (i := i.val + 1) hqk (by omega) s.isLt).2 hs_t
    have hdisj12 : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [T1, T2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [mem_cyclicWin_iff hq1 (by omega) (by omega) hc1 hc_le] at h1
      split_ifs at h1 <;> omega
    have hdisj13 : Disjoint T1 T3 := by
      rw [Finset.disjoint_left]; intro i h1 h3
      simp only [T1, T3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h3
      rw [mem_cyclicWin_iff hq1 (by omega) (by omega) hc1 hc_le] at h1
      split_ifs at h1 <;> omega
    have hdisj23 : Disjoint T2 T3 := by
      rw [Finset.disjoint_left]; intro i h2 h3
      simp only [T2, T3, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3; omega
    have hT1 : T1.card = q := card_cyclic_contains k q c hq1 hqk hc1 hc_le
    have hT23 : (k - q) / 2 ≤ T2.card + T3.card := by
      -- Map a : Fin ((k - q) / 2) to (c + 1 + 2 * a) wrapped into [1..k]:
      -- unwrapped values land in T3, wrapped values land in T2.
      let f : Fin ((k - q) / 2) → Fin k := fun a =>
        if h : c + 1 + 2 * a.val ≤ k then
          ⟨c + 2 * a.val, by omega⟩
        else
          ⟨c + 2 * a.val - k, by omega⟩
      have hf_mem : ∀ a : Fin ((k - q) / 2), f a ∈ T2 ∪ T3 := by
        intro a
        simp only [Finset.mem_union, T2, T3, Finset.mem_filter, Finset.mem_univ, true_and, f]
        split_ifs with hle
        · refine Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
          have : (c + 2 * a.val + 1) % 2 = (c + 1) % 2 := by omega
          dsimp only; rw [this]; exact hc_par
        · refine Or.inl ⟨by dsimp only; omega, ?_⟩
          have : (c + 2 * a.val - k + 1 + q - 1) % 2 = c % 2 := by omega
          dsimp only; rw [this]; exact hc_type
      have hf_inj : Function.Injective f := by
        intro a₁ a₂ h
        have hv : (f a₁).val = (f a₂).val := congrArg Fin.val h
        dsimp only [f] at hv
        split_ifs at hv <;> (dsimp only at hv; ext; omega)
      have hcard_img : (k - q) / 2 ≤ (T2 ∪ T3).card := by
        calc (k - q) / 2 = (Finset.univ.image f).card := by
              rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
          _ ≤ (T2 ∪ T3).card := Finset.card_le_card fun x hx => by
              obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem a
      rwa [Finset.card_union_of_disjoint hdisj23] at hcard_img
    have htot : (k + q) / 2 ≤ (T1 ∪ T2 ∪ T3).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12, hT1]
      omega
    exact htot.trans (Finset.card_le_card hsub)

/-! ### Theorem 1(i) and Theorem 1(ii) Combinatorial Window Counts -/

private theorem exists_max_odd_mark (k : ℕ) (hk : 1 ≤ k) (f : ℕ → ℝ) (a : ℝ) (h1 : f 1 ≤ a) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ j % 2 = 1 ∧ f j ≤ a ∧
      ∀ t, j < t → t ≤ k → t % 2 = 1 → a < f t := by
  let S := Finset.univ.filter fun t : Fin k => (t.val + 1) % 2 = 1 ∧ f (t.val + 1) ≤ a
  have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h1⟩⟩
  let j := (S.max' hS_ne).val + 1
  have hj_mem := Finset.max'_mem S hS_ne
  refine ⟨j, by omega, by omega, (Finset.mem_filter.mp hj_mem).2.1,
    (Finset.mem_filter.mp hj_mem).2.2, fun t hjt htk htodd => ?_⟩
  by_contra hge; push Not at hge
  have hmem : (⟨t - 1, by omega⟩ : Fin k) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using hge⟩
  have hle : t - 1 ≤ (S.max' hS_ne).val := Finset.le_max' S _ hmem; omega

/-- **Combinatorial window count for odd `k`, odd `q`** (Theorem 1(i), Sections 3.1.1 & 3.1.3; also
reused for Case 1 of Theorem 1(ii) with odd `q`): with marks `γ_i = (i - (k+1)/2) Δ`, at least
`(k + q) / 2` of the `k` cyclic `q`-windows output the correct answer `ans`. -/
theorem odd_k_odd_q_window_count (k q : ℕ) (hk : Odd k) (hq : Odd q) (hq1 : 1 ≤ q) (hqk : q ≤ k)
    {β Δ a b : ℝ} (hΔ : 0 < Δ) (hb_lo : -β ≤ b) (hb_hi : b ≤ β)
    (hβ : β ≤ (((k + 1) / 2 : ℕ) : ℝ) * Δ)
    (ans : Bool) (hgap : if ans then a - b > Δ else b - a > Δ) :
    (k + q) / 2 ≤ (Finset.univ.filter fun i : Fin k =>
      let t₀ := decide (cyclicWinIdx k q (i.val + 1) 0 % 2 = 1)
      let evalAns : Fin q → Bool := fun s =>
        let idx := cyclicWinIdx k q (i.val + 1) s.val
        let γ : ℝ := ((idx : ℝ) - (((k + 1) / 2 : ℕ) : ℝ)) * Δ
        if idx % 2 = 1 then decide (a ≥ γ) else decide (b ≥ γ)
      altEval t₀ evalAns = ans).card := by
  have hk_odd : k % 2 = 1 := Nat.odd_iff.mp hk
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hq
  have hpar : (k + q) % 2 = 0 := by omega
  let γ : ℕ → ℝ := fun t => ((t : ℝ) - (((k + 1) / 2 : ℕ) : ℝ)) * Δ
  let val : ℕ → Bool := fun t => if t % 2 = 1 then decide (a ≥ γ t) else decide (b ≥ γ t)
  have hγ_step : ∀ t : ℕ, γ (t + 1) = γ t + Δ := fun t => by dsimp only [γ]; push_cast; ring
  have hγ_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → γ t₁ ≤ γ t₂ := fun h => by
    dsimp only [γ]; exact mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr h) _) hΔ.le
  have hγ1_lo : γ 1 - (-β) ≤ Δ := by
    dsimp only [γ]
    have : (1 : ℝ) ≤ (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (k + 1) / 2)
    nlinarith
  have hγk_hi : β - γ k ≤ Δ := by
    dsimp only [γ]
    have hdiv : 2 * ((k + 1) / 2) = k + 1 := by omega
    have hdivR : 2 * (((k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hdiv
    nlinarith
  cases ans
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgap
    have ha_lt_k : a < γ k := by linarith
    let S := Finset.univ.filter fun t : Fin k => (t.val + 1) % 2 = 1 ∧ a < γ (t.val + 1)
    have hS_ne : S.Nonempty := ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp only; omega,
        by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using ha_lt_k⟩⟩
    let j := (S.min' hS_ne).val + 1
    have hj_mem := Finset.min'_mem S hS_ne
    have hj_odd : j % 2 = 1 := (Finset.mem_filter.mp hj_mem).2.1
    have hj_lt : a < γ j := (Finset.mem_filter.mp hj_mem).2.2
    have hj_lek : j ≤ k := by omega
    have hj_min : ∀ t, 1 ≤ t → t < j → t % 2 = 1 → γ t ≤ a := by
      intro t ht1 htj htodd
      by_contra hlt; push Not at hlt
      have hmem : (⟨t - 1, by omega⟩ : Fin k) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by simpa [Nat.sub_add_cancel ht1] using hlt⟩
      have hle : (S.min' hS_ne).val ≤ t - 1 := Finset.min'_le S _ hmem; omega
    refine cyclicWin_count_of_cutoff k q (j - 1) false hpar hq1 hqk (by omega)
      (by simp [show j - 1 + 1 = j by omega, hj_odd]) val ?_ ?_
    · intro t ht1 htle ht_ev
      have hne1 : t % 2 ≠ 1 := by simpa using ht_ev
      have hj3 : 3 ≤ j := by omega
      have ha_ge := hj_min (j - 2) (by omega) (by omega) (by omega)
      have hb_gt : γ (j - 1) < b := by
        have hstep := hγ_step (j - 2); rw [show j - 2 + 1 = j - 1 by omega] at hstep; linarith
      simp only [val, hne1, ↓reduceIte, decide_eq_true_eq]
      exact (hγ_mono htle).trans hb_gt.le
    · intro t htgt _ ht_odd
      have h1 : t % 2 = 1 := by simpa using ht_odd
      simp only [val, h1, ↓reduceIte, decide_eq_false_iff_not, not_le]
      exact lt_of_lt_of_le hj_lt (hγ_mono (by omega))
  · simp only [↓reduceIte] at hgap
    have ha_gt_1 : γ 1 < a := by linarith
    obtain ⟨j, _, hj_lek, hj_odd, hj_le, hj_max⟩ := exists_max_odd_mark k (by omega) γ a ha_gt_1.le
    refine cyclicWin_count_of_cutoff k q j true hpar hq1 hqk hj_lek
      (by simp [show (j + 1) % 2 ≠ 1 by omega]) val ?_ ?_
    · intro t _ htle ht_odd
      have h1 : t % 2 = 1 := by simpa using ht_odd
      simp only [val, h1, ↓reduceIte, decide_eq_true_eq]
      exact (hγ_mono htle).trans hj_le
    · intro t htgt htk ht_ev
      have hne1 : t % 2 ≠ 1 := by simpa using ht_ev
      have hjp2_le : j + 2 ≤ k := by omega
      have ha_lt := hj_max (j + 2) (by omega) hjp2_le (by omega)
      have hb_lt : b < γ (j + 1) := by have := hγ_step (j + 1); linarith
      simp only [val, hne1, ↓reduceIte, decide_eq_false_iff_not, not_le]
      exact lt_of_lt_of_le hb_lt (hγ_mono (by omega))

/-- **Combinatorial window count for even `k`, even `q`** (Theorem 1(ii), even `q`): using the `k`
cyclic `q`-windows over the `ζ`-marks `ζ_t = -β + t Δ`, at least `(k + q) / 2` of the `k` windows
output the correct answer `ans`. -/
theorem even_k_even_q_window_count (k q : ℕ) (hk : Even k) (hq : Even q) (hq1 : 1 ≤ q)
    (hqk : q ≤ k) {α β Δ a b : ℝ} (hΔ : 0 < Δ) (hsum : α + β = ((k : ℝ) + 1) * Δ)
    (ha_hi : a ≤ α) (hb_lo : -β ≤ b)
    (ans : Bool) (hgap : if ans then a - b > Δ else b - a > Δ) :
    (k + q) / 2 ≤ (Finset.univ.filter fun i : Fin k =>
      let t₀ := decide (cyclicWinIdx k q (i.val + 1) 0 % 2 = 1)
      let evalAns : Fin q → Bool := fun s =>
        let idx := cyclicWinIdx k q (i.val + 1) s.val
        let ζ : ℝ := -β + (idx : ℝ) * Δ
        if idx % 2 = 1 then decide (a ≥ ζ) else decide (b ≥ ζ)
      altEval t₀ evalAns = ans).card := by
  have hk_ev : k % 2 = 0 := Nat.even_iff.mp hk
  have hq_ev : q % 2 = 0 := Nat.even_iff.mp hq
  have hpar : (k + q) % 2 = 0 := by omega
  let ζ : ℕ → ℝ := fun t => -β + (t : ℝ) * Δ
  let val : ℕ → Bool := fun t => if t % 2 = 1 then decide (a ≥ ζ t) else decide (b ≥ ζ t)
  have hζ_step : ∀ t : ℕ, ζ (t + 1) = ζ t + Δ := fun t => by dsimp only [ζ]; push_cast; ring
  have hζ_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ζ t₁ ≤ ζ t₂ := fun h => by
    dsimp only [ζ]; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h) hΔ.le]
  have hα_ζk : α - ζ k = Δ := by dsimp only [ζ]; linarith
  cases ans
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgap
    let S := Finset.univ.filter fun t : Fin k => (t.val + 1) % 2 = 1 ∧ a < ζ (t.val + 1)
    by_cases hS : S.Nonempty
    · let j := (S.min' hS).val + 1
      have hj_mem := Finset.min'_mem S hS
      have hj_odd : j % 2 = 1 := (Finset.mem_filter.mp hj_mem).2.1
      have hj_lt : a < ζ j := (Finset.mem_filter.mp hj_mem).2.2
      have hj_min : ∀ t, 1 ≤ t → t < j → t % 2 = 1 → ζ t ≤ a := by
        intro t ht1 htj htodd
        by_contra hlt; push Not at hlt
        have hmem : (⟨t - 1, by omega⟩ : Fin k) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, by simpa [Nat.sub_add_cancel ht1] using hlt⟩
        have hle : (S.min' hS).val ≤ t - 1 := Finset.min'_le S _ hmem; omega
      refine cyclicWin_count_of_cutoff k q (j - 1) false hpar hq1 hqk (by omega)
        (by simp [show j - 1 + 1 = j by omega, hj_odd]) val ?_ ?_
      · intro t _ htle ht_ev
        have hne1 : t % 2 ≠ 1 := by simpa using ht_ev
        have ha_ge := hj_min (j - 2) (by omega) (by omega) (by omega)
        have hb_gt : ζ (j - 1) < b := by
          have := hζ_step (j - 2); rw [show j - 2 + 1 = j - 1 by omega] at this; linarith
        simp only [val, hne1, ↓reduceIte, decide_eq_true_eq]
        exact (hζ_mono htle).trans hb_gt.le
      · intro t htgt _ ht_odd
        have h1 : t % 2 = 1 := by simpa using ht_odd
        simp only [val, h1, ↓reduceIte, decide_eq_false_iff_not, not_le]
        exact lt_of_lt_of_le hj_lt (hζ_mono (by omega))
    · -- S empty: all odd marks ≤ k - 1 satisfy a ≥ ζ t, so b > ζ k ⇒ cutoff c = k!
      have ha_km1 : ζ (k - 1) ≤ a := by
        by_contra hlt; push Not at hlt
        exact hS ⟨⟨k - 2, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp only; omega,
            by simpa [show k - 2 + 1 = k - 1 by omega] using hlt⟩⟩
      have hb_gt_k : ζ k < b := by
        have := hζ_step (k - 1); rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this; linarith
      refine cyclicWin_count_of_cutoff k q k false hpar hq1 hqk le_rfl
        (by simp [show (k + 1) % 2 = 1 by omega]) val ?_ ?_
      · intro t _ htle ht_ev
        have hne1 : t % 2 ≠ 1 := by simpa using ht_ev
        simp only [val, hne1, ↓reduceIte, decide_eq_true_eq]
        exact (hζ_mono htle).trans hb_gt_k.le
      · intro t htgt htk; omega
  · simp only [↓reduceIte] at hgap
    have ha_gt_1 : ζ 1 < a := by simp only [ζ, Nat.cast_one, one_mul]; linarith
    obtain ⟨j, _, hj_lek, hj_odd, hj_le, hj_max⟩ := exists_max_odd_mark k (by omega) ζ a ha_gt_1.le
    have hj_ltk : j < k := by omega
    have hb_lt_jp1 : b < ζ (j + 1) := by
      by_cases hjm : j = k - 1
      · rw [show j + 1 = k by omega]; linarith
      · have ha_lt := hj_max (j + 2) (by omega) (by omega) (by omega)
        have := hζ_step (j + 1); linarith
    refine cyclicWin_count_of_cutoff k q j true hpar hq1 hqk hj_ltk.le
      (by simp [show (j + 1) % 2 ≠ 1 by omega]) val ?_ ?_
    · intro t _ htle ht_odd
      have h1 : t % 2 = 1 := by simpa using ht_odd
      simp only [val, h1, ↓reduceIte, decide_eq_true_eq]
      exact (hζ_mono htle).trans hj_le
    · intro t htgt _ ht_ev
      have hne1 : t % 2 ≠ 1 := by simpa using ht_ev
      simp only [val, hne1, ↓reduceIte, decide_eq_false_iff_not, not_le]
      exact lt_of_lt_of_le hb_lt_jp1 (hζ_mono (by omega))

/-! ### Cross-Wrapped `(ζ, η)` Windows for Even `k`, Odd `q` (Case 2: `α - β < Δ`) -/

/-- Cross-wrapped window entry `(useEta, idx)` for even `k`, odd `q` (`1 ≤ q < k`), indexed by
`tag : Bool` (`false` = `Z`-family starting in `ζ`, `true` = `H`-family starting in `η`),
`i ∈ {1, ..., k}`, and `s : Fin q`. -/
def crossWinEntry (k q : ℕ) (tag : Bool) (i s : ℕ) : Bool × ℕ :=
  if i + q - 1 ≤ k then
    (tag, i + s)
  else if s < i + q - 1 - k then
    (!tag, s + 1)
  else
    (tag, i + (s - (i + q - 1 - k)))

/-- Whether entry `(useEta, idx)` is an `a`-mark (`true`) or `b`-mark (`false`). -/
def crossWinIsA (e : Bool × ℕ) : Bool :=
  if e.1 then decide (e.2 % 2 = 0) else decide (e.2 % 2 = 1)

private theorem crossWinIsA_not (tag : Bool) (t : ℕ) :
    crossWinIsA (!tag, t) = !crossWinIsA (tag, t) := by
  cases tag <;> simp only [crossWinIsA, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] <;> by_cases h : t % 2 = 0 <;> simp [h, show (t % 2 = 1) ↔ ¬ (t % 2 = 0) by omega]

private theorem crossWinEntry_alt {k q : ℕ} (hk : k % 2 = 0) (hq : q % 2 = 1)
    (tag : Bool) {i s : ℕ} (hi1 : 1 ≤ i) :
    altType (crossWinIsA (crossWinEntry k q tag i 0)) s =
      crossWinIsA (crossWinEntry k q tag i s) := by
  unfold altType crossWinIsA crossWinEntry
  by_cases hwrap : i + q - 1 ≤ k
  · simp only [hwrap, ↓reduceIte, add_zero]
    cases tag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      by_cases hs2 : s % 2 = 0 <;> by_cases hi2 : i % 2 = 0 <;>
      simp only [hs2, hi2, ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false] <;>
      (try simp only [show (i % 2 = 1) ↔ ¬ (i % 2 = 0) by omega, hi2,
        not_false_eq_true, decide_true, Bool.not_true]) <;>
      (try exact (decide_eq_true (by omega)).symm) <;>
      exact (decide_eq_false (by omega)).symm
  · simp only [hwrap, ↓reduceIte, show 0 < i + q - 1 - k by omega, zero_add]
    cases tag <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      by_cases hs2 : s % 2 = 0 <;> by_cases hsr : s < i + q - 1 - k <;>
      simp only [hs2, hsr, ↓reduceIte, decide_true, Bool.not_true] <;>
      (try exact (decide_eq_true (by omega)).symm) <;>
      exact (decide_eq_false (by omega)).symm

/-- Universal counting lemma for the `2k` cross-wrapped `(ζ, η)` windows when `k` is even and
`q` is odd (`1 ≤ q < k`): given cutoffs `c : Bool → ℕ` with `c hiTag = p` and `c (!hiTag) = p - 1`
(`1 ≤ p ≤ k`) satisfying the monotonicity and boundary-parity conditions, at least `k + q` of the
`2k` windows output `target`. -/
private theorem crossWin_count_of_cutoffs (k q p : ℕ) (target hiTag : Bool)
    (hk : k % 2 = 0) (hq : q % 2 = 1) (hq1 : 1 ≤ q) (hqk : q < k)
    (hp1 : 1 ≤ p) (hpk : p ≤ k)
    (c : Bool → ℕ) (hc_hi : c hiTag = p) (hc_lo : c (!hiTag) = p - 1)
    (hc_par : ∀ tag, crossWinIsA (tag, c tag + 1) = !target)
    (val : Bool → ℕ → Bool)
    (hlo : ∀ tag t, 1 ≤ t → t ≤ c tag → crossWinIsA (tag, t) = target → val tag t = true)
    (hhi : ∀ tag t, c tag < t → t ≤ k → crossWinIsA (tag, t) = !target → val tag t = false) :
    k + q ≤ (Finset.univ.filter fun w : Bool × Fin k =>
      let t₀ := crossWinIsA (crossWinEntry k q w.1 (w.2.val + 1) 0)
      altEval t₀ (fun s : Fin q =>
        let e := crossWinEntry k q w.1 (w.2.val + 1) s.val
        val e.1 e.2) = target).card := by
  have hwin_eval : ∀ (tag : Bool) (i : Fin k) (s : Fin q),
      altType (crossWinIsA (crossWinEntry k q tag (i.val + 1) 0)) s.val =
        crossWinIsA (crossWinEntry k q tag (i.val + 1) s.val) :=
    fun tag i s => crossWinEntry_alt hk hq tag (by omega)
  have hc_type : ∀ tag, 1 ≤ c tag → crossWinIsA (tag, c tag) = target := by
    intro tag hct
    have h1 := hc_par tag
    cases tag <;> simp only [crossWinIsA, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
      cases target <;> simp only [Bool.not_false, Bool.not_true, decide_eq_true_eq,
        decide_eq_false_iff_not] at h1 ⊢ <;> omega
  let good : Bool → Fin k → Prop := fun tag i =>
    let t₀ := crossWinIsA (crossWinEntry k q tag (i.val + 1) 0)
    altEval t₀ (fun s : Fin q =>
      let e := crossWinEntry k q tag (i.val + 1) s.val
      val e.1 e.2) = target
  -- Sufficient conditions for `good tag i` (unified for BOTH tags!)
  have hgood_unwrapped_hit : ∀ tag (i : Fin k), i.val + 1 + q - 1 ≤ k →
      i.val + 1 ≤ c tag → c tag ≤ i.val + 1 + q - 1 → good tag i := by
    intro tag i hwrap h1 h2
    have hct : 1 ≤ c tag := by omega
    let s₀ : Fin q := ⟨c tag - (i.val + 1), by omega⟩
    refine altEval_eq_of_hit _ _ target s₀ ?_ ?_ ?_
    · rw [hwin_eval tag i s₀]
      simp only [crossWinEntry, hwrap, ↓reduceIte, s₀,
        show i.val + 1 + (c tag - (i.val + 1)) = c tag by omega]
      exact hc_type tag hct
    · simp only [crossWinEntry, hwrap, ↓reduceIte, s₀,
        show i.val + 1 + (c tag - (i.val + 1)) = c tag by omega]
      exact hlo tag (c tag) hct le_rfl (hc_type tag hct)
    · intro s hs_gt hs_t
      rw [hwin_eval tag i s] at hs_t
      simp only [crossWinEntry, hwrap, ↓reduceIte] at hs_t ⊢
      exact hhi tag _ (by dsimp [s₀] at hs_gt; omega) (by omega) hs_t
  have hgood_unwrapped_last : ∀ tag (i : Fin k), i.val + 1 + q - 1 ≤ k →
      i.val + 1 + q - 1 ≤ c tag → crossWinIsA (tag, i.val + 1 + q - 1) = target → good tag i := by
    intro tag i hwrap hle hty
    let s₀ : Fin q := ⟨q - 1, by omega⟩
    refine altEval_eq_of_hit _ _ target s₀ ?_ ?_ ?_
    · rw [hwin_eval tag i s₀]
      simp only [crossWinEntry, hwrap, ↓reduceIte, s₀,
        show i.val + 1 + (q - 1) = i.val + 1 + q - 1 by omega]
      exact hty
    · simp only [crossWinEntry, hwrap, ↓reduceIte, s₀,
        show i.val + 1 + (q - 1) = i.val + 1 + q - 1 by omega]
      exact hlo tag _ (by omega) hle hty
    · intro s hs_gt; dsimp [s₀] at hs_gt; omega
  have hgood_unwrapped_start : ∀ tag (i : Fin k), i.val + 1 + q - 1 ≤ k →
      c tag < i.val + 1 → crossWinIsA (tag, i.val + 1) = !target → good tag i := by
    intro tag i hwrap hgt hty
    refine altEval_eq_of_no_opp _ _ target ?_ ?_
    · simp only [crossWinEntry, hwrap, ↓reduceIte, add_zero]; exact hty
    · intro s hs_t
      rw [hwin_eval tag i s] at hs_t
      simp only [crossWinEntry, hwrap, ↓reduceIte] at hs_t ⊢
      exact hhi tag _ (by omega) (by omega) hs_t
  have hgood_wrapped_suf : ∀ tag (i : Fin k), ¬ (i.val + 1 + q - 1 ≤ k) →
      i.val + 1 ≤ c tag → good tag i := by
    intro tag i hwrap h1
    have hct : 1 ≤ c tag := by omega
    have hck : c tag ≤ k := by
      cases eq_or_ne tag hiTag with
      | inl h => rw [h, hc_hi]; exact hpk
      | inr h =>
        have : tag = !hiTag := by cases tag <;> cases hiTag <;> simp_all
        rw [this, hc_lo]; omega
    let s₀ : Fin q := ⟨(i.val + 1 + q - 1 - k) + (c tag - (i.val + 1)), by omega⟩
    have hns0 : ¬ (s₀.val < i.val + 1 + q - 1 - k) := by dsimp [s₀]; omega
    have hval_s0 : i.val + 1 + (s₀.val - (i.val + 1 + q - 1 - k)) = c tag := by dsimp [s₀]; omega
    refine altEval_eq_of_hit _ _ target s₀ ?_ ?_ ?_
    · rw [hwin_eval tag i s₀]
      simp only [crossWinEntry, hwrap, hns0, ↓reduceIte, hval_s0]
      exact hc_type tag hct
    · simp only [crossWinEntry, hwrap, hns0, ↓reduceIte, hval_s0]
      exact hlo tag (c tag) hct le_rfl (hc_type tag hct)
    · intro s hs_gt hs_t
      rw [hwin_eval tag i s] at hs_t
      have hnsr : ¬ (s.val < i.val + 1 + q - 1 - k) := by dsimp [s₀] at hs_gt; omega
      simp only [crossWinEntry, hwrap, hnsr, ↓reduceIte] at hs_t ⊢
      exact hhi tag _ (by dsimp [s₀] at hs_gt; omega) (by omega) hs_t
  have hgood_wrapped_pre : ∀ tag (i : Fin k), ¬ (i.val + 1 + q - 1 ≤ k) →
      c tag < i.val + 1 → c (!tag) ≤ i.val + 1 + q - 1 - k → good tag i := by
    intro tag i hwrap hgt hrge
    by_cases hc0 : c (!tag) = 0
    · refine altEval_eq_of_no_opp _ _ target ?_ ?_
      · simp only [crossWinEntry, hwrap, show 0 < i.val + 1 + q - 1 - k by omega,
          ↓reduceIte, zero_add]
        simpa [hc0] using hc_par (!tag)
      · intro s hs_t
        rw [hwin_eval tag i s] at hs_t
        simp only [crossWinEntry, hwrap, ↓reduceIte] at hs_t ⊢
        split_ifs at hs_t ⊢ with hsr
        · exact hhi (!tag) _ (by omega) (by omega) hs_t
        · exact hhi tag _ (by omega) (by omega) hs_t
    · have hc1 : 1 ≤ c (!tag) := by omega
      let s₀ : Fin q := ⟨c (!tag) - 1, by omega⟩
      have hs0_r : s₀.val < i.val + 1 + q - 1 - k := by dsimp [s₀]; omega
      have hval_s0 : s₀.val + 1 = c (!tag) := by dsimp [s₀]; omega
      refine altEval_eq_of_hit _ _ target s₀ ?_ ?_ ?_
      · rw [hwin_eval tag i s₀]
        simp only [crossWinEntry, hwrap, hs0_r, ↓reduceIte, hval_s0]
        exact hc_type (!tag) hc1
      · simp only [crossWinEntry, hwrap, hs0_r, ↓reduceIte, hval_s0]
        exact hlo (!tag) _ hc1 le_rfl (hc_type (!tag) hc1)
      · intro s hs_gt hs_t
        rw [hwin_eval tag i s] at hs_t
        simp only [crossWinEntry, hwrap, ↓reduceIte] at hs_t ⊢
        split_ifs at hs_t ⊢ with hsr
        · exact hhi (!tag) _ (by dsimp [s₀] at hs_gt; omega) (by omega) hs_t
        · exact hhi tag _ (by omega) (by omega) hs_t
  have hgood_wrapped_pre_end : ∀ tag (i : Fin k), ¬ (i.val + 1 + q - 1 ≤ k) →
      c tag < i.val + 1 → i.val + 1 + q - 1 - k ≤ c (!tag) →
      crossWinIsA (!tag, i.val + 1 + q - 1 - k) = target → good tag i := by
    intro tag i hwrap hgt hrle hty
    have hr1 : 1 ≤ i.val + 1 + q - 1 - k := by omega
    let s₀ : Fin q := ⟨i.val + 1 + q - 1 - k - 1, by omega⟩
    have hs0_r : s₀.val < i.val + 1 + q - 1 - k := by dsimp [s₀]; omega
    have hval_s0 : s₀.val + 1 = i.val + 1 + q - 1 - k := by dsimp [s₀]; omega
    refine altEval_eq_of_hit _ _ target s₀ ?_ ?_ ?_
    · rw [hwin_eval tag i s₀]
      simp only [crossWinEntry, hwrap, hs0_r, ↓reduceIte, hval_s0]; exact hty
    · simp only [crossWinEntry, hwrap, hs0_r, ↓reduceIte, hval_s0]
      exact hlo (!tag) _ hr1 hrle hty
    · intro s hs_gt hs_t
      rw [hwin_eval tag i s] at hs_t
      have hnsr : ¬ (s.val < i.val + 1 + q - 1 - k) := by dsimp [s₀] at hs_gt; omega
      simp only [crossWinEntry, hwrap, hnsr, ↓reduceIte] at hs_t ⊢
      exact hhi tag _ (by omega) (by omega) hs_t
  -- Verify: BOTH tags work when p ∈ cyclicWin(i), and AT LEAST ONE tag works for every i!
  have hboth : ∀ i : Fin k, (∃ s : Fin q, cyclicWinIdx k q (i.val + 1) s.val = p) →
      good hiTag i ∧ good (!hiTag) i := by
    intro i hhit
    rw [mem_cyclicWin_iff hq1 (by omega) (by omega) hp1 hpk] at hhit
    by_cases hwrap : i.val + 1 + q - 1 ≤ k
    · simp only [hwrap, ↓reduceIte] at hhit
      refine ⟨hgood_unwrapped_hit hiTag i hwrap (by omega) (by omega), ?_⟩
      by_cases heq : i.val + 1 = p
      · refine hgood_unwrapped_start (!hiTag) i hwrap (by omega) ?_
        have := hc_par (!hiTag)
        rw [hc_lo, Nat.sub_add_cancel hp1] at this
        rwa [heq]
      · exact hgood_unwrapped_hit (!hiTag) i hwrap (by omega) (by omega)
    · simp only [hwrap, ↓reduceIte] at hhit
      rcases hhit with hrge | hile
      · exact ⟨hgood_wrapped_pre hiTag i hwrap (by omega) (by omega),
          hgood_wrapped_pre (!hiTag) i hwrap (by omega)
            (by simp only [Bool.not_not, hc_hi]; exact hrge)⟩
      · refine ⟨hgood_wrapped_suf hiTag i hwrap (by omega), ?_⟩
        by_cases heq : i.val + 1 = p
        · refine hgood_wrapped_pre_end (!hiTag) i hwrap (by omega)
            (by simp only [Bool.not_not, hc_hi]; omega) ?_
          have hpar_rp : (i.val + 1 + q - 1 - k) % 2 = p % 2 := by omega
          have htp : crossWinIsA (hiTag, p) = target := by
            have := hc_type hiTag (by omega); rwa [hc_hi] at this
          simpa only [Bool.not_not, crossWinIsA, hpar_rp] using htp
        · exact hgood_wrapped_suf (!hiTag) i hwrap (by omega)
  have hbool_flip : ∀ (x y : Bool), x ≠ y → (!x) = y := by decide
  have hall : ∀ i : Fin k, good hiTag i ∨ good (!hiTag) i := by
    intro i
    by_cases hhit : ∃ s : Fin q, cyclicWinIdx k q (i.val + 1) s.val = p
    · exact Or.inl (hboth i hhit).1
    · rw [mem_cyclicWin_iff hq1 (by omega) (by omega) hp1 hpk] at hhit
      by_cases hwrap : i.val + 1 + q - 1 ≤ k
      · simp only [hwrap, ↓reduceIte, not_and_or, not_le] at hhit
        rcases hhit with hgt | hlt
        · by_cases hty : crossWinIsA (hiTag, i.val + 1) = !target
          · exact Or.inl (hgood_unwrapped_start hiTag i hwrap (by omega) hty)
          · refine Or.inr (hgood_unwrapped_start (!hiTag) i hwrap (by omega) ?_)
            rw [crossWinIsA_not]
            exact hbool_flip _ _ hty
        · by_cases hty : crossWinIsA (hiTag, i.val + 1 + q - 1) = target
          · exact Or.inl (hgood_unwrapped_last hiTag i hwrap (by omega) hty)
          · refine Or.inr (hgood_unwrapped_last (!hiTag) i hwrap (by omega) ?_)
            rw [crossWinIsA_not]
            exact hbool_flip _ _ hty
      · simp only [hwrap, ↓reduceIte, not_or, not_le] at hhit
        by_cases hty : crossWinIsA (!hiTag, i.val + 1 + q - 1 - k) = target
        · exact Or.inl (hgood_wrapped_pre_end hiTag i hwrap (by omega) (by omega) hty)
        · refine Or.inr (hgood_wrapped_pre_end (!hiTag) i hwrap (by omega)
            (by simp only [Bool.not_not, hc_hi]; omega) ?_)
          rw [Bool.not_not]
          have hne : (!crossWinIsA (hiTag, i.val + 1 + q - 1 - k)) ≠ target := by
            rwa [← crossWinIsA_not]
          have heq := hbool_flip _ _ hne
          rwa [Bool.not_not] at heq
  -- Count on Bool × Fin k = |A| + |B| = |A ∪ B| + |A ∩ B| ≥ k + q!
  let Aset := Finset.univ.filter fun i : Fin k => good hiTag i
  let Bset := Finset.univ.filter fun i : Fin k => good (!hiTag) i
  have hcard_split : (Finset.univ.filter fun w : Bool × Fin k => good w.1 w.2).card =
      Aset.card + Bset.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    cases hiTag <;> simp [Aset, Bset, Finset.card_filter, add_comm]
  have hunion : Aset ∪ Bset = Finset.univ := by
    ext i; simp only [Aset, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; exact hall i
  let Pset := Finset.univ.filter fun i : Fin k =>
    ∃ s : Fin q, cyclicWinIdx k q (i.val + 1) s.val = p
  have hinter : Pset ⊆ Aset ∩ Bset := by
    intro i hi
    simp only [Pset, Aset, Bset, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    exact hboth i hi
  have hcu := Finset.card_union_add_card_inter Aset Bset
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcu
  have hPcard : Pset.card = q := card_cyclic_contains k q p hq1 hqk.le hp1 hpk
  have hle := Finset.card_le_card hinter
  rw [hcard_split]; omega

/-- **Combinatorial window count for even `k`, odd `q`, and `0 ≤ α - β < Δ`** (Theorem 1(ii),
odd `q`, Case 2): across the `2 * k` cross-wrapped `(ζ, η)` windows (`Bool × Fin k`), at least
`k + q` output the correct answer `ans`. -/
theorem even_k_odd_q_close_window_count (k q : ℕ) (hk : Even k) (hq : Odd q) (hq1 : 1 ≤ q)
    (hqk : q < k) {α β Δ a b : ℝ} (hΔ : 0 < Δ) (hsum : α + β = ((k : ℝ) + 1) * Δ)
    (hαβ : β ≤ α) (hclose : α - β < Δ)
    (ha_lo : -α ≤ a) (ha_hi : a ≤ α) (hb_lo : -β ≤ b) (hb_hi : b ≤ β)
    (ans : Bool) (hgap : if ans then a - b > Δ else b - a > Δ) :
    k + q ≤ (Finset.univ.filter fun w : Bool × Fin k =>
      let t₀ := crossWinIsA (crossWinEntry k q w.1 (w.2.val + 1) 0)
      let evalAns : Fin q → Bool := fun s =>
        let e := crossWinEntry k q w.1 (w.2.val + 1) s.val
        let mark : ℝ := (if e.1 then -α else -β) + (e.2 : ℝ) * Δ
        if crossWinIsA e then decide (a ≥ mark) else decide (b ≥ mark)
      altEval t₀ evalAns = ans).card := by
  have hk_ev : k % 2 = 0 := Nat.even_iff.mp hk
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hq
  let ζ : ℕ → ℝ := fun t => -β + (t : ℝ) * Δ
  let η : ℕ → ℝ := fun t => -α + (t : ℝ) * Δ
  let val : Bool → ℕ → Bool := fun tag t =>
    let mark : ℝ := (if tag then -α else -β) + (t : ℝ) * Δ
    if crossWinIsA (tag, t) then decide (a ≥ mark) else decide (b ≥ mark)
  have hζ_step : ∀ t : ℕ, ζ (t + 1) = ζ t + Δ := fun t => by dsimp only [ζ]; push_cast; ring
  have hη_step : ∀ t : ℕ, η (t + 1) = η t + Δ := fun t => by dsimp only [η]; push_cast; ring
  have hζ_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ζ t₁ ≤ ζ t₂ := fun h => by
    dsimp only [ζ]; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h) hΔ.le]
  have hη_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → η t₁ ≤ η t₂ := fun h => by
    dsimp only [η]; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h) hΔ.le]
  have hη_le_ζ : ∀ t : ℕ, η t ≤ ζ t := fun t => by dsimp only [η, ζ]; linarith
  have hζ_lt_η : ∀ t : ℕ, ζ t < η (t + 1) := fun t => by dsimp only [η, ζ]; push_cast; linarith
  have hα_ζk : α - ζ k = Δ := by dsimp only [ζ]; linarith
  have hβ_ηk : β - η k = Δ := by dsimp only [η]; linarith
  cases ans
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgap
    have ha_lt_ηk : a < η k := by linarith
    let S := Finset.univ.filter fun t : Fin k => (t.val + 1) % 2 = 0 ∧ a < η (t.val + 1)
    have hS_ne : S.Nonempty := ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp only; omega,
        by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using ha_lt_ηk⟩⟩
    let j := (S.min' hS_ne).val + 1
    have hj_mem := Finset.min'_mem S hS_ne
    have hj_ev : j % 2 = 0 := (Finset.mem_filter.mp hj_mem).2.1
    have hj_lt : a < η j := (Finset.mem_filter.mp hj_mem).2.2
    have hj_ge2 : 2 ≤ j := by omega
    have hj_lek : j ≤ k := by omega
    have hj_min : ∀ t, 1 ≤ t → t < j → t % 2 = 0 → η t ≤ a := by
      intro t ht1 htj htev
      by_contra hlt; push Not at hlt
      have hmem : (⟨t - 1, by omega⟩ : Fin k) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by simpa [Nat.sub_add_cancel ht1] using hlt⟩
      have hle : (S.min' hS_ne).val ≤ t - 1 := Finset.min'_le S _ hmem; omega
    have hb_gt_ηjm1 : η (j - 1) < b := by
      by_cases hj2 : j = 2
      · rw [hj2]; simp only [η, Nat.reduceSub, Nat.cast_one, one_mul]; linarith
      · have ha_ge := hj_min (j - 2) (by omega) (by omega) (by omega)
        have := hη_step (j - 2); rw [show j - 2 + 1 = j - 1 by omega] at this; linarith
    by_cases hA : a < ζ (j - 1)
    · -- Subcase A: c(true) = j - 1, c(false) = j - 2, pivot p = j - 1
      have hb_gt_ζjm2 : 4 ≤ j → ζ (j - 2) < b := by
        intro hj4
        have ha_ge := hj_min (j - 2) (by omega) (by omega) (by omega)
        have h1 := hζ_lt_η (j - 3); rw [show j - 3 + 1 = j - 2 by omega] at h1
        have h2 := hζ_step (j - 3); rw [show j - 3 + 1 = j - 2 by omega] at h2
        linarith
      refine crossWin_count_of_cutoffs k q (j - 1) false true hk_ev hq_odd hq1 hqk
        (by omega) (by omega) (fun tag => if tag then j - 1 else j - 2) rfl rfl ?_ val ?_ ?_
      · intro tag; cases tag <;> simp [crossWinIsA] <;> omega
      · intro tag t ht1 htle hty
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at htle
          have hj4 : 4 ≤ j := by omega
          simp only [val, hty, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          exact (hζ_mono htle).trans (hb_gt_ζjm2 hj4).le
        · simp only [↓reduceIte] at htle
          simp only [val, hty, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          exact (hη_mono htle).trans hb_gt_ηjm1.le
      · intro tag t htgt _ hty
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at htgt
          simp only [val, hty, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not, not_le]
          exact lt_of_lt_of_le hA (hζ_mono (by omega))
        · simp only [↓reduceIte] at htgt
          simp only [val, hty, Bool.not_false, ↓reduceIte, decide_eq_false_iff_not, not_le]
          exact lt_of_lt_of_le hj_lt (hη_mono (by omega))
    · -- Subcase B: ζ (j - 1) ≤ a ⇒ c(false) = j, c(true) = j - 1, pivot p = j
      push Not at hA
      have hb_gt_ζj : ζ j < b := by
        have := hζ_step (j - 1); rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this; linarith
      have ha_lt_ζjp1 : a < ζ (j + 1) := by
        have := hζ_step j; have := hη_le_ζ j; linarith
      refine crossWin_count_of_cutoffs k q j false false hk_ev hq_odd hq1 hqk
        (by omega) hj_lek (fun tag => if tag then j - 1 else j) rfl rfl ?_ val ?_ ?_
      · intro tag; cases tag <;> simp [crossWinIsA] <;> omega
      · intro tag t _ htle hty
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at htle
          simp only [val, hty, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          exact (hζ_mono htle).trans hb_gt_ζj.le
        · simp only [↓reduceIte] at htle
          simp only [val, hty, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          exact (hη_mono htle).trans hb_gt_ηjm1.le
      · intro tag t htgt _ hty
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at htgt
          simp only [val, hty, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not, not_le]
          exact lt_of_lt_of_le ha_lt_ζjp1 (hζ_mono (by omega))
        · simp only [↓reduceIte] at htgt
          simp only [val, hty, Bool.not_false, ↓reduceIte, decide_eq_false_iff_not, not_le]
          exact lt_of_lt_of_le hj_lt (hη_mono (by omega))
  · simp only [↓reduceIte] at hgap
    have ha_gt_ζ1 : ζ 1 < a := by simp only [ζ, Nat.cast_one, one_mul]; linarith
    obtain ⟨j, _, hj_lek, hj_odd, hj_le, hj_max⟩ := exists_max_odd_mark k (by omega) ζ a ha_gt_ζ1.le
    have hj_ltk : j < k := by omega
    have hb_lt_ζjp1 : b < ζ (j + 1) := by
      by_cases hjm : j = k - 1
      · rw [show j + 1 = k by omega]; linarith
      · have ha_lt := hj_max (j + 2) (by omega) (by omega) (by omega)
        have := hζ_step (j + 1); linarith
    have ha_ge_ηjm1 : η (j - 1) ≤ a :=
      (hη_le_ζ (j - 1)).trans ((hζ_mono (by omega : j - 1 ≤ j)).trans hj_le)
    by_cases hA : a < η (j + 1)
    · -- Subcase A: c(false) = j, c(true) = j - 1, pivot p = j
      have hb_lt_ηj : b < η j := by have := hη_step j; linarith
      refine crossWin_count_of_cutoffs k q j true false hk_ev hq_odd hq1 hqk
        (by omega) hj_ltk.le (fun tag => if tag then j - 1 else j) rfl rfl ?_ val ?_ ?_
      · intro tag; cases tag <;> simp [crossWinIsA] <;> omega
      · intro tag t _ htle hty
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at htle
          simp only [val, hty, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          exact (hζ_mono htle).trans hj_le
        · simp only [↓reduceIte] at htle
          simp only [val, hty, ↓reduceIte, decide_eq_true_eq]
          exact (hη_mono htle).trans ha_ge_ηjm1
      · intro tag t htgt _ hty
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at htgt
          simp only [val, hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not, not_le]
          exact lt_of_lt_of_le hb_lt_ζjp1 (hζ_mono (by omega))
        · simp only [↓reduceIte] at htgt
          simp only [val, hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not, not_le]
          exact lt_of_lt_of_le hb_lt_ηj (hη_mono (by omega))
    · -- Subcase B: η (j + 1) ≤ a ⇒ c(true) = j + 1, c(false) = j, pivot p = j + 1
      push Not at hA
      have hb_lt_ηjp2 : ∀ t, j + 2 ≤ t → t ≤ k → b < η t := by
        intro t ht htk
        have ha_lt := hj_max (j + 2) (by omega) (by omega) (by omega)
        have hlt3 : a < η (j + 3) := lt_trans ha_lt (hζ_lt_η (j + 2))
        have := hη_step (j + 2)
        exact lt_of_lt_of_le (by linarith : b < η (j + 2)) (hη_mono ht)
      refine crossWin_count_of_cutoffs k q (j + 1) true true hk_ev hq_odd hq1 hqk
        (by omega) (by omega) (fun tag => if tag then j + 1 else j) rfl rfl ?_ val ?_ ?_
      · intro tag; cases tag <;> simp [crossWinIsA] <;> omega
      · intro tag t _ htle hty
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at htle
          simp only [val, hty, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          exact (hζ_mono htle).trans hj_le
        · simp only [↓reduceIte] at htle
          simp only [val, hty, ↓reduceIte, decide_eq_true_eq]
          exact (hη_mono htle).trans hA
      · intro tag t htgt htk hty
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at htgt
          simp only [val, hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not, not_le]
          exact lt_of_lt_of_le hb_lt_ζjp1 (hζ_mono (by omega))
        · simp only [↓reduceIte] at htgt
          simp only [val, hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not, not_le]
          exact hb_lt_ηjp2 t (by omega) htk

end Papers.lipics_icalp_2019_96
