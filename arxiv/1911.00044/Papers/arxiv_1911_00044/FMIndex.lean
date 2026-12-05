module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Baier, Thomas Büchler, Enno Ohlebusch,
   Pascal Weber, "Edge minimization in de Bruijn graphs", arXiv:1911.00044,
   https://arxiv.org/abs/1911.00044. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_1911_00044.Algorithm1Complexity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm

/-!
# FM-Index Operations, `getIntervals`, and Boundary Bitvector `B` (`arXiv:1911.00044`, Section 4)

This module formalizes the FM-index primitives built on `Cslib.Algorithms.Lean.BurrowsWheeler`,
proves exact backward-search and `getIntervals` correctness (`main.tex:958-982, 1002-1008`),
constructs the LF-mapping permutation `lfPerm` (`Equiv.Perm (Fin S.length)`), and proves the
level-boundary bitvector `B` characterizations (Statements (1) and (2), `main.tex:984-1025`).

## Main definitions

* `cArray`, `bwtRank`, `alphabetList`, `backwardSearch`, `getIntervals`: FM-index backward-search
  and `getIntervals` primitives on `bwtLast S`.
* `lfPerm`: the LF-mapping as an explicit permutation `Equiv.Perm (Fin S.length)`.
* `levelBoundBitvec`: the 0-based boundary bitvector `B` marking all node right boundaries of
  level `k` in `RT(S)` (plus `0` and `|S|`).

## Main results

* `backwardSearch_eq_rtInterval`: backward search on `[rtLb S u, rtRb S u]` computes the exact
  `c :: u`-interval `[rtLb S (c :: u), rtRb S (c :: u)]`.
* `getIntervals_eq_weinerChars`: `getIntervals S (rtLb S u) (rtRb S u)` returns the exact sorted
  list of `(c, rtLb S (c :: u), rtRb S (c :: u))` for `c ∈ weinerChars S u`.
* `levelBoundBitvec_no_siblings_iff` (Statement (1)) and `levelBoundBitvec_rightmost_iff`
  (Statement (2)): sibling and rightmost-sibling tests in `O(1)` via `B`.
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler

variable {α : Type*} [LinearOrder α]

/-! ## FM-index primitives and `lfPerm` -/

/-- The `C`-array of `S`: number of occurrences in `bwtLast S` of characters strictly smaller than
`c` (`main.tex:960-962`). -/
def cArray (S : List α) (c : α) : ℕ :=
  (bwtLast S).countP (· < c)

/-- Rank query `rank_c(BWT, p)` in 0-based indexing: number of occurrences of `c` in the prefix
`(bwtLast S).take p` (`main.tex:966-967`). -/
def bwtRank (S : List α) (c : α) (p : ℕ) : ℕ :=
  ((bwtLast S).take p).count c

/-- Sorted list of distinct symbols occurring in `S` (alphabet `Σ` in alphabetical order). -/
def alphabetList (S : List α) : List α :=
  S.toFinset.sort (· ≤ ·)

/-- Single backward-search step (`main.tex:963-968`) in 0-based indexing: returns
`(C[c] + rank_c(BWT, lb), C[c] + rank_c(BWT, rb + 1) - 1)` when `c` occurs in `BWT[lb..rb]`. -/
def backwardSearch (S : List α) (lb rb : ℕ) (c : α) : Option (ℕ × ℕ) :=
  let r1 := bwtRank S c lb
  let r2 := bwtRank S c (rb + 1)
  if r1 < r2 then some (cArray S c + r1, cArray S c + r2 - 1) else none

/-- Generalized backward search `getIntervals(lb, rb)` (`main.tex:973-978`): returns the sorted list
of all `(c, i, j)` such that `c` occurs in `BWT[lb..rb]` and `[i, j]` is the backward-search
interval for `c`. -/
def getIntervals (S : List α) (lb rb : ℕ) : List (α × ℕ × ℕ) :=
  (alphabetList S).filterMap fun c =>
    (backwardSearch S lb rb c).map fun ij => (c, ij)

/-- `alphabetList S` is duplicate-free. -/
theorem alphabetList_nodup (S : List α) : (alphabetList S).Nodup :=
  Finset.sort_nodup S.toFinset (· ≤ ·)

/-- `alphabetList S` is strictly increasing. -/
theorem alphabetList_pairwise_lt (S : List α) : (alphabetList S).Pairwise (· < ·) := by
  have hle : (alphabetList S).Pairwise (· ≤ ·) := Finset.pairwise_sort S.toFinset (· ≤ ·)
  have hnd : (alphabetList S).Nodup := alphabetList_nodup S
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

/-- Membership in `alphabetList S` coincides with membership in `S`. -/
theorem mem_alphabetList_iff {S : List α} {c : α} : c ∈ alphabetList S ↔ c ∈ S := by
  simp [alphabetList]

/-- `alphabetList S` has length equal to `|RT_1(S)|`. -/
theorem length_alphabetList_eq_card_rtLevel_one {S : List α} (hS : IsNullTerminated S) :
    (alphabetList S).length = (rtLevel S 1).card := by
  have h1 : (alphabetList S).length = S.toFinset.card := Finset.length_sort (· ≤ ·)
  rw [h1]
  refine Finset.card_bij (fun c _ => [c]) ?_ ?_ ?_
  · intro c hc
    rw [List.mem_toFinset] at hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    refine mem_rtLevel_iff.mpr ⟨S.rotate i, rotate_mem_bwtMatrix hS i, ?_⟩
    have hlen : (S.rotate i).length = S.length := List.length_rotate S i
    have hpos : 0 < (S.rotate i).length := by omega
    have h0 : (S.rotate i)[0]'hpos = S[i]'hi := by
      rw [List.getElem_rotate]; simp [Nat.mod_eq_of_lt hi]
    cases hr : S.rotate i with
    | nil => simp [hr] at hpos
    | cons a rest =>
      simp only [hr, List.getElem_cons_zero] at h0
      simp [h0]
  · intro c₁ _ c₂ _ h; exact (List.cons.inj h).1
  · intro u hu
    obtain ⟨r, hr, htake⟩ := mem_rtLevel_iff.mp hu
    have hr_len : r.length = S.length := length_of_mem_bwtMatrix hr
    have hr_pos : 0 < r.length := by rw [hr_len]; exact hS.length_pos
    cases hr_eq : r with
    | nil => simp [hr_eq] at hr_pos
    | cons c rest =>
      have hc_mem : c ∈ S := by
        have hperm := (bwtMatrix_perm S).subset hr
        have hrc : c ∈ r := by rw [hr_eq]; exact List.mem_cons_self
        obtain ⟨i, _, hi⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
        rw [← hi] at hrc
        exact (List.mem_rotate.mp hrc)
      refine ⟨c, List.mem_toFinset.mpr hc_mem, ?_⟩
      simpa [hr_eq] using htake

/-- Monotonicity of `bwtRank S c`. -/
theorem bwtRank_mono (S : List α) (c : α) {p q : ℕ} (hpq : p ≤ q) :
    bwtRank S c p ≤ bwtRank S c q :=
  ((List.take_prefix_take_left hpq).sublist).count_le c

/-- Step formula for `bwtRank S c (p + 1)`. -/
theorem bwtRank_succ (S : List α) (c : α) {p : ℕ} (hp : p < S.length) :
    bwtRank S c (p + 1) =
      bwtRank S c p + if (bwtLast S)[p]'(by rw [length_bwtLast]; exact hp) = c then 1 else 0 := by
  have hp' : p < (bwtLast S).length := by rw [length_bwtLast]; exact hp
  simp only [bwtRank, List.take_add_one, List.getElem?_eq_getElem hp', Option.toList_some,
    List.count_append, List.count_singleton]
  by_cases h : (bwtLast S)[p]'hp' = c
  · subst h; simp
  · simp [h]

/-- At `p = 0`, `bwtRank S c 0 = 0`. -/
@[simp]
theorem bwtRank_zero (S : List α) (c : α) : bwtRank S c 0 = 0 := by
  simp [bwtRank]

/-- At `p = S.length`, `bwtRank S c S.length = (bwtLast S).count c`. -/
theorem bwtRank_length (S : List α) (c : α) : bwtRank S c S.length = (bwtLast S).count c := by
  rw [bwtRank, ← length_bwtLast S, List.take_length]

/-- `cArray S d + bwtRank S d r < cArray S c` whenever `d < c` and `r < S.length` with
`(bwtLast S)[r] = d`. -/
private theorem cArray_add_bwtRank_lt {S : List α} {r : ℕ} (hr : r < S.length) {c d : α}
    (hdc : d < c) (hLr : (bwtLast S)[r]'(by rw [length_bwtLast]; exact hr) = d) :
    cArray S d + bwtRank S d r < cArray S c := by
  have hr_succ : bwtRank S d r + 1 ≤ (bwtLast S).count d := by
    calc bwtRank S d r + 1 = bwtRank S d (r + 1) := by rw [bwtRank_succ S d hr, hLr]; simp
      _ ≤ bwtRank S d S.length := bwtRank_mono S d (by omega)
      _ = (bwtLast S).count d := bwtRank_length S d
  have hcount_le : (bwtLast S).countP (· < d) + (bwtLast S).count d ≤
      (bwtLast S).countP (· < c) := by
    have hsplit : ∀ l : List α,
        l.countP (· < d) + l.count d ≤ l.countP (· < c) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.countP_cons, List.count_cons]
        by_cases had : a < d
        · have hac : a < c := lt_trans had hdc
          have hne : (a == d) = false := beq_false_of_ne (ne_of_lt had)
          simp [had, hac, hne]; omega
        · by_cases haeq : a = d
          · subst haeq
            simp [hdc]; omega
          · have hne : (a == d) = false := beq_false_of_ne haeq
            simp only [had, hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases hac : a < c <;> simp [hac] <;> omega
    exact hsplit (bwtLast S)
  change (bwtLast S).countP (· < d) + bwtRank S d r < (bwtLast S).countP (· < c)
  omega

/-- `cArray S c + (bwtLast S).count c ≤ cArray S d` whenever `c < d`. -/
private theorem cArray_add_count_le {S : List α} {c d : α} (hcd : c < d) :
    cArray S c + (bwtLast S).count c ≤ cArray S d := by
  have hsplit : ∀ l : List α, l.countP (· < c) + l.count c ≤ l.countP (· < d) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.countP_cons, List.count_cons]
      by_cases hac : a < c
      · have had : a < d := lt_trans hac hcd
        have hne : (a == c) = false := beq_false_of_ne (ne_of_lt hac)
        simp [hac, had, hne]; omega
      · by_cases haeq : a = c
        · subst haeq
          simp [hcd]; omega
        · have hne : (a == c) = false := beq_false_of_ne haeq
          simp only [hac, hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases had : a < d <;> simp [had] <;> omega
  exact hsplit (bwtLast S)

/-- The LF-mapping of `S` as a permutation of `Fin S.length` (`main.tex:952-955, 1185-1190`). -/
noncomputable def lfPerm (S : List α) (hS : IsNullTerminated S) : Equiv.Perm (Fin S.length) :=
  let f : Fin S.length → Fin S.length := fun r =>
    ⟨lfMap (bwtLast S) r.1, by
      have h := lfMap_bwtLast_lt S (by rw [length_bwtMatrix hS.ne_nil]; exact r.2)
      rwa [length_bwtMatrix hS.ne_nil] at h⟩
  Equiv.ofBijective f (by
    have hinj : Function.Injective f := by
      intro r₁ r₂ h
      apply Fin.ext
      exact lfMap_bwtLast_injOn S
        (by rw [length_bwtMatrix hS.ne_nil]; exact r₁.2)
        (by rw [length_bwtMatrix hS.ne_nil]; exact r₂.2)
        (congrArg Fin.val h)
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

/-- Underlying value of `lfPerm S hS r` is `lfMap (bwtLast S) r.1`. -/
theorem lfPerm_val (S : List α) (hS : IsNullTerminated S) (r : Fin S.length) :
    (lfPerm S hS r).1 = lfMap (bwtLast S) r.1 := by
  rfl

/-- Explicit `C + rank` formula for `lfPerm S hS r`. -/
theorem lfPerm_val_eq_cArray_add_bwtRank (S : List α) (hS : IsNullTerminated S) (r : Fin S.length) :
    let c := (bwtLast S)[r.1]'(by rw [length_bwtLast]; exact r.2)
    (lfPerm S hS r).1 = cArray S c + bwtRank S c r.1 := by
  simp [lfPerm_val, lfMap, cArray, bwtRank]

/-- Row property of `lfPerm`: rotating row `lfPerm S hS r` of `bwtMatrix S` left by 1 yields
row `r`. -/
theorem rotate_one_bwtMatrix_lfPerm (S : List α) (hS : IsNullTerminated S) (r : Fin S.length) :
    ((bwtMatrix S)[(lfPerm S hS r).1]'(by rw [length_bwtMatrix hS.ne_nil]; exact (lfPerm S hS r).2)
      ).rotate 1 =
      (bwtMatrix S)[r.1]'(by rw [length_bwtMatrix hS.ne_nil]; exact r.2) := by
  simpa [lfPerm_val] using
    rotate_one_getElem_bwtMatrix_lfMap S (by rw [length_bwtMatrix hS.ne_nil]; exact r.2)

/-- First-symbol property of `lfPerm`: the head of row `lfPerm S hS r` is `(bwtLast S)[r]`. -/
theorem head?_bwtMatrix_lfPerm (S : List α) (hS : IsNullTerminated S) (r : Fin S.length) :
    ((bwtMatrix S)[(lfPerm S hS r).1]'(by rw [length_bwtMatrix hS.ne_nil]; exact (lfPerm S hS r).2)
      ).head? =
      some ((bwtLast S)[r.1]'(by rw [length_bwtLast]; exact r.2)) := by
  have h1 := getElem?_bwtFirst_lfMap S r.1
  rw [getElem?_bwtFirst,
    List.getElem?_eq_getElem (by rw [length_bwtMatrix hS.ne_nil]; exact (lfPerm S hS r).2),
    Option.bind_some, List.getElem?_eq_getElem (by rw [length_bwtLast]; exact r.2)] at h1
  simpa [lfPerm_val] using h1

/-! ## Exact backward-search and `getIntervals` correctness -/

/-- Exact row-interval characterization of backward search: for any `u ∈ RT(S)` with
`u.length < |S|` and any character `c`, row `q` of `bwtMatrix S` starts with `c :: u` iff
`q ∈ [cArray S c + bwtRank S c (rtLb S u), cArray S c + bwtRank S c (rtRb S u + 1))`. -/
theorem take_bwtMatrix_eq_cons_iff {S : List α} (hS : IsNullTerminated S)
    {u : List α} (hu : u ∈ rtNodes S) (hult : u.length < S.length) (c : α)
    {q : ℕ} (hq : q < S.length) :
    ((bwtMatrix S)[q]'(by rw [length_bwtMatrix hS.ne_nil]; exact hq)).take (u.length + 1) = c :: u ↔
      cArray S c + bwtRank S c (rtLb S u) ≤ q ∧ q < cArray S c + bwtRank S c (rtRb S u + 1) := by
  let qF : Fin S.length := ⟨q, hq⟩
  let rF : Fin S.length := (lfPerm S hS).symm qF
  have hq_eq : lfPerm S hS rF = qF := (lfPerm S hS).apply_symm_apply qF
  have hq_val : (lfPerm S hS rF).1 = q := congrArg Fin.val hq_eq
  have hr_len_M : rF.1 < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; exact rF.2
  have hq_len_M : q < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; exact hq
  have hrot : ((bwtMatrix S)[q]'hq_len_M).rotate 1 = (bwtMatrix S)[rF.1]'hr_len_M := by
    have h := rotate_one_bwtMatrix_lfPerm S hS rF
    simpa [hq_val] using h
  have hhead : ((bwtMatrix S)[q]'hq_len_M).head? =
      some ((bwtLast S)[rF.1]'(by rw [length_bwtLast]; exact rF.2)) := by
    have h := head?_bwtMatrix_lfPerm S hS rF
    simpa [hq_val] using h
  have hq_row_len : ((bwtMatrix S)[q]'hq_len_M).length = S.length :=
    length_of_mem_bwtMatrix (List.getElem_mem hq_len_M)
  have hr_row_len : ((bwtMatrix S)[rF.1]'hr_len_M).length = S.length :=
    length_of_mem_bwtMatrix (List.getElem_mem hr_len_M)
  have hrow_iff : ((bwtMatrix S)[q]'hq_len_M).take (u.length + 1) = c :: u ↔
      (bwtLast S)[rF.1]'(by rw [length_bwtLast]; exact rF.2) = c ∧
        rtLb S u ≤ rF.1 ∧ rF.1 ≤ rtRb S u := by
    have htake_rot := take_rotate_one_cons (r := (bwtMatrix S)[q]'hq_len_M) (u := u) (c := c)
      (by omega)
    rw [hrot, take_getElem_bwtMatrix_eq_iff hu hr_len_M] at htake_rot
    have hlast_r : ((bwtMatrix S)[rF.1]'hr_len_M).getLast? =
        some ((bwtLast S)[rF.1]'(by rw [length_bwtLast]; exact rF.2)) := by
      have h := getElem?_bwtLast S rF.1
      rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; exact rF.2),
        List.getElem?_eq_getElem hr_len_M, Option.bind_some] at h
      exact h.symm
    rw [htake_rot, hlast_r, Option.some.injEq]
    tauto
  rw [hrow_iff]
  have hlf : q = cArray S ((bwtLast S)[rF.1]'(by rw [length_bwtLast]; exact rF.2)) +
      bwtRank S ((bwtLast S)[rF.1]'(by rw [length_bwtLast]; exact rF.2)) rF.1 := by
    simpa [hq_val] using lfPerm_val_eq_cArray_add_bwtRank S hS rF
  let d := (bwtLast S)[rF.1]'(by rw [length_bwtLast]; exact rF.2)
  have hlf_d : q = cArray S d + bwtRank S d rF.1 := hlf
  have hrb_lt : rtRb S u < S.length := by
    rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hu
  constructor
  · rintro ⟨hdc, hlb, hrb⟩
    have hq_c : q = cArray S c + bwtRank S c rF.1 := by simpa [d, hdc] using hlf_d
    rw [hq_c]
    refine ⟨Nat.add_le_add_left (bwtRank_mono S c hlb) _, ?_⟩
    have hstep : bwtRank S c rF.1 + 1 = bwtRank S c (rF.1 + 1) := by
      rw [bwtRank_succ S c rF.2]; simp [hdc]
    have hle := bwtRank_mono S c (by omega : rF.1 + 1 ≤ rtRb S u + 1)
    omega
  · rintro ⟨hq1, hq2⟩
    have hdc : d = c := by
      rcases lt_trichotomy d c with hlt | heq | hgt
      · have := cArray_add_bwtRank_lt rF.2 hlt rfl
        change cArray S d + bwtRank S d rF.1 < cArray S c at this
        omega
      · exact heq
      · have h1 := cArray_add_count_le (S := S) hgt
        have h2 : bwtRank S c (rtRb S u + 1) ≤ (bwtLast S).count c := by
          rw [← bwtRank_length S c]; exact bwtRank_mono S c (by omega)
        omega
    have hq_c : q = cArray S c + bwtRank S c rF.1 := by simpa [d, hdc] using hlf_d
    have hlb : rtLb S u ≤ rF.1 := by
      by_contra hlt
      push Not at hlt
      have hstep : bwtRank S c rF.1 + 1 = bwtRank S c (rF.1 + 1) := by
        rw [bwtRank_succ S c rF.2]; simp [d, hdc]
      have hle := bwtRank_mono S c (by omega : rF.1 + 1 ≤ rtLb S u)
      omega
    have hrb : rF.1 ≤ rtRb S u := by
      by_contra hgt
      push Not at hgt
      have hle := bwtRank_mono S c (by omega : rtRb S u + 1 ≤ rF.1)
      omega
    exact ⟨hdc, hlb, hrb⟩

/-- Character `c` labels an outgoing Weiner link from `u` iff `bwtRank S c (rtLb S u) <
bwtRank S c (rtRb S u + 1)`. -/
theorem mem_weinerChars_iff_bwtRank_lt {S : List α} (hS : IsNullTerminated S)
    {u : List α} (hu : u ∈ rtNodes S) (hult : u.length < S.length) (c : α) :
    c ∈ weinerChars S u ↔ bwtRank S c (rtLb S u) < bwtRank S c (rtRb S u + 1) := by
  have hrb_lt : rtRb S u < S.length := by
    rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hu
  have hle_n : cArray S c + bwtRank S c (rtRb S u + 1) ≤ S.length := by
    have h1 : bwtRank S c (rtRb S u + 1) ≤ (bwtLast S).count c := by
      rw [← bwtRank_length S c]; exact bwtRank_mono S c (by omega)
    have h2 : cArray S c + (bwtLast S).count c ≤ (bwtLast S).length := by
      have hsplit : ∀ l : List α, l.countP (· < c) + l.count c ≤ l.length := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.countP_cons, List.count_cons, List.length_cons]
          by_cases hlt : a < c
          · have hne : (a == c) = false := beq_false_of_ne (ne_of_lt hlt)
            simp [hlt, hne]; omega
          · by_cases heq : a = c
            · subst heq; simp; omega
            · have hne : (a == c) = false := beq_false_of_ne heq
              simp [hlt, hne]; omega
      exact hsplit (bwtLast S)
    rw [length_bwtLast] at h2
    omega
  constructor
  · intro hc
    have hcuN : c :: u ∈ rtNodes S := by
      have := (mem_weinerChars_iff.mp hc).2
      rwa [weinerTarget_of_lt hult] at this
    have hq_lt : rtLb S (c :: u) < S.length := by
      have := rtLb_le_rtRb hcuN
      have := rtRb_lt_length_bwtMatrix hcuN
      rw [length_bwtMatrix hS.ne_nil] at this; omega
    have htake : ((bwtMatrix S)[rtLb S (c :: u)]'(by rw [length_bwtMatrix hS.ne_nil]; exact hq_lt)
        ).take (c :: u).length = c :: u :=
      (take_getElem_bwtMatrix_eq_iff hcuN _).mpr ⟨le_rfl, rtLb_le_rtRb hcuN⟩
    have hbound := (take_bwtMatrix_eq_cons_iff hS hu hult c hq_lt).mp (by simpa using htake)
    omega
  · intro hlt
    let q := cArray S c + bwtRank S c (rtLb S u)
    have hq_lt : q < S.length := by omega
    have htake := (take_bwtMatrix_eq_cons_iff hS hu hult c hq_lt).mpr ⟨le_rfl, by omega⟩
    have hcu_lvl : c :: u ∈ rtLevel S (u.length + 1) :=
      mem_rtLevel_iff.mpr ⟨(bwtMatrix S)[q]'(by rw [length_bwtMatrix hS.ne_nil]; exact hq_lt),
        List.getElem_mem _, htake⟩
    have hc_mem_L : c ∈ bwtLast S := by
      have hpos : 0 < (bwtLast S).count c := by
        have hle := bwtRank_mono S c (by omega : rtRb S u + 1 ≤ S.length)
        rw [bwtRank_length] at hle; omega
      exact List.count_pos_iff.mp hpos
    exact mem_weinerChars_iff.mpr ⟨hc_mem_L, by
      rw [weinerTarget_of_lt hult]
      exact mem_rtNodes_of_mem_rtLevel (by omega) hcu_lvl⟩

/-- **Backward-search correctness (`main.tex:963-968`)**: for `u ∈ RT(S)` (`u.length < |S|`),
`backwardSearch S (rtLb S u) (rtRb S u) c` returns `some (rtLb S (c :: u), rtRb S (c :: u))` if
`c ∈ weinerChars S u` and `none` otherwise. -/
theorem backwardSearch_eq_rtInterval {S : List α} (hS : IsNullTerminated S)
    {u : List α} (hu : u ∈ rtNodes S) (hult : u.length < S.length) (c : α) :
    backwardSearch S (rtLb S u) (rtRb S u) c =
      if c ∈ weinerChars S u then some (rtLb S (c :: u), rtRb S (c :: u)) else none := by
  unfold backwardSearch
  by_cases hc : c ∈ weinerChars S u
  · have hlt : bwtRank S c (rtLb S u) < bwtRank S c (rtRb S u + 1) :=
      (mem_weinerChars_iff_bwtRank_lt hS hu hult c).mp hc
    simp only [hc, hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    have hcuN : c :: u ∈ rtNodes S := by
      have := (mem_weinerChars_iff.mp hc).2
      rwa [weinerTarget_of_lt hult] at this
    have hcu_rb_lt : rtRb S (c :: u) < S.length := by
      rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hcuN
    have hcu_lb_le := rtLb_le_rtRb hcuN
    have hrb_lt : rtRb S u < S.length := by
      rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hu
    have hle_n : cArray S c + bwtRank S c (rtRb S u + 1) ≤ S.length := by
      have h1 : bwtRank S c (rtRb S u + 1) ≤ (bwtLast S).count c := by
        rw [← bwtRank_length S c]; exact bwtRank_mono S c (by omega)
      have h2 : cArray S c + (bwtLast S).count c ≤ (bwtLast S).length := by
        have hsplit : ∀ l : List α, l.countP (· < c) + l.count c ≤ l.length := by
          intro l; induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.countP_cons, List.count_cons, List.length_cons]
            by_cases h1 : a < c
            · have hne : (a == c) = false := beq_false_of_ne (ne_of_lt h1)
              simp [h1, hne]; omega
            · by_cases heq : a = c
              · subst heq; simp; omega
              · have hne : (a == c) = false := beq_false_of_ne heq
                simp [h1, hne]; omega
        exact hsplit (bwtLast S)
      rw [length_bwtLast] at h2; omega
    have hlb_in :=
      (take_bwtMatrix_eq_cons_iff hS hu hult c (by omega : rtLb S (c :: u) < S.length)).mp
        (by simpa using (take_getElem_bwtMatrix_eq_iff hcuN _).mpr ⟨le_rfl, hcu_lb_le⟩)
    have hrb_in := (take_bwtMatrix_eq_cons_iff hS hu hult c hcu_rb_lt).mp
      (by simpa using (take_getElem_bwtMatrix_eq_iff hcuN _).mpr ⟨hcu_lb_le, le_rfl⟩)
    have hlo_in := (take_getElem_bwtMatrix_eq_iff hcuN
        (by rw [length_bwtMatrix hS.ne_nil]; omega : cArray S c + bwtRank S c (rtLb S u) <
          (bwtMatrix S).length)).mp
      (by simpa using (take_bwtMatrix_eq_cons_iff hS hu hult c (by omega)).mpr ⟨le_rfl, by omega⟩)
    have hhi_in := (take_getElem_bwtMatrix_eq_iff hcuN
        (by rw [length_bwtMatrix hS.ne_nil]; omega : cArray S c + bwtRank S c (rtRb S u + 1) - 1 <
          (bwtMatrix S).length)).mp
      (by simpa using (take_bwtMatrix_eq_cons_iff hS hu hult c (by omega)).mpr ⟨by omega, by omega⟩)
    exact ⟨by omega, by omega⟩
  · have hnot : ¬ bwtRank S c (rtLb S u) < bwtRank S c (rtRb S u + 1) :=
      fun h => hc ((mem_weinerChars_iff_bwtRank_lt hS hu hult c).mpr h)
    simp [hc, hnot]

/-- **`getIntervals` correctness (`main.tex:973-978, 1002-1008`)**: for `u ∈ RT(S)` with
`u.length < |S|`, `getIntervals S (rtLb S u) (rtRb S u)` returns the exact list of
`(c, rtLb S (c :: u), rtRb S (c :: u))` for `c ∈ (weinerChars S u).sort (· ≤ ·)`. -/
theorem getIntervals_eq_weinerChars {S : List α} (hS : IsNullTerminated S)
    {u : List α} (hu : u ∈ rtNodes S) (hult : u.length < S.length) :
    getIntervals S (rtLb S u) (rtRb S u) =
      ((weinerChars S u).sort (· ≤ ·)).map fun c => (c, rtLb S (c :: u), rtRb S (c :: u)) := by
  have hsub : weinerChars S u ⊆ S.toFinset := by
    intro c hc
    obtain ⟨r, hr, _, hlast⟩ := (mem_weinerChars_iff_exists_leaf hS hu c).mp hc
    have hc_r : c ∈ r := List.mem_of_getLast? hlast
    obtain ⟨i, _, hi⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
    rw [← hi] at hc_r
    exact List.mem_toFinset.mpr (List.mem_rotate.mp hc_r)
  have hfilt_eq : (alphabetList S).filter (fun c => decide (c ∈ weinerChars S u)) =
      (weinerChars S u).sort (· ≤ ·) := by
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · exact ((alphabetList_pairwise_lt S).imp le_of_lt).filter _
    · exact Finset.pairwise_sort (weinerChars S u) (· ≤ ·)
    · rw [List.perm_ext_iff_of_nodup ((alphabetList_nodup S).filter _)
        (Finset.sort_nodup (weinerChars S u) (· ≤ ·))]
      intro c
      simp only [List.mem_filter, mem_alphabetList_iff, decide_eq_true_eq, Finset.mem_sort]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩⟩
  have hgen : ∀ l : List α,
      l.filterMap (fun c => (backwardSearch S (rtLb S u) (rtRb S u) c).map fun ij => (c, ij)) =
        (l.filter fun c => decide (c ∈ weinerChars S u)).map fun c =>
          (c, rtLb S (c :: u), rtRb S (c :: u)) := by
    intro l
    induction l with
    | nil => simp
    | cons c rest ih =>
      simp only [List.filterMap_cons, List.filter_cons, backwardSearch_eq_rtInterval hS hu hult c]
      by_cases hc : c ∈ weinerChars S u
      · simp [hc, ih]
      · simp [hc, ih]
  unfold getIntervals
  rw [hgen, hfilt_eq]

/-- For the root interval `[0, |S| - 1]`, `getIntervals S 0 (S.length - 1)` returns
`(c, rtLb S [c], rtRb S [c])` for every `c ∈ alphabetList S` (`main.tex:1036-1039`). -/
theorem getIntervals_root {S : List α} (hS : IsNullTerminated S) :
    getIntervals S 0 (S.length - 1) =
      (alphabetList S).map fun c => (c, rtLb S [c], rtRb S [c]) := by
  have hnilN : ([] : List α) ∈ rtNodes S :=
    mem_rtNodes_of_mem_rtLevel (Nat.zero_le _)
      (mem_rtLevel_iff.mpr ⟨S, mem_bwtMatrix_self S, rfl⟩)
  have hlb0 : rtLb S ([] : List α) = 0 := by
    have := take_getElem_bwtMatrix_eq_iff hnilN
      (by rw [length_bwtMatrix hS.ne_nil]; exact hS.length_pos : 0 < (bwtMatrix S).length)
    have h0 := this.mp (by simp)
    omega
  have hrb_n : rtRb S ([] : List α) = S.length - 1 := by
    have hlt := rtRb_lt_length_bwtMatrix hnilN
    rw [length_bwtMatrix hS.ne_nil] at hlt
    have hge := (take_getElem_bwtMatrix_eq_iff hnilN
      (by rw [length_bwtMatrix hS.ne_nil]; omega : S.length - 1 < (bwtMatrix S).length)).mp
      (by simp)
    omega
  have hwl_root : weinerChars S ([] : List α) = S.toFinset := by
    ext c
    rw [mem_weinerChars_iff_bwtRank_lt hS hnilN (by simpa using hS.length_pos), hlb0, hrb_n,
      Nat.sub_add_cancel hS.length_pos, bwtRank_zero, bwtRank_length, List.count_pos_iff,
      List.mem_toFinset]
    exact (bwtLast_perm S).mem_iff
  rw [← hlb0, ← hrb_n, getIntervals_eq_weinerChars hS hnilN (by simpa using hS.length_pos),
    hwl_root]
  rfl

/-- For a singleton BWT interval `[r, r]`, `getIntervals S r r` returns the single character
`(bwtLast S)[r]` paired with `[LF[r], LF[r]]`. -/
theorem getIntervals_singleton {S : List α} (hS : IsNullTerminated S) (r : Fin S.length) :
    getIntervals S r.1 r.1 =
      [((bwtLast S)[r.1]'(by rw [length_bwtLast]; exact r.2),
        (lfPerm S hS r).1, (lfPerm S hS r).1)] := by
  let c₀ := (bwtLast S)[r.1]'(by rw [length_bwtLast]; exact r.2)
  have hbw : ∀ c : α, backwardSearch S r.1 r.1 c =
      if c = c₀ then some ((lfPerm S hS r).1, (lfPerm S hS r).1) else none := by
    intro c
    unfold backwardSearch
    rw [bwtRank_succ S c r.2]
    by_cases hc : c = c₀
    · subst hc
      simp only [c₀, ↓reduceIte, Nat.lt_add_one, Option.some.injEq, Prod.mk.injEq]
      have hlf := lfPerm_val_eq_cArray_add_bwtRank S hS r
      exact ⟨hlf.symm, by omega⟩
    · have hne : (bwtLast S)[r.1]'(by rw [length_bwtLast]; exact r.2) ≠ c := Ne.symm hc
      simp [hc, hne]
  have hc₀_mem : c₀ ∈ alphabetList S := by
    rw [mem_alphabetList_iff]
    have hmem_L : c₀ ∈ bwtLast S := List.getElem_mem (by rw [length_bwtLast]; exact r.2)
    exact (bwtLast_perm S).subset hmem_L
  have hgen : ∀ l : List α, l.Nodup →
      l.filterMap (fun c => (backwardSearch S r.1 r.1 c).map fun ij => (c, ij)) =
        if c₀ ∈ l then [(c₀, (lfPerm S hS r).1, (lfPerm S hS r).1)] else [] := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.filterMap_cons, hbw a, ih hnd.2]
      by_cases ha : a = c₀
      · subst ha; simp [hnd.1]
      · simp [ha, Ne.symm ha]
  unfold getIntervals
  rw [hgen _ (alphabetList_nodup S)]
  simp [hc₀_mem, c₀]

/-! ## Level-boundary bitvector `B` and sibling characterizations (`main.tex:984-1025`) -/

/-- The 0-based level-`k` boundary bitvector `B` (`main.tex:988-992`): `B[0] = true`,
`B[|S|] = true`, and `B[rtRb S u + 1] = true` for all `u ∈ RT_k(S)`. -/
def levelBoundBitvec (S : List α) (k : ℕ) (p : ℕ) : Bool :=
  decide (p = 0 ∨ p = S.length ∨ ∃ u ∈ rtLevel S k, rtRb S u + 1 = p)

/-- Characterization of `levelBoundBitvec S k p = true`. -/
theorem levelBoundBitvec_eq_true_iff (S : List α) (k p : ℕ) :
    levelBoundBitvec S k p = true ↔ p = 0 ∨ p = S.length ∨ ∃ u ∈ rtLevel S k, rtRb S u + 1 = p := by
  simp [levelBoundBitvec]

/-- At level `0`, `B` marks only `0` and `|S|` (`main.tex:1072`). -/
theorem levelBoundBitvec_zero {S : List α} (hS : IsNullTerminated S) (p : ℕ) :
    levelBoundBitvec S 0 p = decide (p = 0 ∨ p = S.length) := by
  apply Bool.eq_iff_iff.mpr
  rw [levelBoundBitvec_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro (rfl | rfl | ⟨u, hu, hrb⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have hu0 : u = [] := List.eq_nil_of_length_eq_zero (length_of_mem_rtLevel (Nat.zero_le _) hu)
      subst hu0
      have hnilN := mem_rtNodes_of_mem_rtLevel (Nat.zero_le _) hu
      have hlt := rtRb_lt_length_bwtMatrix hnilN
      rw [length_bwtMatrix hS.ne_nil] at hlt
      have hge := (take_getElem_bwtMatrix_eq_iff hnilN
        (by rw [length_bwtMatrix hS.ne_nil]; omega : S.length - 1 < (bwtMatrix S).length)).mp
        (by simp)
      right; omega
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- For every node `ψ ∈ RT_k(S)` (`k ≤ |S|`), `B[rtLb S ψ] = true` and
`B[rtRb S ψ + 1] = true`, while `B[p] = false` for all strictly interior positions
`rtLb S ψ < p < rtRb S ψ + 1` (`main.tex:1016-1018`). -/
theorem levelBoundBitvec_on_node {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk : k ≤ S.length) {ψ : List α} (hψ : ψ ∈ rtLevel S k) :
    levelBoundBitvec S k (rtLb S ψ) = true ∧
    levelBoundBitvec S k (rtRb S ψ + 1) = true ∧
    ∀ p, rtLb S ψ < p → p < rtRb S ψ + 1 → levelBoundBitvec S k p = false := by
  have hψN := mem_rtNodes_of_mem_rtLevel hk hψ
  have hψ_rb_lt : rtRb S ψ < S.length := by
    rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hψN
  have hψ_lb_le := rtLb_le_rtRb hψN
  refine ⟨?_, (levelBoundBitvec_eq_true_iff S k _).mpr (Or.inr (Or.inr ⟨ψ, hψ, rfl⟩)), ?_⟩
  · rw [levelBoundBitvec_eq_true_iff]
    by_cases h0 : rtLb S ψ = 0
    · exact Or.inl h0
    · right; right
      have hprev_lt : rtLb S ψ - 1 < (bwtMatrix S).length := by
        rw [length_bwtMatrix hS.ne_nil]; omega
      let r := (bwtMatrix S)[rtLb S ψ - 1]'hprev_lt
      let ψ' := r.take k
      have hψ'_lvl : ψ' ∈ rtLevel S k :=
        mem_rtLevel_iff.mpr ⟨r, List.getElem_mem hprev_lt, rfl⟩
      have hψ'_len : ψ'.length = k := length_of_mem_rtLevel hk hψ'_lvl
      have hψ'_N := mem_rtNodes_of_mem_rtLevel hk hψ'_lvl
      have hprev_in : rtLb S ψ' ≤ rtLb S ψ - 1 ∧ rtLb S ψ - 1 ≤ rtRb S ψ' :=
        (take_getElem_bwtMatrix_eq_iff hψ'_N hprev_lt).mp (by rw [hψ'_len])
      have hψ'_lt : ψ' < ψ := by
        rcases lt_trichotomy ψ' ψ with hlt | heq | hgt
        · exact hlt
        · rw [heq] at hprev_in; omega
        · have := rtRb_lt_rtLb_of_lt hk hψ hψ'_lvl hgt; omega
      have hrb_lt := rtRb_lt_rtLb_of_lt hk hψ'_lvl hψ hψ'_lt
      exact ⟨ψ', hψ'_lvl, by omega⟩
  · intro p hp1 hp2
    rw [Bool.eq_false_iff]
    intro ht
    rcases (levelBoundBitvec_eq_true_iff S k p).mp ht with rfl | rfl | ⟨ψ', hψ', hrb'⟩
    · omega
    · omega
    · rcases lt_trichotomy ψ' ψ with hlt | rfl | hgt
      · have := rtRb_lt_rtLb_of_lt hk hψ' hψ hlt; omega
      · omega
      · have := rtRb_lt_rtLb_of_lt hk hψ hψ' hgt
        have := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hk hψ')
        omega

/-- **Statement (1) (`main.tex:1011-1012`)**: For any child `φ ∈ RT_{k+1}(S)` (`k < |S|`),
`φ` has no siblings iff `B_k[rtLb S φ] = true` and `B_k[rtRb S φ + 1] = true`. -/
theorem levelBoundBitvec_no_siblings_iff {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk : k < S.length) {φ : List α} (hφ : φ ∈ rtLevel S (k + 1)) :
    ¬ rtHasSiblings S φ ↔
      levelBoundBitvec S k (rtLb S φ) = true ∧ levelBoundBitvec S k (rtRb S φ + 1) = true := by
  have hψ : rtParent φ ∈ rtLevel S k := rtParent_mem_rtLevel hk hφ
  have hφN := mem_rtNodes_of_mem_rtLevel (by omega) hφ
  have hsub := rtInterval_subset_of_prefix hφN (rtParent_prefix φ)
  have hφ_le := rtLb_le_rtRb hφN
  obtain ⟨hB_lb, hB_rb, hB_int⟩ := levelBoundBitvec_on_node hS (by omega) hψ
  rw [not_rtHasSiblings_iff_interval_eq hk hφ]
  constructor
  · rintro ⟨hlb, hrb⟩
    rw [hlb, hrb]; exact ⟨hB_lb, hB_rb⟩
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hne
      have := hB_int (rtLb S φ) (by omega) (by omega)
      rw [this] at h1; simp at h1
    · by_contra hne
      have := hB_int (rtRb S φ + 1) (by omega) (by omega)
      rw [this] at h2; simp at h2

/-- **Statement (2) (`main.tex:1013-1014`)**: For any child `φ ∈ RT_{k+1}(S)` (`k < |S|`),
`φ` is the rightmost sibling (equivalently has no right sibling) iff
`B_k[rtRb S φ + 1] = true`. -/
theorem levelBoundBitvec_rightmost_iff {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk : k < S.length) {φ : List α} (hφ : φ ∈ rtLevel S (k + 1)) :
    rtIsRightmostSibling S φ ↔ levelBoundBitvec S k (rtRb S φ + 1) = true := by
  have hψ : rtParent φ ∈ rtLevel S k := rtParent_mem_rtLevel hk hφ
  have hφN := mem_rtNodes_of_mem_rtLevel (by omega) hφ
  have hsub := rtInterval_subset_of_prefix hφN (rtParent_prefix φ)
  have hφ_le := rtLb_le_rtRb hφN
  obtain ⟨_, hB_rb, hB_int⟩ := levelBoundBitvec_on_node hS (by omega) hψ
  rw [rtIsRightmostSibling_iff_rtRb_eq hk hφ]
  constructor
  · intro hrb; rw [hrb]; exact hB_rb
  · intro h2
    by_contra hne
    have := hB_int (rtRb S φ + 1) (by omega) (by omega)
    rw [this] at h2; simp at h2

/-- Monotone update law for `B` (`main.tex:992-997`): moving from level `k` to `k + 1` adds
precisely the right boundaries `rtRb S u + 1` of sibling nodes `u ∈ RT_{k+1}(S)`. -/
theorem levelBoundBitvec_succ_iff {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk : k < S.length) (p : ℕ) :
    levelBoundBitvec S (k + 1) p = true ↔
      levelBoundBitvec S k p = true ∨
      ∃ u ∈ rtLevel S (k + 1), rtHasSiblings S u ∧ rtRb S u + 1 = p := by
  constructor
  · intro h
    rcases (levelBoundBitvec_eq_true_iff S (k + 1) p).mp h with rfl | rfl | ⟨u, hu, hrb⟩
    · exact Or.inl ((levelBoundBitvec_eq_true_iff S k 0).mpr (Or.inl rfl))
    · exact Or.inl ((levelBoundBitvec_eq_true_iff S k S.length).mpr (Or.inr (Or.inl rfl)))
    · by_cases hsib : rtHasSiblings S u
      · exact Or.inr ⟨u, hu, hsib, hrb⟩
      · left
        have h1 := ((levelBoundBitvec_no_siblings_iff hS hk hu).mp hsib).2
        rwa [hrb] at h1
  · rintro (hk_true | ⟨u, hu, _, hrb⟩)
    · rcases (levelBoundBitvec_eq_true_iff S k p).mp hk_true with rfl | rfl | ⟨z, hz, hrb⟩
      · exact (levelBoundBitvec_eq_true_iff S (k + 1) 0).mpr (Or.inl rfl)
      · exact (levelBoundBitvec_eq_true_iff S (k + 1) S.length).mpr (Or.inr (Or.inl rfl))
      · have hne := rtChildren_nonempty hk hz
        let u := (rtChildren S z).max' hne
        have hu_ch : u ∈ rtChildren S z := Finset.max'_mem _ hne
        have hz_len : z.length = k := length_of_mem_rtLevel (by omega) hz
        have hu_lvl : u ∈ rtLevel S (k + 1) := by
          rw [mem_rtChildren_iff, hz_len] at hu_ch; exact hu_ch.1
        have hu_par : rtParent u = z := rtParent_of_mem_rtChildren (by omega) hu_ch
        have hu_rm : rtIsRightmostSibling S u := by
          rw [rtIsRightmostSibling_iff, hu_par]
          intro w hw; exact Finset.le_max' (rtChildren S z) w hw
        have hu_rb : rtRb S u = rtRb S z := by
          rw [← hu_par]; exact (rtIsRightmostSibling_iff_rtRb_eq hk hu_lvl).mp hu_rm
        exact (levelBoundBitvec_eq_true_iff S (k + 1) p).mpr
          (Or.inr (Or.inr ⟨u, hu_lvl, by rw [hu_rb]; exact hrb⟩))
    · exact (levelBoundBitvec_eq_true_iff S (k + 1) p).mpr (Or.inr (Or.inr ⟨u, hu, hrb⟩))

end Papers.arxiv_1911_00044
