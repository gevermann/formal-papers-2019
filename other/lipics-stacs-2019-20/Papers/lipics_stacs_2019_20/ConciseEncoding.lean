module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Cook and Turlough Neary,
   "Average-Case Completeness in Tag Systems", lipics-stacs-2019-20, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_20.TagSystem
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concise Input Encoding and 2-Tag Decoder (Equations (3)–(4) and Lemma 11)

This module formalizes:
1. The padding parameters `padK` and `totalL`, and the literal parity-bit formula
   `paperParityBit` of Equation (4), together with a verified counterexample at `n = 7`
   (`paperParityBit_counterexample_n7`) demonstrating that Equation (4)'s literal condition
   triggers premature termination on `k = 2`.
2. The repaired parity-bit formula `parityBit` and concise encoding `conciseEncode`
   (`|conciseEncode w s| = 2 * (|w| + padK |w|)`), preserving all structural properties
   (length, injectivity on fixed length, and polynomial-time computability).
3. **Lemma 11** (`lemma11_decoder_correct`): a deterministic 2-tag system `decoderTagSystem`
   that decodes `conciseEncode w s` (for any nonempty `w` and arbitrary `s` of length
   `|w| + padK |w|`) into the Equation (1) dataword `D(w[0]) d(w[1]) ... d(w[n-1]) e^{2^K}`
   in `O(n log n)` steps.
-/

public section

namespace Papers.lipics_stacs_2019_20

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

private theorem mod_two_pow_succ (i k : ℕ) :
    i % 2 ^ (k + 1) = i % 2 ^ k + 2 ^ k * ((i / 2 ^ k) % 2) := by
  have h1 : i = 2 ^ k * (i / 2 ^ k) + i % 2 ^ k := (Nat.div_add_mod i (2 ^ k)).symm
  have h2 : i / 2 ^ k = 2 * (i / 2 ^ k / 2) + (i / 2 ^ k) % 2 :=
    (Nat.div_add_mod (i / 2 ^ k) 2).symm
  have hlt : i % 2 ^ k + 2 ^ k * ((i / 2 ^ k) % 2) < 2 ^ (k + 1) := by
    have hm := Nat.mod_lt i (Nat.two_pow_pos k)
    have hmul : 2 ^ k * ((i / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ]; omega
  have heq : i = i % 2 ^ k + 2 ^ k * ((i / 2 ^ k) % 2) + 2 ^ (k + 1) * (i / 2 ^ k / 2) := by
    calc i = 2 ^ k * (i / 2 ^ k) + i % 2 ^ k := h1
      _ = 2 ^ k * (2 * (i / 2 ^ k / 2) + (i / 2 ^ k) % 2) + i % 2 ^ k := by rw [← h2]
      _ = _ := by rw [pow_succ]; ring
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## Padding Parameters and Parity Bits (Equations (3)–(4)) -/

/-- Ceiling of `log₂ n` (defined as `0` for `n ≤ 1` and `Nat.clog 2 n` for `n ≥ 2`). -/
@[expose] def ceilLog2 (n : ℕ) : ℕ := Nat.clog 2 n
/-- The paper's adjustment bit `c`: `1` if `2 ^ ⌈log₂ n⌉ < n + ⌈log₂ n⌉`, else `0`. -/
@[expose] def extraC (n : ℕ) : ℕ := if 2 ^ ceilLog2 n < n + ceilLog2 n then 1 else 0
/-- Number of extra parity bits `K(n)`. For all `n ≥ 2`, `padK n = ceilLog2 n + extraC n`,
and `padK 1 = 1` so that `2 ^ (padK n - 1) < n + padK n ≤ 2 ^ padK n` holds for all `n ≥ 1`. -/
@[expose] def padK (n : ℕ) : ℕ := max 1 (ceilLog2 n + extraC n)
/-- Total number of encoded bit pairs `L(n) = n + padK n`. -/
@[expose] def totalL (n : ℕ) : ℕ := n + padK n
theorem ceilLog2_val (n : ℕ) : ceilLog2 n = Nat.clog 2 n := rfl
theorem extraC_val (n : ℕ) : extraC n = if 2 ^ ceilLog2 n < n + ceilLog2 n then 1 else 0 := rfl
theorem padK_val (n : ℕ) : padK n = max 1 (ceilLog2 n + extraC n) := rfl
theorem totalL_val (n : ℕ) : totalL n = n + padK n := rfl
theorem padK_pos (n : ℕ) : 1 ≤ padK n := by simp [padK]

theorem padK_eq_paper {n : ℕ} (hn : 2 ≤ n) : padK n = ceilLog2 n + extraC n := by
  have hcl : 1 ≤ ceilLog2 n := Nat.clog_pos (by omega) (by omega)
  simp only [padK]; omega

theorem totalL_le_two_pow_padK {n : ℕ} (hn : 1 ≤ n) : totalL n ≤ 2 ^ padK n := by
  by_cases hn1 : n = 1
  · subst hn1; simp [totalL, padK, ceilLog2, extraC]
  · rw [totalL, padK_eq_paper (by omega)]; unfold extraC; split_ifs with hlt
    · have hpow : n ≤ 2 ^ ceilLog2 n := Nat.le_pow_clog (by omega) n
      have hlog : ceilLog2 n < 2 ^ ceilLog2 n := Nat.lt_two_pow_self
      rw [pow_succ]; omega
    · rw [Nat.add_zero]; omega

theorem two_pow_padK_pred_lt_totalL {n : ℕ} (hn : 1 ≤ n) : 2 ^ (padK n - 1) < totalL n := by
  by_cases hn1 : n = 1
  · subst hn1; simp [totalL, padK, ceilLog2, extraC]
  · rw [totalL, padK_eq_paper (by omega)]
    have hcl_pos : 1 ≤ ceilLog2 n := Nat.clog_pos (by omega) (by omega)
    have hlt_n : 2 ^ (ceilLog2 n - 1) < n := by
      simpa [ceilLog2] using Nat.pow_pred_clog_lt_self (b := 2) (x := n) (by omega)
    unfold extraC; split_ifs with hlt
    · rw [Nat.add_sub_cancel]; omega
    · rw [Nat.add_zero]; omega

theorem two_pow_padK_lt_two_mul_totalL {n : ℕ} (hn : 1 ≤ n) : 2 ^ padK n < 2 * totalL n := by
  have h1 := two_pow_padK_pred_lt_totalL hn
  have hpow : 2 ^ padK n = 2 * 2 ^ (padK n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (padK_pos n), pow_succ, mul_comm]
  omega

theorem padK_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) : padK n ≤ Nat.clog 2 n + 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    simp [padK, ceilLog2, extraC]
  · have hn2 : 2 ≤ n := by omega
    rw [padK_eq_paper hn2]
    unfold extraC ceilLog2
    split_ifs <;> omega

/-- Decidable check whether a 0-based index `i` is an extra parity position `2 ^ j` (`j < K`). -/
@[expose] def isExtraIdx (K i : ℕ) : Bool :=
  (List.range K).any (fun j => decide (i = 2 ^ j))

theorem isExtraIdx_iff (K i : ℕ) : isExtraIdx K i = true ↔ ∃ j < K, i = 2 ^ j := by
  simp [isExtraIdx]

/-- Number of extra parity positions strictly less than `i` (among `2^0, ..., 2^(K-1)`). -/
@[expose] def countExtraBelow (K i : ℕ) : ℕ :=
  ((List.range K).filter (fun j => decide (2 ^ j < i))).length

theorem countExtraBelow_succ (K i : ℕ) :
    countExtraBelow K (i + 1) = countExtraBelow K i + if isExtraIdx K i then 1 else 0 := by
  have hpart : ∀ m : ℕ,
      ((List.range m).filter (fun j => decide (2 ^ j < i + 1))).length =
      ((List.range m).filter (fun j => decide (2 ^ j < i))).length +
      if (List.range m).any (fun j => decide (i = 2 ^ j)) then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_append,
        List.length_append, List.any_append]
      simp only [List.filter_cons, List.filter_nil, List.any_cons, List.any_nil, Bool.or_false]
      by_cases heq : i = 2 ^ m
      · have hnot : (List.range m).any (fun j => decide (i = 2 ^ j)) = false := by
          rw [Bool.eq_false_iff]
          intro h
          rw [List.any_eq_true] at h
          obtain ⟨j, hj, hjeq⟩ := h
          rw [List.mem_range] at hj
          rw [decide_eq_true_eq] at hjeq
          have : 2 ^ j < 2 ^ m := Nat.pow_lt_pow_right (by omega) hj
          omega
        simp only [hnot] at ih
        simp [heq] at ih ⊢
        omega
      · by_cases hlt : 2 ^ m < i
        · have hlt1 : 2 ^ m < i + 1 := by omega
          simp [heq, hlt, hlt1] at ih ⊢
          omega
        · have hnot1 : ¬ 2 ^ m < i + 1 := by omega
          simpa [heq, hlt, hnot1] using ih
  exact hpart K

theorem countExtraBelow_of_le_two_pow {K L : ℕ} (hKL : 2 ^ (K - 1) < L) (hK : 1 ≤ K) :
    countExtraBelow K L = K := by
  unfold countExtraBelow
  have hall : ∀ j ∈ List.range K, decide (2 ^ j < L) = true := by
    intro j hj
    rw [List.mem_range] at hj
    rw [decide_eq_true_eq]
    have hle : 2 ^ j ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [List.filter_eq_self.mpr hall, List.length_range]

/-- Unmarked bit sequence `w_{2^k + 1}` in the paper: the data bits at 0-based indices
`i = (2 * m + 1) * 2 ^ k` for `m ≥ 1` (i.e. 1-based `3 * 2^k + 1, 5 * 2^k + 1, ...`).
None of these indices is a power of 2, so each holds a data bit of `w`. -/
@[expose] def dataBitAt (w : List Bool) (K i : ℕ) : Bool :=
  w.getD (i - countExtraBelow K i) false

/-- Count of `true` data bits marked alongside the `k`-th extra bit (at 0-based indices
`(2 * m + 1) * 2 ^ k` for `m ≥ 1`, `< L`). -/
@[expose] def markedDataOnes (w : List Bool) (k : ℕ) : ℕ :=
  let K := padK w.length
  let L := totalL w.length
  ((List.range L).filter fun i =>
    decide (i % 2 ^ (k + 1) = 2 ^ k ∧ i ≠ 2 ^ k ∧ dataBitAt w K i = true)).length

/-- Literal paper parity bit `h(w, k)` from Equation (4): `true` if the subsequence `w_{2^k+1}`
is empty (i.e. `3 * 2^k ≥ L`), otherwise parity of `#(1s in w_{2^k+1})` (even-making). -/
def paperParityBit (w : List Bool) (k : ℕ) : Bool :=
  let L := totalL w.length
  if 3 * 2 ^ k ≥ L then true
  else decide (markedDataOnes w k % 2 = 1)

/-- **Verified Counterexample to Equation (4) (`n = 7`, Figure 1 word `1011010`)**:
For `w = [true, false, true, true, false, true, false]` (`n = 7`, `K = 4`, `L = 11`),
both `k = 2` (iteration 3 of 4) and `k = 3` (iteration 4 of 4) have empty `w_{2^k+1}`
(`3 * 2^2 = 12 ≥ 11` and `3 * 2^3 = 24 ≥ 11`), so `paperParityBit w 2 = true` and
`markedDataOnes w 2 = 0`, yielding an **odd** total marked-ones count (`1`) on iteration `k = 2`
instead of an even count, triggering premature termination before iteration `k = 3`. -/
theorem paperParityBit_counterexample_n7 :
    let w : List Bool := [true, false, true, true, false, true, false]
    padK w.length = 4 ∧
    totalL w.length = 11 ∧
    paperParityBit w 2 = true ∧
    markedDataOnes w 2 = 0 ∧
    paperParityBit w 3 = true := by
  decide

/-- Number of unmarked pairs `U_k = ⌈L / 2^k⌉` at the start of iteration `k`. -/
@[expose] def unmarkedCount (L k : ℕ) : ℕ :=
  (L + 2 ^ k - 1) / 2 ^ k

/-- **Repaired parity bit `h'(w, k)`**: accounts for both the exact Round-2 length parity shift
`U_k mod 2` and the exact termination iteration `k = K - 1` (rather than `|w_{2^k+1}| = 0`). -/
@[expose] def parityBit (w : List Bool) (k : ℕ) : Bool :=
  let K := padK w.length
  let L := totalL w.length
  let target := if k = K - 1 then 1 else 0
  decide ((unmarkedCount L k + markedDataOnes w k + target) % 2 = 1)

/-- The length-`L` interleaved bitstring `u_1 ... u_L` placing `parityBit w k` at 0-based index
`2^k` (`0 ≤ k < K`) and the bits of `w` in order at all remaining indices. -/
@[expose] def encodeBitsU (w : List Bool) : List Bool :=
  let K := padK w.length
  let L := totalL w.length
  (List.range L).map fun i =>
    if isExtraIdx K i then parityBit w (Nat.log 2 i)
    else dataBitAt w K i

theorem length_encodeBitsU (w : List Bool) : (encodeBitsU w).length = totalL w.length := by
  simp [encodeBitsU]

theorem getElem_encodeBitsU_extra {w : List Bool} {k : ℕ}
    (hn : 1 ≤ w.length) (hk : k < padK w.length) :
    have hlt : 2 ^ k < (encodeBitsU w).length := by
      rw [length_encodeBitsU]
      have h1 := two_pow_padK_pred_lt_totalL hn
      have h2 : 2 ^ k ≤ 2 ^ (padK w.length - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    (encodeBitsU w)[2 ^ k]'hlt = parityBit w k := by
  have hex : isExtraIdx (padK w.length) (2 ^ k) = true :=
    (isExtraIdx_iff _ _).mpr ⟨k, hk, rfl⟩
  simp [encodeBitsU, hex, Nat.log_pow (by omega : 1 < 2)]

theorem getElem_encodeBitsU_nonExtra {w : List Bool} {i : ℕ}
    (hi : i < totalL w.length) (hne : isExtraIdx (padK w.length) i = false) :
    (encodeBitsU w)[i]'(by rw [length_encodeBitsU]; exact hi) = dataBitAt w (padK w.length) i := by
  simp [encodeBitsU, hne]

/-- The concise input bitstring `f'(w, s) = u_1 s_1 u_2 s_2 ... u_L s_L` of length
`2 * (|w| + padK |w|)` (Equation (3) with repaired parity bit `h'`). -/
@[expose] def conciseEncodeBits (w s : List Bool) : List Bool :=
  ((encodeBitsU w).zip s).flatMap fun p => [p.1, p.2]

theorem length_conciseEncodeBits {w s : List Bool} (hs : s.length = totalL w.length) :
    (conciseEncodeBits w s).length = 2 * totalL w.length := by
  have hzip : ((encodeBitsU w).zip s).length = totalL w.length := by
    rw [List.length_zip, length_encodeBitsU, hs, min_self]
  unfold conciseEncodeBits
  rw [List.length_flatMap]
  have hsum : ∀ (l : List (Bool × Bool)),
      (l.map fun p : Bool × Bool => [p.1, p.2].length).sum = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ _ _ => simp; omega
  rw [hsum, hzip]

/-- Extracting the non-extra elements of `encodeBitsU w` recovers `w` verbatim. -/
theorem filter_nonExtra_encodeBitsU {w : List Bool} (hn : 1 ≤ w.length) :
    ((List.range (totalL w.length)).filter (fun i => !isExtraIdx (padK w.length) i)).map
      (fun i => (encodeBitsU w).getD i false) = w := by
  set K := padK w.length
  set L := totalL w.length
  have hcnt_le : ∀ r, countExtraBelow K r ≤ r := by
    intro r; induction r with
    | zero => simp [countExtraBelow]
    | succ r ihr => rw [countExtraBelow_succ]; split_ifs <;> omega
  have hdiff : ∀ a b, a ≤ b → a - countExtraBelow K a ≤ b - countExtraBelow K b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | step _ ihb => rw [countExtraBelow_succ]; split_ifs <;> omega
  have hgen : ∀ m ≤ L,
      ((List.range m).filter (fun i => !isExtraIdx K i)).map
        (fun i => (encodeBitsU w).getD i false) =
      w.take (m - countExtraBelow K m) := by
    intro m hm
    induction m with
    | zero => simp [countExtraBelow]
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.map_append, ih (by omega), countExtraBelow_succ]
      simp only [List.filter_cons, List.filter_nil]
      cases hex : isExtraIdx K m
      · simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil, Bool.false_eq_true,
          Nat.add_zero]
        have hlt_u : m < (encodeBitsU w).length := by rw [length_encodeBitsU]; omega
        have hget : (encodeBitsU w).getD m false = dataBitAt w K m := by
          rw [getD_eq_getElem _ _ hlt_u]; exact getElem_encodeBitsU_nonExtra (by omega) hex
        rw [hget]
        have hcm := hcnt_le m
        have hsub : m + 1 - countExtraBelow K m = (m - countExtraBelow K m) + 1 := by omega
        have hidx_lt : m - countExtraBelow K m < w.length := by
          have hL : countExtraBelow K L = K :=
            countExtraBelow_of_le_two_pow (two_pow_padK_pred_lt_totalL hn) (padK_pos w.length)
          have hstep := hdiff (m + 1) L hm
          rw [hL, countExtraBelow_succ, hex] at hstep
          have : L - K = w.length := by simp [L, K, totalL]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep
          omega
        rw [hsub, List.take_succ_eq_append_getElem hidx_lt, dataBitAt, getD_eq_getElem _ _ hidx_lt]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil]
        have hcm := hcnt_le m
        rw [show m + 1 - (countExtraBelow K m + 1) = m - countExtraBelow K m by omega]
  have hfinal := hgen L le_rfl
  have hL : countExtraBelow K L = K :=
    countExtraBelow_of_le_two_pow (two_pow_padK_pred_lt_totalL hn) (padK_pos w.length)
  rw [hL, show L - K = w.length by simp [L, K, totalL], List.take_length] at hfinal
  exact hfinal

/-- Injectivity of `conciseEncodeBits` on words of the same length: from `conciseEncodeBits w s`
one recovers `u = encodeBitsU w`, `s`, and hence `w`. -/
theorem conciseEncodeBits_injective {w₁ w₂ s₁ s₂ : List Bool}
    (hw1 : 1 ≤ w₁.length) (hw2 : 1 ≤ w₂.length)
    (hlen : w₁.length = w₂.length)
    (hs1 : s₁.length = totalL w₁.length) (hs2 : s₂.length = totalL w₂.length)
    (heq : conciseEncodeBits w₁ s₁ = conciseEncodeBits w₂ s₂) :
    w₁ = w₂ ∧ s₁ = s₂ := by
  have hzip_eq : ∀ (a₁ a₂ b₁ b₂ : List Bool),
      a₁.length = b₁.length → a₂.length = b₂.length →
      ((a₁.zip b₁).flatMap fun p => [p.1, p.2]) =
        ((a₂.zip b₂).flatMap fun p => [p.1, p.2]) →
      a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁
    induction a₁ with
    | nil =>
      intro a₂ b₁ b₂ h1 h2 he
      cases b₁ with
      | nil =>
        cases a₂ with
        | nil =>
          cases b₂ with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => simp at h2
        | cons _ _ =>
          cases b₂ with
          | nil => simp at h2
          | cons _ _ => simp at he
      | cons _ _ => simp at h1
    | cons x₁ xs₁ ih =>
      intro a₂ b₁ b₂ h1 h2 he
      cases b₁ with
      | nil => simp at h1
      | cons y₁ ys₁ =>
        cases a₂ with
        | nil =>
          cases b₂ with
          | nil => simp at he
          | cons _ _ => simp at h2
        | cons x₂ xs₂ =>
          cases b₂ with
          | nil => simp at h2
          | cons y₂ ys₂ =>
            simp only [List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append,
              List.cons.injEq] at he
            obtain ⟨rfl, rfl, htail⟩ := he
            obtain ⟨hxs, hys⟩ := ih xs₂ ys₁ ys₂ (by simpa using h1) (by simpa using h2) htail
            exact ⟨congrArg _ hxs, congrArg _ hys⟩
  have ⟨hu, hs⟩ := hzip_eq (encodeBitsU w₁) (encodeBitsU w₂) s₁ s₂
    (by rw [length_encodeBitsU, hs1]) (by rw [length_encodeBitsU, hs2]) heq
  refine ⟨?_, hs⟩
  rw [← filter_nonExtra_encodeBitsU hw1, ← filter_nonExtra_encodeBitsU hw2, hlen, hu]

/-! ## Lemma 11: Deterministic 2-Tag Decoder `decoderTagSystem` -/

/-- Base paired-token symbols of the Lemma 11 2-tag decoder (Table 2 paired notation). -/
inductive DecSym : Type where
  | A (b : Bool)
  | aP (b : Bool)
  | aM (b : Bool)
  | semi
  | B (b : Bool)
  | bP (b : Bool)
  | bM (b : Bool)
  | comma
  | C (b : Bool)
  | cP (b : Bool)
  | cM (b : Bool)
  | dot
  | iTok
  | D (b : Bool)
  | d (b : Bool)
  | e
  deriving DecidableEq, Repr

/-- Plain-parity paired rules (`r0`) for the Lemma 11 decoder (Table 2). -/
def decR0 : DecSym → List (PairedToken DecSym)
  | .A b => [some (.B b), none]
  | .aP b => [some (.bP b)]
  | .aM b => [some (.bM b)]
  | .semi => [some .comma, some .comma]
  | .B b => [some .dot, some (.C b)]
  | .bP b => [some (.cM b)]
  | .bM b => [some (.cM b)]
  | .comma => [some .dot]
  | .C b => [some (.A b)]
  | .cP b => [some (.aP b)]
  | .cM b => [some (.aM b)]
  | .dot => [some .semi]
  | .iTok => [some .e]
  | .D _ => []
  | .d _ => []
  | .e => []

/-- Flipped-parity paired rules (`r1`) for the Lemma 11 decoder (clean Table 2 parity). -/
def decR1 : DecSym → List (PairedToken DecSym)
  | .A b => [some .iTok, none, some (.D b)]
  | .aP _ => []
  | .aM b => [some (.d b)]
  | .semi => [some .iTok]
  | .B true => [some (.cP true), none]
  | .B false => [some (.cP false)]
  | .bP b => [some (.cP b)]
  | .bM b => [some (.cM b)]
  | .comma => []
  | .C b => [some (.A b)]
  | .cP b => [some (.aP b)]
  | .cM b => [some (.aM b)]
  | .dot => [some .semi]
  | .iTok => [some .e]
  | .D _ => []
  | .d _ => []
  | .e => []

/-- Partial rule maps for compiling the standalone Lemma 11 decoder (halting on `D`, `d`, `e`). -/
@[expose] def decRule0Opt : DecSym → Option (List (PairedToken DecSym))
  | .D _ | .d _ | .e => none
  | s => some (decR0 s)

/-- Odd-parity partial rule map for compiling the standalone Lemma 11 decoder. -/
@[expose] def decRule1Opt : DecSym → Option (List (PairedToken DecSym))
  | .D _ | .d _ | .e => none
  | s => some (decR1 s)

/-- The standalone deterministic 2-tag decoder of Lemma 11. -/
@[expose] def decoderTagSystem : TagSystem2 (PairedSym DecSym) :=
  compilePaired decRule0Opt decRule1Opt

theorem decoderTagSystem_isDeterministic : decoderTagSystem.IsDeterministic :=
  compilePaired_isDeterministic _ _

/-- Input encoding `f'(w, s)` as a 2-tag word over `PairedSym DecSym`:
every bit `b` of `conciseEncodeBits w s` is mapped to the plain `A`-symbol `some (.A b, false)`. -/
@[expose] def encodeConciseInput (w s : List Bool) : List (PairedSym DecSym) :=
  (conciseEncodeBits w s).map fun b => some (.A b, false)

theorem length_encodeConciseInput {w s : List Bool} (hs : s.length = totalL w.length) :
    (encodeConciseInput w s).length = 2 * totalL w.length := by
  simp [encodeConciseInput, length_conciseEncodeBits hs]

/-- Target Equation (1) dataword output by Lemma 11:
`D(w[0]) d(w[1]) ... d(w[n-1]) e^{2^K}` (in plain paired encoding). -/
@[expose] def decoderTargetTokens (w : List Bool) : List (PairedToken DecSym) :=
  match w with
  | [] => []
  | b :: rest =>
      [some (.D b)] ++ rest.map (fun x => some (.d x)) ++
        List.replicate (2 ^ padK (b :: rest).length) (some .e)

/-- Encoded target Equation (1) 2-tag word output by Lemma 11. -/
@[expose] def decoderTargetWord (w : List Bool) : List (PairedSym DecSym) :=
  encodeTokens (decoderTargetTokens w)

/-! ### Round-by-Round Invariant Proof of Lemma 11 -/

private inductive BitStatus : Type where
  | unmarked
  | primed
  | marked
  deriving DecidableEq

private def bitStatus (k i : ℕ) : BitStatus :=
  if i % 2 ^ k = 0 then .unmarked
  else if isExtraIdx k (i % 2 ^ k) then .primed
  else .marked

private theorem bitStatus_zero (i : ℕ) : bitStatus 0 i = .unmarked := by
  simp [bitStatus, Nat.mod_one]

private theorem bitStatus_succ (k i : ℕ) :
    bitStatus (k + 1) i =
      match bitStatus k i with
      | .unmarked => if i % 2 ^ (k + 1) = 0 then .unmarked else .primed
      | .primed => if i % 2 ^ (k + 1) < 2 ^ k then .primed else .marked
      | .marked => .marked := by
  unfold bitStatus
  have hmod : i % 2 ^ (k + 1) = i % 2 ^ k + 2 ^ k * ((i / 2 ^ k) % 2) := mod_two_pow_succ i k
  have hlt : i % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hdiv2 : (i / 2 ^ k) % 2 = 0 ∨ (i / 2 ^ k) % 2 = 1 := by omega
  by_cases h0 : i % 2 ^ k = 0
  · simp only [h0, ↓reduceIte]
    rcases hdiv2 with hd | hd
    · simp only [hd, Nat.mul_zero, Nat.add_zero] at hmod
      have h0' : i % 2 ^ (k + 1) = 0 := by omega
      simp [h0']
    · simp only [hd, Nat.mul_one] at hmod
      have h1' : i % 2 ^ (k + 1) = 2 ^ k := by omega
      have hne0 : i % 2 ^ (k + 1) ≠ 0 := by have := Nat.two_pow_pos k; omega
      have hex : isExtraIdx (k + 1) (i % 2 ^ (k + 1)) = true :=
        (isExtraIdx_iff _ _).mpr ⟨k, Nat.lt_succ_self k, h1'⟩
      simp [hne0, hex]
  · simp only [h0, ↓reduceIte]
    have hne0' : i % 2 ^ (k + 1) ≠ 0 := by omega
    cases hex : isExtraIdx k (i % 2 ^ k)
    · simp only [Bool.false_eq_true, ↓reduceIte, hne0']
      have hex' : isExtraIdx (k + 1) (i % 2 ^ (k + 1)) = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨j, hj, hjeq⟩ := (isExtraIdx_iff _ _).mp h
        rcases hdiv2 with hd | hd
        · simp only [hd, Nat.mul_zero, Nat.add_zero] at hmod
          have hjk : j < k := by
            by_contra hge
            have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have : isExtraIdx k (i % 2 ^ k) = true :=
            (isExtraIdx_iff _ _).mpr ⟨j, hjk, hmod.symm.trans hjeq⟩
          simp [hex] at this
        · simp only [hd, Nat.mul_one] at hmod
          have hpowle : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      simp [hex']
    · simp only [↓reduceIte, hne0']
      obtain ⟨j, hj, hjeq⟩ := (isExtraIdx_iff _ _).mp hex
      rcases hdiv2 with hd | hd
      · simp only [hd, Nat.mul_zero, Nat.add_zero] at hmod
        have hlt' : i % 2 ^ (k + 1) < 2 ^ k := by omega
        have hex' : isExtraIdx (k + 1) (i % 2 ^ (k + 1)) = true :=
          (isExtraIdx_iff _ _).mpr ⟨j, Nat.lt_succ_of_lt hj, hmod.trans hjeq⟩
        simp [hlt', hex']
      · simp only [hd, Nat.mul_one] at hmod
        have hge' : ¬ i % 2 ^ (k + 1) < 2 ^ k := by omega
        have hex' : isExtraIdx (k + 1) (i % 2 ^ (k + 1)) = false := by
          rw [Bool.eq_false_iff]
          intro h
          obtain ⟨j', hj', hj'eq⟩ := (isExtraIdx_iff _ _).mp h
          have hpowle : 2 ^ j' ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hge', hex']

private def roundATok (k : ℕ) (u : List Bool) (i : ℕ) : List (PairedToken DecSym) :=
  let b := u.getD i false
  match bitStatus k i with
  | .unmarked => List.replicate (2 ^ k - 1) (some .semi) ++ [some (.A b)]
  | .primed => [some (.aP b)]
  | .marked => [some (.aM b)]

private def roundBTok (k : ℕ) (u : List Bool) (i : ℕ) : List (PairedToken DecSym) :=
  let b := u.getD i false
  match bitStatus k i with
  | .unmarked => List.replicate (2 * (2 ^ k - 1)) (some .comma) ++ [some (.B b), none]
  | .primed => [some (.bP b)]
  | .marked => [some (.bM b)]

private def roundCTok (k : ℕ) (u : List Bool) (i : ℕ) : List (PairedToken DecSym) :=
  let b := u.getD i false
  match bitStatus k i with
  | .unmarked =>
      if i % 2 ^ (k + 1) = 0 then
        List.replicate (2 ^ (k + 1) - 1) (some .dot) ++ [some (.C b)]
      else
        if b then [some (.cP true), none] else [some (.cP false)]
  | .primed =>
      if i % 2 ^ (k + 1) < 2 ^ k then [some (.cP b)] else [some (.cM b)]
  | .marked => [some (.cM b)]

private def stateA (k : ℕ) (u : List Bool) : List (PairedToken DecSym) :=
  (List.range u.length).flatMap (roundATok k u)

private def stateB (k : ℕ) (u : List Bool) : List (PairedToken DecSym) :=
  (List.range u.length).flatMap (roundBTok k u)

private def stateC (k : ℕ) (u : List Bool) : List (PairedToken DecSym) :=
  (List.range u.length).flatMap (roundCTok k u)

private theorem pairedRound_replicate {A : Type*} (r0 r1 : A → List (PairedToken A))
    (p : Bool) (n : ℕ) (a : A) :
    pairedRound r0 r1 p (List.replicate n (some a)) =
      ((List.replicate n (if p then r1 a else r0 a)).flatten, p, n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases p <;> simp only [List.replicate_succ, pairedRound_cons_some_false,
      pairedRound_cons_some_true, ih, List.flatten_cons, Bool.false_eq_true, ↓reduceIte]

private theorem pairedRound_stateA_plain (k : ℕ) (u : List Bool) :
    (pairedRound decR0 decR1 false (stateA k u)).1 = stateB k u ∧
    (pairedRound decR0 decR1 false (stateA k u)).2.1 = false := by
  have hgen : ∀ m,
      (pairedRound decR0 decR1 false ((List.range m).flatMap (roundATok k u))).1 =
        (List.range m).flatMap (roundBTok k u) ∧
      (pairedRound decR0 decR1 false ((List.range m).flatMap (roundATok k u))).2.1 = false := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, pairedRound_append, ih.1, ih.2]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold roundATok roundBTok
      cases bitStatus k m with
      | unmarked =>
        rw [pairedRound_append, pairedRound_replicate]
        simp only [Bool.false_eq_true, ↓reduceIte, decR0, pairedRound_cons_some_false,
          pairedRound_nil, List.append_nil]
        have hrep : (List.replicate (2 ^ k - 1) [some DecSym.comma, some DecSym.comma]).flatten =
            List.replicate (2 * (2 ^ k - 1)) (some DecSym.comma) := by
          clear ih
          induction (2 ^ k - 1) with
          | zero => rfl
          | succ t iht =>
            rw [List.replicate_succ, List.flatten_cons, iht,
              show 2 * (t + 1) = (2 * t + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
            rfl
        rw [hrep]
        simp
      | primed => simp [decR0]
      | marked => simp [decR0]
  exact hgen u.length

/-- Recurrence for `unmarkedCount` on incrementing `m`. -/
private theorem unmarkedCount_succ (m k : ℕ) :
    unmarkedCount (m + 1) k = unmarkedCount m k + if m % 2 ^ k = 0 then 1 else 0 := by
  unfold unmarkedCount
  have hpow : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  by_cases h0 : m % 2 ^ k = 0
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    have h1 : (2 ^ k * q + 2 ^ k - 1) / 2 ^ k = q := by
      have : 2 ^ k * q + 2 ^ k - 1 = (2 ^ k - 1) + 2 ^ k * q := by omega
      rw [this, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt (by omega)]; omega
    have h2 : (2 ^ k * q + 1 + 2 ^ k - 1) / 2 ^ k = q + 1 := by
      have : 2 ^ k * q + 1 + 2 ^ k - 1 = 2 ^ k * (q + 1) := by ring_nf; omega
      rw [this, Nat.mul_div_right _ hpow]
    rw [h1, h2]; simp [h0]
  · have hmod_lt : m % 2 ^ k < 2 ^ k := Nat.mod_lt m hpow
    have hdm := Nat.div_add_mod m (2 ^ k)
    have h1 : (m + 2 ^ k - 1) / 2 ^ k = m / 2 ^ k + 1 := by
      have : m + 2 ^ k - 1 = (m % 2 ^ k - 1) + 2 ^ k * (m / 2 ^ k + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [this, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt (by omega)]; omega
    have h2 : (m + 1 + 2 ^ k - 1) / 2 ^ k = m / 2 ^ k + 1 := by
      have : m + 1 + 2 ^ k - 1 = m % 2 ^ k + 2 ^ k * (m / 2 ^ k + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [this, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hmod_lt]; omega
    rw [h1, h2]; simp [h0]

private theorem pairedRound_stateB_plain (k : ℕ) (u : List Bool) :
    (pairedRound decR0 decR1 false (stateB k u)).1 = stateC k u ∧
    (pairedRound decR0 decR1 false (stateB k u)).2.1 =
      decide (unmarkedCount u.length k % 2 = 1) := by
  have hgen : ∀ m,
      (pairedRound decR0 decR1 false ((List.range m).flatMap (roundBTok k u))).1 =
        (List.range m).flatMap (roundCTok k u) ∧
      (pairedRound decR0 decR1 false ((List.range m).flatMap (roundBTok k u))).2.1 =
        decide (unmarkedCount m k % 2 = 1) := by
    intro m
    induction m with
    | zero =>
      have h0 : unmarkedCount 0 k = 0 := by
        unfold unmarkedCount; have := Nat.two_pow_pos k; exact Nat.div_eq_of_lt (by omega)
      simp [h0]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, pairedRound_append, ih.1, ih.2]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hpow : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have hdiv_step := unmarkedCount_succ m k
      have hpar_eq : ∀ q : ℕ, unmarkedCount m k = q →
          (m % 2 ^ k = 0 → q = m / 2 ^ k) ∧ (m % 2 ^ k ≠ 0 → q = m / 2 ^ k + 1) := by
        intro q hq
        subst hq
        unfold unmarkedCount
        constructor
        · intro h0
          obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
          have h1 : (2 ^ k * r + 2 ^ k - 1) / 2 ^ k = r := by
            have : 2 ^ k * r + 2 ^ k - 1 = (2 ^ k - 1) + 2 ^ k * r := by omega
            rw [this, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt (by omega)]
            omega
          rw [h1, Nat.mul_div_right _ hpow]
        · intro hne
          have hmod_lt : m % 2 ^ k < 2 ^ k := Nat.mod_lt m hpow
          have hdm := Nat.div_add_mod m (2 ^ k)
          have : m + 2 ^ k - 1 = (m % 2 ^ k - 1) + 2 ^ k * (m / 2 ^ k + 1) := by
            rw [Nat.mul_add, mul_one]; omega
          rw [this, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt (by omega)]
          omega
      unfold roundBTok roundCTok
      cases hbs : bitStatus k m with
      | unmarked =>
        have hm0 : m % 2 ^ k = 0 := by unfold bitStatus at hbs; split_ifs at hbs with h0; simp_all
        have hq := (hpar_eq _ rfl).1 hm0
        rw [pairedRound_append, pairedRound_replicate]
        by_cases hodd : unmarkedCount m k % 2 = 1
        · have hmod2 : m % 2 ^ (k + 1) ≠ 0 := by
            have h1 := mod_two_pow_succ m k
            rw [hm0, show (m / 2 ^ k) % 2 = 1 by omega] at h1
            have := Nat.two_pow_pos k; omega
          have hfl : (List.replicate (2 * (2 ^ k - 1)) ([] : List (PairedToken DecSym))).flatten =
              [] := by
            clear ih hdiv_step hpar_eq hq hodd hmod2
            induction (2 * (2 ^ k - 1)) with
            | zero => rfl
            | succ t iht => simp [List.replicate_succ, iht]
          simp only [hodd, decide_true, ↓reduceIte, decR1, hfl, List.nil_append, hmod2,
            hdiv_step, hm0]
          cases u.getD m false <;> simp [decR1] <;> omega
        · have hmod2 : m % 2 ^ (k + 1) = 0 := by
            have h1 := mod_two_pow_succ m k
            rw [hm0, show (m / 2 ^ k) % 2 = 0 by omega] at h1; omega
          have hfl : (List.replicate (2 * (2 ^ k - 1)) [some DecSym.dot]).flatten =
              List.replicate (2 * (2 ^ k - 1)) (some DecSym.dot) := by
            clear ih hdiv_step hpar_eq hq hodd hmod2
            induction (2 * (2 ^ k - 1)) with
            | zero => rfl
            | succ t iht => simp [List.replicate_succ, iht]
          have hrep : List.replicate (2 * (2 ^ k - 1)) (some DecSym.dot) ++ [some DecSym.dot] =
              List.replicate (2 ^ (k + 1) - 1) (some DecSym.dot) := by
            rw [← List.replicate_succ']
            congr 1; rw [pow_succ]; omega
          simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte, decR0, hfl, hmod2,
            pairedRound_cons_some_false, pairedRound_cons_none_false, pairedRound_nil,
            List.append_nil, hdiv_step, hm0]
          exact ⟨by simp only [← hrep, List.append_assoc]; rfl, by simp; omega⟩
      | primed =>
        have hmne : m % 2 ^ k ≠ 0 := by unfold bitStatus at hbs; split_ifs at hbs with h0; simp_all
        have hq := (hpar_eq _ rfl).2 hmne
        have hlt_iff : unmarkedCount m k % 2 = 1 ↔ m % 2 ^ (k + 1) < 2 ^ k := by
          have h1 := mod_two_pow_succ m k
          have hmlt := Nat.mod_lt m hpow
          rcases (by omega : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1) with hd | hd <;>
            simp only [hd, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h1 <;> omega
        by_cases hodd : unmarkedCount m k % 2 = 1
        · have hlt' := hlt_iff.mp hodd
          simp [hodd, hlt', decR1, hdiv_step, hmne]
        · have hge' : ¬ m % 2 ^ (k + 1) < 2 ^ k := fun h => hodd (hlt_iff.mpr h)
          simp [hodd, hge', decR0, hdiv_step, hmne]
      | marked =>
        have hmne : m % 2 ^ k ≠ 0 := by unfold bitStatus at hbs; split_ifs at hbs with h0; simp_all
        by_cases hodd : unmarkedCount m k % 2 = 1
        · simp [hodd, decR1, hdiv_step, hmne]
        · simp [hodd, decR0, hdiv_step, hmne]
  exact hgen u.length

/-- Count of `true` entries in `u` at 0-based indices `i` with `i % 2 ^ (k + 1) = 2 ^ k`. -/
private def allMarkedOnesU (u : List Bool) (k : ℕ) : ℕ :=
  ((List.range u.length).filter fun i =>
    decide (i % 2 ^ (k + 1) = 2 ^ k ∧ u.getD i false = true)).length

private theorem pairedRound_stateC (k : ℕ) (u : List Bool) (p0 : Bool) :
    (pairedRound decR0 decR1 p0 (stateC k u)).1 = stateA (k + 1) u ∧
    (pairedRound decR0 decR1 p0 (stateC k u)).2.1 =
      xor p0 (decide (allMarkedOnesU u k % 2 = 1)) := by
  have hgen : ∀ m,
      (pairedRound decR0 decR1 p0 ((List.range m).flatMap (roundCTok k u))).1 =
        (List.range m).flatMap (roundATok (k + 1) u) ∧
      (pairedRound decR0 decR1 p0 ((List.range m).flatMap (roundCTok k u))).2.1 =
        xor p0 (decide (((List.range m).filter fun i =>
          decide (i % 2 ^ (k + 1) = 2 ^ k ∧ u.getD i false = true)).length % 2 = 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, pairedRound_append, ih.1, ih.2]
      rw [List.filter_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons,
        List.filter_nil]
      set q := ((List.range m).filter fun i =>
        decide (i % 2 ^ (k + 1) = 2 ^ k ∧ u.getD i false = true)).length
      unfold roundCTok roundATok
      rw [bitStatus_succ]
      have hpow : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      cases hbs : bitStatus k m with
      | unmarked =>
        have hm0 : m % 2 ^ k = 0 := by unfold bitStatus at hbs; split_ifs at hbs with h0; simp_all
        by_cases h0' : m % 2 ^ (k + 1) = 0
        · have hne0 : (0 : ℕ) ≠ 2 ^ k := by omega
          simp only [h0', hne0, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_nil, Nat.add_zero]
          rw [pairedRound_append, pairedRound_replicate]
          have hrep : ∀ p : Bool,
              (List.replicate (2 ^ (k + 1) - 1) (if p then decR1 .dot else decR0 .dot)).flatten =
                List.replicate (2 ^ (k + 1) - 1) (some .semi) := by
            intro p
            cases p <;> simp only [decR0, decR1, Bool.false_eq_true, ↓reduceIte] <;>
            · clear ih
              induction (2 ^ (k + 1) - 1) with
              | zero => rfl
              | succ t iht => simp [List.replicate_succ, iht]
          rw [hrep]
          set p1 := xor p0 (decide (q % 2 = 1))
          cases p1 <;> simp [decR0, decR1]
        · have hm2k : m % 2 ^ (k + 1) = 2 ^ k := by
            have h1 := mod_two_pow_succ m k
            rcases (by omega : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1) with hd | hd <;>
              simp only [hd, hm0, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] at h1 <;>
              omega
          have h2kne0 : 2 ^ k ≠ 0 := by omega
          simp only [hm2k, h2kne0, ↓reduceIte, true_and]
          cases hb : u.getD m false
          · simp only [Bool.false_eq_true, decide_false, ↓reduceIte, List.length_nil, Nat.add_zero]
            set p1 := xor p0 (decide (q % 2 = 1))
            cases p1 <;> simp [decR0, decR1]
          · simp only [decide_true, ↓reduceIte, List.length_singleton]
            cases p0 <;> by_cases hq : q % 2 = 1 <;> simp [hq, decR0, decR1] <;> omega
      | primed =>
        have hmne : m % 2 ^ k ≠ 0 := by unfold bitStatus at hbs; split_ifs at hbs with h0; simp_all
        have hne2k : m % 2 ^ (k + 1) ≠ 2 ^ k := by
          have h1 := mod_two_pow_succ m k; have hmlt := Nat.mod_lt m hpow
          rcases (by omega : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1) with hd | hd <;>
            simp only [hd, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h1 <;> omega
        simp only [hne2k, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_nil, Nat.add_zero]
        set p1 := xor p0 (decide (q % 2 = 1))
        split_ifs <;> cases p1 <;> simp [decR0, decR1]
      | marked =>
        have hmne : m % 2 ^ k ≠ 0 := by unfold bitStatus at hbs; split_ifs at hbs with h0; simp_all
        have hne2k : m % 2 ^ (k + 1) ≠ 2 ^ k := by
          have h1 := mod_two_pow_succ m k; have hmlt := Nat.mod_lt m hpow
          rcases (by omega : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1) with hd | hd <;>
            simp only [hd, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h1 <;> omega
        simp only [hne2k, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_nil, Nat.add_zero]
        set p1 := xor p0 (decide (q % 2 = 1))
        cases p1 <;> simp [decR0, decR1]
  exact hgen u.length

/-- Connecting `allMarkedOnesU (encodeBitsU w) k` to `markedDataOnes w k + parityBit w k`. -/
private theorem allMarkedOnesU_encodeBitsU {w : List Bool} (hn : 1 ≤ w.length)
    {k : ℕ} (hk : k < padK w.length) :
    allMarkedOnesU (encodeBitsU w) k =
      markedDataOnes w k + if parityBit w k then 1 else 0 := by
  unfold allMarkedOnesU markedDataOnes
  rw [length_encodeBitsU]
  set K := padK w.length
  set L := totalL w.length
  have h2k_lt : 2 ^ k < L := by
    have h1 : 2 ^ (K - 1) < L := two_pow_padK_pred_lt_totalL hn
    have h2 : 2 ^ k ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hgen : ∀ m ≤ L,
      ((List.range m).filter fun i =>
        decide (i % 2 ^ (k + 1) = 2 ^ k ∧ (encodeBitsU w).getD i false = true)).length =
      ((List.range m).filter fun i =>
        decide (i % 2 ^ (k + 1) = 2 ^ k ∧ i ≠ 2 ^ k ∧ dataBitAt w K i = true)).length +
      if 2 ^ k < m ∧ parityBit w k = true then 1 else 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append,
        List.filter_append, List.length_append, ih (by omega)]
      simp only [List.filter_cons, List.filter_nil]
      by_cases heq : m = 2 ^ k
      · subst heq
        have hmod : 2 ^ k % 2 ^ (k + 1) = 2 ^ k :=
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
        have hlt_u : 2 ^ k < (encodeBitsU w).length := by rw [length_encodeBitsU]; exact h2k_lt
        have hget : (encodeBitsU w).getD (2 ^ k) false = parityBit w k := by
          rw [getD_eq_getElem _ _ hlt_u]
          exact getElem_encodeBitsU_extra hn hk
        have hlt1 : 2 ^ k < 2 ^ k + 1 := Nat.lt_succ_self _
        rw [hget]
        cases parityBit w k <;> simp [hmod, hlt1]
      · have hiff : 2 ^ k < m + 1 ↔ 2 ^ k < m := by omega
        by_cases hmod : m % 2 ^ (k + 1) = 2 ^ k
        · have hne_ex : isExtraIdx K m = false := by
            rw [Bool.eq_false_iff]
            intro hex
            obtain ⟨j, -, hjeq⟩ := (isExtraIdx_iff _ _).mp hex
            subst hjeq
            have hne_jk : j ≠ k := fun h => heq (by rw [h])
            rcases lt_or_gt_of_ne hne_jk with hlt | hgt
            · have : 2 ^ j < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
              rw [Nat.mod_eq_of_lt this] at hmod
              have : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by omega) hlt
              omega
            · have hdvd : 2 ^ (k + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
              rw [Nat.mod_eq_zero_of_dvd hdvd] at hmod
              have := Nat.two_pow_pos k
              omega
          have hlt_u : m < (encodeBitsU w).length := by rw [length_encodeBitsU]; omega
          have hget : (encodeBitsU w).getD m false = dataBitAt w K m := by
            rw [getD_eq_getElem _ _ hlt_u]
            exact getElem_encodeBitsU_nonExtra (by omega) hne_ex
          rw [hget]
          simp only [hmod, heq, hiff, true_and, ne_eq, not_false_eq_true]
          cases dataBitAt w K m <;> simp; omega
        · simp [hmod, hiff]
  have hfin := hgen L le_rfl
  simpa [h2k_lt] using hfin

/-- Parity check after iteration `k`: `false` for `k < K - 1`, and `true` for `k = K - 1`. -/
private theorem exit_parity_iter {w : List Bool} (hn : 1 ≤ w.length)
    {k : ℕ} (hk : k < padK w.length) :
    xor (decide (unmarkedCount (encodeBitsU w).length k % 2 = 1))
        (decide (allMarkedOnesU (encodeBitsU w) k % 2 = 1)) =
      decide (k = padK w.length - 1) := by
  rw [length_encodeBitsU, allMarkedOnesU_encodeBitsU hn hk]
  unfold parityBit
  by_cases hlast : k = padK w.length - 1
  · simp only [hlast, ↓reduceIte, decide_true]
    by_cases hsum : (unmarkedCount (totalL w.length) k + markedDataOnes w k + 1) % 2 = 1 <;>
      by_cases ha : unmarkedCount (totalL w.length) k % 2 = 1 <;>
      by_cases hb : markedDataOnes w k % 2 = 1 <;> simp_all <;> omega
  · simp only [hlast, ↓reduceIte, decide_false]
    by_cases hsum : (unmarkedCount (totalL w.length) k + markedDataOnes w k + 0) % 2 = 1 <;>
      by_cases ha : unmarkedCount (totalL w.length) k % 2 = 1 <;>
      by_cases hb : markedDataOnes w k % 2 = 1 <;> simp_all <;> omega

/-- Final A-round at `k = K`, `p = true` produces `iTok^{2^K} ++ [none, D(w[0])] ++ d(w.tail)`. -/
private theorem pairedRound_stateA_final {w : List Bool} (hn : 1 ≤ w.length) :
    let u := encodeBitsU w
    let K := padK w.length
    (pairedRound decR0 decR1 true (stateA K u)).1 =
      List.replicate (2 ^ K) (some .iTok) ++ [none, some (.D (w.headD false))] ++
        w.tail.map (fun b => some (.d b)) ∧
    (pairedRound decR0 decR1 true (stateA K u)).2.1 = true := by
  set u := encodeBitsU w
  set K := padK w.length
  set L := totalL w.length
  have hLu : u.length = L := length_encodeBitsU w
  have hLle : L ≤ 2 ^ K := totalL_le_two_pow_padK hn
  have hLpos : 1 ≤ L := by simp [L, totalL]; omega
  -- Split `List.range L` into `0` and `(List.range (L - 1)).map (· + 1)`
  have hrange : List.range u.length = 0 :: (List.range (L - 1)).map (· + 1) := by
    rw [hLu]
    cases hL : L with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      exact List.range_succ_eq_map
  have hu0 : u.getD 0 false = w.headD false := by
    have h0lt : 0 < u.length := by omega
    have hne : isExtraIdx K 0 = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨j, -, hj⟩ := (isExtraIdx_iff _ _).mp h
      have := Nat.two_pow_pos j
      omega
    rw [getD_eq_getElem _ _ h0lt]
    rw [getElem_encodeBitsU_nonExtra (w := w) (i := 0) (by omega) hne]
    cases w with
    | nil => simp at hn
    | cons b bs => simp [dataBitAt]
  have htail : ∀ m ≤ L - 1,
      (pairedRound decR0 decR1 true
        (((List.range m).map (· + 1)).flatMap (roundATok K u))).1 =
        (((List.range m).map (· + 1)).filter (fun i => !isExtraIdx K i)).map
          (fun i => some (.d (u.getD i false))) ∧
      (pairedRound decR0 decR1 true
        (((List.range m).map (· + 1)).flatMap (roundATok K u))).2.1 = true := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatMap_append, pairedRound_append,
        (ih (by omega)).1, (ih (by omega)).2, List.filter_append, List.map_append]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.filter_cons, List.filter_nil]
      have hlt2K : m + 1 < 2 ^ K := by omega
      have hmod : (m + 1) % 2 ^ K = m + 1 := Nat.mod_eq_of_lt hlt2K
      have hbs : bitStatus K (m + 1) =
          if isExtraIdx K (m + 1) then .primed else .marked := by
        unfold bitStatus; simp [hmod]
      have hrt : roundATok K u (m + 1) =
          if isExtraIdx K (m + 1) then [some (.aP (u.getD (m + 1) false))]
          else [some (.aM (u.getD (m + 1) false))] := by
        unfold roundATok; rw [hbs]; cases isExtraIdx K (m + 1) <;> rfl
      rw [hrt]
      cases isExtraIdx K (m + 1) <;> simp [decR1]
  have htail_full := htail (L - 1) le_rfl
  have hfilt_w : (((List.range (L - 1)).map (· + 1)).filter (fun i => !isExtraIdx K i)).map
      (fun i => u.getD i false) = w.tail := by
    have hfull : ((List.range L).filter fun i => !isExtraIdx K i).map
        (fun i => u.getD i false) = w := filter_nonExtra_encodeBitsU hn
    have hr0 : List.range L = 0 :: (List.range (L - 1)).map (· + 1) := by
      rwa [hLu] at hrange
    rw [hr0] at hfull
    have hne0 : isExtraIdx K 0 = false := by
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨j, -, hj⟩ := (isExtraIdx_iff _ _).mp h
      have := Nat.two_pow_pos j; omega
    simp only [List.filter_cons, hne0, Bool.not_false, ↓reduceIte, List.map_cons] at hfull
    have := congrArg List.tail hfull
    simpa [List.tail_cons] using this
  dsimp only
  unfold stateA
  rw [hrange, List.flatMap_cons, pairedRound_append]
  have h0_eval : pairedRound decR0 decR1 true (roundATok K u 0) =
      (List.replicate (2 ^ K) (some .iTok) ++ [none, some (.D (w.headD false))], true, 2 ^ K) := by
    unfold roundATok
    have hb0 : bitStatus K 0 = .unmarked := by simp [bitStatus]
    rw [hb0, pairedRound_append, pairedRound_replicate]
    have hfl : (List.replicate (2 ^ K - 1) [some DecSym.iTok]).flatten =
        List.replicate (2 ^ K - 1) (some DecSym.iTok) := by
      clear htail htail_full hfilt_w
      induction (2 ^ K - 1) with
      | zero => rfl
      | succ t iht => simp [List.replicate_succ, iht]
    have hrep : List.replicate (2 ^ K - 1) (some DecSym.iTok) ++ [some DecSym.iTok] =
        List.replicate (2 ^ K) (some DecSym.iTok) := by
      rw [← List.replicate_succ']; congr 1; have := Nat.two_pow_pos K; omega
    simp only [↓reduceIte, decR1, hfl, pairedRound_cons_some_true, pairedRound_nil,
      List.append_nil, hu0, Prod.mk.injEq]
    refine ⟨?_, trivial, ?_⟩
    · have hsplit : [some DecSym.iTok, none, some (DecSym.D (w.headD false))] =
          [some DecSym.iTok] ++ [none, some (DecSym.D (w.headD false))] := rfl
      rw [hsplit, ← List.append_assoc, hrep]
    · have := Nat.two_pow_pos K; omega
  rw [h0_eval]
  simp only [htail_full.1, htail_full.2, List.append_assoc, and_true]
  rw [← hfilt_w, List.map_map]
  rfl

/-- Initial round: reading `encodeConciseInput w s` (length `2 * L`) in `L` steps discards `s`
and yields `encodeTokens (stateB 0 (encodeBitsU w))`! -/
private theorem init_round_reachesIn {T : TagSystem2 (PairedSym DecSym)}
    (hA0 : ∀ b, encodeTokens (decR0 (.A b)) ∈ T.rules (some (.A b, false)))
    (u s : List Bool) (hs : s.length = u.length) :
    T.ReachesIn u.length
      (((u.zip s).flatMap fun p => [p.1, p.2]).map fun b => some (.A b, false))
      (encodeTokens (stateB 0 u)) := by
  have hgen : ∀ (u' s' : List Bool) (acc : List (PairedSym DecSym)),
      s'.length = u'.length →
      T.ReachesIn u'.length
        ((((u'.zip s').flatMap fun p => [p.1, p.2]).map fun b => some (.A b, false)) ++ acc)
        (acc ++ encodeTokens (u'.flatMap fun b => [some (.B b), none])) := by
    intro u'
    induction u' with
    | nil =>
      intro s' acc hs'
      cases s' with
      | nil =>
        simp only [List.length_nil, List.zip_nil_right, List.flatMap_nil, List.map_nil,
          List.nil_append, encodeTokens_nil, List.append_nil]
        exact .zero _
      | cons _ _ => simp at hs'
    | cons b bs ih =>
      intro s' acc hs'
      cases s' with
      | nil => simp at hs'
      | cons c cs =>
        have hstep : T.Step
            (some (.A b, false) :: some (.A c, false) ::
              ((((bs.zip cs).flatMap fun p => [p.1, p.2]).map fun x => some (.A x, false)) ++ acc))
            ((((bs.zip cs).flatMap fun p => [p.1, p.2]).map fun x => some (.A x, false)) ++
              (acc ++ encodeTokens [some (.B b), none])) := by
          rw [← List.append_assoc]
          exact TagSystem2.Step.mk (hA0 b)
        have hrest := ih cs (acc ++ encodeTokens [some (.B b), none]) (by simpa using hs')
        simp only [List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append,
          List.map_cons, List.length_cons]
        rw [Nat.add_comm]
        simpa [encodeTokens_append, List.append_assoc] using
          (TagSystem2.ReachesIn.single hstep).trans hrest
  have h0 := hgen u s [] hs
  have hstateB0 : stateB 0 u = u.flatMap (fun b => [some (.B b), none]) := by
    unfold stateB
    have : ∀ m ≤ u.length,
        (List.range m).flatMap (roundBTok 0 u) =
          (u.take m).flatMap (fun b => [some (.B b), none]) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, ih (by omega),
          List.take_succ_eq_append_getElem (by omega), List.flatMap_append]
        have hget : u.getD m false = u[m]'(by omega) := getD_eq_getElem u false (i := m) (by omega)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, roundBTok, bitStatus_zero,
          hget, Nat.pow_zero, Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.nil_append]
    simpa using this u.length le_rfl
  rw [hstateB0]
  simpa using h0

/-- Partial round over the leading `iTok^{2^K}` and `none` (`λ`) after Final A-round. -/
private theorem partial_iTok_reachesIn {T : TagSystem2 (PairedSym DecSym)}
    (hi1 : encodeTokens [some .e] ∈ T.rules (some (.iTok, true)))
    (m : ℕ) (tailToks : List (PairedToken DecSym)) (_htail : tailToks ≠ []) :
    T.ReachesIn m
      (tailIf true (encodeTokens (List.replicate m (some .iTok) ++ [none] ++ tailToks)))
      (encodeTokens (tailToks ++ List.replicate m (some .e))) := by
  have hgen : ∀ (r : ℕ) (acc : List (PairedSym DecSym)),
      T.ReachesIn r
        (tailIf true (encodeTokens (List.replicate r (some .iTok) ++ [none] ++ tailToks) ++ acc))
        (encodeTokens tailToks ++ acc ++ encodeTokens (List.replicate r (some .e))) := by
    intro r
    induction r with
    | zero =>
      intro acc
      simp only [List.replicate_zero, List.nil_append,
        encodeTokens_cons_none, List.cons_append, tailIf_true, List.tail_cons, encodeTokens_nil,
        List.append_nil]
      exact .zero _
    | succ r ih =>
      intro acc
      simp only [List.replicate_succ, List.cons_append, encodeTokens_cons_some, tailIf_true,
        List.tail_cons]
      have hne : encodeTokens (List.replicate r (some DecSym.iTok) ++ [none] ++ tailToks) ++
          acc ≠ [] := by
        simp [List.append_eq_nil_iff, encodeTokens_eq_nil_iff]
      obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne
      have h1 : T.Step
          (some (DecSym.iTok, true) ::
            (encodeTokens (List.replicate r (some DecSym.iTok) ++ [none] ++ tailToks) ++ acc))
          ((encodeTokens (List.replicate r (some DecSym.iTok) ++ [none] ++ tailToks) ++
            (acc ++ encodeTokens [some DecSym.e])).tail) := by
        have htl : (encodeTokens (List.replicate r (some DecSym.iTok) ++ [none] ++ tailToks) ++
              acc).tail ++ encodeTokens [some DecSym.e] =
            (encodeTokens (List.replicate r (some DecSym.iTok) ++ [none] ++ tailToks) ++
              (acc ++ encodeTokens [some DecSym.e])).tail := by
          rw [← List.append_assoc, List.tail_append_of_ne_nil hne]
        rw [← htl, hxs]
        simpa using TagSystem2.Step.mk (b := x) (rest := xs) hi1
      have hrest := ih (acc ++ encodeTokens [some DecSym.e])
      rw [tailIf_true] at hrest
      rw [Nat.add_comm]
      have hcomb := (TagSystem2.ReachesIn.single h1).trans hrest
      have hrhs : encodeTokens tailToks ++ (acc ++ encodeTokens [some DecSym.e]) ++
            encodeTokens (List.replicate r (some DecSym.e)) =
          encodeTokens tailToks ++ acc ++
            encodeTokens (some DecSym.e :: List.replicate r (some DecSym.e)) := by
        simp [encodeTokens_cons_some, List.append_assoc]
      simpa [hrhs] using hcomb
  have h0 := hgen m []
  simpa [encodeTokens_append] using h0

/-- Tight length bound for `stateA k u`. -/
private theorem length_stateA_tight (k : ℕ) (u : List Bool) :
    (stateA k u).length ≤ u.length + 2 ^ k * unmarkedCount u.length k := by
  have hgen : ∀ m,
      ((List.range m).flatMap (roundATok k u)).length ≤ m + 2 ^ k * unmarkedCount m k := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, unmarkedCount_succ]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have htok : (roundATok k u m).length ≤ 1 + 2 ^ k * (if m % 2 ^ k = 0 then 1 else 0) := by
        unfold roundATok bitStatus
        split_ifs with h0
        · simp; omega
        all_goals simp
      have hdist := Nat.mul_add (2 ^ k) (unmarkedCount m k) (if m % 2 ^ k = 0 then 1 else 0)
      omega
  exact hgen u.length

private theorem length_stateB_tight (k : ℕ) (u : List Bool) :
    (stateB k u).length ≤ 2 * u.length + 2 * (2 ^ k * unmarkedCount u.length k) := by
  have hgen : ∀ m,
      ((List.range m).flatMap (roundBTok k u)).length ≤
        2 * m + 2 * (2 ^ k * unmarkedCount m k) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, unmarkedCount_succ]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have htok : (roundBTok k u m).length ≤
          2 + 2 * (2 ^ k * (if m % 2 ^ k = 0 then 1 else 0)) := by
        unfold roundBTok bitStatus
        split_ifs with h0
        · simp; omega
        all_goals simp
      have hdist := Nat.mul_add (2 ^ k) (unmarkedCount m k) (if m % 2 ^ k = 0 then 1 else 0)
      omega
  exact hgen u.length

private theorem length_stateC_tight (k : ℕ) (u : List Bool) :
    (stateC k u).length ≤ 2 * u.length + 2 ^ (k + 1) * unmarkedCount u.length (k + 1) := by
  have hgen : ∀ m,
      ((List.range m).flatMap (roundCTok k u)).length ≤
        2 * m + 2 ^ (k + 1) * unmarkedCount m (k + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, unmarkedCount_succ]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have htok : (roundCTok k u m).length ≤
          2 + 2 ^ (k + 1) * (if m % 2 ^ (k + 1) = 0 then 1 else 0) := by
        unfold roundCTok
        cases bitStatus k m with
        | unmarked =>
          by_cases h0' : m % 2 ^ (k + 1) = 0
          · simp only [h0', ↓reduceIte, List.length_append, List.length_replicate,
              List.length_singleton, mul_one]; omega
          · simp only [h0', ↓reduceIte, mul_zero]; split_ifs <;> simp
        | primed => split_ifs <;> simp <;> omega
        | marked => simp; omega
      have hdist := Nat.mul_add (2 ^ (k + 1)) (unmarkedCount m (k + 1))
        (if m % 2 ^ (k + 1) = 0 then 1 else 0)
      omega
  exact hgen u.length

private theorem two_pow_mul_unmarkedCount_le {L k : ℕ} (hk : 2 ^ k ≤ 2 * L) :
    2 ^ k * unmarkedCount L k ≤ 3 * L := by
  unfold unmarkedCount
  have h1 : 2 ^ k * ((L + 2 ^ k - 1) / 2 ^ k) ≤ L + 2 ^ k - 1 :=
    Nat.mul_div_le (L + 2 ^ k - 1) (2 ^ k)
  omega

/-- Generic Lemma 11 reachability for any 2-tag system `T` containing the decoder rules
(used both for standalone `decoderTagSystem` and for Corollary 12's combined system). -/
theorem decoder_reachesIn_of_rules {T : TagSystem2 (PairedSym DecSym)}
    (hlam : [] ∈ T.rules none)
    (hrule0 : ∀ s, (match s with | .D _ | .d _ | .e => False | _ => True) →
      encodeTokens (decR0 s) ∈ T.rules (some (s, false)))
    (hrule1 : ∀ s, (match s with | .D _ | .d _ | .e => False | _ => True) →
      encodeTokens (decR1 s) ∈ T.rules (some (s, true)))
    {w s : List Bool} (hn : 1 ≤ w.length) (hs : s.length = totalL w.length) :
    ∃ steps ≤ 30 * totalL w.length * (padK w.length + 1),
      T.ReachesIn steps (encodeConciseInput w s) (decoderTargetWord w) := by
  set u := encodeBitsU w
  set K := padK w.length
  set L := totalL w.length
  have hLu : u.length = L := length_encodeBitsU w
  have hKpos : 1 ≤ K := padK_pos w.length
  have hLpos : 1 ≤ L := by simp [L, totalL]; omega
  have hLge2 : 2 ≤ L := by simp [L, totalL]; omega
  have hLle : L ≤ 2 ^ K := totalL_le_two_pow_padK hn
  have h2K_lt : 2 ^ K < 2 * L := two_pow_padK_lt_two_mul_totalL hn
  have hmemA : ∀ k a, some a ∈ stateA k u →
      (match a with | .D _ | .d _ | .e => False | _ => True) := by
    intro k a ha; unfold stateA at ha; rw [List.mem_flatMap] at ha
    obtain ⟨i, -, hi⟩ := ha; unfold roundATok at hi
    cases hbs : bitStatus k i <;> rw [hbs] at hi
    · simp only [List.mem_append, List.mem_replicate, List.mem_singleton, Option.some.injEq] at hi
      rcases hi with ⟨-, rfl⟩ | rfl <;> trivial
    · simp only [List.mem_singleton, Option.some.injEq] at hi; subst hi; trivial
    · simp only [List.mem_singleton, Option.some.injEq] at hi; subst hi; trivial
  have hmemB : ∀ k a, some a ∈ stateB k u →
      (match a with | .D _ | .d _ | .e => False | _ => True) := by
    intro k a ha; unfold stateB at ha; rw [List.mem_flatMap] at ha
    obtain ⟨i, -, hi⟩ := ha; unfold roundBTok at hi
    cases hbs : bitStatus k i <;> rw [hbs] at hi
    · simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        Option.some.injEq, reduceCtorEq, or_false] at hi
      rcases hi with ⟨-, rfl⟩ | rfl <;> trivial
    · simp only [List.mem_singleton, Option.some.injEq] at hi; subst hi; trivial
    · simp only [List.mem_singleton, Option.some.injEq] at hi; subst hi; trivial
  have hmemC : ∀ k a, some a ∈ stateC k u →
      (match a with | .D _ | .d _ | .e => False | _ => True) := by
    intro k a ha; unfold stateC at ha; rw [List.mem_flatMap] at ha
    obtain ⟨i, -, hi⟩ := ha; unfold roundCTok at hi
    cases hbs : bitStatus k i <;> rw [hbs] at hi
    · by_cases hmod : i % 2 ^ (k + 1) = 0
      · simp only [hmod, ↓reduceIte, List.mem_append, List.mem_replicate, List.mem_singleton,
          Option.some.injEq] at hi; rcases hi with ⟨-, rfl⟩ | rfl <;> trivial
      · simp only [hmod, ↓reduceIte] at hi
        split_ifs at hi <;> simp only [List.mem_cons, List.not_mem_nil, Option.some.injEq,
          reduceCtorEq, or_false] at hi <;> (subst hi; trivial)
    · by_cases hlt : i % 2 ^ (k + 1) < 2 ^ k <;>
        (simp only [hlt, ↓reduceIte, List.mem_singleton,
          Option.some.injEq] at hi; subst hi; trivial)
    · simp only [List.mem_singleton, Option.some.injEq] at hi; subst hi; trivial
  have hrange0 : List.range u.length = 0 :: (List.range (L - 1)).map (· + 1) := by
    rw [hLu]; cases hL : L with
    | zero => omega
    | succ m => simpa using (List.range_succ_eq_map (n := m))
  have hsafeA : ∀ k p, (p = false ∨ 1 ≤ k) → PairedSafe decR0 decR1 p (stateA k u) false := by
    intro k p hp; unfold stateA; rw [hrange0, List.flatMap_cons]
    have hne_tail : ((List.range (L - 1)).map (· + 1)).flatMap (roundATok k u) ≠ [] := by
      intro hemp
      have hmem1 : 1 ∈ (List.range (L - 1)).map (· + 1) :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      have hround_ne : roundATok k u 1 ≠ [] := by unfold roundATok; cases bitStatus k 1 <;> simp
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hround_ne
      have : x ∈ ((List.range (L - 1)).map (· + 1)).flatMap (roundATok k u) :=
        List.mem_flatMap.mpr ⟨1, hmem1, hx⟩
      rw [hemp] at this; simp at this
    have hb0 : bitStatus k 0 = .unmarked := by simp [bitStatus]
    have hhd : roundATok k u 0 =
        List.replicate (2 ^ k - 1) (some DecSym.semi) ++ [some (.A (u.getD 0 false))] := by
      unfold roundATok; rw [hb0]
    rw [hhd]
    cases hk0 : 2 ^ k - 1 with
    | zero =>
      have hp0 : p = false := by
        rcases hp with rfl | hk1
        · rfl
        · have : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by simp
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
          omega
      subst hp0
      simp only [List.replicate_zero, List.nil_append, List.cons_append]
      exact pairedSafe_cons_some_of_ne_nil decR0 decR1 hne_tail (by simp [decR0])
    | succ t =>
      simp only [List.replicate_succ, List.cons_append]
      exact pairedSafe_cons_some_of_ne_nil decR0 decR1 (by simp) (by cases p <;> simp [decR0,
        decR1])
  have hsafeB : ∀ k, PairedSafe decR0 decR1 false (stateB k u) false := by
    intro k; unfold stateB; rw [hrange0, List.flatMap_cons]
    have hb0 : bitStatus k 0 = .unmarked := by simp [bitStatus]
    have hhd : roundBTok k u 0 =
        List.replicate (2 * (2 ^ k - 1)) (some DecSym.comma) ++
          [some (.B (u.getD 0 false)), none] := by
      unfold roundBTok; rw [hb0]
    rw [hhd]
    cases h2 : 2 * (2 ^ k - 1) with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons_append]
      exact pairedSafe_cons_some_of_ne_nil decR0 decR1 (by simp) (by simp [decR0])
    | succ t =>
      simp only [List.replicate_succ, List.cons_append]
      exact pairedSafe_cons_some_of_ne_nil decR0 decR1 (by simp) (by simp [decR0])
  have hsafeC : ∀ k p, PairedSafe decR0 decR1 p (stateC k u) false := by
    intro k p; unfold stateC; rw [hrange0, List.flatMap_cons]
    unfold roundCTok; have hb0 : bitStatus k 0 = .unmarked := by simp [bitStatus]
    rw [hb0]
    simp only [Nat.zero_mod, ↓reduceIte]
    have hge1 : 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    cases h2 : 2 ^ (k + 1) - 1 with
    | zero => omega
    | succ t =>
      simp only [List.replicate_succ, List.cons_append]
      exact pairedSafe_cons_some_of_ne_nil decR0 decR1 (by simp) (by cases p <;> simp [decR0,
        decR1])
  have hinit : T.ReachesIn L (encodeConciseInput w s) (encodeTokens (stateB 0 u)) := by
    simpa [encodeConciseInput, conciseEncodeBits, hLu] using
      init_round_reachesIn (fun b => hrule0 (.A b) trivial) u s (by rw [hLu]; exact hs)
  have hiter : ∀ k < K,
      ∃ s_k ≤ 25 * L * (k + 1),
        T.ReachesIn s_k (encodeTokens (stateB 0 u))
          (tailIf (decide (k = K - 1)) (encodeTokens (stateA (k + 1) u))) := by
    intro k hk
    induction k with
    | zero =>
      have hB := pairedRound_reachesIn hlam (stateB 0 u) false
        (fun a ha => hrule0 a (hmemB 0 a ha)) (fun a ha => hrule1 a (hmemB 0 a ha)) (hsafeB 0)
      have hBeq := pairedRound_stateB_plain 0 u
      have hC := pairedRound_reachesIn hlam (stateC 0 u) (decide (unmarkedCount u.length 0 % 2 = 1))
        (fun a ha => hrule0 a (hmemC 0 a ha)) (fun a ha => hrule1 a (hmemC 0 a ha)) (hsafeC 0 _)
      have hCeq := pairedRound_stateC 0 u (decide (unmarkedCount u.length 0 % 2 = 1))
      rw [hBeq.1, hBeq.2] at hB
      rw [hCeq.1, hCeq.2, exit_parity_iter hn hk] at hC
      have hcomb := hB.trans hC
      refine ⟨_, ?_, by simpa using hcomb⟩
      have hsB := (pairedRound_steps_le decR0 decR1 false (stateB 0 u)).trans
        (length_stateB_tight 0 u)
      have hsC := (pairedRound_steps_le decR0 decR1 (decide (unmarkedCount u.length 0 % 2 = 1))
        (stateC 0 u)).trans (length_stateC_tight 0 u)
      have hU0 : 2 ^ 0 * unmarkedCount L 0 ≤ 3 * L := two_pow_mul_unmarkedCount_le (by omega)
      have hU1 : 2 ^ 1 * unmarkedCount L 1 ≤ 3 * L := by
        apply two_pow_mul_unmarkedCount_le
        have : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hKpos
        omega
      rw [hLu] at hsB hsC ⊢
      simp only [Nat.zero_add] at hsC
      omega
    | succ k ih =>
      have hk_lt : k < K := Nat.lt_of_succ_lt hk
      have hkne : decide (k = K - 1) = false := by simp; omega
      obtain ⟨s_prev, hs_prev, hreach_prev⟩ := ih hk_lt
      rw [hkne, tailIf_false] at hreach_prev
      have hA := pairedRound_reachesIn hlam (stateA (k + 1) u) false
        (fun a ha => hrule0 a (hmemA (k + 1) a ha))
        (fun a ha => hrule1 a (hmemA (k + 1) a ha)) (hsafeA (k + 1) false (Or.inl rfl))
      have hAeq := pairedRound_stateA_plain (k + 1) u
      rw [hAeq.1, hAeq.2, tailIf_false, tailIf_false] at hA
      have hB := pairedRound_reachesIn hlam (stateB (k + 1) u) false
        (fun a ha => hrule0 a (hmemB (k + 1) a ha))
        (fun a ha => hrule1 a (hmemB (k + 1) a ha)) (hsafeB (k + 1))
      have hBeq := pairedRound_stateB_plain (k + 1) u
      rw [hBeq.1, hBeq.2, tailIf_false] at hB
      have hC := pairedRound_reachesIn hlam (stateC (k + 1) u)
        (decide (unmarkedCount u.length (k + 1) % 2 = 1))
        (fun a ha => hrule0 a (hmemC (k + 1) a ha))
        (fun a ha => hrule1 a (hmemC (k + 1) a ha)) (hsafeC (k + 1) _)
      have hCeq := pairedRound_stateC (k + 1) u (decide (unmarkedCount u.length (k + 1) % 2 = 1))
      rw [hCeq.1, hCeq.2, exit_parity_iter hn hk] at hC
      have hcomb := ((hreach_prev.trans hA).trans hB).trans hC
      refine ⟨_, ?_, hcomb⟩
      have hsA := (pairedRound_steps_le decR0 decR1 false (stateA (k + 1) u)).trans
        (length_stateA_tight (k + 1) u)
      have hsB := (pairedRound_steps_le decR0 decR1 false (stateB (k + 1) u)).trans
        (length_stateB_tight (k + 1) u)
      have hsC := (pairedRound_steps_le decR0 decR1
        (decide (unmarkedCount u.length (k + 1) % 2 = 1)) (stateC (k + 1) u)).trans
        (length_stateC_tight (k + 1) u)
      have hUk1 : 2 ^ (k + 1) * unmarkedCount L (k + 1) ≤ 3 * L := by
        apply two_pow_mul_unmarkedCount_le
        have : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hUk2 : 2 ^ (k + 2) * unmarkedCount L (k + 2) ≤ 4 * L := by
        by_cases hleK : k + 2 ≤ K
        · have := two_pow_mul_unmarkedCount_le (L := L) (k := k + 2) (by
            have : 2 ^ (k + 2) ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hleK
            omega)
          omega
        · have heqK : k + 2 = K + 1 := by omega
          rw [heqK]
          have h1 : unmarkedCount L (K + 1) = 1 := by
            unfold unmarkedCount
            have hpow_ge : 2 * L ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
            have hpos := Nat.two_pow_pos (K + 1)
            have hdiv : (L + 2 ^ (K + 1) - 1) / 2 ^ (K + 1) =
                ((L - 1) + 2 ^ (K + 1) * 1) / 2 ^ (K + 1) := by congr 1; omega
            rw [hdiv, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega)]
          rw [h1, mul_one, pow_succ]
          omega
      rw [hLu] at hsA hsB hsC ⊢
      have h12 : k + 1 + 1 = k + 2 := rfl
      rw [h12] at hsC
      have hmul : 25 * L * (k + 1 + 1) = 25 * L * (k + 1) + 25 * L := by ring
      omega
  -- Step 3: Apply `hiter (K - 1)` to reach `stateA K u` at parity `true`
  obtain ⟨s_loop, hs_loop, hreach_loop⟩ := hiter (K - 1) (by omega)
  have hKeq : K - 1 + 1 = K := by omega
  rw [hKeq] at hs_loop
  simp only [decide_true, hKeq] at hreach_loop
  have hfinA := pairedRound_reachesIn hlam (stateA K u) true
    (fun a ha => hrule0 a (hmemA K a ha))
    (fun a ha => hrule1 a (hmemA K a ha)) (hsafeA K true (Or.inr hKpos))
  rw [(pairedRound_stateA_final hn).1, (pairedRound_stateA_final hn).2] at hfinA
  have hpart := partial_iTok_reachesIn (T := T) (hrule1 .iTok trivial) (2 ^ K)
    ([some (.D (w.headD false))] ++ w.tail.map (fun b => some (.d b))) (by simp)
  have hnorm_in : List.replicate (2 ^ K) (some DecSym.iTok) ++
      [none, some (.D (w.headD false))] ++ w.tail.map (fun b => some (.d b)) =
      List.replicate (2 ^ K) (some DecSym.iTok) ++ [none] ++
        ([some (.D (w.headD false))] ++ w.tail.map (fun b => some (.d b))) := by
    simp [List.append_assoc]
  rw [hnorm_in] at hfinA
  have htarget : encodeTokens (([some (.D (w.headD false))] ++
      w.tail.map (fun b => some (.d b))) ++ List.replicate (2 ^ K) (some .e)) =
      decoderTargetWord w := by
    cases w with | nil => simp at hn | cons _ _ => simp [decoderTargetWord, decoderTargetTokens, K]
  rw [htarget] at hpart
  refine ⟨_, ?_, ((hinit.trans hreach_loop).trans hfinA).trans hpart⟩
  have hsFinA :=
    (pairedRound_steps_le decR0 decR1 true (stateA K u)).trans (length_stateA_tight K u)
  have hUK : unmarkedCount L K = 1 := by
    unfold unmarkedCount; have hpos := Nat.two_pow_pos K
    rw [show (L + 2 ^ K - 1) / 2 ^ K = ((L - 1) + 2 ^ K * 1) / 2 ^ K by congr 1; omega,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega)]
  rw [hLu, hUK, mul_one] at hsFinA
  have hmul : 30 * L * (K + 1) = 25 * L * K + 5 * L * K + 30 * L := by ring
  omega

/-- **Lemma 11** (Cook–Neary 2019, with repaired Equation (4) parity bit `h'`):
`decoderTagSystem` decodes `encodeConciseInput w s` (`|w| ≥ 1`, `|s| = totalL |w|`) into
`decoderTargetWord w` and halts in at most `30 * totalL |w| * (padK |w| + 1)` steps. -/
theorem lemma11_decoder_correct {w s : List Bool}
    (hn : 1 ≤ w.length) (hs : s.length = totalL w.length) :
    ∃ steps ≤ 30 * totalL w.length * (padK w.length + 1),
      decoderTagSystem.ReachesIn steps (encodeConciseInput w s) (decoderTargetWord w) ∧
      decoderTagSystem.IsHalting (decoderTargetWord w) := by
  have hlam : [] ∈ decoderTagSystem.rules none := by simp [decoderTagSystem]
  have hr0 : ∀ a, (match a with | .D _ | .d _ | .e => False | _ => True) →
      encodeTokens (decR0 a) ∈ decoderTagSystem.rules (some (a, false)) := fun a ha => by
    cases a <;> simp_all [decoderTagSystem, decRule0Opt]
  have hr1 : ∀ a, (match a with | .D _ | .d _ | .e => False | _ => True) →
      encodeTokens (decR1 a) ∈ decoderTagSystem.rules (some (a, true)) := fun a ha => by
    cases a <;> simp_all [decoderTagSystem, decRule1Opt]
  obtain ⟨steps, hsteps, hreach⟩ := decoder_reachesIn_of_rules hlam hr0 hr1 hn hs
  refine ⟨steps, hsteps, hreach, ?_⟩
  rw [TagSystem2.isHalting_iff]
  cases w with
  | nil => simp at hn
  | cons _ _ => simp [decoderTargetWord, decoderTargetTokens, decoderTagSystem, decRule0Opt]

theorem encodeBitsU_val (w : List Bool) :
    encodeBitsU w = (List.range (totalL w.length)).map fun i =>
      if isExtraIdx (padK w.length) i then parityBit w (Nat.log 2 i)
      else dataBitAt w (padK w.length) i := rfl
theorem encodeConciseInput_val (w s : List Bool) :
    encodeConciseInput w s = (conciseEncodeBits w s).map fun b => some (.A b, false) := rfl
theorem decoderTargetWord_val (w : List Bool) :
    decoderTargetWord w = encodeTokens (decoderTargetTokens w) := rfl
theorem decoderTargetTokens_cons (b : Bool) (rest : List Bool) :
    decoderTargetTokens (b :: rest) = [some (.D b)] ++ rest.map (fun x => some (.d x)) ++
      List.replicate (2 ^ padK (b :: rest).length) (some .e) := rfl
theorem decoderTagSystem_rules_none : decoderTagSystem.rules none = [[]] := by
  simp [decoderTagSystem]
theorem decoderTagSystem_rules_D (b p : Bool) :
    decoderTagSystem.rules (some (.D b, p)) = [] := by
  cases p <;> simp [decoderTagSystem, decRule0Opt, decRule1Opt]
theorem decoderTagSystem_rules_d (b p : Bool) :
    decoderTagSystem.rules (some (.d b, p)) = [] := by
  cases p <;> simp [decoderTagSystem, decRule0Opt, decRule1Opt]
theorem decoderTagSystem_rules_e (p : Bool) :
    decoderTagSystem.rules (some (.e, p)) = [] := by
  cases p <;> simp [decoderTagSystem, decRule0Opt, decRule1Opt]

end Papers.lipics_stacs_2019_20
