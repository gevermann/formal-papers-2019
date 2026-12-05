module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose, "P-Optimal Proof Systems for
   Each NP-Set but no Complete Disjoint NP-Pairs Relative to an Oracle", lipics-mfcs-2019-47,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_47.OracleValidity
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-!
# Task Enumeration, Stage Prefixes, Claim 10.1, and Non-Diagonalization Steps

This module defines the bijective task enumeration `Task` / `taskEnum`, the diagonalization
success condition `DiagSucceeded`, the per-stage specification `StepSpec`, and finite prefixes
`StagePrefix` of the oracle construction. It proves Claim 10.1 (`StagePrefix.soundPosF`) and shows
that all non-diagonalization steps (`Task.f` and `Task.pair`) always succeed.

## Main definitions

* `Task`, `Task.Valid`, `taskEnum`, `taskIdx`: bijective task enumeration with `(1, 1)` at stage `0`
  and `(i, j)` preceding `(i, j, r)`.
* `DiagSucceeded`, `StepSpec`, `StagePrefix`: finite stage history of the oracle construction.

## Main results

* `StagePrefix.dom_iff_taskIdx_lt`, `StagePrefix.pos_val_lt_len`: domain and threshold invariants.
* `StagePrefix.soundPosF`: Claim 10.1 (`SoundPosF (P.t k) (P.w k)` for every `k ≤ s`).
* `StagePrefix.step_f_exists`, `StagePrefix.step_pair_exists`: every `Task.f` and `Task.pair`
  stage succeeds.
-/

public section

namespace Papers.lipics_mfcs_2019_47

/-! ### Task enumeration `Task`, `taskEnum`, and `taskIdx` -/

/-- Tasks enumerated during the oracle construction:
`f i` (proof system `F_i`), `pair i j` (pair `(M_i, M_j)` if `i ≠ j` or UP machine `M_i` if
`i = j`), and `triple i j r` (diagonalization against reduction `F_r`). -/
inductive Task where
  | f (i : ℕ)
  | pair (i j : ℕ)
  | triple (i j r : ℕ)
  deriving DecidableEq

/-- Positivity invariant for valid tasks. -/
def Task.Valid : Task → Prop
  | .f i => 1 ≤ i
  | .pair i j => 1 ≤ i ∧ 1 ≤ j
  | .triple i j r => 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ r

theorem Task.valid_f_iff {i : ℕ} : (Task.f i).Valid ↔ 1 ≤ i := Iff.rfl

theorem Task.valid_pair_iff {i j : ℕ} : (Task.pair i j).Valid ↔ 1 ≤ i ∧ 1 ≤ j := Iff.rfl

theorem Task.valid_triple_iff {i j r : ℕ} :
    (Task.triple i j r).Valid ↔ 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ r := Iff.rfl

/-- Bijective enumeration of all valid tasks with `taskEnum 0 = Task.pair 1 1` and
`taskIdx (Task.pair i j) < taskIdx (Task.triple i j r)`. -/
def taskEnum (s : ℕ) : Task :=
  let n := s / 3
  match s % 3 with
  | 0 => let p := Nat.unpair n; .pair (p.1 + 1) (p.2 + 1)
  | 1 => .f (n + 1)
  | _ => let q := Nat.unpair n; let p := Nat.unpair q.1; .triple (p.1 + 1) (p.2 + 1) (q.2 + 1)

/-- Index of a valid task in `taskEnum`. -/
def taskIdx : Task → ℕ
  | .pair i j => 3 * Nat.pair (i - 1) (j - 1)
  | .f i => 3 * (i - 1) + 1
  | .triple i j r => 3 * Nat.pair (Nat.pair (i - 1) (j - 1)) (r - 1) + 2

theorem taskEnum_zero : taskEnum 0 = .pair 1 1 := by simp [taskEnum]

theorem taskEnum_valid (s : ℕ) : (taskEnum s).Valid := by
  unfold taskEnum
  split <;> simp [Task.Valid]

theorem taskEnum_taskIdx {τ : Task} (h : τ.Valid) : taskEnum (taskIdx τ) = τ := by
  cases τ with
  | pair i j =>
    rcases h with ⟨hi, hj⟩
    have hdiv : 3 * Nat.pair (i - 1) (j - 1) / 3 = Nat.pair (i - 1) (j - 1) := by omega
    have hmod : 3 * Nat.pair (i - 1) (j - 1) % 3 = 0 := by omega
    simp only [taskIdx, taskEnum, hdiv, hmod, Nat.unpair_pair]
    congr 1 <;> omega
  | f i =>
    have hi : 1 ≤ i := h
    have hdiv : (3 * (i - 1) + 1) / 3 = i - 1 := by omega
    have hmod : (3 * (i - 1) + 1) % 3 = 1 := by omega
    simp only [taskIdx, taskEnum, hdiv, hmod]
    congr 1; omega
  | triple i j r =>
    rcases h with ⟨hi, hj, hr⟩
    have hdiv : (3 * Nat.pair (Nat.pair (i - 1) (j - 1)) (r - 1) + 2) / 3 =
        Nat.pair (Nat.pair (i - 1) (j - 1)) (r - 1) := by omega
    have hmod : (3 * Nat.pair (Nat.pair (i - 1) (j - 1)) (r - 1) + 2) % 3 = 2 := by omega
    simp only [taskIdx, taskEnum, hdiv, hmod, Nat.unpair_pair]
    congr 1 <;> omega

theorem taskIdx_taskEnum (s : ℕ) : taskIdx (taskEnum s) = s := by
  unfold taskEnum
  have hm : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · simp only [h0, taskIdx, Nat.add_sub_cancel, Nat.pair_unpair]; omega
  · simp only [h1, taskIdx, Nat.add_sub_cancel]; omega
  · simp only [h2, taskIdx, Nat.add_sub_cancel, Nat.pair_unpair]; omega

theorem taskEnum_injective : Function.Injective taskEnum :=
  Function.LeftInverse.injective taskIdx_taskEnum

theorem taskIdx_pair_lt_triple (i j r : ℕ) :
    taskIdx (.pair i j) < taskIdx (.triple i j r) := by
  simp only [taskIdx]
  have hle := Nat.left_le_pair (Nat.pair (i - 1) (j - 1)) (r - 1)
  omega

theorem taskIdx_f_pos (i : ℕ) : 0 < taskIdx (.f i) := by
  simp [taskIdx]

/-! ### Stage specifications and finite prefixes `StagePrefix` -/

/-- Diagonalization success condition for task `(i, j, r)` (`paper.md:170–175`). -/
def DiagSucceeded (i j r : ℕ) (p : ℕ) (w : PartialOracle) : Prop :=
  ∃ k ≥ 1,
    let x0 := List.replicate (p ^ k) false
    if i ≠ j then
      (TransducerDefined w r x0 ∧
        (∀ O, TotalExtends w O → x0 ∈ langA p O) ∧
        DefRejects w i (evalF (toOracle w) r x0)) ∨
      (TransducerDefined w r x0 ∧
        (∀ O, TotalExtends w O → x0 ∈ langB p O) ∧
        DefRejects w j (evalF (toOracle w) r x0))
    else
      (TransducerDefined w r x0 ∧
        (∀ O, TotalExtends w O → x0 ∈ langC p O) ∧
        DefRejects w i (evalF (toOracle w) r x0)) ∨
      (TransducerDefined w r x0 ∧
        (∀ O, TotalExtends w O → x0 ∉ langC p O) ∧
        DefAccepts w i (evalF (toOracle w) r x0))

/-- Exact transition rule for one stage of the oracle construction (`paper.md:165–175`). -/
def StepSpec (τ : Task) (t : ReqTable) (w : PartialOracle) (t' : ReqTable) (w' : PartialOracle) :
    Prop :=
  match τ with
  | .f i =>
    Sum.inl i ∉ t.dom ∧
      ((t'.dom = insert (.inl i) t.dom ∧ (∀ k ∈ t.dom, t'.val k = t.val k) ∧
          t'.val (.inl i) = 0) ∨
        ((¬∃ (t0 : ReqTable) (v : PartialOracle),
            t.Extends t0 ∧ t0.dom = insert (.inl i) t.dom ∧ t0.val (.inl i) = 0 ∧
            Extends w v ∧ w.length < v.length ∧ IsValid t0 v) ∧
          t'.dom = insert (.inl i) t.dom ∧ (∀ k ∈ t.dom, t'.val k = t.val k) ∧
          t'.val (.inl i) = (w.length : ℤ)))
  | .pair i j =>
    Sum.inr (i, j) ∉ t.dom ∧
      ((t'.dom = insert (.inr (i, j)) t.dom ∧ (∀ k ∈ t.dom, t'.val k = t.val k) ∧
          t'.val (.inr (i, j)) = 0) ∨
        ((¬∃ (t0 : ReqTable) (v : PartialOracle),
            t.Extends t0 ∧ t0.dom = insert (.inr (i, j)) t.dom ∧ t0.val (.inr (i, j)) = 0 ∧
            Extends w v ∧ w.length < v.length ∧ IsValid t0 v) ∧
          ∃ p : ℕ, (if i = j then IsPrimeMod4One p else IsPrimeMod4Three p) ∧
            (dyadInv w.length).length < p ∧ (∀ p', t.hasNegPrime p' → p' < p) ∧
            t'.dom = insert (.inr (i, j)) t.dom ∧ (∀ k ∈ t.dom, t'.val k = t.val k) ∧
            t'.val (.inr (i, j)) = -(p : ℤ)))
  | .triple i j r =>
    t' = t ∧
      (∀ p : ℕ, t.val (.inr (i, j)) = -(p : ℤ) → p ≠ 0 → DiagSucceeded i j r p w')

theorem diagSucceeded_iff {i j r p : ℕ} {w : PartialOracle} :
    DiagSucceeded i j r p w ↔
      ∃ k ≥ 1,
        let x0 := List.replicate (p ^ k) false
        if i ≠ j then
          (TransducerDefined w r x0 ∧
            (∀ O, TotalExtends w O → x0 ∈ langA p O) ∧
            DefRejects w i (evalF (toOracle w) r x0)) ∨
          (TransducerDefined w r x0 ∧
            (∀ O, TotalExtends w O → x0 ∈ langB p O) ∧
            DefRejects w j (evalF (toOracle w) r x0))
        else
          (TransducerDefined w r x0 ∧
            (∀ O, TotalExtends w O → x0 ∈ langC p O) ∧
            DefRejects w i (evalF (toOracle w) r x0)) ∨
          (TransducerDefined w r x0 ∧
            (∀ O, TotalExtends w O → x0 ∉ langC p O) ∧
            DefAccepts w i (evalF (toOracle w) r x0)) := Iff.rfl

theorem stepSpec_f_iff {i : ℕ} {t t' : ReqTable} {w w' : PartialOracle} :
    StepSpec (.f i) t w t' w' ↔
      Sum.inl i ∉ t.dom ∧
        ((t'.dom = insert (.inl i) t.dom ∧ (∀ k ∈ t.dom, t'.val k = t.val k) ∧
            t'.val (.inl i) = 0) ∨
          ((¬∃ (t0 : ReqTable) (v : PartialOracle),
              t.Extends t0 ∧ t0.dom = insert (.inl i) t.dom ∧ t0.val (.inl i) = 0 ∧
              Extends w v ∧ w.length < v.length ∧ IsValid t0 v) ∧
            t'.dom = insert (.inl i) t.dom ∧ (∀ k ∈ t.dom, t'.val k = t.val k) ∧
            t'.val (.inl i) = (w.length : ℤ))) := Iff.rfl

theorem stepSpec_pair_iff {i j : ℕ} {t t' : ReqTable} {w w' : PartialOracle} :
    StepSpec (.pair i j) t w t' w' ↔
      Sum.inr (i, j) ∉ t.dom ∧
        ((t'.dom = insert (.inr (i, j)) t.dom ∧ (∀ k ∈ t.dom, t'.val k = t.val k) ∧
            t'.val (.inr (i, j)) = 0) ∨
          ((¬∃ (t0 : ReqTable) (v : PartialOracle),
              t.Extends t0 ∧ t0.dom = insert (.inr (i, j)) t.dom ∧ t0.val (.inr (i, j)) = 0 ∧
              Extends w v ∧ w.length < v.length ∧ IsValid t0 v) ∧
            ∃ p : ℕ, (if i = j then IsPrimeMod4One p else IsPrimeMod4Three p) ∧
              (dyadInv w.length).length < p ∧ (∀ p', t.hasNegPrime p' → p' < p) ∧
              t'.dom = insert (.inr (i, j)) t.dom ∧ (∀ k ∈ t.dom, t'.val k = t.val k) ∧
              t'.val (.inr (i, j)) = -(p : ℤ))) := Iff.rfl

theorem stepSpec_triple_iff {i j r : ℕ} {t t' : ReqTable} {w w' : PartialOracle} :
    StepSpec (.triple i j r) t w t' w' ↔
      t' = t ∧ (∀ p : ℕ, t.val (.inr (i, j)) = -(p : ℤ) → p ≠ 0 → DiagSucceeded i j r p w') :=
  Iff.rfl

/-- A valid finite prefix `(t_0, w_0), ..., (t_s, w_s)` of the oracle construction. -/
structure StagePrefix (s : ℕ) where
  /-- Requirement table at each stage `0 ≤ k ≤ s`. -/
  t : Fin (s + 1) → ReqTable
  /-- Partial oracle at each stage `0 ≤ k ≤ s`. -/
  w : Fin (s + 1) → PartialOracle
  /-- Stage `0` begins with the empty requirement table. -/
  init_t : t 0 = ReqTable.empty
  /-- Stage `0` begins with the empty partial oracle. -/
  init_w : w 0 = []
  /-- Every stage oracle `w k` is `t k`-valid. -/
  valid : ∀ k : Fin (s + 1), IsValid (t k) (w k)
  /-- Requirement tables grow monotonically. -/
  t_mono : ∀ (k : ℕ) (hk : k < s), (t ⟨k, by omega⟩).Extends (t ⟨k + 1, by omega⟩)
  /-- Partial oracles extend strictly at every stage. -/
  w_strict : ∀ (k : ℕ) (hk : k < s),
    Extends (w ⟨k, by omega⟩) (w ⟨k + 1, by omega⟩) ∧
      (w ⟨k, by omega⟩).length < (w ⟨k + 1, by omega⟩).length
  /-- Every transition satisfies `StepSpec (taskEnum k)`. -/
  step_spec : ∀ (k : ℕ) (hk : k < s),
    StepSpec (taskEnum k) (t ⟨k, by omega⟩) (w ⟨k, by omega⟩)
      (t ⟨k + 1, by omega⟩) (w ⟨k + 1, by omega⟩)

namespace StagePrefix

/-- The empty stage prefix at `s = 0`. -/
def zero : StagePrefix 0 where
  t := fun _ => ReqTable.empty
  w := fun _ => []
  init_t := rfl
  init_w := rfl
  valid := fun _ => isValid_empty
  t_mono := fun _ hk => by omega
  w_strict := fun _ hk => by omega
  step_spec := fun _ hk => by omega

/-- Append one valid step `(t', w')` to a `StagePrefix s` to obtain a `StagePrefix (s + 1)`. -/
def snoc {s : ℕ} (P : StagePrefix s) (t' : ReqTable) (w' : PartialOracle)
    (ht' : (P.t ⟨s, by omega⟩).Extends t')
    (hw'_ext : Extends (P.w ⟨s, by omega⟩) w')
    (hw'_lt : (P.w ⟨s, by omega⟩).length < w'.length)
    (hvalid' : IsValid t' w')
    (hspec' : StepSpec (taskEnum s) (P.t ⟨s, by omega⟩) (P.w ⟨s, by omega⟩) t' w') :
    StagePrefix (s + 1) where
  t := fun k => if h : k.val ≤ s then P.t ⟨k.val, by omega⟩ else t'
  w := fun k => if h : k.val ≤ s then P.w ⟨k.val, by omega⟩ else w'
  init_t := by simpa using P.init_t
  init_w := by simpa using P.init_w
  valid := fun k => by
    split_ifs with h
    · exact P.valid ⟨k.val, by omega⟩
    · exact hvalid'
  t_mono := fun k hk => by
    have hk1 : k ≤ s := by omega
    by_cases hks : k + 1 ≤ s
    · simp only [hk1, hks, ↓reduceDIte]
      exact P.t_mono k (by omega)
    · simp only [hk1, hks, ↓reduceDIte]
      have hkeq : k = s := by omega
      subst hkeq; exact ht'
  w_strict := fun k hk => by
    have hk1 : k ≤ s := by omega
    by_cases hks : k + 1 ≤ s
    · simp only [hk1, hks, ↓reduceDIte]
      exact P.w_strict k (by omega)
    · simp only [hk1, hks, ↓reduceDIte]
      have hkeq : k = s := by omega
      subst hkeq; exact ⟨hw'_ext, hw'_lt⟩
  step_spec := fun k hk => by
    have hk1 : k ≤ s := by omega
    by_cases hks : k + 1 ≤ s
    · simp only [hk1, hks, ↓reduceDIte]
      exact P.step_spec k (by omega)
    · simp only [hk1, hks, ↓reduceDIte]
      have hkeq : k = s := by omega
      subst hkeq; exact hspec'

theorem snoc_t_le {s : ℕ} (P : StagePrefix s) (t' : ReqTable) (w' : PartialOracle)
    (ht' : (P.t ⟨s, by omega⟩).Extends t')
    (hw'_ext : Extends (P.w ⟨s, by omega⟩) w')
    (hw'_lt : (P.w ⟨s, by omega⟩).length < w'.length)
    (hvalid' : IsValid t' w')
    (hspec' : StepSpec (taskEnum s) (P.t ⟨s, by omega⟩) (P.w ⟨s, by omega⟩) t' w')
    {k : ℕ} (hk : k ≤ s) :
    (P.snoc t' w' ht' hw'_ext hw'_lt hvalid' hspec').t ⟨k, by omega⟩ = P.t ⟨k, by omega⟩ := by
  simp [snoc, hk]

theorem snoc_w_le {s : ℕ} (P : StagePrefix s) (t' : ReqTable) (w' : PartialOracle)
    (ht' : (P.t ⟨s, by omega⟩).Extends t')
    (hw'_ext : Extends (P.w ⟨s, by omega⟩) w')
    (hw'_lt : (P.w ⟨s, by omega⟩).length < w'.length)
    (hvalid' : IsValid t' w')
    (hspec' : StepSpec (taskEnum s) (P.t ⟨s, by omega⟩) (P.w ⟨s, by omega⟩) t' w')
    {k : ℕ} (hk : k ≤ s) :
    (P.snoc t' w' ht' hw'_ext hw'_lt hvalid' hspec').w ⟨k, by omega⟩ = P.w ⟨k, by omega⟩ := by
  simp [snoc, hk]

theorem t_mono_le {s : ℕ} (P : StagePrefix s) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s) :
    (P.t ⟨a, by omega⟩).Extends (P.t ⟨b, by omega⟩) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact ReqTable.extends_refl _
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ReqTable.extends_refl _
    · exact ReqTable.extends_trans (ih (by omega) (by omega)) (P.t_mono b (by omega))

theorem w_mono_le {s : ℕ} (P : StagePrefix s) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s) :
    Extends (P.w ⟨a, by omega⟩) (P.w ⟨b, by omega⟩) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact extends_refl _
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact extends_refl _
    · exact extends_trans (ih (by omega) (by omega)) (P.w_strict b (by omega)).1

theorem w_length_lt {s : ℕ} (P : StagePrefix s) {a b : ℕ} (hab : a < b) (hb : b ≤ s) :
    (P.w ⟨a, by omega⟩).length < (P.w ⟨b, by omega⟩).length := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact (P.w_strict a (by omega)).2
    · exact lt_trans (ih hlt (by omega)) (P.w_strict b (by omega)).2

/-- Every key in `(P.t k).dom` was introduced at its unique task stage `< k`. -/
theorem dom_iff_taskIdx_lt {s : ℕ} (P : StagePrefix s) {k : ℕ} (hk : k ≤ s) :
    (∀ i, Sum.inl i ∈ (P.t ⟨k, by omega⟩).dom ↔ 1 ≤ i ∧ taskIdx (.f i) < k) ∧
    (∀ i j, Sum.inr (i, j) ∈ (P.t ⟨k, by omega⟩).dom ↔
      1 ≤ i ∧ 1 ≤ j ∧ taskIdx (.pair i j) < k) := by
  induction k with
  | zero =>
    have h0 : P.t 0 = ReqTable.empty := P.init_t
    change (∀ i, Sum.inl i ∈ (P.t 0).dom ↔ _) ∧ (∀ i j, Sum.inr (i, j) ∈ (P.t 0).dom ↔ _)
    simp [h0, ReqTable.empty_dom]
  | succ k ih =>
    obtain ⟨ihF, ihP⟩ := ih (by omega)
    have hsp := P.step_spec k (by omega)
    cases hτ : taskEnum k with
    | f i₀ =>
      have hv : 1 ≤ i₀ := by have := taskEnum_valid k; rw [hτ] at this; exact this
      have hidx : taskIdx (.f i₀) = k := by rw [← hτ, taskIdx_taskEnum]
      rw [hτ] at hsp
      have hdom : (P.t ⟨k + 1, by omega⟩).dom = insert (.inl i₀) (P.t ⟨k, by omega⟩).dom := by
        rcases hsp.2 with h1 | h2
        · exact h1.1
        · exact h2.2.1
      constructor
      · intro i
        rw [hdom, Finset.mem_insert, ihF i]
        constructor
        · rintro (heq | ⟨hi, hlt⟩)
          · injection heq with hi0; subst hi0; exact ⟨hv, by omega⟩
          · exact ⟨hi, by omega⟩
        · rintro ⟨hi, hlt⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
          · left
            have := taskEnum_taskIdx (τ := .f i) hi
            rw [heq, hτ] at this
            injection this with hi0; subst hi0; rfl
          · exact Or.inr ⟨hi, hlt'⟩
      · intro i j
        rw [hdom, Finset.mem_insert, ihP i j]
        simp only [reduceCtorEq, false_or]
        constructor
        · rintro ⟨hi, hj, hlt⟩; exact ⟨hi, hj, by omega⟩
        · rintro ⟨hi, hj, hlt⟩
          refine ⟨hi, hj, ?_⟩
          have hne : taskIdx (.pair i j) ≠ k := by
            intro heq
            have := taskEnum_taskIdx (τ := .pair i j) ⟨hi, hj⟩
            rw [heq, hτ] at this
            cases this
          omega
    | pair i₀ j₀ =>
      have hv : 1 ≤ i₀ ∧ 1 ≤ j₀ := by have := taskEnum_valid k; rw [hτ] at this; exact this
      have hidx : taskIdx (.pair i₀ j₀) = k := by rw [← hτ, taskIdx_taskEnum]
      rw [hτ] at hsp
      have hdom : (P.t ⟨k + 1, by omega⟩).dom = insert (.inr (i₀, j₀)) (P.t ⟨k, by omega⟩).dom := by
        rcases hsp.2 with h1 | ⟨_, _, _, _, _, hdom', _⟩
        · exact h1.1
        · exact hdom'
      constructor
      · intro i
        rw [hdom, Finset.mem_insert, ihF i]
        simp only [reduceCtorEq, false_or]
        constructor
        · rintro ⟨hi, hlt⟩; exact ⟨hi, by omega⟩
        · rintro ⟨hi, hlt⟩
          refine ⟨hi, ?_⟩
          have hne : taskIdx (.f i) ≠ k := by
            intro heq
            have := taskEnum_taskIdx (τ := .f i) hi
            rw [heq, hτ] at this
            cases this
          omega
      · intro i j
        rw [hdom, Finset.mem_insert, ihP i j]
        constructor
        · rintro (heq | ⟨hi, hj, hlt⟩)
          · injection heq with hpair; injection hpair with hi0 hj0; subst hi0; subst hj0
            exact ⟨hv.1, hv.2, by omega⟩
          · exact ⟨hi, hj, by omega⟩
        · rintro ⟨hi, hj, hlt⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
          · left
            have := taskEnum_taskIdx (τ := .pair i j) ⟨hi, hj⟩
            rw [heq, hτ] at this
            injection this with hi0 hj0; subst hi0; subst hj0; rfl
          · exact Or.inr ⟨hi, hj, hlt'⟩
    | triple i₀ j₀ r₀ =>
      rw [hτ] at hsp
      have hdom : (P.t ⟨k + 1, by omega⟩).dom = (P.t ⟨k, by omega⟩).dom := by rw [hsp.1]
      constructor
      · intro i
        rw [hdom, ihF i]
        constructor
        · rintro ⟨hi, hlt⟩; exact ⟨hi, by omega⟩
        · rintro ⟨hi, hlt⟩
          refine ⟨hi, ?_⟩
          have hne : taskIdx (.f i) ≠ k := by
            intro heq
            have := taskEnum_taskIdx (τ := .f i) hi
            rw [heq, hτ] at this
            cases this
          omega
      · intro i j
        rw [hdom, ihP i j]
        constructor
        · rintro ⟨hi, hj, hlt⟩; exact ⟨hi, hj, by omega⟩
        · rintro ⟨hi, hj, hlt⟩
          refine ⟨hi, hj, ?_⟩
          have hne : taskIdx (.pair i j) ≠ k := by
            intro heq
            have := taskEnum_taskIdx (τ := .pair i j) ⟨hi, hj⟩
            rw [heq, hτ] at this
            cases this
          omega

/-- Positive values in `(P.t k)` are strictly below `(P.w k).length`. -/
theorem pos_val_lt_len {s : ℕ} (P : StagePrefix s) {k : ℕ} (hk : k ≤ s) {i : ℕ}
    (hmem : Sum.inl i ∈ (P.t ⟨k, by omega⟩).dom) (hpos : 0 < (P.t ⟨k, by omega⟩).val (.inl i)) :
    ((P.t ⟨k, by omega⟩).val (.inl i)).toNat < (P.w ⟨k, by omega⟩).length := by
  obtain ⟨hi, hlt⟩ := (P.dom_iff_taskIdx_lt hk).1 i |>.mp hmem
  let k0 := taskIdx (.f i)
  have hk0_lt : k0 < k := hlt
  have hτ : taskEnum k0 = .f i := taskEnum_taskIdx hi
  have hsp := P.step_spec k0 (by omega)
  rw [hτ] at hsp
  have hmem1 : Sum.inl i ∈ (P.t ⟨k0 + 1, by omega⟩).dom :=
    ((P.dom_iff_taskIdx_lt (by omega)).1 i).mpr ⟨hi, Nat.lt_succ_self k0⟩
  have hval_eq : (P.t ⟨k, by omega⟩).val (.inl i) = (P.t ⟨k0 + 1, by omega⟩).val (.inl i) :=
    (P.t_mono_le (a := k0 + 1) (b := k) (by omega) hk).val_eq hmem1
  rw [hval_eq] at hpos ⊢
  rcases hsp.2 with ⟨_, _, h0⟩ | ⟨_, _, _, hval⟩
  · omega
  · rw [hval, Int.toNat_natCast]
    exact P.w_length_lt hk0_lt hk

/-- Core Claim 10.1 helper: if no `(t_prev ∪ {i ↦ 0})`-valid strict extension of `w_prev` exists,
and `w` is a `t_prev`-valid extension of `w_prev` with `dyad (codeword i x y) = w.length` and
`evalF (toOracle w) i x = y`, then `∀ v, Extends w v → y ∈ K_lang (toOracle v)`. -/
theorem claim10_1_core {t_prev : ReqTable} {w_prev w : PartialOracle} {i : ℕ} {x y : List Bool}
    (hi : 1 ≤ i) (hnot : Sum.inl i ∉ t_prev.dom)
    (hno : ¬∃ (t0 : ReqTable) (v : PartialOracle),
      t_prev.Extends t0 ∧ t0.dom = insert (.inl i) t_prev.dom ∧ t0.val (.inl i) = 0 ∧
      Extends w_prev v ∧ w_prev.length < v.length ∧ IsValid t0 v)
    (hw : IsValid t_prev w) (hw_ext : Extends w_prev w)
    (hdyad : dyad (codeword i x y) = w.length)
    (heval : evalF (toOracle w) i x = y) :
    ∀ v, Extends w v → y ∈ K_lang (toOracle v) := by
  by_contra hnotK
  push Not at hnotK
  obtain ⟨v₀, hwv₀, hy_notK⟩ := hnotK
  obtain ⟨hdef_w, _, hKinv⟩ := claim7_partial (le_of_eq hdyad)
  have hy_notKw : y ∉ K_lang (toOracle w) := by
    intro hyw
    exact hy_notK ((heval ▸ hKinv v₀ hwv₀).mp hyw)
  have hy_notK_all : ∀ v, Extends w v → evalF (toOracle w) i x ∉ K_lang (toOracle v) := by
    intro v hwv
    rw [heval]
    intro hyv
    exact hy_notKw ((heval ▸ hKinv v hwv).mpr hyv)
  let t0 : ReqTable := t_prev.insert (.inl i) 0 hnot hi (fun h => absurd rfl h) (le_refl 0)
  have ht0_ext : t_prev.Extends t0 := t_prev.extends_insert (.inl i) 0 hnot hi _ _
  have ht0_dom : t0.dom = insert (.inl i) t_prev.dom := t_prev.insert_dom _ _ _ _ _ _
  have ht0_val : t0.val (.inl i) = 0 := by rw [t_prev.insert_val]; simp
  have hw'_valid_prev : IsValid t_prev (w ++ [false]) := by
    refine isValid_append_false_core hw (fun i' j' p _ _ hp3 _ k _ hrep => ?_)
      (fun i' x' hmem _ _ heq => ?_)
    · have hlen : (codeword i x y).length = p ^ k := by
        rw [← dyadInv_dyad (codeword i x y), hdyad, hrep, List.length_replicate]
      exact absurd hlen (claim7_codeword_ne_prime_pow i x y (by have := hp3.mod_four; omega))
    · rw [← hdyad, dyadInv_dyad] at heq
      obtain ⟨rfl, _, _⟩ := claim7_codeword_inj heq
      exact hnot hmem
  have hext_w : Extends w (w ++ [false]) := extends_append w [false]
  obtain ⟨hdef', heval'⟩ := transducerDefined_of_extends hdef_w hext_w
  have hw'_valid_t0 : IsValid t0 (w ++ [false]) := {
    v1 := hw'_valid_prev.v1
    v2 := fun i' j' hij hmem hv => by
      rw [ht0_dom] at hmem
      have hne : Sum.inr (i', j') ≠ Sum.inl i := Sum.inr_ne_inl
      have hm' : Sum.inr (i', j') ∈ t_prev.dom := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hv
      exact hw'_valid_prev.v2 i' j' hij hm' (by simpa [hne] using hv)
    v3 := fun i' j' p hij hmem hp3 hv => by
      rw [ht0_dom] at hmem
      have hne : Sum.inr (i', j') ≠ Sum.inl i := Sum.inr_ne_inl
      have hm' : Sum.inr (i', j') ∈ t_prev.dom := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hv
      exact hw'_valid_prev.v3 i' j' p hij hm' hp3 (by simpa [hne] using hv)
    v4 := fun i' hmem hv => by
      rw [ht0_dom] at hmem
      rcases Finset.mem_insert.mp hmem with heq | hm'
      · injection heq with hi'; subst hi'
        exact ⟨x, hdef', fun v hvv => by
          rw [heval']; exact hy_notK_all v (extends_trans hext_w hvv)⟩
      · have hne : Sum.inl i' ≠ Sum.inl i := fun h => hnot (h ▸ hm')
        rw [t_prev.insert_val] at hv
        exact hw'_valid_prev.v4 i' hm' (by simpa [hne] using hv)
    v5 := fun i' x' hmem hpos hlo hhi => by
      rw [ht0_dom] at hmem
      rcases Finset.mem_insert.mp hmem with heq | hm'
      · rw [heq, ht0_val] at hpos; omega
      · have hne : Sum.inl i' ≠ Sum.inl i := fun h => hnot (h ▸ hm')
        have hval_eq : t0.val (.inl i') = t_prev.val (.inl i') := by
          rw [t_prev.insert_val]; simp [hne]
        rw [hval_eq] at hpos hlo
        exact hw'_valid_prev.v5 i' x' hm' hpos hlo hhi
    v6 := fun i' hmem hv => by
      rw [ht0_dom] at hmem
      have hne : Sum.inr (i', i') ≠ Sum.inl i := Sum.inr_ne_inl
      have hm' : Sum.inr (i', i') ∈ t_prev.dom := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hv
      exact hw'_valid_prev.v6 i' hm' (by simpa [hne] using hv)
    v7 := fun i' q hmem hq1 hv => by
      rw [ht0_dom] at hmem
      have hne : Sum.inr (i', i') ≠ Sum.inl i := Sum.inr_ne_inl
      have hm' : Sum.inr (i', i') ∈ t_prev.dom := (Finset.mem_insert.mp hmem).resolve_left hne
      rw [t_prev.insert_val] at hv
      exact hw'_valid_prev.v7 i' q hm' hq1 (by simpa [hne] using hv) }
  exact hno ⟨t0, w ++ [false], ht0_ext, ht0_dom, ht0_val, extends_trans hw_ext hext_w,
    by have := extends_length_le hw_ext; simp; omega, hw'_valid_t0⟩

/-- **Claim 10.1** (Dose, MFCS 2019): every stage `k ≤ s` of any `StagePrefix s` satisfies
`SoundPosF (P.t k) (P.w k)`. -/
theorem soundPosF {s : ℕ} (P : StagePrefix s) (k : Fin (s + 1)) :
    SoundPosF (P.t k) (P.w k) := by
  rw [soundPosF_iff]
  intro i x y hmem hpos w hw hw_ext hdyad _ heval
  obtain ⟨hi, hlt⟩ := ((P.dom_iff_taskIdx_lt (Nat.lt_succ_iff.mp k.isLt)).1 i).mp hmem
  let k0 := taskIdx (.f i)
  have hk0_lt : k0 < k.val := hlt
  have hτ : taskEnum k0 = .f i := taskEnum_taskIdx hi
  have hsp := P.step_spec k0 (by omega)
  rw [hτ] at hsp
  have hmem1 : Sum.inl i ∈ (P.t ⟨k0 + 1, by omega⟩).dom :=
    ((P.dom_iff_taskIdx_lt (by omega)).1 i).mpr ⟨hi, Nat.lt_succ_self k0⟩
  have hval_eq : (P.t k).val (.inl i) = (P.t ⟨k0 + 1, by omega⟩).val (.inl i) :=
    (P.t_mono_le (a := k0 + 1) (b := k.val) (by omega) (Nat.lt_succ_iff.mp k.isLt)).val_eq hmem1
  rw [hval_eq] at hpos
  rcases hsp.2 with ⟨_, _, h0⟩ | ⟨hno, _, _, _⟩
  · omega
  · have hw_prev : IsValid (P.t ⟨k0, by omega⟩) w :=
      hw.of_reqExtends (P.t_mono_le (a := k0) (b := k.val) (by omega) (Nat.lt_succ_iff.mp k.isLt))
    have hext_prev : Extends (P.w ⟨k0, by omega⟩) w :=
      extends_trans (P.w_mono_le (a := k0) (b := k.val) (by omega) (Nat.lt_succ_iff.mp k.isLt))
        hw_ext
    exact claim10_1_core hi hsp.1 hno hw_prev hext_prev hdyad heval

/-! ### Construction of non-diagonalization steps (`Task.f` and `Task.pair`) -/

/-- Existence of the next stage when `taskEnum s = Task.f i` (`paper.md:165, 191`). -/
theorem step_f_exists {s : ℕ} (P : StagePrefix s) {i : ℕ} (hτ : taskEnum s = .f i) :
    ∃ (t' : ReqTable) (w' : PartialOracle),
      (P.t ⟨s, by omega⟩).Extends t' ∧
      Extends (P.w ⟨s, by omega⟩) w' ∧ (P.w ⟨s, by omega⟩).length < w'.length ∧
      IsValid t' w' ∧
      StepSpec (.f i) (P.t ⟨s, by omega⟩) (P.w ⟨s, by omega⟩) t' w' := by
  have hi : 1 ≤ i := by have := taskEnum_valid s; rw [hτ] at this; exact this
  have hidx : taskIdx (.f i) = s := by rw [← hτ, taskIdx_taskEnum]
  have hs_pos : 0 < s := hidx ▸ taskIdx_f_pos i
  have hnot : Sum.inl i ∉ (P.t ⟨s, by omega⟩).dom := by
    intro hmem
    have hlt := (((P.dom_iff_taskIdx_lt le_rfl).1 i).mp hmem).2
    omega
  let t_cur := P.t ⟨s, by omega⟩
  let w_cur := P.w ⟨s, by omega⟩
  by_cases hcase : ∃ (t0 : ReqTable) (v : PartialOracle),
      t_cur.Extends t0 ∧ t0.dom = insert (.inl i) t_cur.dom ∧ t0.val (.inl i) = 0 ∧
      Extends w_cur v ∧ w_cur.length < v.length ∧ IsValid t0 v
  · obtain ⟨t0, v, hext_t, hdom, hval0, hext_w, hlt_w, hval_v⟩ := hcase
    exact ⟨t0, v, hext_t, hext_w, hlt_w, hval_v, hnot,
      Or.inl ⟨hdom, fun k hk => hext_t.val_eq hk, hval0⟩⟩
  · have hw_pos : 0 < w_cur.length := by
      have h0 : (P.w ⟨0, by omega⟩).length = 0 := by
        have h := P.init_w; exact congrArg List.length h
      have hlt := P.w_length_lt hs_pos le_rfl
      change (P.w ⟨0, by omega⟩).length < w_cur.length at hlt
      omega
    have hfresh : (w_cur.length : ℤ) ≠ 0 → ∀ k' ∈ t_cur.dom, t_cur.val k' ≠ (w_cur.length : ℤ) := by
      intro _ k' hk' heq
      rcases k' with i' | ⟨i', j'⟩
      · have hpos' : 0 < (P.t ⟨s, by omega⟩).val (.inl i') := by
          change 0 < t_cur.val (.inl i'); omega
        have hlt' := P.pos_val_lt_len le_rfl hk' hpos'
        change (t_cur.val (.inl i')).toNat < w_cur.length at hlt'
        omega
      · by_cases hij' : i' = j'
        · subst hij'
          rcases t_cur.range_diag i' hk' with h0 | ⟨q, _, hq⟩ <;> omega
        · rcases t_cur.range_offdiag i' j' hij' hk' with h0 | ⟨p, _, hp⟩ <;> omega
    let t' : ReqTable :=
      t_cur.insert (.inl i) (w_cur.length : ℤ) hnot hi hfresh (Int.natCast_nonneg _)
    have ht'_dom : t'.dom = insert (.inl i) t_cur.dom := t_cur.insert_dom _ _ _ _ _ _
    have ht'_ext : t_cur.Extends t' := t_cur.extends_insert _ _ hnot hi hfresh _
    have hw_valid_t' : IsValid t' w_cur := by
      have hw_cur := P.valid ⟨s, by omega⟩
      refine {
        v1 := hw_cur.v1
        v2 := fun i' j' hij hmem hv => by
          rw [ht'_dom] at hmem
          have hne : Sum.inr (i', j') ≠ Sum.inl i := Sum.inr_ne_inl
          have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
          rw [t_cur.insert_val] at hv
          exact hw_cur.v2 i' j' hij hm' (by simpa [hne] using hv)
        v3 := fun i' j' p hij hmem hp3 hv => by
          rw [ht'_dom] at hmem
          have hne : Sum.inr (i', j') ≠ Sum.inl i := Sum.inr_ne_inl
          have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
          rw [t_cur.insert_val] at hv
          exact hw_cur.v3 i' j' p hij hm' hp3 (by simpa [hne] using hv)
        v4 := fun i' hmem hv => by
          rw [ht'_dom] at hmem
          rcases Finset.mem_insert.mp hmem with heq | hm'
          · injection heq with hi'; subst hi'
            rw [t_cur.insert_val] at hv
            simp only [↓reduceIte, Nat.cast_eq_zero] at hv
            omega
          · have hne : Sum.inl i' ≠ Sum.inl i := fun h => hnot (h ▸ hm')
            rw [t_cur.insert_val] at hv
            exact hw_cur.v4 i' hm' (by simpa [hne] using hv)
        v5 := fun i' x hmem hpos hlo hhi => by
          rw [ht'_dom] at hmem
          rcases Finset.mem_insert.mp hmem with heq | hm'
          · injection heq with hi'; subst hi'
            rw [t_cur.insert_val] at hlo
            simp only [↓reduceIte, Int.toNat_natCast] at hlo
            omega
          · have hne : Sum.inl i' ≠ Sum.inl i := fun h => hnot (h ▸ hm')
            have hveq : t'.val (.inl i') = t_cur.val (.inl i') := by
              rw [t_cur.insert_val]; simp [hne]
            rw [hveq] at hpos hlo
            exact hw_cur.v5 i' x hm' hpos hlo hhi
        v6 := fun i' hmem hv => by
          rw [ht'_dom] at hmem
          have hne : Sum.inr (i', i') ≠ Sum.inl i := Sum.inr_ne_inl
          have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
          rw [t_cur.insert_val] at hv
          exact hw_cur.v6 i' hm' (by simpa [hne] using hv)
        v7 := fun i' q hmem hq1 hv => by
          rw [ht'_dom] at hmem
          have hne : Sum.inr (i', i') ≠ Sum.inl i := Sum.inr_ne_inl
          have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
          rw [t_cur.insert_val] at hv
          exact hw_cur.v7 i' q hm' hq1 (by simpa [hne] using hv) }
    have hsound' : SoundPosF t' w_cur := by
      rw [soundPosF_iff]
      intro i' x y hmem hpos w hw hw_ext hdyad hlo heval
      rw [ht'_dom] at hmem
      rcases Finset.mem_insert.mp hmem with heq | hm'
      · injection heq with hi'; subst hi'
        exact claim10_1_core hi hnot hcase (hw.of_reqExtends ht'_ext) hw_ext hdyad heval
      · have hne : Sum.inl i' ≠ Sum.inl i := fun h => hnot (h ▸ hm')
        have hveq : t'.val (.inl i') = t_cur.val (.inl i') := by
          rw [t_cur.insert_val]; simp [hne]
        rw [hveq] at hpos hlo
        exact soundPosF_iff.mp (P.soundPosF ⟨s, by omega⟩) i' x y hm' hpos w
          (hw.of_reqExtends ht'_ext) hw_ext hdyad hlo heval
    obtain ⟨b, hwb⟩ := exists_oneBitExt hsound' hw_valid_t' (extends_refl w_cur)
    exact ⟨t', w_cur ++ [b], ht'_ext, extends_append w_cur [b], by simp [w_cur], hwb,
      hnot, Or.inr ⟨hcase, ht'_dom, fun k hk => ht'_ext.val_eq hk,
        by rw [t_cur.insert_val]; simp [w_cur]⟩⟩

/-- Existence of the next stage when `taskEnum s = Task.pair i j` (`paper.md:167, 172, 191`). -/
theorem step_pair_exists {s : ℕ} (P : StagePrefix s) {i j : ℕ} (hτ : taskEnum s = .pair i j) :
    ∃ (t' : ReqTable) (w' : PartialOracle),
      (P.t ⟨s, by omega⟩).Extends t' ∧
      Extends (P.w ⟨s, by omega⟩) w' ∧ (P.w ⟨s, by omega⟩).length < w'.length ∧
      IsValid t' w' ∧
      StepSpec (.pair i j) (P.t ⟨s, by omega⟩) (P.w ⟨s, by omega⟩) t' w' := by
  obtain ⟨hi, hj⟩ : 1 ≤ i ∧ 1 ≤ j := by have := taskEnum_valid s; rw [hτ] at this; exact this
  have hidx : taskIdx (.pair i j) = s := by rw [← hτ, taskIdx_taskEnum]
  have hnot : Sum.inr (i, j) ∉ (P.t ⟨s, by omega⟩).dom := by
    intro hmem
    have hlt := (((P.dom_iff_taskIdx_lt le_rfl).2 i j).mp hmem).2.2
    omega
  let t_cur := P.t ⟨s, by omega⟩
  let w_cur := P.w ⟨s, by omega⟩
  by_cases hcase : ∃ (t0 : ReqTable) (v : PartialOracle),
      t_cur.Extends t0 ∧ t0.dom = insert (.inr (i, j)) t_cur.dom ∧ t0.val (.inr (i, j)) = 0 ∧
      Extends w_cur v ∧ w_cur.length < v.length ∧ IsValid t0 v
  · obtain ⟨t0, v, hext_t, hdom, hval0, hext_w, hlt_w, hval_v⟩ := hcase
    exact ⟨t0, v, hext_t, hext_w, hlt_w, hval_v, hnot,
      Or.inl ⟨hdom, fun k hk => hext_t.val_eq hk, hval0⟩⟩
  · obtain ⟨M, hM⟩ := t_cur.exists_bound_negPrimes
    let B := max (dyadInv w_cur.length).length M
    have hp_ex : ∃ p : ℕ, (if i = j then IsPrimeMod4One p else IsPrimeMod4Three p) ∧ B < p := by
      split_ifs with hij
      · obtain ⟨q, hgt, hq⟩ := exists_prime_mod4_one_gt B
        exact ⟨q, hq, hgt⟩
      · obtain ⟨p, hgt, hp⟩ := exists_prime_mod4_three_gt B
        exact ⟨p, hp, hgt⟩
    obtain ⟨p, hp_kind, hp_gt⟩ := hp_ex
    have hp_gt_len : (dyadInv w_cur.length).length < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
    have hp_gt_neg : ∀ p', t_cur.hasNegPrime p' → p' < p :=
      fun p' hp' => lt_of_le_of_lt ((hM p' hp').trans (le_max_right _ _)) hp_gt
    have hp_ge3 : 3 ≤ p := by
      split_ifs at hp_kind with hij
      · exact hp_kind.ge_three
      · exact hp_kind.ge_three
    have hfresh : -(p : ℤ) ≠ 0 → ∀ k' ∈ t_cur.dom, t_cur.val k' ≠ -(p : ℤ) := by
      intro _ k' hk' heq
      have := hp_gt_neg p (ReqTable.hasNegPrime_iff.mpr ⟨k', hk', heq⟩)
      omega
    have hrange : if i = j then (-(p : ℤ) = 0 ∨ ∃ q, IsPrimeMod4One q ∧ -(p : ℤ) = -(q : ℤ))
        else (-(p : ℤ) = 0 ∨ ∃ p', IsPrimeMod4Three p' ∧ -(p : ℤ) = -(p' : ℤ)) := by
      split_ifs at hp_kind ⊢
      · exact Or.inr ⟨p, hp_kind, rfl⟩
      · exact Or.inr ⟨p, hp_kind, rfl⟩
    let t' : ReqTable := t_cur.insert (.inr (i, j)) (-(p : ℤ)) hnot ⟨hi, hj⟩ hfresh hrange
    have ht'_dom : t'.dom = insert (.inr (i, j)) t_cur.dom := t_cur.insert_dom _ _ _ _ _ _
    have ht'_ext : t_cur.Extends t' := t_cur.extends_insert _ _ hnot ⟨hi, hj⟩ hfresh hrange
    have hlen_lt_pow : ∀ k ≥ 1, w_cur.length < 2 ^ (p ^ k) - 1 := by
      intro k hk
      have hpk : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      have h1 : (dyadInv w_cur.length).length < p ^ k := lt_of_lt_of_le hp_gt_len hpk
      have h2 := dyad_lt_two_pow_of_length_lt h1
      rwa [dyad_dyadInv] at h2
    have hwords_empty : ∀ k ≥ 1, wordsAtLen w_cur (p ^ k) = ∅ := by
      intro k hk
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxlen, hxO⟩ := mem_wordsAtLen.mp hx
      have hle : w_cur.length ≤ dyad x := by
        have h1 := two_pow_sub_one_le_dyad x
        rw [hxlen] at h1
        have h2 := hlen_lt_pow k hk
        omega
      exact toOracle_eq_false_of_le hle hxO
    have hw_valid_t' : IsValid t' w_cur := by
      have hw_cur := P.valid ⟨s, by omega⟩
      refine {
        v1 := hw_cur.v1
        v2 := fun i' j' hij hmem hv => by
          rw [ht'_dom] at hmem
          rcases Finset.mem_insert.mp hmem with heq | hm'
          · rw [heq, t_cur.insert_val] at hv; simp at hv; omega
          · have hne : Sum.inr (i', j') ≠ Sum.inr (i, j) := fun h => hnot (h ▸ hm')
            rw [t_cur.insert_val] at hv
            exact hw_cur.v2 i' j' hij hm' (by simpa [hne] using hv)
        v3 := fun i' j' p' hij hmem hp'3 hv k hk => by
          rw [ht'_dom] at hmem
          rcases Finset.mem_insert.mp hmem with heq | hm'
          · rw [heq, t_cur.insert_val] at hv
            simp only [↓reduceIte] at hv
            have hp_eq : p' = p := by omega
            subst p'
            rw [hwords_empty k hk]
            refine ⟨by simp, fun hge => ?_⟩
            have hlt := hlen_lt_pow k hk
            have hpow : 2 ^ (p ^ k) ≤ 2 ^ (p ^ k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · have hne : Sum.inr (i', j') ≠ Sum.inr (i, j) := fun h => hnot (h ▸ hm')
            rw [t_cur.insert_val] at hv
            exact hw_cur.v3 i' j' p' hij hm' hp'3 (by simpa [hne] using hv) k hk
        v4 := fun i' hmem hv => by
          rw [ht'_dom] at hmem
          have hne : Sum.inl i' ≠ Sum.inr (i, j) := Sum.inl_ne_inr
          have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
          rw [t_cur.insert_val] at hv
          exact hw_cur.v4 i' hm' (by simpa [hne] using hv)
        v5 := fun i' x hmem hpos hlo hhi => by
          rw [ht'_dom] at hmem
          have hne : Sum.inl i' ≠ Sum.inr (i, j) := Sum.inl_ne_inr
          have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
          have hveq : t'.val (.inl i') = t_cur.val (.inl i') := by
            rw [t_cur.insert_val]; simp [hne]
          rw [hveq] at hpos hlo
          exact hw_cur.v5 i' x hm' hpos hlo hhi
        v6 := fun i' hmem hv => by
          rw [ht'_dom] at hmem
          rcases Finset.mem_insert.mp hmem with heq | hm'
          · rw [heq, t_cur.insert_val] at hv; simp at hv; omega
          · have hne : Sum.inr (i', i') ≠ Sum.inr (i, j) := fun h => hnot (h ▸ hm')
            rw [t_cur.insert_val] at hv
            exact hw_cur.v6 i' hm' (by simpa [hne] using hv)
        v7 := fun i' q hmem hq1 hv k hk => by
          rw [ht'_dom] at hmem
          rcases Finset.mem_insert.mp hmem with heq | hm'
          · rw [heq, t_cur.insert_val] at hv
            simp only [↓reduceIte] at hv
            have hq_eq : q = p := by omega
            subst q
            rw [hwords_empty k hk]
            simp
          · have hne : Sum.inr (i', i') ≠ Sum.inr (i, j) := fun h => hnot (h ▸ hm')
            rw [t_cur.insert_val] at hv
            exact hw_cur.v7 i' q hm' hq1 (by simpa [hne] using hv) k hk }
    have hsound' : SoundPosF t' w_cur := by
      rw [soundPosF_iff]
      intro i' x y hmem hpos w hw hw_ext hdyad hlo heval
      rw [ht'_dom] at hmem
      have hne : Sum.inl i' ≠ Sum.inr (i, j) := Sum.inl_ne_inr
      have hm' := (Finset.mem_insert.mp hmem).resolve_left hne
      have hveq : t'.val (.inl i') = t_cur.val (.inl i') := by
        rw [t_cur.insert_val]; simp [hne]
      rw [hveq] at hpos hlo
      exact soundPosF_iff.mp (P.soundPosF ⟨s, by omega⟩) i' x y hm' hpos w
        (hw.of_reqExtends ht'_ext) hw_ext hdyad hlo heval
    obtain ⟨b, hwb⟩ := exists_oneBitExt hsound' hw_valid_t' (extends_refl w_cur)
    exact ⟨t', w_cur ++ [b], ht'_ext, extends_append w_cur [b], by simp [w_cur], hwb,
      hnot, Or.inr ⟨hcase, p, hp_kind, hp_gt_len, hp_gt_neg, ht'_dom,
        fun k hk => ht'_ext.val_eq hk, by rw [t_cur.insert_val]; simp⟩⟩

end StagePrefix

end Papers.lipics_mfcs_2019_47
