module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan V. Latkin, "The complexity of the
   first-order theory of pure equality", arXiv:1907.04521, https://arxiv.org/abs/1907.04521,
   DOI: https://doi.org/10.32523/2077-9879-2022-13-1-44-68. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04521.BooleanEval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tuple, Clause, and Instruction Formula Length Bounds (`arXiv:1907.04521`, §§3.3, 4.1–4.3)

This module formalizes the decimal subscript asymptotics and the syntactic symbol-length bounds of
Sections 3.3 and 4.1–4.3 of `arXiv:1907.04521`:

* **Lemma 2 (, `main.tex:655-662`)**: `lemma_2_i` (`O(max{|α̂|, |β̂|})` length of
  lexicographic comparison `baTupleLt`) and `lemma_2_ii` (`O(l²)` length of binary `±1` tuples
  `baIncTuple` and `baDecTuple`, together with the sharper linear-in-arity bound
  `tupleSymLen_baIncDec_le_length_mul`).
* **Lemma 3 (, `main.tex:757-760`)**: `lemma_3` (`O(n + r)` unindexed symbol length of
  clauses `psiClause` and timers `piTimer`).
* **Lemma 4 (, `main.tex:824-831`)**: `lemma_4_i` (`O(|ψ_{t+1}(ŵ_k → ĝ_k)|)` length
  for write instructions `β ∈ A`) and `lemma_4_ii` (`O((n + 1) · |ψ_{t+1}(ŵ_k → ĝ_k)|)` length
  for head moves `β ∈ {R, L}`).
* **Lemma 5 (, `main.tex:861-871`)**: `lemma_5_i` (vacuous truth of clauses on
  non-matching cell addresses), `lemma_5_ii` (`|\Phi^{(0)}(P)| ≤ D₁ · |P| · |\varphi(N)|` when the
  last instruction `M(N)` is a head move, plus unconditional max-instruction bound), and paired
  instruction-ordering counterexample `lemma_5_ii_order_counterexample` when `M(N)` is a write
  instruction.
-/

public section

namespace Papers.arxiv_1907_04521

/-! ## Decimal digit lengths and elementary `Real.rpow` asymptotics -/

private theorem digits10_length_mono :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → (Nat.digits 10 m₁).length ≤ (Nat.digits 10 m₂).length
  | 0, _, _ => by simp
  | m₁ + 1, m₂, h => by
    have hm₂ : 0 < m₂ := by omega
    rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.succ_pos m₁),
      Nat.digits_of_two_le_of_pos (by decide) hm₂, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (digits10_length_mono (Nat.div_le_div_right h))
termination_by _ m₂ _ => m₂

theorem decDigitsLen_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : decDigitsLen m₁ ≤ decDigitsLen m₂ := by
  by_cases hm₁ : m₁ = 0
  · subst hm₁
    rw [decDigitsLen_zero]
    exact one_le_decDigitsLen m₂
  · have hpos₁ : 1 ≤ (Nat.digits 10 m₁).length := by
      rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero hm₁), List.length_cons]
      omega
    have hpos₂ : 1 ≤ (Nat.digits 10 m₂).length := hpos₁.trans (digits10_length_mono h)
    rw [decDigitsLen_of_digits_pos hpos₁, decDigitsLen_of_digits_pos hpos₂]
    exact digits10_length_mono h

private theorem digits10_length_pos {m : ℕ} (hm : 0 < m) : 1 ≤ (Nat.digits 10 m).length := by
  rw [Nat.digits_of_two_le_of_pos (by decide) hm, List.length_cons]
  omega

private theorem ten_pow_pred_le_of_pos :
    ∀ {m : ℕ}, 0 < m → 10 ^ ((Nat.digits 10 m).length - 1) ≤ m
  | m + 1, _ => by
    rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.succ_pos m), List.length_cons,
      Nat.add_sub_cancel]
    by_cases hdiv : (m + 1) / 10 = 0
    · simp [hdiv]
    · have hpos : 0 < (m + 1) / 10 := Nat.pos_of_ne_zero hdiv
      have ih := ten_pow_pred_le_of_pos hpos
      have hlen := digits10_length_pos hpos
      have hpow : 10 ^ (Nat.digits 10 ((m + 1) / 10)).length =
          10 * 10 ^ ((Nat.digits 10 ((m + 1) / 10)).length - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hlen, Nat.pow_succ, Nat.mul_comm]
      calc
        10 ^ (Nat.digits 10 ((m + 1) / 10)).length
            = 10 * 10 ^ ((Nat.digits 10 ((m + 1) / 10)).length - 1) := hpow
        _ ≤ 10 * ((m + 1) / 10) := Nat.mul_le_mul_left 10 ih
        _ ≤ m + 1 := Nat.mul_div_le (m + 1) 10
termination_by m => m

theorem lt_ten_pow_digits10_length : ∀ m : ℕ, m < 10 ^ (Nat.digits 10 m).length
  | 0 => by simp
  | m + 1 => by
    rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.succ_pos m), List.length_cons, Nat.pow_succ]
    have ih := lt_ten_pow_digits10_length ((m + 1) / 10)
    have hmod : (m + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
    have hdiv := Nat.div_add_mod (m + 1) 10
    linarith
termination_by m => m

theorem decDigitsLen_two_pow_le (n : ℕ) : decDigitsLen (2 ^ n) ≤ n + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpos : 0 < 2 ^ n := by positivity
    have hle : 2 ^ (n + 1) ≤ 10 * 2 ^ n := by rw [Nat.pow_succ]; omega
    exact (decDigitsLen_mono hle).trans (by rw [decDigitsLen_ten_mul hpos]; omega)

private theorem one_add_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h0 : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
    nlinarith

/-- For every `ε > 0`, `(decDigitsLen (6n + 5) + 2)` (and hence `(decDigitsLen (6n + 5) + 2)²`) is
eventually bounded by `n ^ ε` (`main.tex:1419-1420`). -/
theorem decDigitsLen_sq_eventually_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ ε := by
  let q : ℝ := (10 : ℝ) ^ (ε / 2)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  let δ : ℝ := q - 1
  have hδ : 0 < δ := sub_pos.mpr hq
  let K₀ : ℕ := Nat.ceil (16 / δ ^ 2) + 5
  let D₀ : ℕ := 2 * K₀ + 2
  refine ⟨max 16 (10 ^ D₀), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
  have hnPow : 10 ^ D₀ ≤ n := (le_max_right _ _).trans hn
  have hnPos : 0 < n := by omega
  have h6n : 6 * n + 5 ≤ 10 * n := by omega
  have hdec6 : decDigitsLen (6 * n + 5) ≤ decDigitsLen n + 1 :=
    (decDigitsLen_mono h6n).trans (decDigitsLen_ten_mul hnPos).le
  let L := (Nat.digits 10 n).length
  have hLpos : 1 ≤ L := digits10_length_pos hnPos
  let d := L - 1
  have hLd : L = d + 1 := (Nat.sub_add_cancel hLpos).symm
  have hdecN : decDigitsLen n = d + 1 := (decDigitsLen_of_digits_pos hLpos).trans hLd
  have hltPow : 10 ^ D₀ < 10 ^ (d + 1) := hnPow.trans_lt (hLd ▸ lt_ten_pow_digits10_length n)
  have hD₀lt : D₀ < d + 1 := (Nat.pow_lt_pow_iff_right (by decide)).mp hltPow
  have hD₀le : D₀ ≤ d := Nat.lt_succ_iff.mp hD₀lt
  have h10d : 10 ^ d ≤ n := ten_pow_pred_le_of_pos hnPos
  let k := d / 2
  have hkK₀ : K₀ ≤ k := by omega
  have hkGe5 : 5 ≤ k := by omega
  have hkCeil : (16 / δ ^ 2 : ℝ) ≤ (k : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 5).trans hkK₀)
  have hkMul : 16 ≤ (k : ℝ) * δ ^ 2 := by
    have hpos2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    exact (div_le_iff₀ hpos2).mp hkCeil
  have hdLe : (d : ℝ) + 4 ≤ 16 * (k : ℝ) := by
    have hdk : d ≤ 2 * k + 1 := by omega
    have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkGe5
    have hdR : (d : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hdk
    linarith
  have hber : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := one_add_mul_le_pow hδ.le k
  have hsq : (k : ℝ) ^ 2 * δ ^ 2 ≤ ((1 + δ) ^ k) ^ 2 := by
    have hk0 : 0 ≤ (k : ℝ) * δ := by positivity
    have h1 : (k : ℝ) * δ ≤ (1 + δ) ^ k := by linarith
    calc
      (k : ℝ) ^ 2 * δ ^ 2 = ((k : ℝ) * δ) ^ 2 := by ring
      _ ≤ ((1 + δ) ^ k) ^ 2 := pow_le_pow_left₀ hk0 h1 2
  have hqd : (d : ℝ) + 4 ≤ q ^ d := by
    have h2k : 2 * k ≤ d := Nat.mul_div_le d 2
    have hpowMono : q ^ (2 * k) ≤ q ^ d := pow_le_pow_right₀ hq.le h2k
    have h1d : 1 + δ = q := by dsimp only [δ]; ring
    have h2keq : q ^ (2 * k) = ((1 + δ) ^ k) ^ 2 := by
      rw [← h1d, mul_comm 2 k, pow_mul]
    have hkd : (d : ℝ) + 4 ≤ (k : ℝ) ^ 2 * δ ^ 2 := by
      calc
        (d : ℝ) + 4 ≤ 16 * (k : ℝ) := hdLe
        _ ≤ ((k : ℝ) * δ ^ 2) * (k : ℝ) := mul_le_mul_of_nonneg_right hkMul (Nat.cast_nonneg k)
        _ = (k : ℝ) ^ 2 * δ ^ 2 := by ring
    linarith
  have hBoundLhs : ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) ≤ (d : ℝ) + 4 := by
    have : decDigitsLen (6 * n + 5) + 2 ≤ d + 4 := by omega
    exact_mod_cast this
  have hSqLhs : ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) ^ 2 ≤ (q ^ d) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hBoundLhs.trans hqd) 2
  have hqPow : (q ^ d) ^ 2 = ((10 ^ d : ℕ) : ℝ) ^ ε := by
    rw [← pow_mul, Nat.mul_comm d 2, pow_mul, ← Real.rpow_two q,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
      show ε / 2 * 2 = ε by ring, ← Real.rpow_natCast ((10 : ℝ) ^ ε) d,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), mul_comm ε (d : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  calc
    ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) ^ 2 ≤ (q ^ d) ^ 2 := hSqLhs
    _ = ((10 ^ d : ℕ) : ℝ) ^ ε := hqPow
    _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h10d) hε.le

/-! ## Basic `symLen` identities and Lemma 2 (, `main.tex:655-662`) -/

theorem one_le_bavar_symLen (v : BAVar) : 4 ≤ v.symLen :=
  v.four_le_symLen

theorem one_le_term_symLen (t : BATerm) : 1 ≤ t.symLen := by
  cases t with
  | var v => have := v.four_le_symLen; simp only [BATerm.symLen_var]; omega
  | zero | one | compl _ | inter _ _ | union _ _ => simp

theorem one_le_formula_symLen (φ : BAFormula) : 3 ≤ φ.symLen := by
  cases φ with
  | eq t₁ t₂ =>
    have := one_le_term_symLen t₁
    have := one_le_term_symLen t₂
    simp only [BAFormula.symLen_eq]
    omega
  | neg _ | conj _ _ | disj _ _ | imp _ _ | all _ _ | ex _ _ =>
    simp

theorem length_le_tupleSymLen (ts : List BATerm) : ts.length ≤ tupleSymLen ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have := one_le_term_symLen t
    simp only [List.length_cons, tupleSymLen_cons]
    omega

theorem symLen_baBigConj_le (fs : List BAFormula) :
    (baBigConj fs).symLen ≤ (fs.map BAFormula.symLen).sum + 3 * fs.length + 3 := by
  induction fs with
  | nil => simp
  | cons φ rest ih =>
    cases rest with
    | nil => simp; omega
    | cons ψ tail =>
      simp only [baBigConj_cons_cons, BAFormula.symLen_conj, List.map_cons, List.sum_cons,
        List.length_cons] at ih ⊢
      omega

theorem symLen_baTupleEq {xs ys : List BATerm} (hlen : xs.length = ys.length) (hne : xs ≠ []) :
    (baTupleEq xs ys).symLen = tupleSymLen xs + tupleSymLen ys + 4 * xs.length - 3 := by
  induction xs generalizing ys with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases xs with
      | nil =>
        cases ys with
        | nil => simp
        | cons _ _ => simp at hlen
      | cons x' xs' =>
        cases ys with
        | nil => simp at hlen
        | cons y' ys' =>
          have ih' := ih hlen (List.cons_ne_nil _ _)
          have hge : 3 ≤ tupleSymLen (x' :: xs') + tupleSymLen (y' :: ys') +
              4 * (x' :: xs').length := by
            simp only [List.length_cons]; omega
          simp only [baTupleEq_cons_cons_cons, BAFormula.symLen_conj, BAFormula.symLen_eq,
            tupleSymLen_cons, List.length_cons] at ih' ⊢
          omega

/-- **Lemma 2(i) (, `main.tex:655-658`)**: `|⟨α₀, ..., α_n⟩ < ⟨β₀, ..., β_n⟩|` is
`O(max{|⟨α₀, ..., α_n⟩|, |⟨β₀, ..., β_n⟩|})`. -/
theorem lemma_2_i {xs ys : List BATerm} (hlen : xs.length = ys.length) :
    (baTupleLt xs ys).symLen ≤ 18 * max (tupleSymLen xs) (tupleSymLen ys) + 3 := by
  suffices hsum : (baTupleLt xs ys).symLen ≤ 9 * (tupleSymLen xs + tupleSymLen ys) + 3 by
    have h1 : tupleSymLen xs ≤ max (tupleSymLen xs) (tupleSymLen ys) := le_max_left _ _
    have h2 : tupleSymLen ys ≤ max (tupleSymLen xs) (tupleSymLen ys) := le_max_right _ _
    omega
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ha := one_le_term_symLen a
      have hb := one_le_term_symLen b
      cases as with
      | nil =>
        cases bs with
        | nil =>
          simp only [baTupleLt_singleton_singleton, symLen_baLt, tupleSymLen_cons,
            tupleSymLen_nil]
          omega
        | cons _ _ => simp at hlen
      | cons a' as' =>
        cases bs with
        | nil => simp at hlen
        | cons b' bs' =>
          have ih' := ih hlen
          simp only [baTupleLt_cons_cons_cons_cons, BAFormula.symLen_disj, BAFormula.symLen_conj,
            BAFormula.symLen_eq, symLen_baLt, tupleSymLen_cons] at ih' ⊢
          omega

private theorem symLen_baBigInter_le (ts : List BATerm) :
    (baBigInter ts).symLen ≤ 4 * tupleSymLen ts + 1 := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    cases rest with
    | nil => simp only [baBigInter_singleton, tupleSymLen_cons, tupleSymLen_nil]; omega
    | cons t₂ tail =>
      have := one_le_term_symLen t
      simp only [baBigInter_cons_cons, BATerm.symLen_inter, tupleSymLen_cons] at ih ⊢
      omega

private theorem tupleSymLen_map_compl_le (ts : List BATerm) :
    tupleSymLen (ts.map .compl) ≤ 4 * tupleSymLen ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have := one_le_term_symLen t
    simp only [List.map_cons, tupleSymLen_cons, BATerm.symLen_compl]
    omega

/-- Sharper linear-in-arity symbol-length bound for `baIncTuple` and `baDecTuple`. -/
theorem tupleSymLen_baIncDec_le_length_mul (ts : List BATerm) :
    tupleSymLen (baIncTuple ts) ≤ (8 * ts.length + 19) * tupleSymLen ts ∧
      tupleSymLen (baDecTuple ts) ≤ (32 * ts.length + 19) * tupleSymLen ts := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    obtain ⟨ihInc, ihDec⟩ := ih
    have ht := one_le_term_symLen t
    have hbi := symLen_baBigInter_le rest
    have hbic := (symLen_baBigInter_le (rest.map .compl)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (tupleSymLen_map_compl_le rest)) 1)
    simp only [baIncTuple_cons, baDecTuple_cons, tupleSymLen_cons, symLen_baXor, List.length_cons]
    constructor <;> nlinarith

/-- **Lemma 2(ii) (, `main.tex:660-662`)**: if a tuple has symbol length `l`, then its
binary `±1` representations `baIncTuple` and `baDecTuple` have symbol length `O(l²)`. -/
theorem lemma_2_ii (ts : List BATerm) :
    tupleSymLen (baIncTuple ts) ≤ 51 * (tupleSymLen ts) ^ 2 ∧
      tupleSymLen (baDecTuple ts) ≤ 51 * (tupleSymLen ts) ^ 2 := by
  cases ts with
  | nil => simp
  | cons t rest =>
    obtain ⟨hInc, hDec⟩ := tupleSymLen_baIncDec_le_length_mul (t :: rest)
    have hlen := length_le_tupleSymLen (t :: rest)
    have hpos : 1 ≤ tupleSymLen (t :: rest) :=
      (Nat.succ_pos _).trans_le hlen
    constructor <;> nlinarith

/-! ## Lemma 3 (, `main.tex:757-760`) and Lemma 4 (,
  `main.tex:824-831`) -/

private theorem unindexedLen_baTupleEq {xs ys : List BATerm} (hlen : xs.length = ys.length)
    (hne : xs ≠ []) (hxs : ∀ t ∈ xs, t.unindexedLen = 1) (hys : ∀ t ∈ ys, t.unindexedLen = 1) :
    (baTupleEq xs ys).unindexedLen = 6 * xs.length - 3 := by
  induction xs generalizing ys with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx1 : x.unindexedLen = 1 := hxs x (List.mem_cons_self ..)
      have hy1 : y.unindexedLen = 1 := hys y (List.mem_cons_self ..)
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [hx1, hy1]
        | cons _ _ => simp at hlen
      | cons x' xs' =>
        cases ys with
        | nil => simp at hlen
        | cons y' ys' =>
          have ih' := ih hlen (List.cons_ne_nil _ _)
            (fun t ht ↦ hxs t (List.mem_cons_of_mem _ ht))
            (fun t ht ↦ hys t (List.mem_cons_of_mem _ ht))
          rw [baTupleEq_cons_cons_cons, BAFormula.unindexedLen_conj, ih',
            BAFormula.unindexedLen_eq, hx1, hy1]
          simp only [List.length_cons]
          omega

private theorem unindexedLen_varTermTuple (kind : BAVarKind) (idx1 len : ℕ) :
    ∀ t ∈ varTermTuple kind idx1 len, t.unindexedLen = 1 := by
  intro t ht
  rw [mem_varTermTuple_iff] at ht
  obtain ⟨_, _, rfl⟩ := ht
  rfl

/-- **Lemma 3 (, `main.tex:757-760`)**: leaving indices out of account
(`unindexedLen`), a clause `ψ_t(μ̂ → ε̂)` and a timer `π_t(α̂, δ̂, ξ̂)` on single-symbol tuples have
length `O(n + r)`. -/
theorem lemma_3 (n r t : ℕ) {mu eps symB stB hdB : List BATerm}
    (hmu : mu.length = n + 1) (heps : eps.length = r + 1)
    (hsym : symB.length = r + 1) (hst : stB.length = r + 1) (hhd : hdB.length = n + 1)
    (hmu1 : ∀ u ∈ mu, u.unindexedLen = 1) (heps1 : ∀ u ∈ eps, u.unindexedLen = 1)
    (hsym1 : ∀ u ∈ symB, u.unindexedLen = 1) (hst1 : ∀ u ∈ stB, u.unindexedLen = 1)
    (hhd1 : ∀ u ∈ hdB, u.unindexedLen = 1) :
    (psiClause (basicColorVars n r t) mu eps).unindexedLen ≤ 16 * (n + r + 1) ∧
      (piTimer (basicColorVars n r t) symB stB hdB).unindexedLen ≤ 24 * (n + r + 1) := by
  have hxLen : (basicColorVars n r t).x.length = n + 1 := by simp
  have hfLen : (basicColorVars n r t).f.length = r + 1 := by simp
  have hqLen : (basicColorVars n r t).q.length = r + 1 := by simp
  have hdLen : (basicColorVars n r t).d.length = r + 1 := by simp
  have hzLen : (basicColorVars n r t).z.length = n + 1 := by simp
  have hx1 := unindexedLen_varTermTuple .x t (n + 1)
  have hf1 := unindexedLen_varTermTuple .f t (r + 1)
  have hq1 := unindexedLen_varTermTuple .q t (r + 1)
  have hd1 := unindexedLen_varTermTuple .d t (r + 1)
  have hz1 := unindexedLen_varTermTuple .z t (n + 1)
  have hxNe : (basicColorVars n r t).x ≠ [] := List.ne_nil_of_length_eq_add_one hxLen
  have hfNe : (basicColorVars n r t).f ≠ [] := List.ne_nil_of_length_eq_add_one hfLen
  have hqNe : (basicColorVars n r t).q ≠ [] := List.ne_nil_of_length_eq_add_one hqLen
  have hdNe : (basicColorVars n r t).d ≠ [] := List.ne_nil_of_length_eq_add_one hdLen
  have hzNe : (basicColorVars n r t).z ≠ [] := List.ne_nil_of_length_eq_add_one hzLen
  simp only [unindexedLen_psiClause, unindexedLen_piTimer]
  rw [unindexedLen_baTupleEq (hxLen.trans hmu.symm) hxNe hx1 hmu1,
    unindexedLen_baTupleEq (hfLen.trans heps.symm) hfNe hf1 heps1,
    unindexedLen_baTupleEq (hdLen.trans hsym.symm) hdNe hd1 hsym1,
    unindexedLen_baTupleEq (hqLen.trans hst.symm) hqNe hq1 hst1,
    unindexedLen_baTupleEq (hzLen.trans hhd.symm) hzNe hz1 hhd1,
    hxLen, hfLen, hdLen, hqLen, hzLen]
  omega

theorem tupleSymLen_varTermTuple_eq (k₁ k₂ : BAVarKind) (idx len : ℕ) :
    tupleSymLen (varTermTuple k₁ idx len) = tupleSymLen (varTermTuple k₂ idx len) := by
  rw [tupleSymLen_varTermTuple_eq_sum, tupleSymLen_varTermTuple_eq_sum]

private theorem tupleSymLen_varTermTuple_mono {idx₁ idx₂ : ℕ} (h : idx₁ ≤ idx₂) (k₁ k₂ : BAVarKind)
    (len : ℕ) :
    tupleSymLen (varTermTuple k₁ idx₁ len) ≤ tupleSymLen (varTermTuple k₂ idx₂ len) := by
  have hd := decDigitsLen_mono h
  rw [tupleSymLen_varTermTuple_eq_sum, tupleSymLen_varTermTuple_eq_sum]
  exact List.sum_le_sum fun j _ ↦ by omega

theorem four_mul_le_tupleSymLen_varTermTuple (k : BAVarKind) (idx len : ℕ) :
    4 * len ≤ tupleSymLen (varTermTuple k idx len) := by
  rw [tupleSymLen_varTermTuple_eq_sum]
  have h : ∀ l : List ℕ, 4 * l.length ≤
      (l.map fun j ↦ 2 + decDigitsLen idx + decDigitsLen j).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      have h1 := one_le_decDigitsLen idx
      have h2 := one_le_decDigitsLen j
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  simpa using h (List.range len)

theorem varTermTuple_succ_ne_nil (kd : BAVarKind) (id1 m : ℕ) :
    varTermTuple kd id1 (m + 1) ≠ [] :=
  List.ne_nil_of_length_eq_add_one (length_varTermTuple kd id1 (m + 1))

private theorem stepColor_tupleSymLen_bounds {n r t X1 F1 : ℕ}
    (hX1 : X1 = tupleSymLen (varTermTuple .x (t + 1) (n + 1)))
    (hF1 : F1 = tupleSymLen (varTermTuple .f (t + 1) (r + 1))) :
    tupleSymLen (varTermTuple .x t (n + 1)) ≤ X1 ∧
      tupleSymLen (varTermTuple .z t (n + 1)) ≤ X1 ∧
      tupleSymLen (varTermTuple .z (t + 1) (n + 1)) = X1 ∧
      tupleSymLen (varTermTuple .f t (r + 1)) ≤ F1 ∧
      tupleSymLen (varTermTuple .q t (r + 1)) ≤ F1 ∧
      tupleSymLen (varTermTuple .d t (r + 1)) ≤ F1 ∧
      tupleSymLen (varTermTuple .q (t + 1) (r + 1)) = F1 ∧
      tupleSymLen (varTermTuple .d (t + 1) (r + 1)) = F1 := by
  subst hX1 hF1
  exact ⟨tupleSymLen_varTermTuple_mono (Nat.le_succ t) .x .x (n + 1),
    tupleSymLen_varTermTuple_mono (Nat.le_succ t) .z .x (n + 1),
    tupleSymLen_varTermTuple_eq .z .x (t + 1) (n + 1),
    tupleSymLen_varTermTuple_mono (Nat.le_succ t) .f .f (r + 1),
    tupleSymLen_varTermTuple_mono (Nat.le_succ t) .q .f (r + 1),
    tupleSymLen_varTermTuple_mono (Nat.le_succ t) .d .f (r + 1),
    tupleSymLen_varTermTuple_eq .q .f (t + 1) (r + 1),
    tupleSymLen_varTermTuple_eq .d .f (t + 1) (r + 1)⟩

/-- **Lemma 4(i) (, `main.tex:824-828`)**: when `ins.act = .write b` (`β ∈ A`), the
formulas `Γ^{ret}`, `π_{t+1}`, `Δ^{wr}`, `Δ^{cop}`, and `φ(k)` are `O(|ψ_{t+1}(ŵ_k → ĝ_k)|)` in
natural-language symbol length. -/
theorem lemma_4_i {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n k t : ℕ)
    (ins : SingleInstr A) (b : A) (hact : ins.act = .write b) :
    let yt := basicColorVars n P.r t
    let yt1 := basicColorVars n P.r (t + 1)
    let uTerms := varTermTuple .u k (n + 1)
    let wTerms := varTermTuple .w k (n + 1)
    let gTerms := varTermTuple .g k (P.r + 1)
    let hTerms := varTermTuple .h k (P.r + 1)
    let uBeta := stepAddrTerms uTerms ins.act
    let jBits := natToTermTuple (P.r + 1) ins.dstState
    let psiLen := (psiClause yt1 wTerms gTerms).symLen
    (gammaRet P yt uBeta hTerms ins.act).symLen ≤ 20 * psiLen ∧
      (piTimer yt1 hTerms jBits uBeta).symLen ≤ 20 * psiLen ∧
      (deltaWr yt1 uBeta hTerms).symLen ≤ 20 * psiLen ∧
      (deltaCop n P.r k yt yt1 uBeta).symLen ≤ 20 * psiLen ∧
      (phiInstr P n k ins yt yt1).symLen ≤ 20 * psiLen := by
  dsimp only
  have huEq : stepAddrTerms (varTermTuple .u k (n + 1)) ins.act = varTermTuple .u k (n + 1) := by
    simp [hact]
  let X1 := tupleSymLen (varTermTuple .x (t + 1) (n + 1))
  let F1 := tupleSymLen (varTermTuple .f (t + 1) (P.r + 1))
  let W := tupleSymLen (varTermTuple .w k (n + 1))
  let G := tupleSymLen (varTermTuple .g k (P.r + 1))
  obtain ⟨hx0, hz0, hz1, hf0, hq0, hd0, hq1, hd1⟩ :=
    stepColor_tupleSymLen_bounds (n := n) (r := P.r) (t := t) (X1 := X1) (F1 := F1) rfl rfl
  have huW : tupleSymLen (varTermTuple .u k (n + 1)) = W :=
    tupleSymLen_varTermTuple_eq .u .w k (n + 1)
  have hhG : tupleSymLen (varTermTuple .h k (P.r + 1)) = G :=
    tupleSymLen_varTermTuple_eq .h .g k (P.r + 1)
  have hWge : 4 * (n + 1) ≤ W := four_mul_le_tupleSymLen_varTermTuple .w k (n + 1)
  have hGge : 4 * (P.r + 1) ≤ G := four_mul_le_tupleSymLen_varTermTuple .g k (P.r + 1)
  have hpsi : (psiClause (basicColorVars n P.r (t + 1)) (varTermTuple .w k (n + 1))
      (varTermTuple .g k (P.r + 1))).symLen = X1 + W + F1 + G + 4 * n + 4 * P.r + 5 := by
    simp only [symLen_psiClause, basicColorVars_x, basicColorVars_f]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r),
      length_varTermTuple, length_varTermTuple]
    dsimp only [X1, W, F1, G]
    omega
  have hgam : (gammaRet P (basicColorVars n P.r t)
      (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act) (varTermTuple .h k (P.r + 1))
      ins.act).symLen = G + 5 * (P.r + 1) - 3 := by
    rw [hact, gammaRet_write,
      symLen_baTupleEq (by simp [P.symCode_len]) (varTermTuple_succ_ne_nil .h k P.r),
      tupleSymLen_map_boolTerm, P.symCode_len, length_varTermTuple, hhG]
    omega
  have hwr : (deltaWr (basicColorVars n P.r (t + 1))
      (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act)
      (varTermTuple .h k (P.r + 1))).symLen = X1 + W + F1 + G + 4 * n + 4 * P.r + 5 := by
    simp only [symLen_deltaWr, symLen_psiClause, basicColorVars_x, basicColorVars_f, huEq]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r),
      length_varTermTuple, length_varTermTuple, huW, hhG]
    dsimp only [X1, F1]
    omega
  have hpi1 : (piTimer (basicColorVars n P.r (t + 1)) (varTermTuple .h k (P.r + 1))
      (natToTermTuple (P.r + 1) ins.dstState)
      (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act)).symLen =
      2 * F1 + G + X1 + W + 4 * n + 9 * P.r + 10 := by
    simp only [symLen_piTimer, basicColorVars_d, basicColorVars_q, basicColorVars_z, huEq]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .d (t + 1) P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .q (t + 1) P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .z (t + 1) n),
      tupleSymLen_natToTermTuple, length_varTermTuple, length_varTermTuple, length_varTermTuple,
      hd1, hq1, hz1, hhG, huW]
    omega
  have hpi0 : (piTimer (basicColorVars n P.r t) ((P.symCode ins.readSym).map boolTerm)
      (natToTermTuple (P.r + 1) ins.srcState)
      (varTermTuple .u k (n + 1))).symLen ≤ 2 * F1 + X1 + W + 4 * n + 10 * P.r + 11 := by
    simp only [symLen_piTimer, basicColorVars_d, basicColorVars_q, basicColorVars_z]
    rw [symLen_baTupleEq (by simp [P.symCode_len]) (varTermTuple_succ_ne_nil .d t P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .q t P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .z t n),
      tupleSymLen_map_boolTerm, P.symCode_len, tupleSymLen_natToTermTuple,
      length_varTermTuple, length_varTermTuple, length_varTermTuple, huW]
    omega
  have hcop : (deltaCop n P.r k (basicColorVars n P.r t) (basicColorVars n P.r (t + 1))
      (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act)).symLen ≤
      2 * X1 + 5 * W + 2 * F1 + 3 * G + 15 * n + 11 * P.r + 32 := by
    rw [symLen_deltaCop]
    simp only [symLen_psiClause, basicColorVars_x, basicColorVars_f, huEq]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .w k n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x t n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f t P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r)]
    simp only [length_varTermTuple, huW]
    dsimp only [X1, F1, W, G] at hx0 hf0 ⊢
    omega
  have hphi : (phiInstr P n k ins (basicColorVars n P.r t)
      (basicColorVars n P.r (t + 1))).symLen ≤ 20 *
      (psiClause (basicColorVars n P.r (t + 1)) (varTermTuple .w k (n + 1))
        (varTermTuple .g k (P.r + 1))).symLen := by
    rw [symLen_phiInstr]
    rw [huW, hhG, hpsi] at *
    omega
  rw [hpsi] at *
  refine ⟨by omega, by omega, by omega, by omega, hphi⟩

/-- **Lemma 4(ii) (, `main.tex:829-831`)**: when `ins.act ∈ {.moveR, .moveL}`
(`β ∈ {R, L}`), each of `Γ^{ret}`, `π_{t+1}`, `Δ^{wr}`, `Δ^{cop}`, and `φ(k)` has length
`O((n + 1) · |ψ_{t+1}(ŵ_k → ĝ_k)|)` (and hence `O(n · |ψ_{t+1}(ŵ_k → ĝ_k)|)` for `n ≥ 1`). -/
theorem lemma_4_ii {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n k t : ℕ)
    (ins : SingleInstr A) (hact : ins.act = .moveR ∨ ins.act = .moveL) :
    let yt := basicColorVars n P.r t
    let yt1 := basicColorVars n P.r (t + 1)
    let uTerms := varTermTuple .u k (n + 1)
    let wTerms := varTermTuple .w k (n + 1)
    let gTerms := varTermTuple .g k (P.r + 1)
    let hTerms := varTermTuple .h k (P.r + 1)
    let uBeta := stepAddrTerms uTerms ins.act
    let jBits := natToTermTuple (P.r + 1) ins.dstState
    let psiLen := (psiClause yt1 wTerms gTerms).symLen
    (gammaRet P yt uBeta hTerms ins.act).symLen ≤ 250 * (n + 1) * psiLen ∧
      (piTimer yt1 hTerms jBits uBeta).symLen ≤ 250 * (n + 1) * psiLen ∧
      (deltaWr yt1 uBeta hTerms).symLen ≤ 250 * (n + 1) * psiLen ∧
      (deltaCop n P.r k yt yt1 uBeta).symLen ≤ 250 * (n + 1) * psiLen ∧
      (phiInstr P n k ins yt yt1).symLen ≤ 250 * (n + 1) * psiLen := by
  dsimp only
  let X1 := tupleSymLen (varTermTuple .x (t + 1) (n + 1))
  let F1 := tupleSymLen (varTermTuple .f (t + 1) (P.r + 1))
  let W := tupleSymLen (varTermTuple .w k (n + 1))
  let G := tupleSymLen (varTermTuple .g k (P.r + 1))
  let UB := tupleSymLen (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act)
  have huW : tupleSymLen (varTermTuple .u k (n + 1)) = W :=
    tupleSymLen_varTermTuple_eq .u .w k (n + 1)
  have hhG : tupleSymLen (varTermTuple .h k (P.r + 1)) = G :=
    tupleSymLen_varTermTuple_eq .h .g k (P.r + 1)
  have hUB : UB ≤ (32 * (n + 1) + 19) * W := by
    obtain ⟨hInc, hDec⟩ := tupleSymLen_baIncDec_le_length_mul (varTermTuple .u k (n + 1))
    rw [length_varTermTuple, huW] at hInc hDec
    rcases hact with hm | hm
    · dsimp only [UB]; rw [hm, stepAddrTerms_moveR]
      exact hInc.trans (Nat.mul_le_mul_right W (by omega))
    · dsimp only [UB]; rw [hm, stepAddrTerms_moveL]
      exact hDec
  obtain ⟨hx0, hz0, hz1, hf0, hq0, hd0, hq1, hd1⟩ :=
    stepColor_tupleSymLen_bounds (n := n) (r := P.r) (t := t) (X1 := X1) (F1 := F1) rfl rfl
  have hGge : 4 * (P.r + 1) ≤ G := four_mul_le_tupleSymLen_varTermTuple .g k (P.r + 1)
  have hpsi : (psiClause (basicColorVars n P.r (t + 1)) (varTermTuple .w k (n + 1))
      (varTermTuple .g k (P.r + 1))).symLen = X1 + W + F1 + G + 4 * n + 4 * P.r + 5 := by
    simp only [symLen_psiClause, basicColorVars_x, basicColorVars_f]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r),
      length_varTermTuple, length_varTermTuple]
    dsimp only [X1, W, F1, G]
    omega
  have hgam : (gammaRet P (basicColorVars n P.r t)
      (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act) (varTermTuple .h k (P.r + 1))
      ins.act).symLen ≤ X1 + UB + F1 + G + 4 * n + 4 * P.r + 5 := by
    have hpsi0 : (psiClause (basicColorVars n P.r t)
        (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act)
        (varTermTuple .h k (P.r + 1))).symLen ≤ X1 + UB + F1 + G + 4 * n + 4 * P.r + 5 := by
      simp only [symLen_psiClause, basicColorVars_x, basicColorVars_f]
      rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x t n),
        symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f t P.r),
        length_varTermTuple, length_varTermTuple, hhG]
      dsimp only [UB, X1, F1] at hx0 hf0 ⊢
      omega
    rcases hact with hm | hm
    · rw [hm, gammaRet_moveR]; simpa [hm] using hpsi0
    · rw [hm, gammaRet_moveL]; simpa [hm] using hpsi0
  have hwr : (deltaWr (basicColorVars n P.r (t + 1))
      (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act)
      (varTermTuple .h k (P.r + 1))).symLen = X1 + UB + F1 + G + 4 * n + 4 * P.r + 5 := by
    simp only [symLen_deltaWr, symLen_psiClause, basicColorVars_x, basicColorVars_f]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r),
      length_varTermTuple, length_varTermTuple, hhG]
    dsimp only [X1, F1, UB]
    omega
  have hpi1 : (piTimer (basicColorVars n P.r (t + 1)) (varTermTuple .h k (P.r + 1))
      (natToTermTuple (P.r + 1) ins.dstState)
      (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act)).symLen =
      2 * F1 + G + X1 + UB + 4 * n + 9 * P.r + 10 := by
    simp only [symLen_piTimer, basicColorVars_d, basicColorVars_q, basicColorVars_z]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .d (t + 1) P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .q (t + 1) P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .z (t + 1) n),
      tupleSymLen_natToTermTuple, length_varTermTuple, length_varTermTuple, length_varTermTuple,
      hd1, hq1, hz1, hhG]
    dsimp only [UB]
    omega
  have hpi0 : (piTimer (basicColorVars n P.r t) ((P.symCode ins.readSym).map boolTerm)
      (natToTermTuple (P.r + 1) ins.srcState)
      (varTermTuple .u k (n + 1))).symLen ≤ 2 * F1 + X1 + W + 4 * n + 10 * P.r + 11 := by
    simp only [symLen_piTimer, basicColorVars_d, basicColorVars_q, basicColorVars_z]
    rw [symLen_baTupleEq (by simp [P.symCode_len]) (varTermTuple_succ_ne_nil .d t P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .q t P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .z t n),
      tupleSymLen_map_boolTerm, P.symCode_len, tupleSymLen_natToTermTuple,
      length_varTermTuple, length_varTermTuple, length_varTermTuple, huW]
    omega
  have hcop : (deltaCop n P.r k (basicColorVars n P.r t) (basicColorVars n P.r (t + 1))
      (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act)).symLen ≤
      2 * X1 + 4 * W + UB + 2 * F1 + 3 * G + 15 * n + 11 * P.r + 32 := by
    rw [symLen_deltaCop]
    simp only [symLen_psiClause, basicColorVars_x, basicColorVars_f]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .w k n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x t n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f t P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r)]
    simp only [length_varTermTuple]
    dsimp only [X1, F1, W, G, UB] at hx0 hf0 ⊢
    omega
  have hphi : (phiInstr P n k ins (basicColorVars n P.r t)
      (basicColorVars n P.r (t + 1))).symLen ≤
      4 * UB + 6 * X1 + 6 * W + 8 * F1 + 7 * G + 35 * n + 43 * P.r + 85 := by
    rw [symLen_phiInstr]
    rw [huW, hhG]
    omega
  rw [hpsi]
  have hArith :
      4 * UB + 6 * X1 + 6 * W + 8 * F1 + 7 * G + 35 * n + 43 * P.r + 85 ≤
        250 * (n + 1) * (X1 + W + F1 + G + 4 * n + 4 * P.r + 5) := by
    clear_value X1 F1 W G UB
    clear hpsi hgam hwr hpi1 hpi0 hcop hphi
    nlinarith
  exact ⟨hgam.trans (by omega), (le_of_eq hpi1).trans (by omega),
    (le_of_eq hwr).trans (by omega), hcop.trans (by omega), hphi.trans hArith⟩

/-! ## Lemma 5 (, `main.tex:861-877`) -/

/-- **Lemma 5(i) (, `main.tex:861-868`)**: if `x̂_t ≠ μ̂` under `env`, then the clause
`ψ_t(μ̂ → ε̂)` evaluates to `True` independently of `f̂_t`. -/
theorem lemma_5_i {yt : ColorVars} {mu eps : List BATerm} {env : BAVar → Bool}
    (hlen : yt.x.length = mu.length)
    (hne : yt.x.map (BATerm.eval env) ≠ mu.map (BATerm.eval env)) :
    (psiClause yt mu eps).Eval env := by
  rw [eval_psiClause_iff, eval_baTupleEq hlen]
  exact fun h ↦ absurd h hne

theorem syms_length_le_instrs_length {A : Type*} [DecidableEq A] (P : SingleTapeTM A) :
    P.syms.length ≤ P.instrs.length := by
  classical
  let f : A → SingleInstr A := fun a ↦
    Classical.choose (P.no_hanging 0 (Or.inl rfl) (by decide) (by decide) a)
  have hf_mem (a : A) : f a ∈ P.instrs :=
    (Classical.choose_spec (P.no_hanging 0 (Or.inl rfl) (by decide) (by decide) a)).1
  have hf_sym (a : A) : (f a).readSym = a :=
    (Classical.choose_spec (P.no_hanging 0 (Or.inl rfl) (by decide) (by decide) a)).2.2
  have hinj : Function.Injective f := fun a₁ a₂ h ↦ by
    rw [← hf_sym a₁, ← hf_sym a₂, h]
  have hsub : (P.syms.map f).Subperm P.instrs :=
    (P.nodup_syms.map hinj).subperm fun x hx ↦ by
      rw [List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact hf_mem a
  simpa using hsub.length_le

theorem fullInstrs_length_le_progSymLen {A : Type*} [DecidableEq A] (P : SingleTapeTM A) :
    P.fullInstrs.length ≤ progSymLen P.instrs := by
  have hsym := syms_length_le_instrs_length P
  have hseven := seven_mul_length_le_progSymLen P.instrs
  rw [P.length_fullInstrs]
  omega

private theorem tupleSymLen_baBigInter_mono :
    ∀ {xs ys : List BATerm} (hlen : xs.length = ys.length),
      (∀ i (hi : i < xs.length), xs[i].symLen ≤ (ys[i]'(hlen ▸ hi)).symLen) →
      (baBigInter xs).symLen ≤ (baBigInter ys).symLen
  | [], [], _, _ => le_rfl
  | [_], [_], _, h => h 0 (by simp)
  | x₁ :: x₂ :: xs, y₁ :: y₂ :: ys, hlen, h => by
    have h0 : x₁.symLen ≤ y₁.symLen := h 0 (by simp)
    have hlen' : (x₂ :: xs).length = (y₂ :: ys).length := by
      simp only [List.length_cons] at hlen ⊢; omega
    have ih := tupleSymLen_baBigInter_mono hlen'
      (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))
    rw [baBigInter_cons_cons, baBigInter_cons_cons, BATerm.symLen_inter, BATerm.symLen_inter]
    omega

private theorem symLen_baBigInter_map_compl_le :
    ∀ {xs ys : List BATerm} (hlen : xs.length = ys.length),
      (∀ i (hi : i < xs.length), xs[i].symLen ≤ (ys[i]'(hlen ▸ hi)).symLen) →
      (baBigInter (xs.map .compl)).symLen ≤ 4 * (baBigInter ys).symLen
  | [], [], _, _ => by simp
  | [a], [b], _, h => by
    have ha0 : a.symLen ≤ b.symLen := h 0 (by simp)
    have hb1 := one_le_term_symLen b
    simp only [List.map_cons, List.map_nil, baBigInter_singleton, BATerm.symLen_compl]
    omega
  | a :: a' :: as, b :: b' :: bs, hlen, h => by
    have ha0 : a.symLen ≤ b.symLen := h 0 (by simp)
    have hb1 := one_le_term_symLen b
    have hlen' : (a' :: as).length = (b' :: bs).length := by
      simp only [List.length_cons] at hlen ⊢; omega
    have ih := symLen_baBigInter_map_compl_le hlen' fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)
    rw [List.map_cons, List.map_cons, baBigInter_cons_cons, ← List.map_cons, baBigInter_cons_cons,
      BATerm.symLen_inter, BATerm.symLen_compl, BATerm.symLen_inter]
    omega

private theorem tupleSymLen_stepAddr_le_four_mul_move :
    ∀ {xs ys : List BATerm} {A B : Type*} (act₁ : SingleAct A) (act₂ : SingleAct B)
      (hlen : xs.length = ys.length),
      (∀ i (hi : i < xs.length), xs[i].symLen ≤ (ys[i]'(hlen ▸ hi)).symLen) →
      (act₂ = .moveR ∨ act₂ = .moveL) →
      tupleSymLen (stepAddrTerms xs act₁) ≤ 4 * tupleSymLen (stepAddrTerms ys act₂) := by
  intro xs ys A B act₁ act₂ hlen hpt hmove
  have hIncDec : tupleSymLen (baIncTuple xs) ≤ tupleSymLen (baDecTuple ys) ∧
      tupleSymLen (baDecTuple xs) ≤ 4 * tupleSymLen (baIncTuple ys) ∧
      tupleSymLen (baIncTuple xs) ≤ tupleSymLen (baIncTuple ys) ∧
      tupleSymLen (baDecTuple xs) ≤ tupleSymLen (baDecTuple ys) ∧
      tupleSymLen xs ≤ tupleSymLen (baIncTuple ys) ∧
      tupleSymLen xs ≤ tupleSymLen (baDecTuple ys) := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have h0 : x.symLen ≤ y.symLen := hpt 0 (by simp)
        have htail : ∀ i (hi : i < xs.length), xs[i].symLen ≤ (ys[i]'(hlen ▸ hi)).symLen :=
          fun i hi ↦ hpt (i + 1) (Nat.succ_lt_succ hi)
        obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih hlen htail
        have hbi_xy : (baBigInter xs).symLen ≤ (baBigInter ys).symLen :=
          tupleSymLen_baBigInter_mono hlen htail
        have hbi_compl : (baBigInter ys).symLen ≤ (baBigInter (ys.map .compl)).symLen := by
          apply tupleSymLen_baBigInter_mono (by simp)
          intro i hi
          simp only [List.getElem_map, BATerm.symLen_compl]
          omega
        have hcompl_xy : (baBigInter (xs.map .compl)).symLen ≤ 4 * (baBigInter ys).symLen :=
          symLen_baBigInter_map_compl_le hlen htail
        have hcompl_mono : (baBigInter (xs.map .compl)).symLen ≤
            (baBigInter (ys.map .compl)).symLen := by
          apply tupleSymLen_baBigInter_mono (by simp [hlen])
          intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map, BATerm.symLen_compl]
          exact Nat.add_le_add_right (htail i hi) 3
        simp only [baIncTuple_cons, baDecTuple_cons, tupleSymLen_cons, symLen_baXor]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hIncDec
  rcases hmove with hm | hm <;> cases act₁ <;>
    simp only [hm, stepAddrTerms_write, stepAddrTerms_moveR, stepAddrTerms_moveL] <;> omega

/-- **Lemma 5(ii) (, `main.tex:869-871`)**:
(a) unconditionally for every `P`, `|\Phi^{(0)}(P)| ≤ 2 · |P| · max_{1 ≤ k ≤ N} |\varphi(k)|`; and
(b) whenever the last instruction `M(N)` of `P.fullInstrs` is a move instruction (`R` or `L`),
`|\Phi^{(0)}(P)(\widehat{y}_t, \widehat{y}_{t+1})| ≤ 30 · |P| · |\varphi(N)|`. -/
theorem lemma_5_ii {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n t : ℕ) :
    let yt := basicColorVars n P.r t
    let yt1 := basicColorVars n P.r (t + 1)
    let instrLens := P.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ ↦
      (phiInstr P n (idx + 1) ins yt yt1).symLen
    (phiZero P n yt yt1).symLen ≤ 2 * progSymLen P.instrs * instrLens.foldr max 1 ∧
      ∀ lastIns : SingleInstr A, P.fullInstrs.getLast? = some lastIns →
        (lastIns.act = .moveR ∨ lastIns.act = .moveL) →
        (phiZero P n yt yt1).symLen ≤
          30 * progSymLen P.instrs * (phiInstr P n P.fullInstrs.length lastIns yt yt1).symLen := by
  dsimp only
  have hNle := fullInstrs_length_le_progSymLen P
  have hPpos : 1 ≤ progSymLen P.instrs := by
    have hpos : 0 < P.instrs.length := List.length_pos_of_ne_nil P.instrs_nonempty
    have hfull := P.length_instrs_le_fullInstrs
    omega
  have h2N : 2 * P.fullInstrs.length + 1 ≤ progSymLen P.instrs := by
    have hsym := syms_length_le_instrs_length P
    have hpos : 0 < P.instrs.length := List.length_pos_of_ne_nil P.instrs_nonempty
    have hseven := seven_mul_length_le_progSymLen P.instrs
    rw [P.length_fullInstrs]
    omega
  let yt := basicColorVars n P.r t
  let yt1 := basicColorVars n P.r (t + 1)
  let fs := P.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ ↦ phiInstr P n (idx + 1) ins yt yt1
  let M := (fs.map BAFormula.symLen).foldr max 1
  have hsumLe : (fs.map BAFormula.symLen).sum ≤ fs.length * M := by
    have hmem : ∀ x ∈ fs.map BAFormula.symLen, x ≤ M := by
      intro x hx
      dsimp only [M]
      generalize fs.map BAFormula.symLen = l at hx
      induction l with
      | nil => simp at hx
      | cons y ys ih =>
        simp only [List.mem_cons] at hx
        simp only [List.foldr_cons]
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact (ih hx).trans (le_max_right _ _)
    have hns := List.sum_le_length_nsmul _ M hmem
    simp only [smul_eq_mul, List.length_map] at hns
    exact hns
  have hMge3 : 3 ≤ M := by
    have hfsNe : fs ≠ [] := by
      simp [fs, P.fullInstrs_ne_nil]
    cases hfs : fs with
    | nil => exact absurd hfs hfsNe
    | cons φ rest =>
      have h3 := one_le_formula_symLen φ
      dsimp only [M]
      rw [hfs, List.map_cons, List.foldr_cons]
      exact h3.trans (le_max_left _ _)
  have hfsLen : fs.length = P.fullInstrs.length := by simp [fs]
  have hbase : (phiZero P n yt yt1).symLen ≤ 2 * progSymLen P.instrs * M := by
    rw [symLen_phiZero]
    have hconj := symLen_baBigConj_le fs
    change (baBigConj fs).symLen ≤ _
    rw [hfsLen] at hconj hsumLe
    clear_value yt yt1 fs M
    nlinarith
  have hbase' : (phiZero P n yt yt1).symLen ≤
      2 * progSymLen P.instrs *
        (P.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ ↦
          (phiInstr P n (idx + 1) ins yt yt1).symLen).foldr max 1 := by
    dsimp only [fs, M] at hbase
    rwa [List.map_map] at hbase
  refine ⟨hbase', fun lastIns hlast hmove ↦ ?_⟩
  suffices hEach : M ≤ 15 * (phiInstr P n P.fullInstrs.length lastIns yt yt1).symLen by
    nlinarith
  have hAllLe : ∀ x ∈ fs.map BAFormula.symLen,
      x ≤ 15 * (phiInstr P n P.fullInstrs.length lastIns yt yt1).symLen := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨φ, hφ, rfl⟩ := hx
    rw [List.mem_map] at hφ
    obtain ⟨⟨ins, idx⟩, hmem, rfl⟩ := hφ
    have hidxLt : idx < P.fullInstrs.length := by
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨m, hm, hget⟩ := hmem
      simp only [List.getElem_zipIdx, Prod.mk.injEq] at hget
      simp only [List.length_zipIdx] at hm
      omega
    have hkLe : idx + 1 ≤ P.fullInstrs.length := hidxLt
    let N := P.fullInstrs.length
    have hptU : ∀ i (hi : i < (varTermTuple .u (idx + 1) (n + 1)).length),
        (varTermTuple .u (idx + 1) (n + 1))[i].symLen ≤
          ((varTermTuple .u N (n + 1))[i]'(by simpa using hi)).symLen := by
      intro i hi
      have hd := decDigitsLen_mono hkLe
      have hget (id1 : ℕ) (h : i < (varTermTuple .u id1 (n + 1)).length) :
          (varTermTuple .u id1 (n + 1))[i] = BATerm.var ⟨.u, id1, i⟩ := by
        simp only [← map_var_varTuple, List.getElem_map, getElem_varTuple]
      rw [hget (idx + 1) hi, hget N (by simpa using hi)]
      simp only [BATerm.symLen_var, BAVar.symLen_mk, N]
      omega
    let UB_k := tupleSymLen (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)
    let UB_N := tupleSymLen (stepAddrTerms (varTermTuple .u N (n + 1)) lastIns.act)
    have hUBle : UB_k ≤ 4 * UB_N := tupleSymLen_stepAddr_le_four_mul_move ins.act lastIns.act
      (by simp) hptU hmove
    let X1 := tupleSymLen (varTermTuple .x (t + 1) (n + 1))
    let F1 := tupleSymLen (varTermTuple .f (t + 1) (P.r + 1))
    let W_k := tupleSymLen (varTermTuple .w (idx + 1) (n + 1))
    let W_N := tupleSymLen (varTermTuple .w N (n + 1))
    let G_k := tupleSymLen (varTermTuple .g (idx + 1) (P.r + 1))
    let G_N := tupleSymLen (varTermTuple .g N (P.r + 1))
    have hWk : W_k ≤ W_N := tupleSymLen_varTermTuple_mono hkLe .w .w (n + 1)
    have hGk : G_k ≤ G_N := tupleSymLen_varTermTuple_mono hkLe .g .g (P.r + 1)
    have hGge : 4 * (P.r + 1) ≤ G_N := four_mul_le_tupleSymLen_varTermTuple .g N (P.r + 1)
    have hWge : 4 * (n + 1) ≤ W_N := four_mul_le_tupleSymLen_varTermTuple .w N (n + 1)
    have hX1ge : 4 * (n + 1) ≤ X1 := four_mul_le_tupleSymLen_varTermTuple .x (t + 1) (n + 1)
    have hF1ge : 4 * (P.r + 1) ≤ F1 := four_mul_le_tupleSymLen_varTermTuple .f (t + 1) (P.r + 1)
    have hLowerN : 4 * UB_N + 2 * X1 + 2 * W_N + 2 * F1 + 2 * G_N + 8 * n + 8 * P.r + 20 ≤
        (phiInstr P n N lastIns yt yt1).symLen := by
      rw [symLen_phiInstr]
      have hcopN : UB_N + X1 + 2 * W_N + F1 + G_N + 4 * n + 4 * P.r + 10 ≤
          (deltaCop n P.r N yt yt1
            (stepAddrTerms (varTermTuple .u N (n + 1)) lastIns.act)).symLen := by
        rw [symLen_deltaCop]
        simp only [symLen_psiClause, yt1, basicColorVars_x, basicColorVars_f]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .w N n),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r)]
        simp only [length_varTermTuple]
        dsimp only [UB_N, X1, W_N, F1, G_N] at hX1ge hF1ge ⊢; omega
      have hgamN : UB_N ≤ (gammaRet P yt (stepAddrTerms (varTermTuple .u N (n + 1)) lastIns.act)
          (varTermTuple .h N (P.r + 1)) lastIns.act).symLen := by
        have hpsi0N : UB_N ≤ (psiClause yt (stepAddrTerms (varTermTuple .u N (n + 1)) lastIns.act)
            (varTermTuple .h N (P.r + 1))).symLen := by
          simp only [symLen_psiClause, yt, basicColorVars_x]
          rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x t n)]
          dsimp only [UB_N]; omega
        rcases hmove with hm | hm
        · rw [hm, gammaRet_moveR]; simpa [hm] using hpsi0N
        · rw [hm, gammaRet_moveL]; simpa [hm] using hpsi0N
      have hwrN : X1 + UB_N + F1 + G_N ≤
          (deltaWr yt1 (stepAddrTerms (varTermTuple .u N (n + 1)) lastIns.act)
            (varTermTuple .h N (P.r + 1))).symLen := by
        simp only [symLen_deltaWr, symLen_psiClause, yt1, basicColorVars_x, basicColorVars_f]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r),
          tupleSymLen_varTermTuple_eq .h .g N (P.r + 1), length_varTermTuple, length_varTermTuple]
        dsimp only [X1, UB_N, F1, G_N]; omega
      have hpi1N : UB_N ≤ (piTimer yt1 (varTermTuple .h N (P.r + 1))
          (natToTermTuple (P.r + 1) lastIns.dstState)
          (stepAddrTerms (varTermTuple .u N (n + 1)) lastIns.act)).symLen := by
        simp only [symLen_piTimer, yt1, basicColorVars_z]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .z (t + 1) n)]
        dsimp only [UB_N]; omega
      rw [tupleSymLen_varTermTuple_eq .u .w N (n + 1),
        tupleSymLen_varTermTuple_eq .h .g N (P.r + 1)]
      dsimp only [W_N, G_N]; omega
    have hUpperK : (phiInstr P n (idx + 1) ins yt yt1).symLen ≤
        4 * UB_k + 6 * X1 + 6 * W_k + 8 * F1 + 7 * G_k + 35 * n + 43 * P.r + 85 := by
      obtain ⟨hx0, hz0, hz1, hf0, hq0, hd0, hq1, hd1⟩ :=
        stepColor_tupleSymLen_bounds (n := n) (r := P.r) (t := t) (X1 := X1) (F1 := F1) rfl rfl
      have huW : tupleSymLen (varTermTuple .u (idx + 1) (n + 1)) = W_k :=
        tupleSymLen_varTermTuple_eq .u .w (idx + 1) (n + 1)
      have hhG : tupleSymLen (varTermTuple .h (idx + 1) (P.r + 1)) = G_k :=
        tupleSymLen_varTermTuple_eq .h .g (idx + 1) (P.r + 1)
      have hgamK : (gammaRet P yt (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)
          (varTermTuple .h (idx + 1) (P.r + 1)) ins.act).symLen ≤
          X1 + UB_k + F1 + G_k + 4 * n + 5 * P.r + 5 := by
        have hpsi0K : (psiClause yt (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)
            (varTermTuple .h (idx + 1) (P.r + 1))).symLen ≤
            X1 + UB_k + F1 + G_k + 4 * n + 5 * P.r + 5 := by
          simp only [symLen_psiClause, yt, basicColorVars_x, basicColorVars_f]
          rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x t n),
            symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f t P.r),
            length_varTermTuple, length_varTermTuple, hhG]
          dsimp only [X1, F1, UB_k] at hx0 hf0 ⊢; omega
        cases hactK : ins.act with
        | write b =>
          rw [gammaRet_write,
            symLen_baTupleEq (by simp [P.symCode_len]) (varTermTuple_succ_ne_nil .h (idx + 1) P.r),
            tupleSymLen_map_boolTerm, P.symCode_len, length_varTermTuple, hhG]; omega
        | moveR => rw [gammaRet_moveR]; simpa [hactK] using hpsi0K
        | moveL => rw [gammaRet_moveL]; simpa [hactK] using hpsi0K
      have hwrK : (deltaWr yt1 (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)
          (varTermTuple .h (idx + 1) (P.r + 1))).symLen =
          X1 + UB_k + F1 + G_k + 4 * n + 4 * P.r + 5 := by
        simp only [symLen_deltaWr, symLen_psiClause, yt1, basicColorVars_x, basicColorVars_f]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r),
          length_varTermTuple, length_varTermTuple, hhG]
        dsimp only [X1, UB_k, F1, G_k]; omega
      have hpi1K : (piTimer yt1 (varTermTuple .h (idx + 1) (P.r + 1))
          (natToTermTuple (P.r + 1) ins.dstState)
          (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)).symLen =
          2 * F1 + G_k + X1 + UB_k + 4 * n + 9 * P.r + 10 := by
        simp only [symLen_piTimer, yt1, basicColorVars_d, basicColorVars_q, basicColorVars_z]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .d (t + 1) P.r),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .q (t + 1) P.r),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .z (t + 1) n),
          tupleSymLen_natToTermTuple, length_varTermTuple, length_varTermTuple, length_varTermTuple,
          hd1, hq1, hz1, hhG]
        dsimp only [UB_k]; omega
      have hpi0K : (piTimer yt ((P.symCode ins.readSym).map boolTerm)
          (natToTermTuple (P.r + 1) ins.srcState)
          (varTermTuple .u (idx + 1) (n + 1))).symLen ≤
          2 * F1 + X1 + W_k + 4 * n + 10 * P.r + 11 := by
        simp only [symLen_piTimer, yt, basicColorVars_d, basicColorVars_q, basicColorVars_z]
        rw [symLen_baTupleEq (by simp [P.symCode_len]) (varTermTuple_succ_ne_nil .d t P.r),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .q t P.r),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .z t n),
          tupleSymLen_map_boolTerm, P.symCode_len, tupleSymLen_natToTermTuple,
          length_varTermTuple, length_varTermTuple, length_varTermTuple, huW]; omega
      have hcopK : (deltaCop n P.r (idx + 1) yt yt1
          (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)).symLen ≤
          2 * X1 + 4 * W_k + UB_k + 2 * F1 + 3 * G_k + 15 * n + 11 * P.r + 32 := by
        rw [symLen_deltaCop]
        simp only [symLen_psiClause, yt, yt1, basicColorVars_x, basicColorVars_f]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .w (idx + 1) n),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x t n),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f t P.r),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x (t + 1) n),
          symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f (t + 1) P.r)]
        simp only [length_varTermTuple]
        dsimp only [X1, F1, W_k, G_k, UB_k] at hx0 hf0 ⊢; omega
      rw [symLen_phiInstr]
      rw [huW, hhG]
      dsimp only [X1, F1] at hx0 hf0 ⊢; omega
    dsimp only [N] at hLowerN ⊢; omega
  have h1le : 1 ≤ 15 * (phiInstr P n P.fullInstrs.length lastIns yt yt1).symLen := by
    have := one_le_formula_symLen (phiInstr P n P.fullInstrs.length lastIns yt yt1)
    omega
  dsimp only [M]
  generalize fs.map BAFormula.symLen = l at hAllLe
  induction l with
  | nil => exact h1le
  | cons y ys ih =>
    simp only [List.foldr_cons]
    exact max_le (hAllLe y (List.mem_cons_self ..))
      (ih fun z hz ↦ hAllLe z (List.mem_cons_of_mem _ hz))

private def fbAlphabet : TapeAlphabet (Fin 4) where
  blank := 0
  start := 1
  zeroSym := 2
  oneSym := 3
  blank_ne_start := by decide
  blank_ne_zero := by decide
  blank_ne_one := by decide
  start_ne_zero := by decide
  start_ne_one := by decide
  zero_ne_one := by decide

private def orderCeMachine : SingleTapeTM (Fin 4) where
  alph := fbAlphabet
  syms := [0, 1, 2, 3]
  mem_syms a := by fin_cases a <;> simp
  nodup_syms := by decide
  instrs :=
    [⟨0, 1, 1, .moveR⟩, ⟨0, 0, 1, .write 0⟩, ⟨0, 2, 1, .write 2⟩, ⟨0, 3, 1, .write 3⟩]
  instrs_nonempty := by simp
  deterministic := by
    refine ⟨?_, ?_⟩
    · intro ins hins
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl <;> decide
    · intro i₁ h₁ i₂ h₂ hs hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hs hr; decide)
  start_safe := by
    intro ins hins
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl <;> simp [fbAlphabet]
  no_hanging q hq h1 h2 a := by
    rcases hq with rfl | ⟨ins, hins, rfl⟩
    · fin_cases a <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl <;> exact absurd rfl h1
  r := 3
  capacity := by decide
  symCode a := natToBits 4 a.val
  symCode_len a := by simp
  symCode_injective a₁ a₂ h := Fin.ext <| by
    have h1 := bitsToNat_natToBits_of_lt (len := 4) (m := a₁.val) (by omega)
    have h2 := bitsToNat_natToBits_of_lt (len := 4) (m := a₂.val) (by omega)
    rw [← h1, ← h2]
    exact congrArg bitsToNat h

private theorem ten_pow_ge_quad {m : ℕ} (hm : 6 ≤ m) : 1000 * (m + 10) ^ 2 ≤ 10 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ihm =>
    have hstep : 1000 * (m + 1 + 10) ^ 2 ≤ 1000 * (m + 10) ^ 2 * 10 := by nlinarith
    exact hstep.trans (by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right 10 ihm)

/-- **Boundary counterexample for Lemma 5(ii) (`main.tex:869-871`)**: when an earlier instruction
of `P` is a move instruction (`Θ(n²)` length) while the final instruction `M(N)` is a write
instruction (`O(n log n)` length), no constant `D₁` satisfies
`|\Phi^{(0)}(P)| ≤ D₁ · |P| · |\varphi(N)|` for all `n : ℕ`. -/
theorem lemma_5_ii_order_counterexample :
    ∃ (P : SingleTapeTM (Fin 4)) (lastIns : SingleInstr (Fin 4)),
      P.fullInstrs.getLast? = some lastIns ∧
      ∀ D₁ : ℕ, ∃ n : ℕ,
        D₁ * progSymLen P.instrs *
          (phiInstr P n P.fullInstrs.length lastIns
            (basicColorVars n P.r 0) (basicColorVars n P.r 1)).symLen <
          (phiZero P n (basicColorVars n P.r 0) (basicColorVars n P.r 1)).symLen := by
  let P := orderCeMachine
  let lastIns : SingleInstr (Fin 4) := ⟨0, 3, 1, .write 3⟩
  refine ⟨P, lastIns, rfl, fun D₁ ↦ ?_⟩
  let cP := progSymLen P.instrs
  let K := D₁ * cP * 2000 + 6
  let n := 10 ^ K
  refine ⟨n, ?_⟩
  have hnPos : 0 < n := by positivity
  have h4i := (lemma_4_i P n P.fullInstrs.length 0 lastIns 3 rfl).2.2.2.2
  rw [Nat.zero_add] at h4i
  have hN : P.fullInstrs.length = 12 := rfl
  have hr : P.r = 3 := rfl
  have hdecN : decDigitsLen n ≤ K + 1 := by
    have hdig : ∀ m : ℕ, (Nat.digits 10 (10 ^ m)).length = m + 1 := by
      intro m
      induction m with
      | zero => decide
      | succ m ihm =>
        rw [Nat.pow_succ, Nat.mul_comm, Nat.digits_of_two_le_of_pos (by decide) (by positivity),
          Nat.mul_div_right _ (by decide), List.length_cons, ihm]
    have hpos : 1 ≤ (Nat.digits 10 n).length := by dsimp only [n]; rw [hdig K]; omega
    rw [decDigitsLen_of_digits_pos hpos]; dsimp only [n]; rw [hdig K]
  have htupleBound (kd : BAVarKind) (id1 : ℕ) (hid : decDigitsLen id1 ≤ 2) :
      tupleSymLen (varTermTuple kd id1 (n + 1)) ≤ (n + 1) * (K + 5) := by
    rw [tupleSymLen_varTermTuple_eq_sum]
    have h : ∀ j ∈ List.range (n + 1), 2 + decDigitsLen id1 + decDigitsLen j ≤ K + 5 := by
      intro j hj
      have hjle : j ≤ n := by rw [List.mem_range] at hj; omega
      have hdj : decDigitsLen j ≤ K + 1 := (decDigitsLen_mono hjle).trans hdecN
      omega
    have hsum := List.sum_le_length_nsmul
      ((List.range (n + 1)).map fun j ↦ 2 + decDigitsLen id1 + decDigitsLen j) (K + 5) (by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨j, hj, rfl⟩ := hx; exact h j hj)
    simpa using hsum
  have htupleR (kd : BAVarKind) (id1 : ℕ) (hid : decDigitsLen id1 ≤ 2) :
      tupleSymLen (varTermTuple kd id1 4) ≤ 24 := by
    rw [tupleSymLen_varTermTuple_eq_sum]
    have h : ∀ j ∈ List.range 4, 2 + decDigitsLen id1 + decDigitsLen j ≤ 6 := by
      intro j hj
      rw [List.mem_range] at hj
      have hdj : decDigitsLen j ≤ 1 := (decDigitsLen_mono (by omega : j ≤ 3)).trans (by decide)
      omega
    have hsum := List.sum_le_length_nsmul
      ((List.range 4).map fun j ↦ 2 + decDigitsLen id1 + decDigitsLen j) 6 (by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨j, hj, rfl⟩ := hx; exact h j hj)
    simpa using hsum
  have hpsiLast :
      (psiClause (basicColorVars n P.r 1) (varTermTuple .w P.fullInstrs.length (n + 1))
        (varTermTuple .g P.fullInstrs.length (P.r + 1))).symLen ≤
        2 * (n + 1) * (K + 5) + 4 * n + 80 := by
    simp only [symLen_psiClause, basicColorVars_x, basicColorVars_f, hr, hN]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x 1 n),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .f 1 3)]
    have hx1 := htupleBound .x 1 (by decide)
    have hw12 := htupleBound .w 12 (by decide)
    have hf1 : tupleSymLen (varTermTuple .f 1 (3 + 1)) ≤ 24 := htupleR .f 1 (by decide)
    have hg12 : tupleSymLen (varTermTuple .g 12 (3 + 1)) ≤ 24 := htupleR .g 12 (by decide)
    have hmul2 : 2 * ((n + 1) * (K + 5)) = 2 * (n + 1) * (K + 5) := by ring
    simp only [length_varTermTuple]; omega
  have hIncLower : ∀ l : List BATerm, (l.length) * (l.length + 1) ≤
      tupleSymLen (baIncTuple l) := by
    intro l
    induction l with
    | nil => simp
    | cons t rest ih =>
      have ht := one_le_term_symLen t
      have hbi : rest.length ≤ (baBigInter rest).symLen := by
        clear ih ht t
        induction rest with
        | nil => simp
        | cons r rs ihr =>
          cases rs with
          | nil =>
            have := one_le_term_symLen r
            simp only [baBigInter_singleton, List.length_cons, List.length_nil]; omega
          | cons r₂ rs' =>
            have := one_le_term_symLen r
            simp only [baBigInter_cons_cons, BATerm.symLen_inter, List.length_cons] at ihr ⊢; omega
      simp only [baIncTuple_cons, tupleSymLen_cons, symLen_baXor, List.length_cons]
      nlinarith
  have hMoveLower :
      4 * (n + 1) * (n + 2) ≤
        (phiInstr P n 9 ⟨0, 1, 1, .moveR⟩
          (basicColorVars n P.r 0) (basicColorVars n P.r 1)).symLen := by
    have hinc := hIncLower (varTermTuple .u 9 (n + 1))
    rw [length_varTermTuple] at hinc
    have h4I : 4 * tupleSymLen (baIncTuple (varTermTuple .u 9 (n + 1))) ≤
        (phiInstr P n 9 ⟨0, 1, 1, .moveR⟩
          (basicColorVars n P.r 0) (basicColorVars n P.r 1)).symLen := by
      have hwr : tupleSymLen (baIncTuple (varTermTuple .u 9 (n + 1))) ≤
          (deltaWr (basicColorVars n P.r 1) (baIncTuple (varTermTuple .u 9 (n + 1)))
            (varTermTuple .h 9 (P.r + 1))).symLen := by
        simp only [symLen_deltaWr, symLen_psiClause, basicColorVars_x]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x 1 n), length_varTermTuple]
        omega
      have hgam : tupleSymLen (baIncTuple (varTermTuple .u 9 (n + 1))) ≤
          (gammaRet P (basicColorVars n P.r 0) (baIncTuple (varTermTuple .u 9 (n + 1)))
            (varTermTuple .h 9 (P.r + 1)) .moveR).symLen := by
        simp only [gammaRet_moveR, symLen_psiClause, basicColorVars_x]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x 0 n), length_varTermTuple]
        omega
      have hpi : tupleSymLen (baIncTuple (varTermTuple .u 9 (n + 1))) ≤
          (piTimer (basicColorVars n P.r 1) (varTermTuple .h 9 (P.r + 1))
            (natToTermTuple (P.r + 1) 1)
            (baIncTuple (varTermTuple .u 9 (n + 1)))).symLen := by
        simp only [symLen_piTimer, basicColorVars_z]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .z 1 n), length_varTermTuple]
        omega
      have hcop : tupleSymLen (baIncTuple (varTermTuple .u 9 (n + 1))) ≤
          (deltaCop n P.r 9 (basicColorVars n P.r 0) (basicColorVars n P.r 1)
            (baIncTuple (varTermTuple .u 9 (n + 1)))).symLen := by
        rw [symLen_deltaCop]
        rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .w 9 n), length_varTermTuple]
        omega
      rw [symLen_phiInstr]
      simp only [stepAddrTerms_moveR]
      omega
    calc
      4 * (n + 1) * (n + 2) = 4 * ((n + 1) * (n + 1 + 1)) := by ring
      _ ≤ 4 * tupleSymLen (baIncTuple (varTermTuple .u 9 (n + 1))) := Nat.mul_le_mul_left 4 hinc
      _ ≤ _ := h4I
  have hMemPhiZero :
      (phiInstr P n 9 ⟨0, 1, 1, .moveR⟩
        (basicColorVars n P.r 0) (basicColorVars n P.r 1)).symLen ≤
        (phiZero P n (basicColorVars n P.r 0) (basicColorVars n P.r 1)).symLen := by
    rw [symLen_phiZero]
    have hmem :
        phiInstr P n 9 ⟨0, 1, 1, .moveR⟩ (basicColorVars n P.r 0) (basicColorVars n P.r 1) ∈
          P.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ ↦
            phiInstr P n (idx + 1) ins (basicColorVars n P.r 0) (basicColorVars n P.r 1) := by
      rw [List.mem_map]
      exact ⟨(⟨0, 1, 1, .moveR⟩, 8), List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩, rfl⟩
    have hle : ∀ (fs : List BAFormula) (φ : BAFormula), φ ∈ fs →
        φ.symLen ≤ (baBigConj fs).symLen := by
      intro fs φ hφ
      induction fs with
      | nil => simp at hφ
      | cons f rest ih =>
        cases rest with
        | nil => simp only [List.mem_singleton] at hφ; subst hφ; rfl
        | cons g tail =>
          simp only [baBigConj_cons_cons, BAFormula.symLen_conj]
          rcases List.mem_cons.mp hφ with rfl | hφ
          · omega
          · have := ih hφ; omega
    exact hle _ _ hmem
  have hnLarge : 1000 * (K + 10) ^ 2 ≤ n := ten_pow_ge_quad (by dsimp only [K]; omega)
  have hKdef : D₁ * cP * 2000 + 6 = K := rfl
  have hUp1 :
      (phiInstr P n P.fullInstrs.length lastIns
        (basicColorVars n P.r 0) (basicColorVars n P.r 1)).symLen ≤
        60 * (n + 1) * (K + 10) := by
    have h := h4i.trans (Nat.mul_le_mul_left 20 hpsiLast)
    clear_value K n cP P lastIns
    nlinarith
  have hUp2 : D₁ * cP * (60 * (n + 1) * (K + 10)) < 4 * (n + 1) * (n + 2) := by
    have hprod1 : D₁ * cP * 60 ≤ K := by omega
    have h1 : D₁ * cP * (60 * (n + 1) * (K + 10)) =
        (D₁ * cP * 60) * ((K + 10) * (n + 1)) := by ring
    have h2 : (D₁ * cP * 60) * ((K + 10) * (n + 1)) ≤ K * ((K + 10) * (n + 1)) :=
      Nat.mul_le_mul_right _ hprod1
    have h3 : K * ((K + 10) * (n + 1)) < 4 * (n + 1) * (n + 2) := by
      clear_value K n cP P lastIns
      nlinarith
    omega
  exact (Nat.mul_le_mul_left (D₁ * cP) hUp1).trans_lt (hUp2.trans_le (hMoveLower.trans hMemPhiZero))

end Papers.arxiv_1907_04521
