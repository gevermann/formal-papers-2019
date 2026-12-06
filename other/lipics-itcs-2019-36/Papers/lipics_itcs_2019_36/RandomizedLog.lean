module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumegha Garg and Jon Schneider, "The Space
   Complexity of Mirror Games", lipics-itcs-2019-36, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2019.36. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_36.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.NormNum

/-!
# `O(log N)`-Space Randomized Oracle Strategy for Mirror Games (Theorem 15)

Formalizes the first half of Section 4 of the paper together with shared perfect-matching
decomposition and round-iteration helpers used by the `O(√N (log N)²)`-space strategy:
- **Theorem 15**: Using `Nat.clog 2 N` bits of memory (`O(log N)` space) and oracle access to a
  uniformly random perfect matching on `Fin N`, Alice wins the `(1, 1)`-mirror game against any
  deterministic adaptive strategy of Bob with probability at least `1 / N` (in fact at least
  `(N - 2)‼ / (N - 1)‼`).
-/

public section

namespace Papers.lipics_itcs_2019_36

open Finset
open scoped Nat

/-! ### Helper Equivalences for Perfect Matchings on Subsets of `Fin N` -/

/-- Equivalence between `{b : Fin N // b ≠ a}` and `univ.erase a`. -/
def neEquivEraseUniv {N : ℕ} (a : Fin N) :
    {b : Fin N // b ≠ a} ≃ (univ.erase a : Finset (Fin N)) where
  toFun b := ⟨b.1, mem_erase.mpr ⟨b.2, mem_univ _⟩⟩
  invFun b := ⟨b.1, (mem_erase.mp b.2).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `{x : Fin N // x ≠ a ∧ x ≠ b}` and `(univ.erase a).erase b`. -/
def neNeEquivEraseErase {N : ℕ} (a b : Fin N) :
    {x : Fin N // x ≠ a ∧ x ≠ b} ≃ ((univ.erase a).erase b : Finset (Fin N)) where
  toFun x := ⟨x.1, mem_erase.mpr ⟨x.2.2, mem_erase.mpr ⟨x.2.1, mem_univ _⟩⟩⟩
  invFun x :=
    let h1 := mem_erase.mp x.2
    let h2 := mem_erase.mp h1.2
    ⟨x.1, h2.1, h1.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `{x : U // x ≠ b}` and `U.erase b.1`. -/
def subtypeNeEquivErase {N : ℕ} {U : Finset (Fin N)} (b : U) :
    {x : U // x ≠ b} ≃ (U.erase b.1 : Finset (Fin N)) where
  toFun x := ⟨x.1.1, mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
  invFun x := ⟨⟨x.1, (mem_erase.mp x.2).2⟩, fun h => (mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `{x : U // x ≠ a ∧ x ≠ b}` and `(U.erase a.1).erase b.1`. -/
def subtypeNeNeEquivEraseErase {N : ℕ} {U : Finset (Fin N)} (a b : U) :
    {x : U // x ≠ a ∧ x ≠ b} ≃ ((U.erase a.1).erase b.1 : Finset (Fin N)) where
  toFun x := ⟨x.1.1, mem_erase.mpr ⟨fun h => x.2.2 (Subtype.ext h),
    mem_erase.mpr ⟨fun h => x.2.1 (Subtype.ext h), x.1.2⟩⟩⟩
  invFun x :=
    let h1 := mem_erase.mp x.2
    let h2 := mem_erase.mp h1.2
    ⟨⟨x.1, h2.2⟩, fun h => h2.1 (congrArg Subtype.val h),
      fun h => h1.1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Left inverse cancellation for `TauCeti.PerfectMatching.congr`. -/
theorem pm_congr_symm_congr {α β : Type*} (e : α ≃ β) (M : TauCeti.PerfectMatching α) :
    TauCeti.PerfectMatching.congr e.symm (TauCeti.PerfectMatching.congr e M) = M := by
  apply Subtype.ext
  ext x
  simp

/-- Right inverse cancellation for `TauCeti.PerfectMatching.congr`. -/
theorem pm_congr_congr_symm {α β : Type*} (e : α ≃ β) (M : TauCeti.PerfectMatching β) :
    TauCeti.PerfectMatching.congr e (TauCeti.PerfectMatching.congr e.symm M) = M := by
  apply Subtype.ext
  ext x
  simp

/-- Decomposing `PerfectMatching (Fin N)` by the partner of `x₀` into `(w : univ.erase x₀)` and
a perfect matching on `(univ.erase x₀).erase w.1`. -/
def pmDecompUniv {N : ℕ} (x₀ : Fin N) :
    TauCeti.PerfectMatching (Fin N) ≃
      (w : (univ.erase x₀ : Finset (Fin N))) ×
        TauCeti.PerfectMatching (((univ.erase x₀).erase w.1 : Finset (Fin N))) :=
  (TauCeti.PerfectMatching.partnerEquiv x₀).trans
    { toFun := fun ⟨b, M'⟩ =>
        ⟨neEquivEraseUniv x₀ b, TauCeti.PerfectMatching.congr (neNeEquivEraseErase x₀ b.1) M'⟩
      invFun := fun ⟨w, M'⟩ =>
        ⟨(neEquivEraseUniv x₀).symm w,
          TauCeti.PerfectMatching.congr (neNeEquivEraseErase x₀ w.1).symm M'⟩
      left_inv := fun ⟨_, M'⟩ => Sigma.ext rfl (heq_of_eq (pm_congr_symm_congr _ M'))
      right_inv := fun ⟨_, M'⟩ => Sigma.ext rfl (heq_of_eq (pm_congr_congr_symm _ M')) }

/-- The first component of `pmDecompUniv x₀ M` has value `M.val x₀`. -/
theorem pmDecompUniv_fst {N : ℕ} (x₀ : Fin N) (M : TauCeti.PerfectMatching (Fin N)) :
    (pmDecompUniv x₀ M).1.1 = M.val x₀ := by
  simp only [pmDecompUniv, Equiv.trans_apply, TauCeti.PerfectMatching.partnerEquiv_apply,
    Equiv.coe_fn_mk, neEquivEraseUniv]

/-- The second component of `pmDecompUniv x₀ M` agrees with `M` on every remaining element. -/
theorem pmDecompUniv_snd_val {N : ℕ} (x₀ : Fin N) (M : TauCeti.PerfectMatching (Fin N))
    (z : ((univ.erase x₀).erase (pmDecompUniv x₀ M).1.1 : Finset (Fin N))) :
    ((pmDecompUniv x₀ M).2.val z).1 = M.val z.1 := by
  have h1 : pmDecompUniv x₀ M =
      ⟨⟨M.val x₀, mem_erase.mpr ⟨M.apply_ne x₀, mem_univ _⟩⟩,
        TauCeti.PerfectMatching.congr (neNeEquivEraseErase x₀ (M.val x₀)) (M.restrict rfl)⟩ := by
    simp only [pmDecompUniv, Equiv.trans_apply, TauCeti.PerfectMatching.partnerEquiv_apply,
      Equiv.coe_fn_mk, neEquivEraseUniv]
  have hgen : ∀ (p : (w : (univ.erase x₀ : Finset (Fin N))) ×
        TauCeti.PerfectMatching (((univ.erase x₀).erase w.1 : Finset (Fin N))))
      (hp : p = ⟨⟨M.val x₀, mem_erase.mpr ⟨M.apply_ne x₀, mem_univ _⟩⟩,
        TauCeti.PerfectMatching.congr (neNeEquivEraseErase x₀ (M.val x₀)) (M.restrict rfl)⟩)
      (z : ((univ.erase x₀).erase p.1.1 : Finset (Fin N))),
      (p.2.val z).1 = M.val z.1 := by
    rintro _ rfl z
    simp only [TauCeti.PerfectMatching.congr_val_apply, neNeEquivEraseErase,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, TauCeti.PerfectMatching.restrict_apply_coe]
  exact hgen (pmDecompUniv x₀ M) h1 z

/-- Decomposing `PerfectMatching V` by the partner of `b : V` into `(a : V.erase b.1)` and
a perfect matching on `(V.erase b.1).erase a.1`. -/
def pmDecompSubset {N : ℕ} {V : Finset (Fin N)} (b : V) :
    TauCeti.PerfectMatching V ≃
      (a : (V.erase b.1 : Finset (Fin N))) ×
        TauCeti.PerfectMatching (((V.erase b.1).erase a.1 : Finset (Fin N))) :=
  (TauCeti.PerfectMatching.partnerEquiv b).trans
    { toFun := fun ⟨a, M'⟩ =>
        ⟨subtypeNeEquivErase b a,
          TauCeti.PerfectMatching.congr (subtypeNeNeEquivEraseErase b a) M'⟩
      invFun := fun ⟨a, M'⟩ =>
        ⟨(subtypeNeEquivErase b).symm a,
          TauCeti.PerfectMatching.congr
            (subtypeNeNeEquivEraseErase b ((subtypeNeEquivErase b).symm a)).symm M'⟩
      left_inv := fun ⟨_, M'⟩ => Sigma.ext rfl (heq_of_eq (pm_congr_symm_congr _ M'))
      right_inv := fun ⟨_, M'⟩ => Sigma.ext rfl (heq_of_eq (pm_congr_congr_symm _ M')) }

/-- The first component of `pmDecompSubset b M` has value `(M.val b).1`. -/
theorem pmDecompSubset_fst {N : ℕ} {V : Finset (Fin N)} (b : V)
    (M : TauCeti.PerfectMatching V) :
    (pmDecompSubset b M).1.1 = (M.val b).1 := by
  simp only [pmDecompSubset, Equiv.trans_apply, TauCeti.PerfectMatching.partnerEquiv_apply,
    Equiv.coe_fn_mk, subtypeNeEquivErase]

/-- The second component of `pmDecompSubset b M` agrees with `M` on every remaining element. -/
theorem pmDecompSubset_snd_val {N : ℕ} {V : Finset (Fin N)} (b : V)
    (M : TauCeti.PerfectMatching V)
    (z : ((V.erase b.1).erase (pmDecompSubset b M).1.1 : Finset (Fin N))) :
    ((pmDecompSubset b M).2.val z).1 = (M.val ⟨z.1, (mem_erase.mp (mem_erase.mp z.2).2).2⟩).1 := by
  have h1 : pmDecompSubset b M =
      ⟨⟨(M.val b).1, mem_erase.mpr ⟨fun h => M.apply_ne b (Subtype.ext h), (M.val b).2⟩⟩,
        TauCeti.PerfectMatching.congr
          (subtypeNeNeEquivEraseErase b (M.val b)) (M.restrict rfl)⟩ := by
    simp only [pmDecompSubset, Equiv.trans_apply, TauCeti.PerfectMatching.partnerEquiv_apply,
      Equiv.coe_fn_mk, subtypeNeEquivErase]
  have hgen : ∀ (p : (a : (V.erase b.1 : Finset (Fin N))) ×
        TauCeti.PerfectMatching (((V.erase b.1).erase a.1 : Finset (Fin N))))
      (hp : p = ⟨⟨(M.val b).1, mem_erase.mpr ⟨fun h => M.apply_ne b (Subtype.ext h), (M.val b).2⟩⟩,
        TauCeti.PerfectMatching.congr
          (subtypeNeNeEquivEraseErase b (M.val b)) (M.restrict rfl)⟩)
      (z : ((V.erase b.1).erase p.1.1 : Finset (Fin N))),
      (p.2.val z).1 = (M.val ⟨z.1, (mem_erase.mp (mem_erase.mp z.2).2).2⟩).1 := by
    rintro _ rfl z
    simp only [TauCeti.PerfectMatching.congr_val_apply, subtypeNeNeEquivEraseErase,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, TauCeti.PerfectMatching.restrict_apply_coe]
  exact hgen (pmDecompSubset b M) h1 z

/-- Equivalence `((U.erase w).erase b).erase a ≃ ((U.erase b).erase a).erase w`. -/
@[expose]
def eraseRotateEquiv {N : ℕ} (U : Finset (Fin N)) (w b a : Fin N) :
    ((((U.erase w).erase b).erase a : Finset (Fin N))) ≃
      ((((U.erase b).erase a).erase w : Finset (Fin N))) where
  toFun x := ⟨x.1, by
    have h1 := mem_erase.mp x.2
    have h2 := mem_erase.mp h1.2
    have h3 := mem_erase.mp h2.2
    exact mem_erase.mpr ⟨h3.1, mem_erase.mpr ⟨h1.1, mem_erase.mpr ⟨h2.1, h3.2⟩⟩⟩⟩
  invFun x := ⟨x.1, by
    have h1 := mem_erase.mp x.2
    have h2 := mem_erase.mp h1.2
    have h3 := mem_erase.mp h2.2
    exact mem_erase.mpr ⟨h2.1, mem_erase.mpr ⟨h3.1, mem_erase.mpr ⟨h1.1, h3.2⟩⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem eraseRotateEquiv_apply_val {N : ℕ} (U : Finset (Fin N)) (w b a : Fin N)
    (x : (((U.erase w).erase b).erase a : Finset (Fin N))) :
    (eraseRotateEquiv U w b a x).1 = x.1 := rfl

@[simp]
theorem eraseRotateEquiv_symm_apply_val {N : ℕ} (U : Finset (Fin N)) (w b a : Fin N)
    (x : (((U.erase b).erase a).erase w : Finset (Fin N))) :
    ((eraseRotateEquiv U w b a).symm x).1 = x.1 := rfl

/-- Elementary double-factorial inequality: `(2 * k + 1)‼ ≤ (2 * k + 2) * (2 * k)‼`. -/
private theorem doubleFactorial_odd_le_mul_even :
    ∀ k : ℕ, (2 * k + 1)‼ ≤ (2 * k + 2) * (2 * k)‼
  | 0 => by decide
  | k + 1 => by
    have ih := doubleFactorial_odd_le_mul_even k
    have h1 : (2 * (k + 1) + 1)‼ = (2 * k + 3) * (2 * k + 1)‼ := by
      change (2 * k + 3)‼ = _
      exact Nat.doubleFactorial_add_two (2 * k + 1)
    have h2 : (2 * (k + 1))‼ = (2 * k + 2) * (2 * k)‼ := by
      change (2 * k + 2)‼ = _
      exact Nat.doubleFactorial_add_two (2 * k)
    rw [h1, h2]
    calc (2 * k + 3) * (2 * k + 1)‼
        ≤ (2 * k + 3) * ((2 * k + 2) * (2 * k)‼) := Nat.mul_le_mul_left _ ih
      _ ≤ (2 * (k + 1) + 2) * ((2 * k + 2) * (2 * k)‼) :=
          Nat.mul_le_mul_right _ (by omega)

/-- Cardinality of `(w : U) × PerfectMatching (U.erase w.1)` when `U.card = 2 * k + 1` is
`(2 * k + 1)‼`. -/
theorem card_sigma_pm_erase {N k : ℕ} {U : Finset (Fin N)} (hU : U.card = 2 * k + 1) :
    Fintype.card ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) =
      (2 * k + 1)‼ := by
  rw [Fintype.card_sigma]
  have hterm : ∀ w : U,
      Fintype.card (TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) =
        (2 * k - 1)‼ := by
    intro w
    have hcard : Fintype.card (U.erase w.1 : Finset (Fin N)) = 2 * k := by
      rw [Fintype.card_coe, card_erase_of_mem w.2, hU]
      omega
    exact TauCeti.card_perfectMatching (U.erase w.1 : Finset (Fin N)) hcard
  simp_rw [hterm]
  rw [sum_const, card_univ, Fintype.card_coe, hU, smul_eq_mul]
  cases k with
  | zero => decide
  | succ k' =>
    have h1 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
    have h2 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
    rw [h2, h1, Nat.doubleFactorial_add_two]

/-! ### Round-Iteration Helpers -/

/-- Execute `k` remaining rounds of `playRound` starting from round index `r₀` and a given
`GameStatus`. -/
@[expose]
def playRoundsFrom {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) (r₀ : ℕ) :
    ℕ → GameStatus N m → GameStatus N m
  | 0, s => s
  | k + 1, s => playRound A B (r₀ + k) (playRoundsFrom A B r₀ k s)

@[simp]
theorem playRoundsFrom_zero {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) (r₀ : ℕ)
    (s : GameStatus N m) : playRoundsFrom A B r₀ 0 s = s := rfl

theorem playRoundsFrom_succ {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) (r₀ k : ℕ)
    (s : GameStatus N m) :
    playRoundsFrom A B r₀ (k + 1) s = playRound A B (r₀ + k) (playRoundsFrom A B r₀ k s) := rfl

/-- Unrolling `playRoundsFrom` from the left (first round). -/
theorem playRoundsFrom_succ_left {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) :
    ∀ (k r₀ : ℕ) (s : GameStatus N m),
      playRoundsFrom A B r₀ (k + 1) s =
        playRoundsFrom A B (r₀ + 1) k (playRound A B r₀ s) := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro r₀ s
    rw [playRoundsFrom_succ A B, ih r₀ s, playRoundsFrom_succ A B]
    have hadd : r₀ + (k + 1) = r₀ + 1 + k := by omega
    rw [hadd]

/-- `playRounds` coincides with `playRoundsFrom` starting at round `0`. -/
theorem playRounds_eq_playRoundsFrom {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) :
    ∀ k : ℕ, playRounds A B k = playRoundsFrom A B 0 k (.ongoing [] ∅ A.init) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [playRounds_succ A B k, ih, playRoundsFrom_succ, zero_add]

/-- `.aliceLost` is an absorbing state for `playRoundsFrom`. -/
theorem playRoundsFrom_aliceLost {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) :
    ∀ (k r₀ : ℕ), playRoundsFrom A B r₀ k .aliceLost = .aliceLost := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro r₀
    rw [playRoundsFrom_succ, ih r₀, playRound_aliceLost A B]

/-- `.bobLost` is an absorbing state for `playRoundsFrom`. -/
theorem playRoundsFrom_bobLost {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) :
    ∀ (k r₀ : ℕ), playRoundsFrom A B r₀ k .bobLost = .bobLost := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro r₀
    rw [playRoundsFrom_succ, ih r₀, playRound_bobLost A B]

/-! ### Part 1: Theorem 15 (`O(log N)`-Space Randomized Oracle Strategy with Win Prob `≥ 1 / N`) -/

/-- Alice's `Nat.clog 2 N`-bit oracle strategy for Theorem 15: starts with `0` and always replies
with the oracle matching partner `M(b)` of Bob's previous move `b`. -/
def logSpaceOracleStrategy (N : ℕ) (hN : 0 < N) :
    OracleAliceStrategy N (Nat.clog 2 N) Unit where
  init := fun _ => ⟨0, lt_of_lt_of_le hN (Nat.le_pow_clog (by norm_num) N)⟩
  transition := fun M b _ _ =>
    ⟨(M.val b).val, lt_of_lt_of_le (M.val b).2 (Nat.le_pow_clog (by norm_num) N)⟩
  move := fun _ st => if h : st.val < N then ⟨st.val, h⟩ else ⟨0, hN⟩

/-- Abstract post-Alice simulation of `logSpaceOracleStrategy` for `k` additional Alice moves
(total `k + 1` Bob moves) starting with `said` already spoken and `hist` as the move history. -/
private def logSimWins {N : ℕ} (f : Fin N → Fin N) (B : BobStrategy N) :
    ℕ → List (Fin N) → Finset (Fin N) → Bool
  | 0, _, _ => true
  | k + 1, hist, said =>
    let b := B hist
    if b ∈ said then
      true
    else
      let a := f b
      if a ∈ insert b said then
        false
      else
        logSimWins f B k (hist ++ [b] ++ [a]) (insert a (insert b said))

/-- `logSimWins` depends only on the values of `f` on `univ \ said`. -/
private theorem logSimWins_congr {N : ℕ} {f₁ f₂ : Fin N → Fin N} (B : BobStrategy N) :
    ∀ (k : ℕ) (hist : List (Fin N)) (said : Finset (Fin N)),
      (∀ z ∉ said, f₁ z = f₂ z) →
      logSimWins f₁ B k hist said = logSimWins f₂ B k hist said
  | 0, _, _, _ => rfl
  | k + 1, hist, said, hfg => by
    simp only [logSimWins]
    by_cases hb : B hist ∈ said
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      have hfb : f₁ (B hist) = f₂ (B hist) := hfg (B hist) hb
      rw [hfb]
      split_ifs with ha
      · rfl
      · exact logSimWins_congr B k (hist ++ [B hist] ++ [f₂ (B hist)])
          (insert (f₂ (B hist)) (insert (B hist) said))
          fun z hz => hfg z fun hzs => hz (mem_insert_of_mem (mem_insert_of_mem hzs))

/-- Bridge between `playRoundsFrom` of `logSpaceOracleStrategy` and `logSimWins`. -/
private theorem logSpace_playRoundsFrom_ne_aliceLost {N : ℕ} (hN : 0 < N)
    (M : TauCeti.PerfectMatching (Fin N)) (B : BobStrategy N) :
    ∀ (k r₀ : ℕ) (hist : List (Fin N)) (said : Finset (Fin N)) (a : Fin N),
      said.card + (2 * k + 2) = N → a ∉ said →
      ((playRoundsFrom ((logSpaceOracleStrategy N hN).toAliceStrategy M ()) B r₀ (k + 1)
          (.ongoing hist said ⟨a.val, lt_of_lt_of_le a.2 (Nat.le_pow_clog (by norm_num) N)⟩) ≠
        .aliceLost) ↔
      logSimWins M.val B k (hist ++ [a]) (insert a said) = true)
  | 0, r₀, hist, said, a, hcard, ha => by
    rw [playRoundsFrom_succ_left, playRoundsFrom_zero]
    simp only [playRound_ongoing, logSimWins, OracleAliceStrategy.toAliceStrategy_move,
      OracleAliceStrategy.toAliceStrategy_transition, logSpaceOracleStrategy]
    have hne0 : said.card ≠ N := by omega
    have hcard1 : (insert a said).card = said.card + 1 := card_insert_of_notMem ha
    have hne1 : (insert a said).card ≠ N := by omega
    simp only [hne0, a.2, ↓reduceDIte, Fin.eta, ha, ↓reduceIte, hne1]
    by_cases hb : B (hist ++ [a]) ∈ insert a said
    · simp [hb]
    · simp [hb]
  | k + 1, r₀, hist, said, a, hcard, ha => by
    rw [playRoundsFrom_succ_left]
    simp only [playRound_ongoing, logSimWins, OracleAliceStrategy.toAliceStrategy_move,
      OracleAliceStrategy.toAliceStrategy_transition, logSpaceOracleStrategy]
    have hne0 : said.card ≠ N := by omega
    have hcard1 : (insert a said).card = said.card + 1 := card_insert_of_notMem ha
    have hne1 : (insert a said).card ≠ N := by omega
    simp only [hne0, a.2, ↓reduceDIte, Fin.eta, ha, ↓reduceIte, hne1]
    by_cases hb : B (hist ++ [a]) ∈ insert a said
    · simp [hb, playRoundsFrom_bobLost]
    · simp only [hb, ↓reduceIte]
      have hcard2 : (insert (B (hist ++ [a])) (insert a said)).card = said.card + 2 := by
        rw [card_insert_of_notMem hb, hcard1]
      by_cases ha' : M.val (B (hist ++ [a])) ∈ insert (B (hist ++ [a])) (insert a said)
      · rw [playRoundsFrom_succ_left]
        simp only [playRound_ongoing, OracleAliceStrategy.toAliceStrategy_move]
        have hne2 : (insert (B (hist ++ [a])) (insert a said)).card ≠ N := by omega
        simp only [hne2, (M.val (B (hist ++ [a]))).2, ↓reduceDIte, Fin.eta, ha', ↓reduceIte,
          playRoundsFrom_aliceLost]
        simp
      · simp only [ha', ↓reduceIte]
        exact logSpace_playRoundsFrom_ne_aliceLost hN M B k (r₀ + 1)
          (hist ++ [a] ++ [B (hist ++ [a])]) (insert (B (hist ++ [a])) (insert a said))
          (M.val (B (hist ++ [a]))) (by omega) ha'

/-- Partial matching function induced by a poison element `w ∈ U` (mapping to an already-spoken
element `x₀ ∉ U`) and a perfect matching `M_rest` on `U.erase w.1`. -/
private def pmPartnerFun {N : ℕ} {U : Finset (Fin N)} (x₀ : Fin N) (w : U)
    (M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) : Fin N → Fin N :=
  fun z =>
    if hz : z ∈ U.erase w.1 then (M_rest.val ⟨z, hz⟩).1 else x₀

/-- Exact pure-`ℕ` inductive winning count for Theorem 15: on any odd unsaid set `U` of size
`2 * k + 1` (with `said = univ \ U` and `x₀ ∈ said`), at least `(2 * k)‼` pairs `(w, M_rest)`
win `logSimWins` against any deterministic adaptive `B`. -/
private theorem logSimWins_card_ge_doubleFactorial {N : ℕ} (B : BobStrategy N) :
    ∀ (k : ℕ) (U : Finset (Fin N)) (hist : List (Fin N)) (x₀ : Fin N),
      U.card = 2 * k + 1 → x₀ ∉ U →
      (2 * k)‼ ≤ (univ.filter fun p :
        (w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)) =>
          logSimWins (pmPartnerFun x₀ p.1 p.2) B k hist (univ \ U) = true).card
  | 0, U, hist, x₀, hU, _ => by
    have hfilt : (univ.filter fun p :
        (w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)) =>
          logSimWins (pmPartnerFun x₀ p.1 p.2) B 0 hist (univ \ U) = true) = univ := by
      ext p; simp [logSimWins]
    rw [hfilt, card_univ, card_sigma_pm_erase hU]
    decide
  | k + 1, U, hist, x₀, hU, hx₀ => by
    set b := B hist
    by_cases hbU : b ∈ U
    · -- Restrict to `w ≠ b` and decompose `M_rest` by `b`'s partner `a ∈ (U.erase w).erase b`
      set bU : U := ⟨b, hbU⟩
      have hb_not_said : b ∉ univ \ U := by simp [hbU]
      -- Index type `Σ a : U.erase b, Σ w : (U.erase b).erase a, PM (((U.erase b).erase a).erase w)`
      let Dom := (a : (U.erase b : Finset (Fin N))) ×
        (w : ((U.erase b).erase a.1 : Finset (Fin N))) ×
        TauCeti.PerfectMatching ((((U.erase b).erase a.1).erase w.1 : Finset (Fin N)))
      let toOrigFun : Dom → (w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)) :=
        fun ⟨a, w, M'⟩ =>
          let haU : a.1 ∈ U := (mem_erase.mp a.2).2
          let hwa := mem_erase.mp w.2
          let hwb := mem_erase.mp hwa.2
          let hwU : w.1 ∈ U := hwb.2
          let b_in : (U.erase w.1 : Finset (Fin N)) := ⟨b, mem_erase.mpr ⟨hwb.1.symm, hbU⟩⟩
          let a_in : ((U.erase w.1).erase b : Finset (Fin N)) :=
            ⟨a.1, mem_erase.mpr ⟨(mem_erase.mp a.2).1, mem_erase.mpr ⟨hwa.1.symm, haU⟩⟩⟩
          let M_rot : TauCeti.PerfectMatching
              (((U.erase w.1).erase b).erase a.1 : Finset (Fin N)) :=
            TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 b a.1).symm M'
          ⟨⟨w.1, hwU⟩, (pmDecompSubset b_in).symm ⟨a_in, M_rot⟩⟩
      let toOrig : Dom ↪ (w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)) :=
        { toFun := toOrigFun
          inj' := by
            rintro ⟨a₁, w₁, M₁⟩ ⟨a₂, w₂, M₂⟩ heq
            have hw_eq : w₁.1 = w₂.1 := congrArg Subtype.val (congrArg Sigma.fst heq)
            -- Extract `a₁ = a₂` from evaluating the matching at `b`
            have ha_eq : a₁ = a₂ := by
              apply Subtype.ext
              rcases w₁ with ⟨w₁v, hw₁⟩
              rcases w₂ with ⟨w₂v, hw₂⟩
              dsimp only at hw_eq
              subst hw_eq
              let b_in : (U.erase w₁v : Finset (Fin N)) :=
                ⟨b, mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hw₁).2).1.symm, hbU⟩⟩
              have h2 : (pmDecompSubset b_in).symm
                  ⟨⟨a₁.1, _⟩,
                    TauCeti.PerfectMatching.congr (eraseRotateEquiv U w₁v b a₁.1).symm M₁⟩ =
                (pmDecompSubset b_in).symm
                  ⟨⟨a₂.1, _⟩,
                    TauCeti.PerfectMatching.congr (eraseRotateEquiv U w₁v b a₂.1).symm M₂⟩ :=
                eq_of_heq (Sigma.mk.inj heq).2
              have h3 := congrArg (pmDecompSubset b_in) h2
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
              have h4 : (⟨a₁.1, _⟩ : ((U.erase w₁v).erase b : Finset (Fin N))) = ⟨a₂.1, _⟩ :=
                congrArg Sigma.fst h3
              exact Subtype.mk.inj h4
            subst ha_eq
            have hw_sub : w₁ = w₂ := Subtype.ext hw_eq
            subst hw_sub
            have h2 := eq_of_heq (Sigma.mk.inj heq).2
            have h3 := (pmDecompSubset _).symm.injective h2
            have h4 := eq_of_heq (Sigma.mk.inj h3).2
            have h5 :=
              (TauCeti.PerfectMatching.congr (eraseRotateEquiv U w₁.1 b a₁.1).symm).injective h4
            subst h5
            rfl }
      -- Winning predicate on `Dom`:
      let goodDom : Finset Dom := univ.filter fun d =>
        logSimWins (pmPartnerFun x₀ d.2.1 d.2.2) B k
          (hist ++ [b] ++ [d.1.1]) (univ \ ((U.erase b).erase d.1.1)) = true
      have hmap_sub : goodDom.map toOrig ⊆ univ.filter fun p :
          (w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)) =>
            logSimWins (pmPartnerFun x₀ p.1 p.2) B (k + 1) hist (univ \ U) = true := by
        intro p hp
        rcases mem_map.mp hp with ⟨⟨a, w, M'⟩, hgood, rfl⟩
        rw [mem_filter] at hgood ⊢
        refine ⟨mem_univ _, ?_⟩
        have hb_not_said' : B hist ∉ univ \ U := hb_not_said
        simp only [logSimWins, hb_not_said', ↓reduceIte]
        have hwa := mem_erase.mp w.2
        have hwb := mem_erase.mp hwa.2
        have hb_in : b ∈ U.erase w.1 := mem_erase.mpr ⟨hwb.1.symm, hbU⟩
        have hfb : pmPartnerFun x₀ (toOrig ⟨a, w, M'⟩).1 (toOrig ⟨a, w, M'⟩).2 (B hist) = a.1 := by
          change pmPartnerFun x₀ (toOrigFun ⟨a, w, M'⟩).1 (toOrigFun ⟨a, w, M'⟩).2 b = a.1
          dsimp only [pmPartnerFun, toOrigFun]
          rw [dite_eq_left hb_in]
          let a_in : ((U.erase w.1).erase b : Finset (Fin N)) :=
            ⟨a.1, mem_erase.mpr ⟨(mem_erase.mp a.2).1,
              mem_erase.mpr ⟨hwa.1.symm, (mem_erase.mp a.2).2⟩⟩⟩
          let M_rot := TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 b a.1).symm M'
          have hval := pmDecompSubset_fst ⟨b, hb_in⟩
            ((pmDecompSubset ⟨b, hb_in⟩).symm ⟨a_in, M_rot⟩)
          rw [Equiv.apply_symm_apply] at hval
          exact hval.symm
        rw [hfb]
        have ha_not : a.1 ∉ insert (B hist) (univ \ U) := by
          change a.1 ∉ insert b (univ \ U)
          simp only [mem_insert, mem_sdiff, mem_univ, true_and, not_or]
          exact ⟨(mem_erase.mp a.2).1, not_not.mpr (mem_erase.mp a.2).2⟩
        simp only [ha_not, ↓reduceIte]
        have hsaid_eq : insert a.1 (insert (B hist) (univ \ U)) =
            univ \ ((U.erase b).erase a.1) := by
          change insert a.1 (insert b (univ \ U)) = _
          ext z
          simp only [mem_insert, mem_sdiff, mem_univ, true_and, mem_erase, not_and]
          by_cases hza : z = a.1
          · subst hza; simp
          · by_cases hzb : z = b
            · subst hzb; simp [hza]
            · simp [hza, hzb]
        rw [hsaid_eq]
        rw [← hgood.2]
        refine logSimWins_congr B k (hist ++ [b] ++ [a.1]) (univ \ ((U.erase b).erase a.1)) ?_
        intro z hz
        simp only [mem_sdiff, mem_univ, true_and, not_not] at hz
        have hza : z ≠ a.1 := (mem_erase.mp hz).1
        have hzb : z ≠ b := (mem_erase.mp (mem_erase.mp hz).2).1
        have hzU : z ∈ U := (mem_erase.mp (mem_erase.mp hz).2).2
        change pmPartnerFun x₀ (toOrigFun ⟨a, w, M'⟩).1 (toOrigFun ⟨a, w, M'⟩).2 z =
          pmPartnerFun x₀ w M' z
        by_cases hzw : z = w.1
        · subst hzw
          dsimp only [pmPartnerFun, toOrigFun]
          have h1 : ¬ w.1 ∈ U.erase w.1 := notMem_erase _ _
          have h2 : ¬ w.1 ∈ ((U.erase b).erase a.1).erase w.1 := notMem_erase _ _
          rw [dite_eq_right h1, dite_eq_right h2]
        · have hz1 : z ∈ U.erase w.1 := mem_erase.mpr ⟨hzw, hzU⟩
          have hz2 : z ∈ ((U.erase b).erase a.1).erase w.1 := mem_erase.mpr ⟨hzw, hz⟩
          dsimp only [pmPartnerFun, toOrigFun]
          rw [dite_eq_left hz1, dite_eq_left hz2]
          let b_in : (U.erase w.1 : Finset (Fin N)) := ⟨b, hb_in⟩
          let a_in : ((U.erase w.1).erase b : Finset (Fin N)) :=
            ⟨a.1, mem_erase.mpr ⟨(mem_erase.mp a.2).1,
              mem_erase.mpr ⟨hwa.1.symm, (mem_erase.mp a.2).2⟩⟩⟩
          let M_rot := TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 b a.1).symm M'
          let M_full := (pmDecompSubset b_in).symm ⟨a_in, M_rot⟩
          have hpair : pmDecompSubset b_in M_full = ⟨a_in, M_rot⟩ :=
            Equiv.apply_symm_apply _ _
          have hfst : (pmDecompSubset b_in M_full).1.1 = a.1 := by rw [hpair]
          have hz_in : z ∈ ((U.erase w.1).erase b).erase (pmDecompSubset b_in M_full).1.1 := by
            rw [hfst]
            exact mem_erase.mpr ⟨hza, mem_erase.mpr ⟨hzb, hz1⟩⟩
          have hsnd := pmDecompSubset_snd_val b_in M_full ⟨z, hz_in⟩
          have hrot : ((pmDecompSubset b_in M_full).2.val ⟨z, hz_in⟩).1 =
              (M'.val ⟨z, hz2⟩).1 := by
            have hz_in' : z ∈ ((U.erase w.1).erase b).erase a.1 :=
              mem_erase.mpr ⟨hza, mem_erase.mpr ⟨hzb, hz1⟩⟩
            have hcast : ((pmDecompSubset b_in M_full).2.val ⟨z, hz_in⟩).1 =
                (M_rot.val ⟨z, hz_in'⟩).1 := by
              have hval_eq : ∀ (p : (x : (U.erase w.1).erase b) ×
                  TauCeti.PerfectMatching (((U.erase w.1).erase b).erase x.1 : Finset (Fin N)))
                  (hp : p = ⟨a_in, M_rot⟩) (hzp : z ∈ ((U.erase w.1).erase b).erase p.1.1),
                  (p.2.val ⟨z, hzp⟩).1 = (M_rot.val ⟨z, hz_in'⟩).1 := by
                rintro _ rfl _; rfl
              exact hval_eq (pmDecompSubset b_in M_full) hpair hz_in
            rw [hcast]
            simp [M_rot, eraseRotateEquiv]
          exact hsnd.symm.trans hrot
      -- Count `goodDom` fiber-by-fiber over `a : U.erase b`
      have hgood_card : (2 * (k + 1))‼ ≤ goodDom.card := by
        have hfib : goodDom.card = ∑ a : (U.erase b : Finset (Fin N)),
            (univ.filter fun q :
              (w : ((U.erase b).erase a.1 : Finset (Fin N))) ×
                TauCeti.PerfectMatching ((((U.erase b).erase a.1).erase w.1 : Finset (Fin N))) =>
              logSimWins (pmPartnerFun x₀ q.1 q.2) B k
                (hist ++ [b] ++ [a.1]) (univ \ ((U.erase b).erase a.1)) = true).card := by
          have hbi : goodDom = univ.biUnion fun a : (U.erase b : Finset (Fin N)) =>
              (univ.filter fun q :
                (w : ((U.erase b).erase a.1 : Finset (Fin N))) ×
                  TauCeti.PerfectMatching ((((U.erase b).erase a.1).erase w.1 : Finset (Fin N))) =>
                logSimWins (pmPartnerFun x₀ q.1 q.2) B k
                  (hist ++ [b] ++ [a.1]) (univ \ ((U.erase b).erase a.1)) = true).map
                { toFun := fun q => (⟨a, q⟩ : Dom), inj' := fun _ _ h => by cases h; rfl } := by
            ext ⟨a, q⟩
            simp only [goodDom, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
            constructor
            · intro h; exact ⟨a, q, h, rfl⟩
            · rintro ⟨a', q', h', heq⟩
              cases heq
              exact h'
          rw [hbi, card_biUnion]
          · refine sum_congr rfl fun a _ => card_map _
          · intro a₁ _ a₂ _ hne
            change Disjoint _ _
            rw [disjoint_left]
            intro d h1 h2
            rcases mem_map.mp h1 with ⟨_, _, rfl⟩
            rcases mem_map.mp h2 with ⟨_, _, heq⟩
            exact hne (congrArg Sigma.fst heq).symm
        rw [hfib]
        have hih : ∀ a : (U.erase b : Finset (Fin N)),
            (2 * k)‼ ≤ (univ.filter fun q :
              (w : ((U.erase b).erase a.1 : Finset (Fin N))) ×
                TauCeti.PerfectMatching ((((U.erase b).erase a.1).erase w.1 : Finset (Fin N))) =>
              logSimWins (pmPartnerFun x₀ q.1 q.2) B k
                (hist ++ [b] ++ [a.1]) (univ \ ((U.erase b).erase a.1)) = true).card := by
          intro a
          have hcard' : ((U.erase b).erase a.1).card = 2 * k + 1 := by
            rw [card_erase_of_mem a.2, card_erase_of_mem hbU, hU]
            omega
          have hx₀' : x₀ ∉ (U.erase b).erase a.1 := fun h =>
            hx₀ (mem_erase.mp (mem_erase.mp h).2).2
          exact logSimWins_card_ge_doubleFactorial B k ((U.erase b).erase a.1)
            (hist ++ [b] ++ [a.1]) x₀ hcard' hx₀'
        calc (2 * (k + 1))‼
            = (2 * k + 2) * (2 * k)‼ := by
                change (2 * k + 2)‼ = _
                exact Nat.doubleFactorial_add_two (2 * k)
          _ = ∑ _a : (U.erase b : Finset (Fin N)), (2 * k)‼ := by
                rw [sum_const, card_univ, Fintype.card_coe, card_erase_of_mem hbU, hU, smul_eq_mul]
                have : 2 * (k + 1) + 1 - 1 = 2 * k + 2 := by omega
                rw [this]
          _ ≤ ∑ a : (U.erase b : Finset (Fin N)), _ := sum_le_sum fun a _ => hih a
      exact hgood_card.trans ((card_map toOrig).symm.le.trans (card_le_card hmap_sub))
    · -- Bob played an element already in `said = univ \ U`, so ALL pairs win!
      have hb_said : B hist ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ b, hbU⟩
      have hfilt : (univ.filter fun p :
          (w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)) =>
            logSimWins (pmPartnerFun x₀ p.1 p.2) B (k + 1) hist (univ \ U) = true) = univ := by
        ext p
        simp only [mem_filter, mem_univ, true_and, logSimWins, hb_said, ↓reduceIte]
      rw [hfilt, card_univ, card_sigma_pm_erase hU]
      have hle : ∀ n : ℕ, (2 * n)‼ ≤ (2 * n + 1)‼ := by
        intro n
        induction n with
        | zero => decide
        | succ n ih =>
          have h1 : (2 * (n + 1))‼ = (2 * n + 2) * (2 * n)‼ :=
            Nat.doubleFactorial_add_two (2 * n)
          have h2 : (2 * (n + 1) + 1)‼ = (2 * n + 3) * (2 * n + 1)‼ :=
            Nat.doubleFactorial_add_two (2 * n + 1)
          rw [h1, h2]
          exact Nat.mul_le_mul (by omega) ih
      exact hle (k + 1)

/-- Theorem 15: For every even `N > 0`, `logSpaceOracleStrategy N hN` uses `Nat.clog 2 N` bits of
memory (`O(log N)` space) and wins the `(1, 1)`-mirror game against every deterministic strategy
`B` of Bob with probability at least `1 / N` (with oracle access to a uniformly random perfect
matching on `Fin N`). -/
theorem theorem15_log_space_randomized_strategy {N : ℕ} (hN : 0 < N) (heven : Even N) :
    ∀ B : BobStrategy N,
      (1 : ℝ) / (N : ℝ) ≤ (logSpaceOracleStrategy N hN).winProb B := by
  intro B
  rcases heven with ⟨n, hn⟩
  have hn_pos : 0 < n := by omega
  set k := n - 1
  have hN_eq : N = 2 * k + 2 := by omega
  have hrounds : (N + 1) / 2 = k + 1 := by omega
  let x₀ : Fin N := ⟨0, hN⟩
  -- Count winning matchings via `pmDecompUniv x₀`
  let U : Finset (Fin N) := univ.erase x₀
  have hU_card : U.card = 2 * k + 1 := by
    rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin]
    omega
  have hx₀_not : x₀ ∉ U := notMem_erase x₀ univ
  have hcount := logSimWins_card_ge_doubleFactorial B k U [x₀] x₀ hU_card hx₀_not
  -- Show `(pmDecompUniv x₀)` sends winning matchings to winning `(w, M_rest)` pairs
  let := Classical.decEq (TauCeti.PerfectMatching (Fin N))
  have hcard_win :
      (univ.filter fun p : TauCeti.PerfectMatching (Fin N) × Unit =>
        playRounds ((logSpaceOracleStrategy N hN).toAliceStrategy p.1 p.2) B ((N + 1) / 2) ≠
          .aliceLost).card =
      (univ.filter fun p :
        (w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)) =>
          logSimWins (pmPartnerFun x₀ p.1 p.2) B k [x₀] (univ \ U) = true).card := by
    let e : (TauCeti.PerfectMatching (Fin N) × Unit) ≃
        ((w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N))) :=
      (Equiv.prodPUnit _).trans (pmDecompUniv x₀)
    refine Fintype.card_of_subtype _ (fun _ => mem_filter) |>.symm.trans ?_
    refine (Fintype.card_congr ?_).trans (Fintype.card_of_subtype _ (fun _ => mem_filter))
    refine Equiv.subtypeEquiv e fun ⟨M, _⟩ => ?_
    simp only [mem_univ, true_and, e, Equiv.trans_apply, Equiv.prodPUnit_apply, hrounds]
    rw [playRounds_eq_playRoundsFrom]
    have hinit : ((logSpaceOracleStrategy N hN).toAliceStrategy M ()).init =
        ⟨x₀.val, lt_of_lt_of_le x₀.2 (Nat.le_pow_clog (by norm_num) N)⟩ := rfl
    have hempty_card : (∅ : Finset (Fin N)).card + (2 * k + 2) = N := by
      simp [hN_eq]
    rw [hinit, logSpace_playRoundsFrom_ne_aliceLost hN M B k 0 [] ∅ x₀ hempty_card
      (notMem_empty x₀)]
    have hsaid_eq : insert x₀ (∅ : Finset (Fin N)) = univ \ U := by
      ext z; simp [U]
    rw [List.nil_append, hsaid_eq]
    have hcongr := logSimWins_congr (f₁ := M.val)
      (f₂ := pmPartnerFun x₀ (pmDecompUniv x₀ M).1 (pmDecompUniv x₀ M).2)
      B k [x₀] (univ \ U) fun z hz => by
        simp only [mem_sdiff, mem_univ, true_and, not_not] at hz
        by_cases hzw : z = (pmDecompUniv x₀ M).1.1
        · subst hzw
          have h1 : ¬ (pmDecompUniv x₀ M).1.1 ∈
              (univ.erase x₀).erase (pmDecompUniv x₀ M).1.1 := notMem_erase _ _
          dsimp only [pmPartnerFun, U]
          rw [dite_eq_right h1]
          have hinv := congrArg M.val (pmDecompUniv_fst x₀ M)
          rw [M.property.apply_apply] at hinv
          exact hinv
        · have hz' : z ∈ (univ.erase x₀).erase (pmDecompUniv x₀ M).1.1 := mem_erase.mpr ⟨hzw, hz⟩
          dsimp only [pmPartnerFun, U]
          rw [dite_eq_left hz']
          exact (pmDecompUniv_snd_val x₀ M ⟨z, hz'⟩).symm
    rw [hcongr]
    rfl
  have htotal : Fintype.card (TauCeti.PerfectMatching (Fin N) × Unit) = (2 * k + 1)‼ := by
    rw [Fintype.card_prod, Fintype.card_punit, mul_one]
    have hcard_fin : Fintype.card (Fin N) = 2 * (k + 1) := by
      rw [Fintype.card_fin]; omega
    have hpm := TauCeti.card_perfectMatching (Fin N) hcard_fin
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rwa [hsub] at hpm
  -- Convert `winProb` using `hcard_win`, `htotal`, and `doubleFactorial_odd_le_mul_even`
  rw [OracleAliceStrategy.winProb_eq, hcard_win, htotal]
  have hpos_den : (0 : ℝ) < ((2 * k + 1)‼ : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * k + 1)
  have hpos_N : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [div_le_div_iff₀ hpos_N hpos_den, one_mul]
  have hnat_ineq : (2 * k + 1)‼ ≤ N * (2 * k)‼ := by
    rw [hN_eq]
    exact doubleFactorial_odd_le_mul_even k
  have hnat_le : (2 * k + 1)‼ ≤ (univ.filter fun p :
      (w : U) × TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)) =>
        logSimWins (pmPartnerFun x₀ p.1 p.2) B k [x₀] (univ \ U) = true).card * N := by
    rw [mul_comm _ N]
    exact hnat_ineq.trans (Nat.mul_le_mul_left N hcount)
  exact_mod_cast hnat_le

end Papers.lipics_itcs_2019_36
