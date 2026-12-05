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
public import Papers.lipics_itcs_2019_36.MissingNumbers
public import Papers.lipics_itcs_2019_36.RandomizedLog
public import Papers.lipics_itcs_2019_36.RandomizedSupermartingale
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(√N (log N)²)`-Space Randomized Oracle Strategy for Mirror Games (Theorem 18)

Formalizes the second half of Section 4 of the paper (building on `RandomizedLog` for Theorem 15
and `RandomizedSupermartingale` for the exact supermartingale failure bound):
- **Theorem 18**: Using `sqrtSpaceBits N ≤ 17 * √N * (⌈log₂ N⌉)²` bits of memory
  (`O(√N (log N)²)` space), private randomness stored in memory (`Ω = Fin r ↪ Fin N`), and oracle
  access to a uniformly random perfect matching on `Fin N`, Alice wins the `(1, 1)`-mirror game
  against any deterministic adaptive strategy of Bob with probability at least `1 - 2 / N`.
-/

public section

namespace Papers.lipics_itcs_2019_36

open Finset
open scoped Nat

/-! ### Theorem 18 Strategy and Space Bound -/

/-- Number of private random elements stored by Alice in Theorem 18 (`min N (√N + 2)`). -/
@[expose] def sqrtR (N : ℕ) : ℕ := min N (Nat.sqrt N + 2)

/-- Threshold parameter `k = (√N + 1) * ⌈log₂ N⌉` for switching to missing-numbers recovery. -/
@[expose] def sqrtThresh (N : ℕ) : ℕ := (Nat.sqrt N + 1) * Nat.clog 2 N

/-- Number of power sums maintained modulo `bertrandPrime N hN`: `min (2 * k + 1) N`. -/
@[expose] def sqrtK (N : ℕ) : ℕ := min (2 * sqrtThresh N + 1) N

/-- Memory bit-budget for Theorem 18: `O(√N (log N)²)`. -/
@[expose] def sqrtSpaceBits (N : ℕ) : ℕ :=
  (sqrtR N + 1) * Nat.clog 2 N + sqrtR N + sqrtK N * Nat.clog 2 (2 * N)

/-- Internal memory state of Alice's Theorem 18 strategy. -/
private structure SqrtState (N : ℕ) (hN : 0 < N) where
  tuple : Fin (sqrtR N) → Fin N
  used : Fin (sqrtR N) → Bool
  ps : Fin (sqrtK N) → ZMod (bertrandPrime N hN)
  nextMove : Fin N

private instance instNonemptySqrtState (N : ℕ) (hN : 0 < N) : Nonempty (SqrtState N hN) :=
  ⟨⟨fun _ => ⟨0, hN⟩, fun _ => false, fun _ => 0, ⟨0, hN⟩⟩⟩

private noncomputable instance instFintypeSqrtState (N : ℕ) (hN : 0 < N) :
    Fintype (SqrtState N hN) :=
  have : NeZero (bertrandPrime N hN) := ⟨(bertrandPrime_prime N hN).ne_zero⟩
  Fintype.ofEquiv
    ((Fin (sqrtR N) → Fin N) × (Fin (sqrtR N) → Bool) ×
      (Fin (sqrtK N) → ZMod (bertrandPrime N hN)) × Fin N)
    { toFun := fun ⟨t, u, p, nm⟩ => ⟨t, u, p, nm⟩
      invFun := fun s => ⟨s.tuple, s.used, s.ps, s.nextMove⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem card_sqrtState_le (N : ℕ) (hN : 0 < N) :
    Fintype.card (SqrtState N hN) ≤ 2 ^ sqrtSpaceBits N := by
  have : NeZero (bertrandPrime N hN) := ⟨(bertrandPrime_prime N hN).ne_zero⟩
  have hcard : Fintype.card (SqrtState N hN) =
      N ^ sqrtR N * 2 ^ sqrtR N * (bertrandPrime N hN) ^ sqrtK N * N := by
    have heq : Fintype.card (SqrtState N hN) =
        Fintype.card ((Fin (sqrtR N) → Fin N) × (Fin (sqrtR N) → Bool) ×
          (Fin (sqrtK N) → ZMod (bertrandPrime N hN)) × Fin N) :=
      Fintype.card_congr
        { toFun := fun s => ⟨s.tuple, s.used, s.ps, s.nextMove⟩
          invFun := fun ⟨t, u, p, nm⟩ => ⟨t, u, p, nm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, ZMod.card]
    ring
  rw [hcard]
  have hN_le : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have hq_le : bertrandPrime N hN ≤ 2 ^ Nat.clog 2 (2 * N) :=
    (bertrandPrime_le_two_mul N hN).trans (Nat.le_pow_clog (by norm_num) (2 * N))
  calc N ^ sqrtR N * 2 ^ sqrtR N * (bertrandPrime N hN) ^ sqrtK N * N
      = N ^ (sqrtR N + 1) * 2 ^ sqrtR N * (bertrandPrime N hN) ^ sqrtK N := by
          rw [pow_succ]; ring
    _ ≤ (2 ^ Nat.clog 2 N) ^ (sqrtR N + 1) * 2 ^ sqrtR N *
          (2 ^ Nat.clog 2 (2 * N)) ^ sqrtK N := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hN_le _) le_rfl)
            (Nat.pow_le_pow_left hq_le _)
    _ = 2 ^ sqrtSpaceBits N := by
          simp only [sqrtSpaceBits, ← pow_mul, ← pow_add]
          congr 1
          ring

/-- Explicit `O(√N (log N)²)` space upper bound for `sqrtSpaceBits N`. -/
theorem sqrtSpaceBits_le (N : ℕ) (hN : 2 ≤ N) :
    sqrtSpaceBits N ≤ 17 * Nat.sqrt N * (Nat.clog 2 N) ^ 2 := by
  have hsq : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
  have hlog : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have hr : sqrtR N ≤ Nat.sqrt N + 2 := min_le_right _ _
  have hK : sqrtK N ≤ 2 * ((Nat.sqrt N + 1) * Nat.clog 2 N) + 1 := min_le_left _ _
  have hlog2 : Nat.clog 2 (2 * N) ≤ Nat.clog 2 N + 1 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    calc 2 * N ≤ 2 * 2 ^ Nat.clog 2 N := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by norm_num) N)
      _ = 2 ^ (Nat.clog 2 N + 1) := by rw [pow_succ']
  dsimp only [sqrtSpaceBits]
  have h1 : (sqrtR N + 1) * Nat.clog 2 N ≤ (Nat.sqrt N + 3) * Nat.clog 2 N :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : sqrtK N * Nat.clog 2 (2 * N) ≤
      (2 * ((Nat.sqrt N + 1) * Nat.clog 2 N) + 1) * (Nat.clog 2 N + 1) :=
    Nat.mul_le_mul hK hlog2
  set s := Nat.sqrt N
  set L := Nat.clog 2 N
  have hsL : s * L ≤ s * L ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left s (Nat.le_mul_of_pos_right L hlog)
  have hL2 : L ^ 2 ≤ s * L ^ 2 := Nat.le_mul_of_pos_left _ hsq
  have hL : L ≤ s * L ^ 2 := (Nat.le_mul_of_pos_left L hsq).trans hsL
  have hs : s ≤ s * L ^ 2 := Nat.le_mul_of_pos_right s (by positivity)
  have h1le : 1 ≤ s * L ^ 2 := hsq.trans hs
  nlinarith

/-- Encoding `SqrtState N hN` into `Fin (2 ^ sqrtSpaceBits N)`. -/
private noncomputable def encSqrtState (N : ℕ) (hN : 0 < N) :
    SqrtState N hN ↪ Fin (2 ^ sqrtSpaceBits N) :=
  (Fintype.equivFin (SqrtState N hN)).toEmbedding.trans
    (Fin.castLEEmb (card_sqrtState_le N hN))

/-- Decoding `Fin (2 ^ sqrtSpaceBits N)` back to `SqrtState N hN` (left inverse of
`encSqrtState`). -/
private noncomputable def decSqrtState (N : ℕ) (hN : 0 < N) :
    Fin (2 ^ sqrtSpaceBits N) → SqrtState N hN :=
  Function.invFun (encSqrtState N hN)

private theorem decSqrtState_enc (N : ℕ) (hN : 0 < N) (s : SqrtState N hN) :
    decSqrtState N hN (encSqrtState N hN s) = s :=
  Function.leftInverse_invFun (encSqrtState N hN).injective s

/-- Updated `used` bitmap after Alice plays `s.nextMove` and Bob plays `b`. -/
private abbrev sqrtNextUsed {N : ℕ} {hN : 0 < N} (s : SqrtState N hN) (b : Fin N) :
    Fin (sqrtR N) → Bool := fun i =>
  s.used i || decide (s.tuple i = s.nextMove) || decide (s.tuple i = b)

/-- Updated power-sum table after Alice plays `s.nextMove` and Bob plays `b`. -/
private noncomputable abbrev sqrtNextPs {N : ℕ} {hN : 0 < N} (s : SqrtState N hN) (b : Fin N) :
    Fin (sqrtK N) → ZMod (bertrandPrime N hN) := fun j =>
  s.ps j + (s.nextMove.val : ZMod (bertrandPrime N hN)) ^ (j.val + 1) +
    (b.val : ZMod (bertrandPrime N hN)) ^ (j.val + 1)

/-- Alice's `O(√N (log N)²)`-bit randomized oracle strategy for Theorem 18. Private randomness
`ω : Fin (sqrtR N) ↪ Fin N` is stored directly inside Alice's `sqrtSpaceBits N`-bit memory. -/
noncomputable def sqrtSpaceOracleStrategy (N : ℕ) (hN : 0 < N) :
    OracleAliceStrategy N (sqrtSpaceBits N) (Fin (sqrtR N) ↪ Fin N) :=
  have : Fact (bertrandPrime N hN).Prime := ⟨bertrandPrime_prime N hN⟩
  have hr_pos : 0 < sqrtR N := lt_min hN (by omega)
  { init := fun ω =>
      encSqrtState N hN
        { tuple := ω
          used := fun _ => false
          ps := fun _ => 0
          nextMove := ω ⟨0, hr_pos⟩ }
    move := fun _ st => (decSqrtState N hN st).nextMove
    transition := fun M b st turn => by
      classical
      let s := decSqrtState N hN st
      let a := s.nextMove
      let q := bertrandPrime N hN
      let used' := sqrtNextUsed s b
      let ps' := sqrtNextPs s b
      let rem := N - turn
      let nm' : Fin N :=
        if rem ≤ sqrtK N then
          let U_rec := recoverFromPowerSums N q rem fun j =>
            if h : 1 ≤ j ∧ j ≤ sqrtK N then
              (∑ x : Fin N, (x.val : ZMod q) ^ j) - ps' ⟨j - 1, by omega⟩
            else 0
          if hne : U_rec.Nonempty then U_rec.min' hne else a
        else
          let mb := M.val b
          if ∃ i : Fin (sqrtR N), s.tuple i = mb ∧ used' i = true then
            let avail := (univ : Finset (Fin (sqrtR N))).filter fun i => used' i = false
            if hne : avail.Nonempty then s.tuple (avail.min' hne) else a
          else
            mb
      exact encSqrtState N hN
        { tuple := s.tuple
          used := used'
          ps := ps'
          nextMove := nm' } }

/-! ### Transition Helpers and Invariant Bridge -/

private theorem sqrtSpace_move_enc {N : ℕ} (hN : 0 < N)
    (M : TauCeti.PerfectMatching (Fin N)) (ω : Fin (sqrtR N) ↪ Fin N)
    (s : SqrtState N hN) :
    ((sqrtSpaceOracleStrategy N hN).toAliceStrategy M ω).move (encSqrtState N hN s) =
      s.nextMove := by
  simp only [OracleAliceStrategy.toAliceStrategy_move, sqrtSpaceOracleStrategy, decSqrtState_enc]

private theorem sqrtSpace_transition_enc_rec {N : ℕ} (hN : 0 < N)
    (M : TauCeti.PerfectMatching (Fin N)) (ω : Fin (sqrtR N) ↪ Fin N)
    (b : Fin N) (s : SqrtState N hN) (turn : ℕ)
    (hrem : N - turn ≤ sqrtK N) :
    let q := bertrandPrime N hN
    have : Fact q.Prime := ⟨bertrandPrime_prime N hN⟩
    let U_rec := recoverFromPowerSums N q (N - turn) fun j =>
      if h : 1 ≤ j ∧ j ≤ sqrtK N then
        (∑ x : Fin N, (x.val : ZMod q) ^ j) - sqrtNextPs s b ⟨j - 1, by omega⟩
      else 0
    ((sqrtSpaceOracleStrategy N hN).toAliceStrategy M ω).transition b (encSqrtState N hN s) turn =
      encSqrtState N hN
        { tuple := s.tuple
          used := sqrtNextUsed s b
          ps := sqrtNextPs s b
          nextMove := if hne : U_rec.Nonempty then U_rec.min' hne else s.nextMove } := by
  rw [OracleAliceStrategy.toAliceStrategy_transition]
  dsimp only [sqrtSpaceOracleStrategy]
  simp only [decSqrtState_enc, hrem, ↓reduceIte]

private theorem sqrtSpace_transition_enc_match_hit {N : ℕ} (hN : 0 < N)
    (M : TauCeti.PerfectMatching (Fin N)) (ω : Fin (sqrtR N) ↪ Fin N)
    (b : Fin N) (s : SqrtState N hN) (turn : ℕ)
    (hrem : ¬ N - turn ≤ sqrtK N)
    (hhit : ∃ i : Fin (sqrtR N), s.tuple i = M.val b ∧ sqrtNextUsed s b i = true) :
    let avail := (univ : Finset (Fin (sqrtR N))).filter fun i => sqrtNextUsed s b i = false
    ((sqrtSpaceOracleStrategy N hN).toAliceStrategy M ω).transition b (encSqrtState N hN s) turn =
      encSqrtState N hN
        { tuple := s.tuple
          used := sqrtNextUsed s b
          ps := sqrtNextPs s b
          nextMove := if hne : avail.Nonempty then s.tuple (avail.min' hne) else s.nextMove } := by
  rw [OracleAliceStrategy.toAliceStrategy_transition]
  dsimp only [sqrtSpaceOracleStrategy]
  simp only [decSqrtState_enc, hrem, ↓reduceIte]
  congr 1
  congr 1
  simp only [hhit, ↓reduceIte]

private theorem sqrtSpace_transition_enc_match_miss {N : ℕ} (hN : 0 < N)
    (M : TauCeti.PerfectMatching (Fin N)) (ω : Fin (sqrtR N) ↪ Fin N)
    (b : Fin N) (s : SqrtState N hN) (turn : ℕ)
    (hrem : ¬ N - turn ≤ sqrtK N)
    (hmiss : ¬ ∃ i : Fin (sqrtR N), s.tuple i = M.val b ∧ sqrtNextUsed s b i = true) :
    ((sqrtSpaceOracleStrategy N hN).toAliceStrategy M ω).transition b (encSqrtState N hN s) turn =
      encSqrtState N hN
        { tuple := s.tuple
          used := sqrtNextUsed s b
          ps := sqrtNextPs s b
          nextMove := M.val b } := by
  rw [OracleAliceStrategy.toAliceStrategy_transition]
  dsimp only [sqrtSpaceOracleStrategy]
  simp only [decSqrtState_enc, hrem, ↓reduceIte]
  congr 1
  congr 1
  simp only [hmiss, ↓reduceIte]

/-- Transport `sqrtSimFails` across equal sets `V₁ = V₂` and pointwise-equal data. -/
private theorem sqrtSimFails_transport {N : ℕ} (K : ℕ) (B : BobStrategy N) (m R : ℕ)
    (hist : List (Fin N)) {V₁ V₂ : Finset (Fin N)} (hV : V₁ = V₂)
    (w₁ : V₁) (w₂ : V₂) (hw : w₁.1 = w₂.1)
    (M₁ : TauCeti.PerfectMatching (V₁.erase w₁.1 : Finset (Fin N)))
    (M₂ : TauCeti.PerfectMatching (V₂.erase w₂.1 : Finset (Fin N)))
    (hM : ∀ z (h1 : z ∈ V₁.erase w₁.1) (h2 : z ∈ V₂.erase w₂.1),
      (M₁.val ⟨z, h1⟩).1 = (M₂.val ⟨z, h2⟩).1)
    (Y₁ : Fin R ↪ V₁) (Y₂ : Fin R ↪ V₂) (hY : ∀ t, (Y₁ t).1 = (Y₂ t).1) :
    sqrtSimFails K B m V₁ hist w₁ M₁ Y₁ = sqrtSimFails K B m V₂ hist w₂ M₂ Y₂ := by
  subst hV
  have hw' : w₁ = w₂ := Subtype.ext hw
  subst hw'
  have hM' : M₁ = M₂ := by
    apply Subtype.ext
    apply Equiv.ext
    intro ⟨z, hz⟩
    exact Subtype.ext (hM z hz hz)
  have hY' : Y₁ = Y₂ := by
    ext t
    exact congrArg Fin.val (hY t)
  rw [hM', hY']

private theorem sqrtSimFails_succ_hit_zero {N : ℕ} (K : ℕ) (B : BobStrategy N) (m : ℕ)
    (U : Finset (Fin N)) (hist : List (Fin N)) (w : U)
    (M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)))
    {R : ℕ} (X : Fin R ↪ U)
    (hstop : ¬ 2 * (m + 1) ≤ K) (hbU : B hist ∈ U) (hbw : B hist = w.1)
    {X₁ : Fin 0 ↪ (U.erase (B hist) : Finset (Fin N))}
    (hdel : delElem ⟨B hist, hbU⟩ X = ⟨0, X₁⟩) :
    sqrtSimFails K B (m + 1) U hist w M_rest X = true :=
  sqrtSimFails_succ_hit_zero_eq K B m U hist w M_rest X hstop hbU hbw hdel

private theorem sqrtSimFails_succ_hit_succ {N : ℕ} (K : ℕ) (B : BobStrategy N) (m : ℕ)
    (U : Finset (Fin N)) (hist : List (Fin N)) (w : U)
    (M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)))
    {R R₂ : ℕ} (X : Fin R ↪ U)
    (hstop : ¬ 2 * (m + 1) ≤ K) (hbU : B hist ∈ U) (hbw : B hist = w.1)
    {X₁ : Fin (R₂ + 1) ↪ (U.erase (B hist) : Finset (Fin N))}
    (hdel : delElem ⟨B hist, hbU⟩ X = ⟨R₂ + 1, X₁⟩)
    {V : Finset (Fin N)} (hV : V = (U.erase (B hist)).erase (embHeadTail X₁).1.1)
    (w' : V)
    (hw' : w'.1 = (M_rest.val ⟨(embHeadTail X₁).1.1, by
      rw [← hbw]; exact (embHeadTail X₁).1.2⟩).1)
    (M' : TauCeti.PerfectMatching (V.erase w'.1 : Finset (Fin N)))
    (hM' : ∀ z (h1 : z ∈ V.erase w'.1) (h2 : z ∈ U.erase w.1),
      (M'.val ⟨z, h1⟩).1 = (M_rest.val ⟨z, h2⟩).1)
    (X' : Fin R₂ ↪ V) (hX' : ∀ t, (X' t).1 = ((embHeadTail X₁).2 t).1) :
    sqrtSimFails K B (m + 1) U hist w M_rest X =
      sqrtSimFails K B m V (hist ++ [B hist] ++ [(embHeadTail X₁).1.1]) w' M' X' := by
  rcases w with ⟨w_val, hw_mem⟩
  dsimp only at hbw M_rest hw' hM'
  subst hbw
  rw [sqrtSimFails_succ_hit_succ_eq K B m U hist hbU M_rest X hstop hdel]
  refine sqrtSimFails_transport K B m R₂ _ hV.symm _ w' ?_ _ M' ?_ _ X' ?_
  · exact (pmDecompSubset_fst _ M_rest).trans hw'.symm
  · intro z h1 h2
    have hz_in : z ∈ U.erase (B hist) := (mem_erase.mp (mem_erase.mp h1).2).2
    exact (pmDecompSubset_snd_val _ M_rest ⟨z, h1⟩).trans (hM' z h2 hz_in).symm
  · intro t; exact (hX' t).symm

private theorem sqrtSimFails_succ_miss {N : ℕ} (K : ℕ) (B : BobStrategy N) (m : ℕ)
    (U : Finset (Fin N)) (hist : List (Fin N)) (w : U)
    (M_rest : TauCeti.PerfectMatching (U.erase w.1 : Finset (Fin N)))
    {R : ℕ} (X : Fin R ↪ U)
    (hstop : ¬ 2 * (m + 1) ≤ K) (hbU : B hist ∈ U) (hbw : B hist ≠ w.1)
    {V : Finset (Fin N)}
    (hV : V = (U.erase (B hist)).erase
      (pmDecompSubset ⟨B hist, mem_erase.mpr ⟨hbw, hbU⟩⟩ M_rest).1.1)
    (w' : V) (hw' : w'.1 = w.1)
    (M' : TauCeti.PerfectMatching (V.erase w'.1 : Finset (Fin N)))
    (hM' : ∀ z (h1 : z ∈ V.erase w'.1) (h2 : z ∈ U.erase w.1),
      (M'.val ⟨z, h1⟩).1 = (M_rest.val ⟨z, h2⟩).1)
    (X' : Fin (delElem
      ⟨(pmDecompSubset ⟨B hist, mem_erase.mpr ⟨hbw, hbU⟩⟩ M_rest).1.1,
        mem_erase.mpr
          ⟨(mem_erase.mp (pmDecompSubset ⟨B hist, mem_erase.mpr ⟨hbw, hbU⟩⟩ M_rest).1.2).1,
            (mem_erase.mp
              (mem_erase.mp (pmDecompSubset ⟨B hist, mem_erase.mpr ⟨hbw, hbU⟩⟩ M_rest).1.2).2).2⟩⟩
      (delElem ⟨B hist, hbU⟩ X).2).1 ↪ V)
    (hX' : ∀ t, (X' t).1 = ((delElem
      ⟨(pmDecompSubset ⟨B hist, mem_erase.mpr ⟨hbw, hbU⟩⟩ M_rest).1.1,
        mem_erase.mpr
          ⟨(mem_erase.mp (pmDecompSubset ⟨B hist, mem_erase.mpr ⟨hbw, hbU⟩⟩ M_rest).1.2).1,
            (mem_erase.mp
              (mem_erase.mp (pmDecompSubset ⟨B hist, mem_erase.mpr ⟨hbw, hbU⟩⟩ M_rest).1.2).2).2⟩⟩
      (delElem ⟨B hist, hbU⟩ X).2).2 t).1) :
    sqrtSimFails K B (m + 1) U hist w M_rest X =
      sqrtSimFails K B m V
        (hist ++ [B hist] ++ [(pmDecompSubset ⟨B hist, mem_erase.mpr ⟨hbw, hbU⟩⟩ M_rest).1.1])
        w' M' X' := by
  rw [sqrtSimFails_succ_miss_eq K B m U hist w M_rest X hstop hbU hbw]
  dsimp only
  refine sqrtSimFails_transport K B m _ _ hV.symm _ w' hw'.symm _ M' ?_ _ X' ?_
  · intro z h1 h2
    rw [TauCeti.PerfectMatching.congr_val_apply, eraseRotateEquiv_apply_val]
    have hz_in : z ∈ U.erase w.1 := by
      have ha := mem_erase.mp h1
      have hb' := mem_erase.mp ha.2
      have hc := mem_erase.mp hb'.2
      exact mem_erase.mpr ⟨ha.1, hc.2⟩
    refine (pmDecompSubset_snd_val _ M_rest _).trans ?_
    have hval : ((eraseRotateEquiv U w.1 (B hist) _).symm ⟨z, h1⟩).1 = z :=
      eraseRotateEquiv_symm_apply_val U w.1 (B hist) _ ⟨z, h1⟩
    exact (congrArg (fun u => (M_rest.val u).1) (Subtype.ext hval)).trans (hM' z h2 hz_in).symm
  · intro t; exact (hX' t).symm

/-- Equivalence between `V₁.erase w` and `V₂.erase w` given `hV : V₁ = V₂`. -/
private def eraseCastEquiv {N : ℕ} {V₁ V₂ : Finset (Fin N)} (hV : V₁ = V₂) (w : Fin N) :
    (V₁.erase w : Finset (Fin N)) ≃ (V₂.erase w : Finset (Fin N)) where
  toFun z := ⟨z.1, by rw [← hV]; exact z.2⟩
  invFun z := ⟨z.1, by rw [hV]; exact z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- State invariant for `sqrtSpaceOracleStrategy`: `s.tuple = ω`, `s.used` tracks membership in
`said`, `s.ps` tracks the first `sqrtK N` power sums of `said` modulo `q = bertrandPrime N hN`,
and `s.nextMove ∉ said`. -/
private def SqrtStateInv {N : ℕ} (hN : 0 < N) (ω : Fin (sqrtR N) ↪ Fin N)
    (said : Finset (Fin N)) (s : SqrtState N hN) : Prop :=
  s.tuple = ω ∧
  (∀ i : Fin (sqrtR N), s.used i = decide (ω i ∈ said)) ∧
  (∀ j : Fin (sqrtK N), s.ps j = ∑ x ∈ said, (x.val : ZMod (bertrandPrime N hN)) ^ (j.val + 1)) ∧
  s.nextMove ∉ said

/-- Update step for `s.used` and `s.ps` when `a ∉ said` and `b ∉ insert a said`. -/
private theorem sqrtStateInv_update {N : ℕ} (hN : 0 < N) (ω : Fin (sqrtR N) ↪ Fin N)
    {said : Finset (Fin N)} {s : SqrtState N hN} (hinv : SqrtStateInv hN ω said s)
    {b : Fin N} (hb : b ∉ insert s.nextMove said) :
    let a := s.nextMove
    let said' := insert b (insert a said)
    let q := bertrandPrime N hN
    (∀ i : Fin (sqrtR N),
      (s.used i || decide (s.tuple i = a) || decide (s.tuple i = b)) = decide (ω i ∈ said')) ∧
    (∀ j : Fin (sqrtK N),
      s.ps j + (a.val : ZMod q) ^ (j.val + 1) + (b.val : ZMod q) ^ (j.val + 1) =
        ∑ x ∈ said', (x.val : ZMod q) ^ (j.val + 1)) := by
  intro a said' q
  obtain ⟨htup, hused, hps, ha⟩ := hinv
  refine ⟨?_, ?_⟩
  · intro i
    rw [hused i, htup]
    by_cases h1 : ω i ∈ said <;> by_cases h2 : ω i = a <;> by_cases h3 : ω i = b <;>
      simp [said', h1, h2, h3]
  · intro j
    rw [hps j, sum_insert hb, sum_insert ha]
    ring

/-- Once `N - said.card ≤ sqrtK N` (recovery phase), `sqrtSpaceOracleStrategy` NEVER loses! -/
private theorem sqrtRecovery_ne_aliceLost {N : ℕ} (hN : 0 < N)
    (M : TauCeti.PerfectMatching (Fin N)) (ω : Fin (sqrtR N) ↪ Fin N) (B : BobStrategy N) :
    ∀ (k r₀ : ℕ) (hist : List (Fin N)) (said : Finset (Fin N)) (s : SqrtState N hN),
      said.card = 2 * r₀ →
      said.card + 2 * k = N →
      N - said.card ≤ sqrtK N →
      SqrtStateInv hN ω said s →
      playRoundsFrom ((sqrtSpaceOracleStrategy N hN).toAliceStrategy M ω) B r₀ k
        (.ongoing hist said (encSqrtState N hN s)) ≠ .aliceLost
  | 0, _, _, _, _, _, _, _, _ => by
    simp [playRoundsFrom_zero]
  | k + 1, r₀, hist, said, s, hcard, htot, hrec, hinv => by
    rw [playRoundsFrom_succ_left]
    simp only [playRound_ongoing, sqrtSpace_move_enc]
    have hne0 : said.card ≠ N := by omega
    have ha : s.nextMove ∉ said := hinv.2.2.2
    have hcard1 : (insert s.nextMove said).card = said.card + 1 := card_insert_of_notMem ha
    have hne1 : (insert s.nextMove said).card ≠ N := by omega
    simp only [hne0, ha, ↓reduceIte, hne1]
    set b := B (hist ++ [s.nextMove])
    by_cases hb : b ∈ insert s.nextMove said
    · simp only [hb, ↓reduceIte, playRoundsFrom_bobLost]
      simp
    · simp only [hb, ↓reduceIte]
      set said' := insert b (insert s.nextMove said)
      have hcard' : said'.card = 2 * (r₀ + 1) := by
        rw [card_insert_of_notMem hb, hcard1]; omega
      have hrem_le : N - (2 * r₀ + 2) ≤ sqrtK N := by omega
      obtain ⟨hused', hps'⟩ := sqrtStateInv_update hN ω hinv hb
      rcases k with _ | k'
      · simp [playRoundsFrom_zero]
      · have hprime : Fact (bertrandPrime N hN).Prime := ⟨bertrandPrime_prime N hN⟩
        have hq_gt : N < bertrandPrime N hN := lt_bertrandPrime N hN
        have hUcard : (univ \ said').card = N - (2 * r₀ + 2) := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard']
          omega
        set q := bertrandPrime N hN
        set ps' : Fin (sqrtK N) → ZMod q := fun j =>
          s.ps j + (s.nextMove.val : ZMod q) ^ (j.val + 1) + (b.val : ZMod q) ^ (j.val + 1)
        set U_rec := recoverFromPowerSums N q (N - (2 * r₀ + 2)) fun j =>
          if h : 1 ≤ j ∧ j ≤ sqrtK N then
            (∑ x : Fin N, (x.val : ZMod q) ^ j) - ps' ⟨j - 1, by omega⟩
          else 0
        have hU_rec_eq : U_rec = univ \ said' := by
          apply recoverFromPowerSums_eq hq_gt hUcard
          intro j hj1 hjle
          have hjK : j ≤ sqrtK N := hjle.trans hrem_le
          rw [dite_eq_left ⟨hj1, hjK⟩]
          have hps_j := hps' ⟨j - 1, by omega⟩
          have hj_eq : j - 1 + 1 = j := by omega
          dsimp only [ps']
          rw [hps_j, hj_eq]
          have hsplit : (∑ x ∈ univ \ said', (x.val : ZMod q) ^ j) +
              (∑ x ∈ said', (x.val : ZMod q) ^ j) = ∑ x : Fin N, (x.val : ZMod q) ^ j := by
            rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ _)]
          exact (eq_sub_of_add_eq hsplit).symm
        have hU_rec_ne : U_rec.Nonempty := by
          rw [hU_rec_eq, ← card_pos, hUcard]
          omega
        have hmin_not : U_rec.min' hU_rec_ne ∉ said' := by
          have hmem : U_rec.min' hU_rec_ne ∈ univ \ said' := hU_rec_eq ▸ min'_mem U_rec hU_rec_ne
          exact (mem_sdiff.mp hmem).2
        have hst_eq := sqrtSpace_transition_enc_rec hN M ω b s (2 * r₀ + 2) hrem_le
        dsimp only at hst_eq
        have hinv' : SqrtStateInv hN ω said'
            { tuple := s.tuple
              used := fun i =>
                s.used i || decide (s.tuple i = s.nextMove) || decide (s.tuple i = b)
              ps := ps'
              nextMove := if hne : U_rec.Nonempty then U_rec.min' hne else s.nextMove } := by
          refine ⟨hinv.1, hused', hps', ?_⟩
          simp only [hU_rec_ne, ↓reduceDIte]
          exact hmin_not
        rw [hst_eq]
        exact sqrtRecovery_ne_aliceLost hN M ω B (k' + 1) (r₀ + 1)
          (hist ++ [s.nextMove] ++ [b]) said' _ hcard' (by omega) (by omega) hinv'

/-- Order-preserving correspondence between an embedding `X : Fin R ↪ U` and the unused elements
of `ω : Fin r ↪ Fin N` inside `U`. -/
private def EmbedsUnused {N r R : ℕ} (ω : Fin r ↪ Fin N) (U : Finset (Fin N))
    (X : Fin R ↪ U) : Prop :=
  (∀ i : Fin r, ω i ∈ U ↔ ∃ t : Fin R, (X t).1 = ω i) ∧
  (∀ t : Fin R, ∃ i : Fin r, ω i = (X t).1) ∧
  (∀ (t₁ t₂ : Fin R) (i₁ i₂ : Fin r),
    ω i₁ = (X t₁).1 → ω i₂ = (X t₂).1 → (t₁ < t₂ ↔ i₁ < i₂))

private theorem delElem_embedsUnused {N r R : ℕ} {ω : Fin r ↪ Fin N} {U : Finset (Fin N)}
    {X : Fin R ↪ U} (hX : EmbedsUnused ω U X) (b : U) :
    EmbedsUnused ω (U.erase b.1) (delElem b X).2 := by
  classical
  obtain ⟨hmem, hrange, hord⟩ := hX
  change (fun p : (Σ R' : ℕ, Fin R' ↪ (U.erase b.1 : Finset (Fin N))) =>
    EmbedsUnused ω (U.erase b.1) p.2) (delElem b X)
  by_cases hhit : ∃ j : Fin R, X j = b
  · set j := Classical.choose hhit
    have hj : X j = b := Classical.choose_spec hhit
    have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 j
    rw [delElem_eq_of_exists b X hhit]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [mem_erase]
      constructor
      · rintro ⟨hne, hiU⟩
        rcases (hmem i).mp hiU with ⟨t, ht⟩
        have htj : t ≠ j := fun h => hne (by rw [← ht, h, hj])
        let t_c : Fin ((R - 1) + 1) := t.cast (Nat.sub_add_cancel hR).symm
        let j_c : Fin ((R - 1) + 1) := j.cast (Nat.sub_add_cancel hR).symm
        have hne_c : t_c ≠ j_c := fun h => htj (by
          have := congrArg (Fin.cast (Nat.sub_add_cancel hR)) h
          simpa [t_c, j_c] using this)
        rcases Fin.exists_succAbove_eq hne_c with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        change (X (Fin.cast (Nat.sub_add_cancel hR) (j_c.succAbove u))).1 = ω i
        have heq : Fin.cast (Nat.sub_add_cancel hR) (j_c.succAbove u) = t := by
          rw [hu]; simp [t_c]
        rw [heq, ht]
      · rintro ⟨u, hu⟩
        let t' : Fin R := Fin.cast (Nat.sub_add_cancel hR)
          ((j.cast (Nat.sub_add_cancel hR).symm).succAbove u)
        have hne : X t' ≠ b := by
          intro h
          have ht'j : t' = j := X.injective (h.trans hj.symm)
          have hcast := congrArg (Fin.cast (Nat.sub_add_cancel hR).symm) ht'j
          simp [t'] at hcast
        exact ⟨fun hv => hne (Subtype.ext (hu.trans hv)), hu ▸ (X t').2⟩
    · intro u
      exact hrange _
    · intro u₁ u₂ i₁ i₂ h1 h2
      have hord' := hord _ _ i₁ i₂ h1 h2
      rw [← hord']
      simp only [Fin.lt_def, Fin.val_cast]
      exact (Fin.strictMono_succAbove _).lt_iff_lt.symm
  · rw [delElem_eq_of_not_exists b X hhit]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [mem_erase]
      constructor
      · rintro ⟨_, hiU⟩
        exact (hmem i).mp hiU
      · rintro ⟨t, ht⟩
        exact ⟨fun hv => hhit ⟨t, Subtype.ext (ht.trans hv)⟩, ht ▸ (X t).2⟩
    · intro t; exact hrange t
    · intro t₁ t₂ i₁ i₂ h1 h2; exact hord t₁ t₂ i₁ i₂ h1 h2

private theorem embHeadTail_embedsUnused {N r R : ℕ} {ω : Fin r ↪ Fin N} {U : Finset (Fin N)}
    {X : Fin (R + 1) ↪ U} (hX : EmbedsUnused ω U X) :
    EmbedsUnused ω (U.erase (embHeadTail X).1.1) (embHeadTail X).2 := by
  obtain ⟨hmem, hrange, hord⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [mem_erase]
    constructor
    · rintro ⟨hne, hiU⟩
      rcases (hmem i).mp hiU with ⟨t, ht⟩
      refine Fin.cases (fun h0 => absurd h0.symm hne) (fun u hu => ⟨u, hu⟩) t ht
    · rintro ⟨u, hu⟩
      rw [embHeadTail_snd_val] at hu
      rw [embHeadTail_fst]
      exact ⟨fun hv => Fin.succ_ne_zero u (X.injective (Subtype.ext (hu.trans hv))),
        hu ▸ (X u.succ).2⟩
  · intro u; exact hrange u.succ
  · intro u₁ u₂ i₁ i₂ h1 h2
    have h := hord u₁.succ u₂.succ i₁ i₂ h1 h2
    rw [← h]
    exact Fin.succ_lt_succ_iff.symm

private theorem embHeadTail_head_eq_min' {N r R : ℕ} {ω : Fin r ↪ Fin N} {U : Finset (Fin N)}
    {X : Fin (R + 1) ↪ U} (hX : EmbedsUnused ω U X)
    {avail : Finset (Fin r)} (havail : avail = univ.filter fun i => decide (ω i ∈ U) = true) :
    ∃ hne : avail.Nonempty, (embHeadTail X).1.1 = ω (avail.min' hne) := by
  obtain ⟨hmem, hrange, hord⟩ := hX
  rcases hrange 0 with ⟨i₀, hi₀⟩
  have hi₀_mem : i₀ ∈ avail := by
    rw [havail, mem_filter]
    exact ⟨mem_univ _, by simp [hi₀, (X 0).2]⟩
  have hne : avail.Nonempty := ⟨i₀, hi₀_mem⟩
  refine ⟨hne, ?_⟩
  have hle : avail.min' hne ≤ i₀ := min'_le avail i₀ hi₀_mem
  have hmin_mem : ω (avail.min' hne) ∈ U := by
    have hm : avail.min' hne ∈ univ.filter fun i => decide (ω i ∈ U) = true := by
      rw [← havail]
      exact min'_mem avail hne
    simpa using (mem_filter.mp hm).2
  rcases (hmem (avail.min' hne)).mp hmin_mem with ⟨t, ht⟩
  have hge : i₀ ≤ avail.min' hne := by
    by_contra hlt
    push Not at hlt
    have htlt := (hord t 0 (avail.min' hne) i₀ ht.symm hi₀).mpr hlt
    exact (Fin.not_lt_zero t) htlt
  have heq : avail.min' hne = i₀ := le_antisymm hle hge
  rw [heq, hi₀]
  rfl

/-- Matching-phase bridge: if `playRoundsFrom` of `sqrtSpaceOracleStrategy` reaches `.aliceLost`,
then `sqrtSimFails` returns `true`! -/
private theorem sqrtMatching_implies_fails {N : ℕ} (hN : 0 < N)
    (M : TauCeti.PerfectMatching (Fin N)) (ω : Fin (sqrtR N) ↪ Fin N) (B : BobStrategy N) :
    ∀ (m r₀ : ℕ) (hist : List (Fin N)) (said : Finset (Fin N)) (s : SqrtState N hN)
      (w : (univ \ insert s.nextMove said : Finset (Fin N)))
      (M_rest : TauCeti.PerfectMatching
        (((univ \ insert s.nextMove said).erase w.1 : Finset (Fin N))))
      {R : ℕ} (X : Fin R ↪ (univ \ insert s.nextMove said : Finset (Fin N))),
      said.card = 2 * r₀ →
      said.card + (2 * m + 2) = N →
      SqrtStateInv hN ω said s →
      EmbedsUnused ω (univ \ insert s.nextMove said) X →
      (∃ i : Fin (sqrtR N), ω i = M.val w.1 ∧ ω i ∈ insert s.nextMove said) →
      (∀ z : ((univ \ insert s.nextMove said).erase w.1 : Finset (Fin N)),
        (M_rest.val z).1 = M.val z.1) →
      playRoundsFrom ((sqrtSpaceOracleStrategy N hN).toAliceStrategy M ω) B r₀ (m + 1)
        (.ongoing hist said (encSqrtState N hN s)) = .aliceLost →
      sqrtSimFails (sqrtK N) B m (univ \ insert s.nextMove said) (hist ++ [s.nextMove])
        w M_rest X = true
  | 0, _, hist, said, s, _, _, _, _, hcard, htot, hinv, _, _, _, hlost => by
    rw [playRoundsFrom_succ_left, playRoundsFrom_zero] at hlost
    simp only [playRound_ongoing, sqrtSpace_move_enc] at hlost
    have hne0 : said.card ≠ N := by omega
    have ha : s.nextMove ∉ said := hinv.2.2.2
    have hcard1 : (insert s.nextMove said).card = said.card + 1 := card_insert_of_notMem ha
    have hne1 : (insert s.nextMove said).card ≠ N := by omega
    simp only [hne0, ha, ↓reduceIte, hne1] at hlost
    split_ifs at hlost
  | m + 1, r₀, hist, said, s, w, M_rest, R, X, hcard, htot, hinv, hX, hw_part, hM_eq, hlost => by
    let a := s.nextMove
    let said₁ := insert a said
    let U := univ \ said₁
    have ha : a ∉ said := hinv.2.2.2
    have hcard1 : said₁.card = said.card + 1 := card_insert_of_notMem ha
    rw [playRoundsFrom_succ_left] at hlost
    simp only [playRound_ongoing, sqrtSpace_move_enc] at hlost
    have hne0 : said.card ≠ N := by omega
    have hne1 : said₁.card ≠ N := by omega
    simp only [hne0, show s.nextMove ∉ said from ha, ↓reduceIte,
      show (insert s.nextMove said).card ≠ N from hne1] at hlost
    let b := B (hist ++ [a])
    by_cases hb : b ∈ said₁
    · simp only [show B (hist ++ [s.nextMove]) ∈ insert s.nextMove said from hb, ↓reduceIte,
        playRoundsFrom_bobLost] at hlost
      cases hlost
    simp only [show B (hist ++ [s.nextMove]) ∉ insert s.nextMove said from hb, ↓reduceIte] at hlost
    have hbU : b ∈ U := mem_sdiff.mpr ⟨mem_univ b, hb⟩
    let said' := insert b said₁
    have hcard' : said'.card = 2 * (r₀ + 1) := by
      rw [card_insert_of_notMem hb, hcard1]; omega
    obtain ⟨hused', hps'⟩ := sqrtStateInv_update hN ω hinv hb
    -- If `2 * (m + 1) ≤ sqrtK N`, Alice enters recovery mode and CANNOT lose!
    by_cases hstop : 2 * (m + 1) ≤ sqrtK N
    · exfalso
      have hrem_le : N - (2 * r₀ + 2) ≤ sqrtK N := by omega
      have hprime : Fact (bertrandPrime N hN).Prime := ⟨bertrandPrime_prime N hN⟩
      have hq_gt : N < bertrandPrime N hN := lt_bertrandPrime N hN
      have hUcard : (univ \ said').card = N - (2 * r₀ + 2) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard']
        omega
      set q := bertrandPrime N hN
      set ps' : Fin (sqrtK N) → ZMod q := fun j =>
        s.ps j + (a.val : ZMod q) ^ (j.val + 1) + (b.val : ZMod q) ^ (j.val + 1)
      set U_rec := recoverFromPowerSums N q (N - (2 * r₀ + 2)) fun j =>
        if h : 1 ≤ j ∧ j ≤ sqrtK N then
          (∑ x : Fin N, (x.val : ZMod q) ^ j) - ps' ⟨j - 1, by omega⟩
        else 0
      have hU_rec_eq : U_rec = univ \ said' := by
        apply recoverFromPowerSums_eq hq_gt hUcard
        intro j hj1 hjle
        have hjK : j ≤ sqrtK N := hjle.trans hrem_le
        rw [dite_eq_left ⟨hj1, hjK⟩]
        have hps_j := hps' ⟨j - 1, by omega⟩
        have hj_eq : j - 1 + 1 = j := by omega
        dsimp only [ps']
        rw [hps_j, hj_eq]
        have hsplit : (∑ x ∈ univ \ said', (x.val : ZMod q) ^ j) +
            (∑ x ∈ said', (x.val : ZMod q) ^ j) = ∑ x : Fin N, (x.val : ZMod q) ^ j := by
          rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ _)]
        exact (eq_sub_of_add_eq hsplit).symm
      have hU_rec_ne : U_rec.Nonempty := by
        rw [hU_rec_eq, ← card_pos, hUcard]
        omega
      have hmin_not : U_rec.min' hU_rec_ne ∉ said' := by
        have hmem : U_rec.min' hU_rec_ne ∈ univ \ said' := hU_rec_eq ▸ min'_mem U_rec hU_rec_ne
        exact (mem_sdiff.mp hmem).2
      have hst_eq := sqrtSpace_transition_enc_rec hN M ω b s (2 * r₀ + 2) hrem_le
      dsimp only at hst_eq
      have hinv' : SqrtStateInv hN ω said'
          { tuple := s.tuple
            used := fun i => s.used i || decide (s.tuple i = a) || decide (s.tuple i = b)
            ps := ps'
            nextMove := if hne : U_rec.Nonempty then U_rec.min' hne else a } := by
        refine ⟨hinv.1, hused', hps', ?_⟩
        simp only [hU_rec_ne, ↓reduceDIte]
        exact hmin_not
      rw [hst_eq] at hlost
      exact sqrtRecovery_ne_aliceLost hN M ω B (m + 1) (r₀ + 1)
        (hist ++ [a] ++ [b]) said' _ hcard' (by omega) (by omega) hinv' hlost
    -- Otherwise `¬ (2 * (m + 1) ≤ sqrtK N)`: Alice stays in matching mode!
    have hnotrem : ¬ N - (2 * r₀ + 2) ≤ sqrtK N := by omega
    let used' := sqrtNextUsed s b
    let ps' := sqrtNextPs s b
    by_cases hbw : b = w.1
    · -- **Case `b = w.1`**: `M.val b = M.val w.1` IS in `ω` and marked `used'`!
      have hhit_ex : ∃ i : Fin (sqrtR N), s.tuple i = M.val b ∧ used' i = true := by
        rcases hw_part with ⟨i, hi_eq, hi_mem⟩
        refine ⟨i, (congrFun hinv.1 i).trans (hi_eq.trans (congrArg M.val hbw.symm)), ?_⟩
        dsimp only [used', sqrtNextUsed]
        rw [hused' i]
        exact decide_eq_true (mem_insert_of_mem hi_mem)
      have hdel_inv := delElem_embedsUnused hX ⟨b, hbU⟩
      have hU_er_eq : U.erase b = univ \ said' := by
        ext z
        simp only [U, said', mem_erase, mem_sdiff, mem_univ, true_and, mem_insert, not_or]
      cases hdel_eq : delElem ⟨b, hbU⟩ X with
      | mk R₁ X₁ =>
        rw [hdel_eq] at hdel_inv
        cases R₁ with
        | zero =>
          exact sqrtSimFails_succ_hit_zero (sqrtK N) B m U (hist ++ [a]) w M_rest X
            hstop hbU hbw hdel_eq
        | succ R₂ =>
          set ht := embHeadTail X₁
          set x := ht.1
          set X₂ := ht.2
          have hx_not : x.1 ∉ said' := by
            have hx_mem : x.1 ∈ univ \ said' := hU_er_eq ▸ x.2
            exact (mem_sdiff.mp hx_mem).2
          have havail_eq : (univ.filter fun i : Fin (sqrtR N) => used' i = false) =
              univ.filter fun i : Fin (sqrtR N) => decide (ω i ∈ U.erase b) = true := by
            ext i
            simp only [mem_filter, mem_univ, true_and, used', a, hused' i, hU_er_eq, mem_sdiff,
              said', said₁, decide_eq_false_iff_not, decide_eq_true_eq]
          obtain ⟨hne_av, hx_eq_min⟩ := embHeadTail_head_eq_min' hdel_inv havail_eq
          have hst_eq := sqrtSpace_transition_enc_match_hit hN M ω b s (2 * r₀ + 2) hnotrem hhit_ex
          dsimp only at hst_eq
          rw [hst_eq] at hlost
          have hnm_eq : (if hne : ((univ : Finset (Fin (sqrtR N))).filter
              fun i => used' i = false).Nonempty then
              s.tuple (((univ : Finset (Fin (sqrtR N))).filter fun i => used' i = false).min' hne)
            else a) = x.1 := by
            simp only [hne_av, ↓reduceDIte, hinv.1, ← hx_eq_min]
            rfl
          set s' : SqrtState N hN :=
            { tuple := s.tuple, used := used', ps := ps', nextMove := x.1 }
          have hs'_eq : SqrtState.mk s.tuple used' ps'
              (if hne : ((univ : Finset (Fin (sqrtR N))).filter
                fun i => used' i = false).Nonempty then
                s.tuple (((univ : Finset (Fin (sqrtR N))).filter fun i => used' i = false).min' hne)
              else a) = s' := by
            simp only [s', hnm_eq]
          rw [hs'_eq] at hlost
          have hinv' : SqrtStateInv hN ω said' s' := ⟨hinv.1, hused', hps', hx_not⟩
          have hU'_eq : univ \ insert s'.nextMove said' = (U.erase b).erase x.1 := by
            ext z
            simp only [s', U, said', mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, not_or]
          have hUw : U.erase w.1 = U.erase b := by rw [hbw]
          let x_in : (U.erase w.1 : Finset (Fin N)) := ⟨x.1, hUw.symm ▸ x.2⟩
          let dec := pmDecompSubset x_in M_rest
          let w'_sub := dec.1
          have hw'mem : w'_sub.1 ∈ (U.erase b).erase x.1 := by
            have h := mem_erase.mp w'_sub.2
            exact mem_erase.mpr ⟨h.1, by rw [← hUw]; exact h.2⟩
          let w' : ((U.erase b).erase x.1 : Finset (Fin N)) := ⟨w'_sub.1, hw'mem⟩
          let M_sub := dec.2
          let e_rot : (((U.erase w.1).erase x.1).erase w'_sub.1 : Finset (Fin N)) ≃
              (((U.erase b).erase x.1).erase w'.1 : Finset (Fin N)) :=
            { toFun := fun z => ⟨z.1, by
                have h1 := mem_erase.mp z.2
                have h2 := mem_erase.mp h1.2
                have h3 := mem_erase.mp h2.2
                exact mem_erase.mpr ⟨h1.1, mem_erase.mpr ⟨h2.1,
                  mem_erase.mpr ⟨fun h => h3.1 (h.trans hbw), h3.2⟩⟩⟩⟩
              invFun := fun z => ⟨z.1, by
                have h1 := mem_erase.mp z.2
                have h2 := mem_erase.mp h1.2
                have h3 := mem_erase.mp h2.2
                exact mem_erase.mpr ⟨h1.1, mem_erase.mpr ⟨h2.1,
                  mem_erase.mpr ⟨fun h => h3.1 (h.trans hbw.symm), h3.2⟩⟩⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          have hX₂_inv : EmbedsUnused ω ((U.erase b).erase x.1) X₂ :=
            embHeadTail_embedsUnused hdel_inv
          have hw'_part :
              ∃ i : Fin (sqrtR N), ω i = M.val w'.1 ∧ ω i ∈ insert s'.nextMove said' := by
            refine ⟨(univ.filter fun i => used' i = false).min' hne_av, ?_, ?_⟩
            · rw [← hx_eq_min]
              have hm1 : w'.1 = M.val x.1 := (pmDecompSubset_fst x_in M_rest).trans (hM_eq x_in)
              rw [hm1, M.property.apply_apply]
            · rw [← hx_eq_min]; exact mem_insert_self x.1 said'
          have hM'_eq_rest : ∀ z (h1 : z ∈ ((U.erase b).erase x.1).erase w'.1)
              (h2 : z ∈ U.erase w.1),
              ((TauCeti.PerfectMatching.congr e_rot M_sub).val ⟨z, h1⟩).1 =
                (M_rest.val ⟨z, h2⟩).1 := by
            intro z h1 h2
            simp only [TauCeti.PerfectMatching.congr_val_apply, e_rot, Equiv.coe_fn_mk,
              Equiv.coe_fn_symm_mk]
            have hz' : z ∈ ((U.erase w.1).erase x.1).erase w'_sub.1 := by
              have ha' := mem_erase.mp h1
              have hb' := mem_erase.mp ha'.2
              exact mem_erase.mpr ⟨ha'.1, mem_erase.mpr ⟨hb'.1, h2⟩⟩
            exact pmDecompSubset_snd_val x_in M_rest ⟨z, hz'⟩
          let w_ih : (univ \ insert s'.nextMove said' : Finset (Fin N)) :=
            ⟨w'.1, by rw [hU'_eq]; exact w'.2⟩
          let M_ih := TauCeti.PerfectMatching.congr (eraseCastEquiv hU'_eq.symm w'.1)
            (TauCeti.PerfectMatching.congr e_rot M_sub)
          let X_ih : Fin R₂ ↪ (univ \ insert s'.nextMove said' : Finset (Fin N)) :=
            { toFun := fun t => ⟨(X₂ t).1, by rw [hU'_eq]; exact (X₂ t).2⟩
              inj' := fun t₁ t₂ h => by
                dsimp only at h
                exact X₂.injective (Subtype.ext (Subtype.mk.inj h)) }
          have hih := sqrtMatching_implies_fails hN M ω B m (r₀ + 1)
            (hist ++ [a] ++ [b]) said' s' w_ih M_ih X_ih hcard' (by omega) hinv'
            (by
              obtain ⟨hm, hr, ho⟩ := hX₂_inv
              refine ⟨fun i =>
                (by rw [hU'_eq] : ω i ∈ univ \ insert s'.nextMove said' ↔
                  ω i ∈ (U.erase b).erase x.1).trans (hm i), hr, ho⟩)
            hw'_part
            (fun z => by
              dsimp only [M_ih]
              rw [TauCeti.PerfectMatching.congr_val_apply]
              dsimp only [eraseCastEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
              have hz1 : z.1 ∈ ((U.erase b).erase x.1).erase w'.1 :=
                mem_erase.mpr ⟨(mem_erase.mp z.2).1,
                  by rw [← hU'_eq]; exact (mem_erase.mp z.2).2⟩
              have hz2 : z.1 ∈ U.erase w.1 := by
                have ha' := mem_erase.mp (mem_erase.mp (mem_erase.mp hz1).2).2
                exact mem_erase.mpr ⟨fun h => ha'.1 (h.trans hbw.symm), ha'.2⟩
              exact (hM'_eq_rest z.1 hz1 hz2).trans (hM_eq ⟨z.1, hz2⟩))
            hlost
          rw [sqrtSimFails_succ_hit_succ (sqrtK N) B m U (hist ++ [a]) w M_rest X
            hstop hbU hbw hdel_eq hU'_eq w_ih (pmDecompSubset_fst x_in M_rest) M_ih
            (fun z h1 h2 => by
              dsimp only [M_ih]
              rw [TauCeti.PerfectMatching.congr_val_apply]
              dsimp only [eraseCastEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
              have hz1 : z ∈ ((U.erase b).erase x.1).erase w'.1 :=
                mem_erase.mpr ⟨(mem_erase.mp h1).1,
                  by rw [← hU'_eq]; exact (mem_erase.mp h1).2⟩
              exact hM'_eq_rest z hz1 h2)
            X_ih (fun _ => rfl)]
          exact hih
    · -- **Case `b ≠ w.1`**: `M.val b = (M_rest.val b_in).1 ∈ U.erase b`, so NOT marked `used'`!
      let b_in : (U.erase w.1 : Finset (Fin N)) := ⟨b, mem_erase.mpr ⟨hbw, hbU⟩⟩
      let dec := pmDecompSubset b_in M_rest
      let a_sub := dec.1
      have ha_eq_M : a_sub.1 = M.val b := (pmDecompSubset_fst b_in M_rest).trans (hM_eq b_in)
      have ha_ne_b : a_sub.1 ≠ b := (mem_erase.mp a_sub.2).1
      have ha_ne_w : a_sub.1 ≠ w.1 := (mem_erase.mp (mem_erase.mp a_sub.2).2).1
      have haU : a_sub.1 ∈ U := (mem_erase.mp (mem_erase.mp a_sub.2).2).2
      have ha'_not : a_sub.1 ∉ said' := by
        intro hmem
        rcases mem_insert.mp hmem with h1 | h2
        · exact ha_ne_b h1
        · exact (mem_sdiff.mp haU).2 h2
      have hnot_hit : ¬ ∃ i : Fin (sqrtR N), s.tuple i = M.val b ∧ used' i = true := by
        rintro ⟨i, hi_eq, hi_used⟩
        dsimp only [used', sqrtNextUsed] at hi_used
        rw [hused' i, decide_eq_true_eq, ← hinv.1, hi_eq, ← ha_eq_M] at hi_used
        exact ha'_not hi_used
      have hst_eq := sqrtSpace_transition_enc_match_miss hN M ω b s (2 * r₀ + 2) hnotrem hnot_hit
      rw [hst_eq, ← ha_eq_M] at hlost
      set s' : SqrtState N hN :=
        { tuple := s.tuple, used := used', ps := ps', nextMove := a_sub.1 }
      have hinv' : SqrtStateInv hN ω said' s' := ⟨hinv.1, hused', hps', ha'_not⟩
      have hU'_eq : univ \ insert s'.nextMove said' = (U.erase b).erase a_sub.1 := by
        ext z
        simp only [s', U, said', mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, not_or]
      let a_in_Ub : (U.erase b : Finset (Fin N)) := ⟨a_sub.1, mem_erase.mpr ⟨ha_ne_b, haU⟩⟩
      let del1 := delElem ⟨b, hbU⟩ X
      let del2 := delElem a_in_Ub del1.2
      have hX₂_inv : EmbedsUnused ω ((U.erase b).erase a_sub.1) del2.2 :=
        delElem_embedsUnused (delElem_embedsUnused hX ⟨b, hbU⟩) a_in_Ub
      let w' : ((U.erase b).erase a_sub.1 : Finset (Fin N)) :=
        ⟨w.1, mem_erase.mpr ⟨ha_ne_w.symm, mem_erase.mpr ⟨Ne.symm hbw, w.2⟩⟩⟩
      let M' := TauCeti.PerfectMatching.congr (eraseRotateEquiv U w.1 b a_sub.1) dec.2
      have hw'_part : ∃ i : Fin (sqrtR N), ω i = M.val w'.1 ∧ ω i ∈ insert s'.nextMove said' := by
        rcases hw_part with ⟨i, hi_eq, hi_mem⟩
        exact ⟨i, hi_eq, mem_insert_of_mem (mem_insert_of_mem hi_mem)⟩
      have hM'_eq_rest : ∀ z (h1 : z ∈ ((U.erase b).erase a_sub.1).erase w'.1)
          (h2 : z ∈ U.erase w.1),
          (M'.val ⟨z, h1⟩).1 = (M_rest.val ⟨z, h2⟩).1 := by
        intro z h1 h2
        dsimp only [M']
        rw [TauCeti.PerfectMatching.congr_val_apply, eraseRotateEquiv_apply_val]
        exact pmDecompSubset_snd_val b_in M_rest _
      let w_ih : (univ \ insert s'.nextMove said' : Finset (Fin N)) :=
        ⟨w'.1, by rw [hU'_eq]; exact w'.2⟩
      let M_ih := TauCeti.PerfectMatching.congr (eraseCastEquiv hU'_eq.symm w'.1) M'
      let X_ih : Fin del2.1 ↪ (univ \ insert s'.nextMove said' : Finset (Fin N)) :=
        { toFun := fun t => ⟨(del2.2 t).1, by rw [hU'_eq]; exact (del2.2 t).2⟩
          inj' := fun t₁ t₂ h => by
            dsimp only at h
            exact del2.2.injective (Subtype.ext (Subtype.mk.inj h)) }
      have hih := sqrtMatching_implies_fails hN M ω B m (r₀ + 1)
        (hist ++ [a] ++ [b]) said' s' w_ih M_ih X_ih hcard' (by omega) hinv'
        (by
          obtain ⟨hm, hr, ho⟩ := hX₂_inv
          refine ⟨fun i =>
            (by rw [hU'_eq] : ω i ∈ univ \ insert s'.nextMove said' ↔
              ω i ∈ (U.erase b).erase a_sub.1).trans (hm i), hr, ho⟩)
        hw'_part
        (fun z => by
          dsimp only [M_ih]
          rw [TauCeti.PerfectMatching.congr_val_apply]
          dsimp only [eraseCastEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hz1 : z.1 ∈ ((U.erase b).erase a_sub.1).erase w'.1 :=
            mem_erase.mpr ⟨(mem_erase.mp z.2).1,
              by rw [← hU'_eq]; exact (mem_erase.mp z.2).2⟩
          have hz2 : z.1 ∈ U.erase w.1 := by
            have ha' := mem_erase.mp hz1
            have hb' := mem_erase.mp ha'.2
            have hc' := mem_erase.mp hb'.2
            exact mem_erase.mpr ⟨ha'.1, hc'.2⟩
          exact (hM'_eq_rest z.1 hz1 hz2).trans (hM_eq ⟨z.1, hz2⟩))
        hlost
      rw [sqrtSimFails_succ_miss (sqrtK N) B m U (hist ++ [a]) w M_rest X
        hstop hbU hbw hU'_eq w_ih rfl M_ih
        (fun z h1 h2 => by
          dsimp only [M_ih]
          rw [TauCeti.PerfectMatching.congr_val_apply]
          dsimp only [eraseCastEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hz1 : z ∈ ((U.erase b).erase a_sub.1).erase w'.1 :=
            mem_erase.mpr ⟨(mem_erase.mp h1).1,
              by rw [← hU'_eq]; exact (mem_erase.mp h1).2⟩
          exact hM'_eq_rest z hz1 h2)
        X_ih (fun _ => rfl)]
      exact hih

/-! ### Main Theorem 18 -/

/-- Theorem 18: For every even `N > 0`, `sqrtSpaceOracleStrategy N hN` uses
`sqrtSpaceBits N ≤ 17 * √N * (⌈log₂ N⌉)²` bits of memory (`O(√N (log N)²)` space) and wins the
`(1, 1)`-mirror game against every deterministic adaptive strategy `B` of Bob with probability
at least `1 - 2 / N` (`1 - O(1 / N)`). -/
theorem theorem18_sqrt_space_randomized_strategy {N : ℕ} (hN : 0 < N) (heven : Even N) :
    ∀ B : BobStrategy N,
      1 - 2 / (N : ℝ) ≤ (sqrtSpaceOracleStrategy N hN).winProb B := by
  intro B
  rcases heven with ⟨n, hn⟩
  have hn_pos : 0 < n := by omega
  have hN2 : 2 ≤ N := by omega
  set m := n - 1
  have hN_eq : N = 2 * m + 2 := by omega
  have hrounds : (N + 1) / 2 = m + 1 := by omega
  set k := sqrtThresh N
  set K := sqrtK N
  set r := sqrtR N
  have hr_pos : 0 < r := lt_min hN (by omega)
  have hr_leN : r ≤ N := min_le_left _ _
  let := Classical.decEq (TauCeti.PerfectMatching (Fin N))
  let := Classical.decEq (Fin r ↪ Fin N)
  -- Express `winProb = 1 - failCount / totalCount`
  set tot : ℕ := Fintype.card (TauCeti.PerfectMatching (Fin N) × (Fin r ↪ Fin N))
  have htot_eq : tot = (2 * m + 1)‼ * N.descFactorial r := by
    dsimp only [tot]
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    congr 1
    have hcard_fin : Fintype.card (Fin N) = 2 * (m + 1) := by
      rw [Fintype.card_fin]; omega
    have hpm := TauCeti.card_perfectMatching (Fin N) hcard_fin
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rwa [hsub] at hpm
  have htot_pos : 0 < tot := by
    rw [htot_eq]
    exact Nat.mul_pos (Nat.doubleFactorial_pos _) (Nat.descFactorial_pos.mpr hr_leN)
  set failSet := univ.filter fun p : TauCeti.PerfectMatching (Fin N) × (Fin r ↪ Fin N) =>
    playRounds ((sqrtSpaceOracleStrategy N hN).toAliceStrategy p.1 p.2) B ((N + 1) / 2) =
      .aliceLost
  have hwin_eq : (sqrtSpaceOracleStrategy N hN).winProb B =
      1 - (failSet.card : ℝ) / (tot : ℝ) := by
    rw [OracleAliceStrategy.winProb_eq]
    have hadd : (univ.filter fun p : TauCeti.PerfectMatching (Fin N) × (Fin r ↪ Fin N) =>
        playRounds ((sqrtSpaceOracleStrategy N hN).toAliceStrategy p.1 p.2) B ((N + 1) / 2) ≠
          .aliceLost).card + failSet.card = tot := by
      have hcomp := card_filter_add_card_filter_not
        (s := (univ : Finset (TauCeti.PerfectMatching (Fin N) × (Fin r ↪ Fin N))))
        (p := fun p =>
          playRounds ((sqrtSpaceOracleStrategy N hN).toAliceStrategy p.1 p.2) B ((N + 1) / 2) =
            .aliceLost)
      rw [card_univ] at hcomp
      rw [add_comm]
      exact hcomp
    have hcast : ((univ.filter fun p : TauCeti.PerfectMatching (Fin N) × (Fin r ↪ Fin N) =>
        playRounds ((sqrtSpaceOracleStrategy N hN).toAliceStrategy p.1 p.2) B ((N + 1) / 2) ≠
          .aliceLost).card : ℝ) = (tot : ℝ) - (failSet.card : ℝ) := by
      have : ((univ.filter fun p : TauCeti.PerfectMatching (Fin N) × (Fin r ↪ Fin N) =>
          playRounds ((sqrtSpaceOracleStrategy N hN).toAliceStrategy p.1 p.2) B ((N + 1) / 2) ≠
            .aliceLost).card : ℝ) + (failSet.card : ℝ) = (tot : ℝ) := by
        exact_mod_cast hadd
      linarith
    rw [hcast, sub_div, div_self (by exact_mod_cast htot_pos.ne' : (tot : ℝ) ≠ 0)]
  rw [hwin_eq]
  suffices hfail : (failSet.card : ℝ) / (tot : ℝ) ≤ 2 / (N : ℝ) by linarith
  -- Case A: `N ≤ 2 * k + 1` (immediately in recovery phase from round 0, so `failSet = ∅`)
  by_cases hsmall : N ≤ 2 * k + 1
  · have hK_eq : sqrtK N = N := min_eq_right hsmall
    have hempty : failSet = ∅ := by
      ext ⟨M, ω⟩
      simp only [failSet, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rw [hrounds, playRounds_eq_playRoundsFrom]
      have hinit : ((sqrtSpaceOracleStrategy N hN).toAliceStrategy M ω).init =
          encSqrtState N hN
            { tuple := ω, used := fun _ => false, ps := fun _ => 0, nextMove := ω ⟨0, hr_pos⟩ } :=
        rfl
      rw [hinit]
      exact sqrtRecovery_ne_aliceLost hN M ω B (m + 1) 0 [] ∅ _ rfl (by simp [hN_eq]; omega)
        (by rw [card_empty, Nat.sub_zero, hK_eq])
        ⟨rfl, fun _ => rfl, fun _ => by simp, notMem_empty _⟩
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    positivity
  -- Case B: `2 * k + 1 < N`
  have hK_eq : K = 2 * k + 1 := min_eq_left (by omega)
  have hkm : k ≤ m := by omega
  have hlog_pos : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have hk_ge : Nat.sqrt N + 1 ≤ k := by
    dsimp only [k, sqrtThresh]
    exact Nat.le_mul_of_pos_right _ hlog_pos
  have hr_eq : r = Nat.sqrt N + 2 := min_eq_right (by omega)
  set R := r - 1
  have hR_eq : R = Nat.sqrt N + 1 := by omega
  have hR_succ : R + 1 = r := by omega
  -- Decompose `(M, ω)` directly by `x₀ = ω ⟨0, hr_pos⟩`, `pmDecompUniv x₀ M`, and `tail ω`
  let eHead : (Fin r ↪ Fin N) ≃ (x₀ : Fin N) × (Fin R ↪ (univ.erase x₀ : Finset (Fin N))) :=
    { toFun := fun ω =>
        ⟨ω ⟨0, hr_pos⟩,
          { toFun := fun t =>
              ⟨ω ⟨t.val + 1, by omega⟩, mem_erase.mpr
                ⟨fun h => by
                  have hinj := congrArg Fin.val (ω.injective h)
                  simp only at hinj
                  omega,
                mem_univ _⟩⟩
            inj' := fun t₁ t₂ h => by
              dsimp only at h
              have hinj := congrArg Fin.val (ω.injective (Subtype.mk.inj h))
              simp only at hinj
              exact Fin.ext (by omega) }⟩
      invFun := fun ⟨x₀, X₀⟩ =>
        { toFun := fun i =>
            if hi : i.val = 0 then x₀ else (X₀ ⟨i.val - 1, by omega⟩).1
          inj' := by
            intro i₁ i₂ h
            dsimp only at h
            by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
            · exact Fin.ext (by omega)
            · simp only [h1, h2, ↓reduceDIte] at h
              exact absurd h.symm (mem_erase.mp (X₀ ⟨i₂.val - 1, by omega⟩).2).1
            · simp only [h1, h2, ↓reduceDIte] at h
              exact absurd h (mem_erase.mp (X₀ ⟨i₁.val - 1, by omega⟩).2).1
            · simp only [h1, h2, ↓reduceDIte] at h
              have hinj := congrArg Fin.val (X₀.injective (Subtype.ext h))
              simp only at hinj
              exact Fin.ext (by omega) }
      left_inv := fun ω => by
        refine Function.Embedding.ext fun i => ?_
        change (if hi : i.val = 0 then ω ⟨0, hr_pos⟩
          else ω ⟨i.val - 1 + 1, by omega⟩) = ω i
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]
          congr 1; exact Fin.ext hi.symm
        · simp only [hi, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨x₀, X₀⟩ => by
        refine Sigma.ext (by simp) (heq_of_eq ?_)
        refine Function.Embedding.ext fun t => Subtype.ext ?_
        simp
        rfl }
  let eFull : (TauCeti.PerfectMatching (Fin N) × (Fin r ↪ Fin N)) ≃
      (x₀ : Fin N) ×
        (((w : (univ.erase x₀ : Finset (Fin N))) ×
            TauCeti.PerfectMatching (((univ.erase x₀).erase w.1 : Finset (Fin N)))) ×
          (Fin R ↪ (univ.erase x₀ : Finset (Fin N)))) :=
    { toFun := fun ⟨M, ω⟩ =>
        ⟨(eHead ω).1, pmDecompUniv (eHead ω).1 M, (eHead ω).2⟩
      invFun := fun ⟨x₀, pm, X₀⟩ =>
        ⟨(pmDecompUniv x₀).symm pm, eHead.symm ⟨x₀, X₀⟩⟩
      left_inv := fun ⟨M, ω⟩ => by
        dsimp only
        rw [Equiv.symm_apply_apply, Sigma.eta, Equiv.symm_apply_apply]
      right_inv := fun ⟨x₀, pm, X₀⟩ => by
        dsimp only
        have h : eHead (eHead.symm ⟨x₀, X₀⟩) = ⟨x₀, X₀⟩ := Equiv.apply_symm_apply eHead ⟨x₀, X₀⟩
        have h1 : (eHead (eHead.symm ⟨x₀, X₀⟩)).1 = x₀ := congrArg Sigma.fst h
        refine Sigma.ext h1 ?_
        have hpair : ∀ (q : (x : Fin N) × (Fin R ↪ (univ.erase x : Finset (Fin N)))),
            q = ⟨x₀, X₀⟩ →
            HEq ((pmDecompUniv q.1 ((pmDecompUniv x₀).symm pm), q.2) :
              ((w : (univ.erase q.1 : Finset (Fin N))) ×
                  TauCeti.PerfectMatching (((univ.erase q.1).erase w.1 : Finset (Fin N)))) ×
                (Fin R ↪ (univ.erase q.1 : Finset (Fin N))))
              ((pm, X₀) :
                ((w : (univ.erase x₀ : Finset (Fin N))) ×
                    TauCeti.PerfectMatching (((univ.erase x₀).erase w.1 : Finset (Fin N)))) ×
                  (Fin R ↪ (univ.erase x₀ : Finset (Fin N)))) := by
          rintro _ rfl
          exact heq_of_eq (Prod.ext (Equiv.apply_symm_apply _ _) rfl)
        exact hpair _ h }
  -- Show `eFull` maps `failSet` into the union of `sqrtSimFails` fibers over `x₀ : Fin N`
  have hfail_le_sum : (failSet.card : ℝ) ≤
      ∑ x₀ : Fin N,
        ((univ.filter fun t :
          ((w : (univ.erase x₀ : Finset (Fin N))) ×
            TauCeti.PerfectMatching (((univ.erase x₀).erase w.1 : Finset (Fin N)))) ×
          (Fin R ↪ (univ.erase x₀ : Finset (Fin N))) =>
          sqrtSimFails K B m (univ.erase x₀) [x₀] t.1.1 t.1.2 t.2 = true).card : ℝ) := by
    have hnat : failSet.card ≤ ∑ x₀ : Fin N,
        (univ.filter fun t :
          ((w : (univ.erase x₀ : Finset (Fin N))) ×
            TauCeti.PerfectMatching (((univ.erase x₀).erase w.1 : Finset (Fin N)))) ×
          (Fin R ↪ (univ.erase x₀ : Finset (Fin N))) =>
          sqrtSimFails K B m (univ.erase x₀) [x₀] t.1.1 t.1.2 t.2 = true).card := by
      have hmap_sub : failSet.map eFull.toEmbedding ⊆
          univ.biUnion fun x₀ : Fin N =>
            (univ.filter fun t :
              ((w : (univ.erase x₀ : Finset (Fin N))) ×
                TauCeti.PerfectMatching (((univ.erase x₀).erase w.1 : Finset (Fin N)))) ×
              (Fin R ↪ (univ.erase x₀ : Finset (Fin N))) =>
              sqrtSimFails K B m (univ.erase x₀) [x₀] t.1.1 t.1.2 t.2 = true).map
              { toFun := fun t => ⟨x₀, t⟩,
                inj' := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2 } := by
        intro q hq
        rcases mem_map.mp hq with ⟨⟨M, ω⟩, hfail_m, rfl⟩
        rw [mem_filter] at hfail_m
        rw [mem_biUnion]
        set x₀ := (eHead ω).1
        set X₀ := (eHead ω).2
        refine ⟨x₀, mem_univ x₀, mem_map.mpr ⟨(pmDecompUniv x₀ M, X₀), ?_, rfl⟩⟩
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        -- Bridge via `sqrtMatching_implies_fails`!
        have hx₀_eq : x₀ = ω ⟨0, hr_pos⟩ := rfl
        have hlost := hfail_m.2
        rw [hrounds, playRounds_eq_playRoundsFrom] at hlost
        set s₀ : SqrtState N hN :=
          { tuple := ω, used := fun _ => false, ps := fun _ => 0, nextMove := x₀ }
        have hinit : ((sqrtSpaceOracleStrategy N hN).toAliceStrategy M ω).init =
            encSqrtState N hN s₀ := by
          simp only [OracleAliceStrategy.toAliceStrategy_init, sqrtSpaceOracleStrategy, s₀, hx₀_eq]
        rw [hinit] at hlost
        have hU0_eq : univ \ insert s₀.nextMove (∅ : Finset (Fin N)) = univ.erase x₀ := by
          ext z; simp [s₀]
        have hX₀_inv : EmbedsUnused ω (univ.erase x₀) X₀ := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            rw [mem_erase]
            constructor
            · rintro ⟨hne, _⟩
              have hi0 : i.val ≠ 0 := fun h => hne (by rw [hx₀_eq]; congr 1; exact Fin.ext h)
              refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
              change ω ⟨i.val - 1 + 1, _⟩ = ω i
              congr 1
              exact Fin.ext (by dsimp only; omega)
            · rintro ⟨t, ht⟩
              exact ⟨fun h => (mem_erase.mp (X₀ t).2).1 (ht.trans h), mem_univ _⟩
          · intro t
            exact ⟨⟨t.val + 1, by omega⟩, rfl⟩
          · intro t₁ t₂ i₁ i₂ h1 h2
            have hi1 : i₁.val = t₁.val + 1 := congrArg Fin.val (ω.injective h1)
            have hi2 : i₂.val = t₂.val + 1 := congrArg Fin.val (ω.injective h2)
            simp only [Fin.lt_def]
            omega
        have hw0_part : ∃ i : Fin (sqrtR N), ω i = M.val (pmDecompUniv x₀ M).1.1 ∧
            ω i ∈ insert s₀.nextMove (∅ : Finset (Fin N)) := by
          refine ⟨⟨0, hr_pos⟩, ?_, ?_⟩
          · rw [← hx₀_eq, pmDecompUniv_fst, M.property.apply_apply]
          · rw [← hx₀_eq]; exact mem_insert_self x₀ ∅
        let w₀ : (univ \ insert s₀.nextMove (∅ : Finset (Fin N)) : Finset (Fin N)) :=
          ⟨(pmDecompUniv x₀ M).1.1, by rw [hU0_eq]; exact (pmDecompUniv x₀ M).1.2⟩
        let M₀ := TauCeti.PerfectMatching.congr
          (eraseCastEquiv hU0_eq.symm (pmDecompUniv x₀ M).1.1) (pmDecompUniv x₀ M).2
        let X₀' : Fin R ↪ (univ \ insert s₀.nextMove (∅ : Finset (Fin N)) : Finset (Fin N)) :=
          { toFun := fun t => ⟨(X₀ t).1, by rw [hU0_eq]; exact (X₀ t).2⟩
            inj' := fun t₁ t₂ h => by
              dsimp only at h
              exact X₀.injective (Subtype.ext (Subtype.mk.inj h)) }
        have hih := sqrtMatching_implies_fails hN M ω B m 0 [] ∅ s₀ w₀ M₀ X₀'
          rfl (by simp [hN_eq])
          ⟨rfl, fun _ => rfl, fun _ => by simp [s₀], notMem_empty _⟩
          (by
            obtain ⟨hm, hr, ho⟩ := hX₀_inv
            refine ⟨fun i =>
              (by rw [hU0_eq] : ω i ∈ univ \ insert s₀.nextMove ∅ ↔ ω i ∈ univ.erase x₀).trans
                (hm i), hr, ho⟩)
          hw0_part
          (fun z => by
            simp only [M₀, TauCeti.PerfectMatching.congr_val_apply, eraseCastEquiv,
              Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
            exact pmDecompUniv_snd_val x₀ M ⟨z.1,
              mem_erase.mpr ⟨(mem_erase.mp z.2).1, by rw [← hU0_eq]; exact (mem_erase.mp z.2).2⟩⟩)
          hlost
        rw [List.nil_append] at hih
        have heq_sim := sqrtSimFails_transport K B m R [x₀] hU0_eq w₀ (pmDecompUniv x₀ M).1 rfl
          M₀ (pmDecompUniv x₀ M).2
          (fun z h1 h2 => by
            simp only [M₀, TauCeti.PerfectMatching.congr_val_apply, eraseCastEquiv,
              Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk])
          X₀' X₀ (fun _ => rfl)
        rw [← heq_sim]
        exact hih
      calc failSet.card = (failSet.map eFull.toEmbedding).card := (card_map _).symm
        _ ≤ _ := (card_le_card hmap_sub).trans card_biUnion_le
        _ = _ := sum_congr rfl fun x₀ _ => card_map _
    exact_mod_cast hnat
  -- Bound each `x₀` fiber via `sqrtSimFails_card_le`
  have hfail_bound : (failSet.card : ℝ) ≤
      (N : ℝ) * (((2 * m + 1)‼ : ℝ) * (((2 * m + 1).descFactorial R : ℕ) : ℝ) *
        supermartingaleProd k m * (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R) := by
    calc (failSet.card : ℝ)
        ≤ ∑ x₀ : Fin N, _ := hfail_le_sum
      _ ≤ ∑ _x₀ : Fin N,
            (((2 * m + 1)‼ : ℝ) * (((2 * m + 1).descFactorial R : ℕ) : ℝ) *
              supermartingaleProd k m * (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R) := by
          refine sum_le_sum fun x₀ _ =>
            sqrtSimFails_card_le (k := k) (K := K) (by rw [hK_eq]) B m hkm
              (univ.erase x₀) [x₀] R ?_
          rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin]
          omega
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Simplify `tot = N * (2 * m + 1)‼ * (2 * m + 1).descFactorial R`
  have htot_fact : (tot : ℝ) =
      (N : ℝ) * ((2 * m + 1)‼ : ℝ) * (((2 * m + 1).descFactorial R : ℕ) : ℝ) := by
    have hnat : tot = N * (2 * m + 1)‼ * (2 * m + 1).descFactorial R := by
      rw [htot_eq, show N.descFactorial r = N * (2 * m + 1).descFactorial R by
        rw [show N = (2 * m + 1) + 1 by omega, ← hR_succ, Nat.succ_descFactorial_succ]]
      ring
    exact_mod_cast hnat
  have hprob_le : (failSet.card : ℝ) / (tot : ℝ) ≤
      supermartingaleProd k m * (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R := by
    rw [div_le_iff₀ (by exact_mod_cast htot_pos : (0 : ℝ) < (tot : ℝ)), htot_fact]
    linarith
  -- Final analytic bound: `P(k, m) * (1 - k / (N - 1))^R ≤ 2 * exp(-R*k / (N - 1)) ≤ 2 / N`
  have hP_le2 : supermartingaleProd k m ≤ 2 := supermartingaleProd_le_two k m
  have hbase_nn : 0 ≤ 1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast (by omega : k ≤ 2 * m + 1)
  have hbase_exp : 1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤
      Real.exp (-((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) := by
    have h := Real.add_one_le_exp (-((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))
    linarith
  have hpow_exp : (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R ≤
      Real.exp (-((R : ℝ) * (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) := by
    calc (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R
        ≤ (Real.exp (-((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))) ^ R :=
          pow_le_pow_left₀ hbase_nn hbase_exp R
      _ = Real.exp ((R : ℝ) * (-((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-((R : ℝ) * (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) := by ring_nf
  have hlog_le : Real.log (N : ℝ) ≤ (R : ℝ) * (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
    have hlogN_le_clog : Real.log (N : ℝ) ≤ (Nat.clog 2 N : ℝ) := by
      have hNle : (N : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 N := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) N
      have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
        rw [← Real.log_exp 1]
        apply Real.log_le_log (by norm_num)
        linarith [Real.exp_one_gt_d9]
      calc Real.log (N : ℝ)
          ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 N) := Real.log_le_log (by positivity) hNle
        _ = (Nat.clog 2 N : ℝ) * Real.log 2 := Real.log_pow 2 _
        _ ≤ (Nat.clog 2 N : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _)
        _ = (Nat.clog 2 N : ℝ) := mul_one _
    have hsq_ge : 2 * m + 1 ≤ (Nat.sqrt N + 1) ^ 2 := by
      have hlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      rw [sq]
      omega
    have hsq_geR : ((2 * m + 1 : ℕ) : ℝ) ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hsq_ge
    rw [le_div_iff₀ (by positivity)]
    have hRk : (R : ℝ) * (k : ℝ) = (Nat.clog 2 N : ℝ) * ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by
      rw [hR_eq]
      dsimp only [k, sqrtThresh]
      push_cast
      ring
    rw [hRk]
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact mul_le_mul hlogN_le_clog hsq_geR (by positivity) (by positivity)
  have hexp_le : Real.exp (-((R : ℝ) * (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) ≤ (N : ℝ)⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (N : ℝ)), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (failSet.card : ℝ) / (tot : ℝ)
      ≤ supermartingaleProd k m * (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R := hprob_le
    _ ≤ 2 * (1 - (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ R :=
        mul_le_mul_of_nonneg_right hP_le2 (pow_nonneg hbase_nn R)
    _ ≤ 2 * Real.exp (-((R : ℝ) * (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_exp (by norm_num)
    _ ≤ 2 * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 2 / (N : ℝ) := by rw [div_eq_mul_inv]

end Papers.lipics_itcs_2019_36
