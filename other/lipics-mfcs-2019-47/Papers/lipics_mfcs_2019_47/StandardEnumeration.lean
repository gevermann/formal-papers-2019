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

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
public import Papers.lipics_mfcs_2019_47.Encoding
public import Papers.lipics_mfcs_2019_47.RelativizedProofSystem
public import Papers.lipics_mfcs_2019_47.UniversalOracleMachine
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Tactic.Linarith

/-!
# Standard Enumerations, Universal NP-Complete Language, Partial Oracles, and Codewords

This module constructs concrete standard enumerations of deterministic polynomial-time oracle
transducers `F_i^O` and nondeterministic polynomial-time oracle Turing machines `M_i^O`
(Definition 1 of Dose, MFCS 2019), defines the standard `NP^O`-complete language `K_lang O`,
establishes finite partial oracles and query-locality (Lemma 5), and proves the codeword
properties of `codeword i x y` (Claim 7).

## Main definitions

* `decodeF`, `clockF`, `evalF`, `queriesF`: standard enumeration of polynomial-time oracle
  transducers with runtime clock `≤ |x|^i + i`.
* `decodeM`, `witLenM`, `verStepsM`, `PathAcceptsWithin`, `pathQueriesWithin`, `AcceptsWithin`,
  `PathAcceptsM`, `pathQueriesM`, `MAccepts`, `MLang`, `acceptCountM`: standard enumeration of
  nondeterministic polynomial-time oracle machines with witness-count preservation.
* `K_lang`: the standard `NP^O`-complete language `{⟨0^i, 0^t, x⟩ | M_i^O(x) accepts in ≤ t steps}`.
* `PartialOracle`, `toOracle`, `Extends`, `TotalExtends`: finite partial oracles indexed in
  length-lexicographic order via `dyad`.
* `codeword`: the encoding `c(i, x, y) = ⟨0^i, 0^{|x|^i + i}, x, y⟩`.

## Main results

* `computableInPolyTimeWithOracle_evalF`, `exists_index_evalF`: soundness and completeness (with
  arbitrarily large indices) of `evalF` for `FP^O`.
* `MLang_mem_NPWithOracle`, `MLang_mem_UPWithOracle_of_le_one`,
  `exists_index_M_of_NPWithOracle`, `exists_index_M_of_UPWithOracle`: soundness and completeness
  of `MLang` for `NP^O` and `UP^O`.
* `K_lang_mem_NPWithOracle`, `K_lang_npCompleteWithOracle`: `K_lang O` is `NP^O`-complete.
* `lemma5_mem_K_iff_of_agree_lt`, `lemma5_mem_K_iff_partial`: Lemma 5 (`u ∈ K^O` depends only on
  queries of length `< |u|`).
* `claim7_codeword_inj`, `claim7_codeword_bounds`, `claim7_codeword_ne_prime_pow`: Claim 7.
-/

public section

namespace Papers.lipics_mfcs_2019_47

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Index padding via `ofBits` and `frame` -/

private theorem ofBits_append_true (w : List Bool) :
    ofBits (w ++ [true]) = ofBits w + 2 ^ w.length := by
  induction w with
  | nil => simp [ofBits]
  | cons b w ih =>
    have h1 : ofBits ((b :: w) ++ [true]) = Nat.bit b (ofBits (w ++ [true])) := rfl
    have h2 : ofBits (b :: w) = Nat.bit b (ofBits w) := rfl
    rw [h1, h2, ih, Nat.bit_val, Nat.bit_val, List.length_cons, pow_succ]
    omega

private theorem bits_ofBits_append_true (w : List Bool) :
    (ofBits (w ++ [true])).bits = w ++ [true] := by
  rw [bits_ofBits]
  simp [List.rdropWhile, List.reverse_append]

/-- Produce an arbitrarily large index `i ≥ max N 1` whose `unframe i.bits` equals `code`. -/
theorem exists_index_with_unframe (code : List Bool) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ 1 ≤ i ∧ unframe i.bits = code := by
  let w : List Bool := frame code ++ List.replicate N false
  refine ⟨ofBits (w ++ [true]), ?_, ?_, ?_⟩
  · rw [ofBits_append_true]
    have hpow : N < 2 ^ N := Nat.lt_two_pow_self
    have hlen : N ≤ w.length := by simp [w]
    have h2 : 2 ^ N ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hlen
    omega
  · rw [ofBits_append_true]
    have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    omega
  · rw [bits_ofBits_append_true]
    simp only [w, List.append_assoc, unframe_frame_append]

private theorem poly_le_pow_add_self (c d : ℕ) :
    ∃ I : ℕ, ∀ i ≥ I, ∀ n : ℕ, c * (n + 1) ^ d ≤ n ^ i + i := by
  refine ⟨d + c * 2 ^ d + 1, fun i hi n => ?_⟩
  match n with
  | 0 =>
    have hi1 : i ≠ 0 := by omega
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hc : c ≤ c * 2 ^ d := Nat.le_mul_of_pos_right c h2
    simp only [one_pow, mul_one, zero_pow hi1, zero_add]
    omega
  | 1 =>
    have h11 : (1 + 1 : ℕ) = 2 := rfl
    rw [h11, one_pow]
    omega
  | n + 2 =>
    have h1 : n + 2 + 1 ≤ 2 * (n + 2) := by omega
    have h2 : (n + 2 + 1) ^ d ≤ (2 * (n + 2)) ^ d := Nat.pow_le_pow_left h1 d
    rw [mul_pow] at h2
    have h3 : c * (n + 2 + 1) ^ d ≤ (c * 2 ^ d) * (n + 2) ^ d := by
      calc c * (n + 2 + 1) ^ d ≤ c * (2 ^ d * (n + 2) ^ d) := Nat.mul_le_mul_left c h2
        _ = (c * 2 ^ d) * (n + 2) ^ d := by ring
    have h4 : c * 2 ^ d ≤ 2 ^ (i - d) := by
      have hlt : c * 2 ^ d < 2 ^ (c * 2 ^ d) := Nat.lt_two_pow_self
      have hpow : 2 ^ (c * 2 ^ d) ≤ 2 ^ (i - d) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h5 : 2 ^ (i - d) ≤ (n + 2) ^ (i - d) := Nat.pow_le_pow_left (by omega) (i - d)
    have h6 : (c * 2 ^ d) * (n + 2) ^ d ≤ (n + 2) ^ (i - d) * (n + 2) ^ d :=
      Nat.mul_le_mul_right _ (h4.trans h5)
    rw [← pow_add, Nat.sub_add_cancel (by omega)] at h6
    exact (h3.trans h6).trans (Nat.le_add_right _ _)

private theorem min_mul_cappedPow_eq (t c b d : ℕ) :
    min t (c * cappedPow t b d) = min t (c * b ^ d) := by
  rw [cappedPow_eq]
  rcases c with _ | c
  · simp
  · by_cases h : t ≤ b ^ d
    · rw [min_eq_left h]
      have h1 : t ≤ (c + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos c)
      have h2 : t ≤ (c + 1) * b ^ d := h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))
      rw [min_eq_left h1, min_eq_left h2]
    · push Not at h
      rw [min_eq_right (le_of_lt h)]

/-! ### Standard enumeration of deterministic polynomial-time oracle transducers `F_i` -/

/-- Clocked deterministic oracle machine description `(desc, c, d)` representing runtime
`c * (|x| + 1)^d`. -/
abbrev ClockedOracleDesc := BitOracleDesc × ℕ × ℕ

/-- Canonical binary encoding of `ClockedOracleDesc` (with `c, d` in unary). -/
def encClockedOracleDesc : ClockedOracleDesc ↪ List Bool :=
  encPair encBitOracleDesc (encPair encUnary encUnary)

/-- Total polynomial-time decoder for `ClockedOracleDesc`. -/
def decClockedOracleDesc : Decoder encClockedOracleDesc :=
  Decoder.pair decBitOracleDesc (Decoder.pair Decoder.unary Decoder.unary)

/-- Decode index `i` into a `ClockedOracleDesc` via `unframe i.bits`. -/
def decodeF (i : ℕ) : ClockedOracleDesc :=
  decClockedOracleDesc.decode (unframe i.bits)

/-- Decoding `decodeF` from unary index `0^i` is polynomial-time computable. -/
theorem computableInPolyTime_decodeF :
    ComputableInPolyTime decodeF encUnary encClockedOracleDesc := by
  have hbits : ComputableInPolyTime (fun i : ℕ => i.bits) encUnary encBits :=
    (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl).comp
      ComputableInPolyTime.unary_to_binary
  have hunf : ComputableInPolyTime (fun i : ℕ => unframe i.bits) encUnary encBits :=
    ComputableInPolyTime.unframe.comp hbits
  exact decClockedOracleDesc.computableInPolyTime.comp hunf

/-- Step budget of the `i`-th deterministic oracle transducer `F_i` on input `x`. -/
def clockF (i : ℕ) (x : List Bool) : ℕ :=
  min (x.length ^ i + i) ((decodeF i).2.1 * (x.length + 1) ^ (decodeF i).2.2)

/-- Output of the `i`-th deterministic polynomial-time oracle transducer `F_i^O(x)`. -/
noncomputable def evalF (O : Set (List Bool)) (i : ℕ) (x : List Bool) : List Bool :=
  oRunOutput O (decodeF i).1 x (clockF i x)

/-- Oracle query list made by `F_i^O(x)`. -/
noncomputable def queriesF (O : Set (List Bool)) (i : ℕ) (x : List Bool) : List (List Bool) :=
  oRunQueries O (decodeF i).1 x (clockF i x)

theorem clockF_le_poly (i : ℕ) (x : List Bool) : clockF i x ≤ x.length ^ i + i :=
  Nat.min_le_left _ _

theorem length_evalF_le (O : Set (List Bool)) (i : ℕ) (x : List Bool) :
    (evalF O i x).length ≤ x.length ^ i + i :=
  (length_oRunOutput_le O _ x _).trans (clockF_le_poly i x)

theorem sum_length_queriesF_le (O : Set (List Bool)) (i : ℕ) (x : List Bool) :
    ((queriesF O i x).map List.length).sum ≤ x.length ^ i + i :=
  (sum_length_oRunQueries_le O _ x _).trans (clockF_le_poly i x)

theorem length_mem_queriesF_le {O : Set (List Bool)} {i : ℕ} {x q : List Bool}
    (hq : q ∈ queriesF O i x) : q.length ≤ x.length ^ i + i :=
  (length_mem_oRunQueries_le hq).trans (clockF_le_poly i x)

theorem evalF_congr {O₁ O₂ : Set (List Bool)} {i : ℕ} {x : List Bool}
    (h : ∀ q ∈ queriesF O₁ i x, q ∈ O₂ ↔ q ∈ O₁) :
    evalF O₂ i x = evalF O₁ i x ∧ queriesF O₂ i x = queriesF O₁ i x :=
  oRun_congr h

theorem exists_common_diff_query_of_evalF_ne {O₁ O₂ : Set (List Bool)} {i : ℕ} {x : List Bool}
    (hne : evalF O₁ i x ≠ evalF O₂ i x ∨ queriesF O₁ i x ≠ queriesF O₂ i x) :
    ∃ q, q ∈ queriesF O₁ i x ∧ q ∈ queriesF O₂ i x ∧ ¬(q ∈ O₁ ↔ q ∈ O₂) :=
  exists_common_diff_query_of_oRun_ne hne

theorem clockF_eq_capped (i : ℕ) (x : List Bool) :
    clockF i x =
      min (x.length ^ i + i)
        ((decodeF i).2.1 * cappedPow (x.length ^ i + i) (x.length + 1) (decodeF i).2.2) :=
  (min_mul_cappedPow_eq _ _ _ _).symm

private abbrev TriInp := (ℕ × ℕ) × List Bool

private abbrev encTriInp : TriInp ↪ List Bool :=
  encPair (encPair encUnary encUnary) encBits

private theorem computableInPolyTime_triIdx :
    ComputableInPolyTime (fun p : TriInp => p.1.1) encTriInp encUnary :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)

private theorem computableInPolyTime_triBudget :
    ComputableInPolyTime (fun p : TriInp => p.1.2) encTriInp encUnary :=
  (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)

private theorem computableInPolyTime_triWord :
    ComputableInPolyTime (fun p : TriInp => p.2) encTriInp encBits :=
  ComputableInPolyTime.snd _ _

/-- Universal simulation of `F_i^O(x)` when given `(0^i, 0^t, x)` with `t` in unary; equals
`evalF O i x` whenever `t = |x|^i + i`. -/
theorem computableInPolyTimeWithOracle_evalF_capped (O : Set (List Bool)) :
    ComputableInPolyTimeWithOracle O
      (fun p : (ℕ × ℕ) × List Bool =>
        let cd := decodeF p.1.1
        oRunOutput O cd.1 p.2 (min p.1.2 (cd.2.1 * cappedPow p.1.2 (p.2.length + 1) cd.2.2)))
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  have hcd : ComputableInPolyTime (fun p : TriInp => decodeF p.1.1) encTriInp
      encClockedOracleDesc :=
    computableInPolyTime_decodeF.comp computableInPolyTime_triIdx
  have hdesc : ComputableInPolyTime (fun p : TriInp => (decodeF p.1.1).1) encTriInp
      encBitOracleDesc :=
    (ComputableInPolyTime.fst _ _).comp hcd
  have hc : ComputableInPolyTime (fun p : TriInp => (decodeF p.1.1).2.1) encTriInp encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcd)
  have hd : ComputableInPolyTime (fun p : TriInp => (decodeF p.1.1).2.2) encTriInp encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcd)
  have hbase : ComputableInPolyTime (fun p : TriInp => p.2.length + 1) encTriInp encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.length_bits.comp computableInPolyTime_triWord).prod
        (ComputableInPolyTime.const 1))
  have hpow : ComputableInPolyTime
      (fun p : TriInp => cappedPow p.1.2 (p.2.length + 1) (decodeF p.1.1).2.2) encTriInp encUnary :=
    computableInPolyTime_cappedPow.comp ((computableInPolyTime_triBudget.prod hbase).prod hd)
  have hsteps : ComputableInPolyTime
      (fun p : TriInp =>
        min p.1.2 ((decodeF p.1.1).2.1 * cappedPow p.1.2 (p.2.length + 1) (decodeF p.1.1).2.2))
      encTriInp encUnary :=
    ComputableInPolyTime.unary_min.comp
      (computableInPolyTime_triBudget.prod (ComputableInPolyTime.unary_mul.comp (hc.prod hpow)))
  exact (computableInPolyTimeWithOracle_oRunOutput O).preprocess
    ((hdesc.prod computableInPolyTime_triWord).prod hsteps)

private theorem computableInPolyTimeWithOracle_congr {α β : Type} {O : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTimeWithOracle O f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTimeWithOracle O g encA encB := by
  rwa [show f = g from funext h] at hf

/-- Every `F_i^O` belongs to `FP^O`. -/
theorem computableInPolyTimeWithOracle_evalF (O : Set (List Bool)) (i : ℕ) :
    ComputableInPolyTimeWithOracle O (evalF O i) encBits encBits := by
  have ht : ComputableInPolyTime (fun x : List Bool => x.length ^ i + i) encBits encUnary :=
    ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.unary_pow i).comp ComputableInPolyTime.length_bits).prod
        (ComputableInPolyTime.const i))
  refine computableInPolyTimeWithOracle_congr
    ((computableInPolyTimeWithOracle_evalF_capped O).preprocess
      (((ComputableInPolyTime.const i).prod ht).prod ComputableInPolyTime.id')) fun x => ?_
  dsimp only [evalF]
  rw [← clockF_eq_capped]

/-- **Uniform completeness of `evalF`**: any `PolyTimeOracleProgram` on bit strings has
arbitrarily large indices `i ≥ N` computing it against every admissible oracle simultaneously. -/
theorem exists_index_evalF_of_program {program : List Bool → WordQueryComp Unit (List Bool)}
    (hcert : Probability.IsOraclePPTOn encBits encBits
      (fun x => OracleComp.interpret ProbOracleComp.query (program x))) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ 1 ≤ i ∧ ∀ (O : Set (List Bool)) (x : List Bool),
      evalF O i x = OracleComp.interpret (m := Id) (languageOracle O) (program x) := by
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  obtain ⟨I, hI⟩ := poly_le_pow_add_self c d
  let cd : ClockedOracleDesc := (ofMultiTapePTM machine, c, d)
  obtain ⟨i, hiN, hi1, hunf⟩ :=
    exists_index_with_unframe (encClockedOracleDesc cd) (max N I)
  have hdec : decodeF i = cd := by
    simp only [decodeF, hunf, decClockedOracleDesc.decode_enc]
  refine ⟨i, (le_max_left N I).trans hiN, hi1, fun O x => ?_⟩
  have hclk : clockF i x = c * (x.length + 1) ^ d := by
    simp only [clockF, hdec, cd]
    exact min_eq_right (hI i ((le_max_right N I).trans hiN) x.length)
  simp only [evalF, hdec, hclk, cd]
  rw [oRunOutput_ofMultiTapePTM]
  exact hrun x (languageOracle O)

/-- For any `N`, there exists `r ≥ N` (`1 ≤ r`) whose transducer `F_r^O` outputs `[]` and makes
zero oracle queries on every oracle `O` and every input `x`. -/
theorem exists_index_evalF_zero_queries (N : ℕ) :
    ∃ r : ℕ, N ≤ r ∧ 1 ≤ r ∧ ∀ (O : Set (List Bool)) (x : List Bool),
      evalF O r x = [] ∧ queriesF O r x = [] := by
  let cd : ClockedOracleDesc := ((decodeF 0).1, 0, 0)
  obtain ⟨r, hrN, hr1, hunf⟩ := exists_index_with_unframe (encClockedOracleDesc cd) N
  have hdec : decodeF r = cd := by
    simp only [decodeF, hunf, decClockedOracleDesc.decode_enc]
  refine ⟨r, hrN, hr1, fun O x => ?_⟩
  have hclk : clockF r x = 0 := by simp [clockF, hdec, cd]
  simp [evalF, queriesF, hclk, oRunOutput_zero, oRunQueries_zero]

/-- **Completeness of `evalF`**: every `f ∈ FP^O` has arbitrarily large indices `i ≥ N`. -/
theorem exists_index_evalF (O : Set (List Bool)) {f : List Bool → List Bool}
    (hf : ComputableInPolyTimeWithOracle O f encBits encBits) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ 1 ≤ i ∧ ∀ x, evalF O i x = f x := by
  obtain ⟨program, hcert, hprog⟩ := hf
  obtain ⟨i, hiN, hi1, heval⟩ := exists_index_evalF_of_program hcert N
  exact ⟨i, hiN, hi1, fun x => (heval O x).trans (hprog x)⟩

/-! ### Standard enumeration of nondeterministic polynomial-time oracle machines `M_i` -/

/-- Nondeterministic polynomial-time oracle machine description `(desc, c, d, wC, wD)`:
witness length `wC * (|x| + 1)^wD` and verifier clock `c * (|encPair(x, w)| + 1)^d`. -/
abbrev NondetOracleDesc := BitOracleDesc × ℕ × ℕ × ℕ × ℕ

/-- Canonical binary encoding of `NondetOracleDesc`. -/
def encNondetOracleDesc : NondetOracleDesc ↪ List Bool :=
  encPair encBitOracleDesc (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))

/-- Total polynomial-time decoder for `NondetOracleDesc`. -/
def decNondetOracleDesc : Decoder encNondetOracleDesc :=
  Decoder.pair decBitOracleDesc
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
      (Decoder.pair Decoder.unary Decoder.unary)))

/-- Decode index `i` into a `NondetOracleDesc` via `unframe i.bits`. -/
def decodeM (i : ℕ) : NondetOracleDesc :=
  decNondetOracleDesc.decode (unframe i.bits)

/-- Decoding `decodeM` from unary index `0^i` is polynomial-time computable. -/
theorem computableInPolyTime_decodeM :
    ComputableInPolyTime decodeM encUnary encNondetOracleDesc := by
  have hbits : ComputableInPolyTime (fun i : ℕ => i.bits) encUnary encBits :=
    (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl).comp
      ComputableInPolyTime.unary_to_binary
  have hunf : ComputableInPolyTime (fun i : ℕ => unframe i.bits) encUnary encBits :=
    ComputableInPolyTime.unframe.comp hbits
  exact decNondetOracleDesc.computableInPolyTime.comp hunf

/-- Witness length of machine `M_i` on input `x` under step budget `t`. -/
def witLenM (i t : ℕ) (x : List Bool) : ℕ :=
  let nd := decodeM i
  min t (nd.2.2.2.1 * cappedPow t (x.length + 1) nd.2.2.2.2)

/-- Verifier step count of machine `M_i` on input `x` under step budget `t`. -/
def verStepsM (i t : ℕ) (x : List Bool) : ℕ :=
  let nd := decodeM i
  min t (nd.2.1 * cappedPow t (2 * x.length + 1 + witLenM i t x + 1) nd.2.2.1)

theorem witLenM_le (i t : ℕ) (x : List Bool) : witLenM i t x ≤ t :=
  Nat.min_le_left _ _

theorem verStepsM_le (i t : ℕ) (x : List Bool) : verStepsM i t x ≤ t :=
  Nat.min_le_left _ _

/-- Witness `w` is an accepting computation path of `M_i^O(x)` within step budget `t`. -/
def PathAcceptsWithin (O : Set (List Bool)) (i t : ℕ) (x w : List Bool) : Prop :=
  w.length = witLenM i t x ∧
    oRunOutput O (decodeM i).1 (encPair encBits encBits (x, w)) (verStepsM i t x) = [true]

/-- Oracle queries made along path `w` of `M_i^O(x)` within step budget `t`. -/
noncomputable def pathQueriesWithin (O : Set (List Bool)) (i t : ℕ) (x w : List Bool) :
    List (List Bool) :=
  oRunQueries O (decodeM i).1 (encPair encBits encBits (x, w)) (verStepsM i t x)

/-- `M_i^O(x)` accepts within step budget `t`. -/
def AcceptsWithin (O : Set (List Bool)) (i t : ℕ) (x : List Bool) : Prop :=
  ∃ w, PathAcceptsWithin O i t x w

theorem acceptsWithin_iff (O : Set (List Bool)) (i t : ℕ) (x : List Bool) :
    AcceptsWithin O i t x ↔ ∃ w, PathAcceptsWithin O i t x w := Iff.rfl

/-- Standard polynomial clock `|x|^i + i` for `M_i`. -/
def clockM (i : ℕ) (x : List Bool) : ℕ := x.length ^ i + i

/-- Witness `w` is an accepting path of `M_i^O(x)` within its standard clock `|x|^i + i`. -/
def PathAcceptsM (O : Set (List Bool)) (i : ℕ) (x w : List Bool) : Prop :=
  PathAcceptsWithin O i (clockM i x) x w

/-- Oracle queries made along path `w` of `M_i^O(x)` within its standard clock `|x|^i + i`. -/
noncomputable def pathQueriesM (O : Set (List Bool)) (i : ℕ) (x w : List Bool) :
    List (List Bool) :=
  pathQueriesWithin O i (clockM i x) x w

/-- `M_i^O(x)` accepts within its standard clock `|x|^i + i`. -/
def MAccepts (O : Set (List Bool)) (i : ℕ) (x : List Bool) : Prop :=
  AcceptsWithin O i (clockM i x) x

/-- Language accepted by `M_i^O`. -/
def MLang (O : Set (List Bool)) (i : ℕ) : Set (List Bool) := {x | MAccepts O i x}

/-- Number of accepting paths of `M_i^O(x)`. -/
noncomputable def acceptCountM (O : Set (List Bool)) (i : ℕ) (x : List Bool) : ℕ :=
  (@Finset.filter _ (fun w : Fin (witLenM i (clockM i x) x) → Bool =>
    PathAcceptsM O i x (List.ofFn w)) (fun _ => Classical.propDecidable _) Finset.univ).card

theorem sum_length_pathQueriesWithin_le (O : Set (List Bool)) (i t : ℕ) (x w : List Bool) :
    ((pathQueriesWithin O i t x w).map List.length).sum ≤ t :=
  (sum_length_oRunQueries_le O _ _ _).trans (verStepsM_le i t x)

theorem length_mem_pathQueriesWithin_le {O : Set (List Bool)} {i t : ℕ} {x w q : List Bool}
    (hq : q ∈ pathQueriesWithin O i t x w) : q.length ≤ t :=
  (length_mem_oRunQueries_le hq).trans (verStepsM_le i t x)

theorem sum_length_pathQueriesM_le (O : Set (List Bool)) (i : ℕ) (x w : List Bool) :
    ((pathQueriesM O i x w).map List.length).sum ≤ x.length ^ i + i :=
  sum_length_pathQueriesWithin_le O i (clockM i x) x w

theorem length_mem_pathQueriesM_le {O : Set (List Bool)} {i : ℕ} {x w q : List Bool}
    (hq : q ∈ pathQueriesM O i x w) : q.length ≤ x.length ^ i + i :=
  length_mem_pathQueriesWithin_le hq

theorem pathAcceptsWithin_congr {O₁ O₂ : Set (List Bool)} {i t : ℕ} {x w : List Bool}
    (h : ∀ q ∈ pathQueriesWithin O₁ i t x w, q ∈ O₂ ↔ q ∈ O₁) :
    (PathAcceptsWithin O₂ i t x w ↔ PathAcceptsWithin O₁ i t x w) ∧
      pathQueriesWithin O₂ i t x w = pathQueriesWithin O₁ i t x w := by
  obtain ⟨hout, hqs⟩ := oRun_congr h
  exact ⟨by simp only [PathAcceptsWithin, hout], hqs⟩

theorem pathAcceptsM_congr {O₁ O₂ : Set (List Bool)} {i : ℕ} {x w : List Bool}
    (h : ∀ q ∈ pathQueriesM O₁ i x w, q ∈ O₂ ↔ q ∈ O₁) :
    (PathAcceptsM O₂ i x w ↔ PathAcceptsM O₁ i x w) ∧
      pathQueriesM O₂ i x w = pathQueriesM O₁ i x w :=
  pathAcceptsWithin_congr h

theorem exists_common_diff_query_of_pathAcceptsWithin_ne {O₁ O₂ : Set (List Bool)} {i t : ℕ}
    {x w : List Bool} (hlen : w.length = witLenM i t x)
    (hne : (¬(PathAcceptsWithin O₁ i t x w ↔ PathAcceptsWithin O₂ i t x w)) ∨
      pathQueriesWithin O₁ i t x w ≠ pathQueriesWithin O₂ i t x w) :
    ∃ q, q ∈ pathQueriesWithin O₁ i t x w ∧ q ∈ pathQueriesWithin O₂ i t x w ∧
      ¬(q ∈ O₁ ↔ q ∈ O₂) := by
  apply exists_common_diff_query_of_oRun_ne
  rcases hne with h1 | h2
  · left
    intro heq
    apply h1
    simp only [PathAcceptsWithin, hlen, heq]
  · exact Or.inr h2

theorem acceptCountM_pos_iff (O : Set (List Bool)) (i : ℕ) (x : List Bool) :
    0 < acceptCountM O i x ↔ MAccepts O i x := by
  classical
  simp only [acceptCountM, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨List.ofFn w, hw⟩
  · rintro ⟨w, hw⟩
    have hlen : w.length = witLenM i (clockM i x) x := hw.1
    refine ⟨fun k => w[k.val]'(by rw [hlen]; exact k.isLt), ?_⟩
    have hof : List.ofFn (fun k : Fin (witLenM i (clockM i x) x) =>
        w[k.val]'(by rw [hlen]; exact k.isLt)) = w := by
      apply List.ext_getElem (by simp [hlen])
      intro k hk1 hk2
      simp
    rwa [hof]

theorem mAccepts_iff (O : Set (List Bool)) (i : ℕ) (x : List Bool) :
    MAccepts O i x ↔ ∃ w, PathAcceptsM O i x w := Iff.rfl

theorem mem_MLang_iff (O : Set (List Bool)) (i : ℕ) (x : List Bool) :
    x ∈ MLang O i ↔ MAccepts O i x := Iff.rfl

theorem pathAcceptsM_length {O : Set (List Bool)} {i : ℕ} {x w : List Bool}
    (h : PathAcceptsM O i x w) : w.length = witLenM i (clockM i x) x := h.1

theorem two_le_acceptCountM_of_distinct {O : Set (List Bool)} {i : ℕ} {x p₁ p₂ : List Bool}
    (hne : p₁ ≠ p₂) (h1 : PathAcceptsM O i x p₁) (h2 : PathAcceptsM O i x p₂) :
    2 ≤ acceptCountM O i x := by
  classical
  let f₁ : Fin (witLenM i (clockM i x) x) → Bool := fun k => p₁[k.val]'(by rw [h1.1]; exact k.isLt)
  let f₂ : Fin (witLenM i (clockM i x) x) → Bool := fun k => p₂[k.val]'(by rw [h2.1]; exact k.isLt)
  have hof₁ : List.ofFn f₁ = p₁ := List.ext_getElem (by simp [h1.1]) fun _ _ _ => by simp [f₁]
  have hof₂ : List.ofFn f₂ = p₂ := List.ext_getElem (by simp [h2.1]) fun _ _ _ => by simp [f₂]
  have hfne : f₁ ≠ f₂ := fun heq => hne (by rw [← hof₁, ← hof₂, heq])
  have hsub : ({f₁, f₂} : Finset _) ⊆
      Finset.univ.filter (fun w : Fin (witLenM i (clockM i x) x) → Bool =>
        PathAcceptsM O i x (List.ofFn w)) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hf with rfl | rfl
    · rwa [hof₁]
    · rwa [hof₂]
  calc 2 = ({f₁, f₂} : Finset _).card := (Finset.card_pair hfne).symm
    _ ≤ acceptCountM O i x := Finset.card_le_card hsub

private theorem computableInPolyTime_witLenM :
    ComputableInPolyTime (fun p : TriInp => witLenM p.1.1 p.1.2 p.2) encTriInp encUnary := by
  have hnd : ComputableInPolyTime (fun p : TriInp => decodeM p.1.1) encTriInp
      encNondetOracleDesc :=
    computableInPolyTime_decodeM.comp computableInPolyTime_triIdx
  have hwC : ComputableInPolyTime (fun p : TriInp => (decodeM p.1.1).2.2.2.1) encTriInp encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hnd)))
  have hwD : ComputableInPolyTime (fun p : TriInp => (decodeM p.1.1).2.2.2.2) encTriInp encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hnd)))
  have hbase : ComputableInPolyTime (fun p : TriInp => p.2.length + 1) encTriInp encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.length_bits.comp computableInPolyTime_triWord).prod
        (ComputableInPolyTime.const 1))
  have hpow := computableInPolyTime_cappedPow.comp
    ((computableInPolyTime_triBudget.prod hbase).prod hwD)
  exact ComputableInPolyTime.unary_min.comp
    (computableInPolyTime_triBudget.prod (ComputableInPolyTime.unary_mul.comp (hwC.prod hpow)))

private theorem computableInPolyTime_verStepsM :
    ComputableInPolyTime (fun p : TriInp => verStepsM p.1.1 p.1.2 p.2) encTriInp encUnary := by
  have hnd : ComputableInPolyTime (fun p : TriInp => decodeM p.1.1) encTriInp
      encNondetOracleDesc :=
    computableInPolyTime_decodeM.comp computableInPolyTime_triIdx
  have hc : ComputableInPolyTime (fun p : TriInp => (decodeM p.1.1).2.1) encTriInp encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hnd)
  have hd : ComputableInPolyTime (fun p : TriInp => (decodeM p.1.1).2.2.1) encTriInp encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hnd))
  have hbase : ComputableInPolyTime
      (fun p : TriInp => 2 * p.2.length + 1 + witLenM p.1.1 p.1.2 p.2 + 1) encTriInp encUnary := by
    have hlen : ComputableInPolyTime (fun p : TriInp => p.2.length) encTriInp encUnary :=
      ComputableInPolyTime.length_bits.comp computableInPolyTime_triWord
    have h2 : ComputableInPolyTime (fun p : TriInp => 2 * p.2.length) encTriInp encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hlen)
    have h21 : ComputableInPolyTime (fun p : TriInp => 2 * p.2.length + 1) encTriInp encUnary :=
      ComputableInPolyTime.unary_add.comp (h2.prod (ComputableInPolyTime.const 1))
    have h21w : ComputableInPolyTime
        (fun p : TriInp => 2 * p.2.length + 1 + witLenM p.1.1 p.1.2 p.2) encTriInp encUnary :=
      ComputableInPolyTime.unary_add.comp (h21.prod computableInPolyTime_witLenM)
    exact ComputableInPolyTime.unary_add.comp (h21w.prod (ComputableInPolyTime.const 1))
  have hpow := computableInPolyTime_cappedPow.comp
    ((computableInPolyTime_triBudget.prod hbase).prod hd)
  exact ComputableInPolyTime.unary_min.comp
    (computableInPolyTime_triBudget.prod (ComputableInPolyTime.unary_mul.comp (hc.prod hpow)))

/-- Universal oracle verifier for `PathAcceptsWithin` given `((i, t, x), w)` with `i, t` unary. -/
private theorem computableInPolyTimeWithOracle_pathVerWithin (O : Set (List Bool)) :
    ComputableInPolyTimeWithOracle O
      (fun p : ((ℕ × ℕ) × List Bool) × List Bool =>
        decide (oRunOutput O (decodeM p.1.1.1).1
          (encPair encBits encBits (p.1.2, p.2)) (verStepsM p.1.1.1 p.1.1.2 p.1.2) = [true]))
      (encPair (encPair (encPair encUnary encUnary) encBits) encBits) encBool := by
  let Q := ((ℕ × ℕ) × List Bool) × List Bool
  let encQ : Q ↪ List Bool := encPair (encPair (encPair encUnary encUnary) encBits) encBits
  have hp1 : ComputableInPolyTime (fun q : Q => q.1) encQ
      (encPair (encPair encUnary encUnary) encBits) := ComputableInPolyTime.fst _ _
  have hdesc : ComputableInPolyTime (fun q : Q => (decodeM q.1.1.1).1) encQ encBitOracleDesc :=
    (ComputableInPolyTime.fst _ _).comp
      (computableInPolyTime_decodeM.comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hp1)))
  have hpair : ComputableInPolyTime (fun q : Q => encPair encBits encBits (q.1.2, q.2))
      encQ encBits :=
    (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl).comp
      (((ComputableInPolyTime.snd _ _).comp hp1).prod (ComputableInPolyTime.snd _ _))
  have hsteps : ComputableInPolyTime (fun q : Q => verStepsM q.1.1.1 q.1.1.2 q.1.2)
      encQ encUnary :=
    computableInPolyTime_verStepsM.comp hp1
  have hrun := (computableInPolyTimeWithOracle_oRunOutput O).preprocess
    ((hdesc.prod hpair).prod hsteps)
  exact hrun.map (ComputableInPolyTime.decide_eq' ComputableInPolyTime.id'
    (ComputableInPolyTime.const [true]))

/-- Soundness of `M_i^O`: `MLang O i` is in `NP^O` with exact `acceptCount` matching
`acceptCountM O i`. -/
theorem exists_verifier_of_MLang (O : Set (List Bool)) (i : ℕ) :
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool ∧
      ∀ x, acceptCount V x (p.eval x.length) = acceptCountM O i x := by
  let p : Polynomial ℕ := Polynomial.X ^ i + Polynomial.C i
  have hp_eval (x : List Bool) : p.eval x.length = clockM i x := by
    simp [p, clockM]
  let k : List Bool → ℕ := fun x => witLenM i (clockM i x) x
  let V0 : List Bool × List Bool → Bool := fun xw =>
    decide (oRunOutput O (decodeM i).1
      (encPair encBits encBits (xw.1, xw.2)) (verStepsM i (clockM i xw.1) xw.1) = [true])
  have hclk : ComputableInPolyTime (fun x : List Bool => clockM i x) encBits encUnary :=
    ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.unary_pow i).comp ComputableInPolyTime.length_bits).prod
        (ComputableInPolyTime.const i))
  have hk : ComputableInPolyTime k encBits encUnary :=
    computableInPolyTime_witLenM.comp (((ComputableInPolyTime.const i).prod hclk).prod
      ComputableInPolyTime.id')
  have hV0 : ComputableInPolyTimeWithOracle O V0 (encPair encBits encBits) encBool :=
    (computableInPolyTimeWithOracle_pathVerWithin O).preprocess
      ((((ComputableInPolyTime.const i).prod
          (hclk.comp (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  refine ⟨p, padVerifier k V0, computableInPolyTimeWithOracle_padVerifier hk hV0, fun x => ?_⟩
  rw [hp_eval x, acceptCount_padVerifier_of_le k V0 (witLenM_le i (clockM i x) x)]
  classical
  simp only [acceptCount, acceptCountM, V0, k, PathAcceptsM, PathAcceptsWithin, List.length_ofFn,
    true_and, decide_eq_true_eq]

/-- Every `MLang O i` belongs to `NPWithOracle O encBits`. -/
theorem MLang_mem_NPWithOracle (O : Set (List Bool)) (i : ℕ) :
    MLang O i ∈ NPWithOracle O encBits := by
  obtain ⟨p, V, hV, hcnt⟩ := exists_verifier_of_MLang O i
  refine ⟨p, V, hV, fun x => ?_⟩
  simp only [encBits_apply]
  rw [← acceptCount_pos_iff, hcnt x, acceptCountM_pos_iff]
  rfl

/-- If `M_i^O` has at most one accepting path on every input, then `MLang O i ∈ UP^O`. -/
theorem MLang_mem_UPWithOracle_of_le_one (O : Set (List Bool)) (i : ℕ)
    (h : ∀ x, acceptCountM O i x ≤ 1) :
    MLang O i ∈ UPWithOracle O encBits := by
  obtain ⟨p, V, hV, hcnt⟩ := exists_verifier_of_MLang O i
  rw [mem_UPWithOracle]
  refine ⟨p, V, hV, fun x => by simp only [encBits_apply]; rw [hcnt x]; exact h x, fun x => ?_⟩
  simp only [encBits_apply]
  rw [hcnt x]
  have hle := h x
  change MAccepts O i x ↔ acceptCountM O i x = 1
  rw [← acceptCountM_pos_iff]
  omega

private theorem polynomial_eval_le_monomial (p : Polynomial ℕ) :
    ∃ wC wD : ℕ, ∀ n : ℕ, p.eval n ≤ wC * (n + 1) ^ wD := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k, p.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine Nat.mul_le_mul_left _ ?_
  calc n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
    _ ≤ (n + 1) ^ p.natDegree := Nat.pow_le_pow_right (Nat.succ_pos n) hkd

private theorem computableInPolyTime_polynomial_eval (p : Polynomial ℕ) :
    ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary := by
  have hpoly : ∀ q : Polynomial ℕ,
      ComputableInPolyTime (fun n : ℕ => q.eval n) encUnary encUnary := by
    intro q
    induction q using Polynomial.induction_on' with
    | add f g hf hg =>
      exact (ComputableInPolyTime.unary_add.comp (hf.prod hg)).of_enc_eq fun n => by
        simp [Polynomial.eval_add]
    | monomial k a =>
      exact (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const a).prod (ComputableInPolyTime.unary_pow k))).of_enc_eq
        fun n => by simp [Polynomial.eval_monomial]
  exact (hpoly p).comp ComputableInPolyTime.length_bits

/-- **General completeness of `M_enum`**: any oracle verifier `(p, V)` in `FP^O` is simulated with
exact `acceptCount` preservation by `M_i^O` for arbitrarily large indices `i ≥ N`. -/
theorem exists_index_M_of_verifier (O : Set (List Bool)) (p : Polynomial ℕ)
    (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ 1 ≤ i ∧
      (∀ x, acceptCountM O i x = acceptCount V x (p.eval x.length)) ∧
      (∀ x, MAccepts O i x ↔ ∃ w, w.length = p.eval x.length ∧ V (x, w) = true) := by
  obtain ⟨wC, wD, hw_le⟩ := polynomial_eval_le_monomial p
  let V' : List Bool × List Bool → Bool := padVerifier (fun x => p.eval x.length) V
  have hV' : ComputableInPolyTimeWithOracle O V' (encPair encBits encBits) encBool :=
    computableInPolyTimeWithOracle_padVerifier (computableInPolyTime_polynomial_eval p) hV
  obtain ⟨program, hcert, hprog⟩ := hV'
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let C : ℕ := max wC (c * (2 + wC) ^ d)
  let D : ℕ := max wD (max 1 wD * d)
  have hbound : ∀ n : ℕ,
      wC * (n + 1) ^ wD ≤ C * (n + 1) ^ D ∧
      c * (2 * n + 1 + wC * (n + 1) ^ wD + 1) ^ d ≤ C * (n + 1) ^ D := by
    intro n
    have hpos : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : wC * (n + 1) ^ wD ≤ C * (n + 1) ^ D :=
      Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hpos (le_max_left _ _))
    have h2 : 2 * n + 1 + wC * (n + 1) ^ wD + 1 ≤ (2 + wC) * (n + 1) ^ max 1 wD := by
      have ha : 2 * n + 2 ≤ 2 * (n + 1) ^ max 1 wD := by
        have hp : n + 1 ≤ (n + 1) ^ max 1 wD :=
          Nat.le_self_pow (by omega) (n + 1)
        omega
      have hb : wC * (n + 1) ^ wD ≤ wC * (n + 1) ^ max 1 wD :=
        Nat.mul_le_mul_left wC (Nat.pow_le_pow_right hpos (le_max_right _ _))
      nlinarith
    have h3 : (2 * n + 1 + wC * (n + 1) ^ wD + 1) ^ d ≤
        (2 + wC) ^ d * (n + 1) ^ (max 1 wD * d) := by
      calc (2 * n + 1 + wC * (n + 1) ^ wD + 1) ^ d
          ≤ ((2 + wC) * (n + 1) ^ max 1 wD) ^ d := Nat.pow_le_pow_left h2 d
        _ = (2 + wC) ^ d * ((n + 1) ^ max 1 wD) ^ d := mul_pow _ _ _
        _ = (2 + wC) ^ d * (n + 1) ^ (max 1 wD * d) := by rw [← pow_mul]
    have h4 : c * (2 * n + 1 + wC * (n + 1) ^ wD + 1) ^ d ≤ C * (n + 1) ^ D := by
      calc c * (2 * n + 1 + wC * (n + 1) ^ wD + 1) ^ d
          ≤ c * ((2 + wC) ^ d * (n + 1) ^ (max 1 wD * d)) := Nat.mul_le_mul_left c h3
        _ = (c * (2 + wC) ^ d) * (n + 1) ^ (max 1 wD * d) := by ring
        _ ≤ C * (n + 1) ^ D :=
          Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hpos (le_max_right _ _))
    exact ⟨h1, h4⟩
  obtain ⟨I, hI⟩ := poly_le_pow_add_self C D
  let nd : NondetOracleDesc := (ofMultiTapePTM machine, c, d, wC, wD)
  obtain ⟨i, hiN, hi1, hunf⟩ :=
    exists_index_with_unframe (encNondetOracleDesc nd) (max N I)
  have hdec : decodeM i = nd := by
    simp only [decodeM, hunf, decNondetOracleDesc.decode_enc]
  have hwit (x : List Bool) : witLenM i (clockM i x) x = wC * (x.length + 1) ^ wD := by
    simp only [witLenM, hdec, nd, min_mul_cappedPow_eq]
    exact min_eq_right ((hbound x.length).1.trans (hI i ((le_max_right N I).trans hiN) x.length))
  have hver (x : List Bool) :
      verStepsM i (clockM i x) x = c * (2 * x.length + 1 + wC * (x.length + 1) ^ wD + 1) ^ d := by
    simp only [verStepsM, hdec, nd, hwit x, min_mul_cappedPow_eq]
    exact min_eq_right ((hbound x.length).2.trans (hI i ((le_max_right N I).trans hiN) x.length))
  have hpath (x w : List Bool) (hw : w.length = wC * (x.length + 1) ^ wD) :
      PathAcceptsM O i x w ↔ V' (x, w) = true := by
    have hlen_enc : (encPair encBits encBits (x, w)).length =
        2 * x.length + 1 + wC * (x.length + 1) ^ wD := by
      simp [hw]
    simp only [PathAcceptsM, PathAcceptsWithin, hwit x, hw, true_and, hdec, nd, hver x]
    rw [← hlen_enc, oRunOutput_ofMultiTapePTM, hrun (x, w) (languageOracle O), hprog (x, w)]
    cases V' (x, w) <;> simp [encBool_apply]
  have hcnt (x : List Bool) : acceptCountM O i x = acceptCount V x (p.eval x.length) := by
    classical
    have h1 : acceptCountM O i x = acceptCount V' x (wC * (x.length + 1) ^ wD) := by
      simp only [acceptCountM, acceptCount]
      have hlen := hwit x
      revert hlen
      generalize witLenM i (clockM i x) x = L
      rintro rfl
      congr 1
      ext w
      simp [hpath x (List.ofFn w) List.length_ofFn]
    rw [h1, acceptCount_padVerifier_of_le _ V (hw_le x.length)]
  refine ⟨i, (le_max_left N I).trans hiN, hi1, hcnt, fun x => ?_⟩
  rw [← acceptCountM_pos_iff, hcnt x, acceptCount_pos_iff]

/-- **Uniform deterministic completeness of `M_enum`**: any oracle-PPT decision program on
`(x, w)` is simulated uniformly across all oracles `O` by `M_i^O` (with empty witness) for
arbitrarily large `i ≥ N`. -/
theorem exists_index_M_of_oracleProgram
    {program : List Bool × List Bool → WordQueryComp Unit Bool}
    (hcert : Probability.IsOraclePPTOn (encPair encBits encBits) encBool
      (fun p => OracleComp.interpret ProbOracleComp.query (program p))) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ 1 ≤ i ∧ ∀ (O : Set (List Bool)) (x : List Bool),
      MAccepts O i x ↔
        OracleComp.interpret (m := Id) (languageOracle O) (program (x, [])) = true := by
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let C : ℕ := c * 2 ^ d
  obtain ⟨I, hI⟩ := poly_le_pow_add_self C d
  let nd : NondetOracleDesc := (ofMultiTapePTM machine, c, d, 0, 0)
  obtain ⟨i, hiN, hi1, hunf⟩ :=
    exists_index_with_unframe (encNondetOracleDesc nd) (max N I)
  have hdec : decodeM i = nd := by
    simp only [decodeM, hunf, decNondetOracleDesc.decode_enc]
  have hwit (x : List Bool) : witLenM i (clockM i x) x = 0 := by
    simp [witLenM, hdec, nd]
  have hver (x : List Bool) : verStepsM i (clockM i x) x = c * (2 * x.length + 1 + 1) ^ d := by
    simp only [verStepsM, hdec, nd, hwit x, add_zero, min_mul_cappedPow_eq]
    have hle : c * (2 * x.length + 1 + 1) ^ d ≤ C * (x.length + 1) ^ d := by
      have : (2 * x.length + 1 + 1) ^ d = 2 ^ d * (x.length + 1) ^ d := by
        rw [show 2 * x.length + 1 + 1 = 2 * (x.length + 1) by omega, mul_pow]
      rw [this]; dsimp only [C]; ring_nf; exact le_rfl
    exact min_eq_right (hle.trans (hI i ((le_max_right N I).trans hiN) x.length))
  refine ⟨i, (le_max_left N I).trans hiN, hi1, fun O x => ?_⟩
  have hlen_enc : (encPair encBits encBits (x, [])).length = 2 * x.length + 1 := by simp
  constructor
  · rintro ⟨w, hwlen, hacc⟩
    rw [hwit x] at hwlen
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero hwlen
    subst hwnil
    simp only [hdec, nd, hver x] at hacc
    rw [← hlen_enc, oRunOutput_ofMultiTapePTM, hrun (x, []) (languageOracle O)] at hacc
    cases hval : OracleComp.interpret (m := Id) (languageOracle O) (program (x, []))
    · simp [hval, encBool_apply] at hacc
    · rfl
  · intro htrue
    refine ⟨[], by simp [hwit x], ?_⟩
    simp only [hdec, nd, hver x]
    rw [← hlen_enc, oRunOutput_ofMultiTapePTM, hrun (x, []) (languageOracle O), htrue]
    rfl

/-- Every language in `NP^O` is accepted by `M_i^O` for arbitrarily large `i ≥ N`. -/
theorem exists_index_M_of_NPWithOracle (O : Set (List Bool)) {L : Set (List Bool)}
    (hL : L ∈ NPWithOracle O encBits) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ 1 ≤ i ∧ MLang O i = L := by
  obtain ⟨p, V, hV, hspec⟩ := hL
  obtain ⟨i, hiN, hi1, _, hacc⟩ := exists_index_M_of_verifier O p V hV N
  refine ⟨i, hiN, hi1, Set.ext fun x => ?_⟩
  change MAccepts O i x ↔ x ∈ L
  simpa only [encBits_apply] using (hacc x).trans (hspec x).symm

/-- Every language in `UP^O` is accepted unambiguously by `M_i^O` for arbitrarily large `i ≥ N`. -/
theorem exists_index_M_of_UPWithOracle (O : Set (List Bool)) {L : Set (List Bool)}
    (hL : L ∈ UPWithOracle O encBits) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ 1 ≤ i ∧ (∀ x, acceptCountM O i x ≤ 1) ∧ MLang O i = L := by
  rw [mem_UPWithOracle] at hL
  obtain ⟨p, V, hV, hle, hspec⟩ := hL
  obtain ⟨i, hiN, hi1, hcnt, _⟩ := exists_index_M_of_verifier O p V hV N
  refine ⟨i, hiN, hi1, fun x => by
    rw [hcnt x]; simpa only [encBits_apply] using hle x, Set.ext fun x => ?_⟩
  change MAccepts O i x ↔ x ∈ L
  rw [← acceptCountM_pos_iff, hcnt x]
  have hs := hspec x
  have hl := hle x
  simp only [encBits_apply] at hs hl
  rw [hs]
  omega

/-! ### Standard `NP^O`-complete language `K_lang O` -/

/-- The standard `NP^O`-complete language:
`K^O = {⟨0^i, 0^t, x⟩ | i ≥ 1 and M_i^O(x) accepts in at most t steps}`. -/
def K_lang (O : Set (List Bool)) : Set (List Bool) :=
  {u | ∃ i t x, 1 ≤ i ∧
    u = pair3 (List.replicate i false) (List.replicate t false) x ∧ AcceptsWithin O i t x}

theorem mem_K_lang_iff {O : Set (List Bool)} {u : List Bool} :
    u ∈ K_lang O ↔
      ∃ i t x, 1 ≤ i ∧
        u = pair3 (List.replicate i false) (List.replicate t false) x ∧ AcceptsWithin O i t x :=
  Iff.rfl

private theorem all_false_eq_replicate (w : List Bool) :
    w.all (fun b => !b) = true ↔ w = List.replicate w.length false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b
    · simp only [List.all_cons, Bool.not_false, Bool.true_and, List.length_cons,
        List.replicate_succ, List.cons.injEq, true_and]
      exact ih
    · simp [List.replicate_succ]

/-- `K_lang O` belongs to `NP^O`. -/
theorem K_lang_mem_NPWithOracle (O : Set (List Bool)) : K_lang O ∈ NPWithOracle O encBits := by
  let parse : List Bool → Option ((ℕ × ℕ) × List Bool) := fun u =>
    match tupleDecode u with
    | some [u0, u1, x] =>
      if u0.all (fun b => !b) && u1.all (fun b => !b) && decide (1 ≤ u0.length) then
        some ((u0.length, u1.length), x)
      else none
    | _ => none
  have hparse_spec (u : List Bool) (i t : ℕ) (x : List Bool) :
      parse u = some ((i, t), x) ↔
        1 ≤ i ∧ u = pair3 (List.replicate i false) (List.replicate t false) x := by
    constructor
    · intro h
      unfold parse at h
      cases hdec : tupleDecode u with
      | none => simp [hdec] at h
      | some xs =>
        rw [hdec] at h
        match xs with
        | [u0, u1, x'] =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          split_ifs at h with hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hu0 := (all_false_eq_replicate u0).mp hc.1.1
          have hu1 := (all_false_eq_replicate u1).mp hc.1.2
          have hu := tupleDecode_eq_some_iff.mp hdec
          refine ⟨hc.2, ?_⟩
          rw [hu, pair3_eq, ← hu0, ← hu1]
        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases h
    · rintro ⟨hi, rfl⟩
      unfold parse
      rw [pair3_eq, tupleDecode_tupleEncode]
      have h0 : (List.replicate i false).all (fun b => !b) = true := by
        rw [all_false_eq_replicate, List.length_replicate]
      have h1 : (List.replicate t false).all (fun b => !b) = true := by
        rw [all_false_eq_replicate, List.length_replicate]
      simp [h0, h1, hi]
  have hparse_poly : ComputableInPolyTime parse encBits
      (encOption (encPair (encPair encUnary encUnary) encBits)) := by
    let encT := encPair (encPair encUnary encUnary) encBits
    let check : List (List Bool) → Option ((ℕ × ℕ) × List Bool) := fun xs =>
      if decide (xs.length = 3) then
        let u0 := xs.getD 0 []
        let u1 := xs.getD 1 []
        let x := xs.getD 2 []
        if u0.all (fun b => !b) && u1.all (fun b => !b) && decide (1 ≤ u0.length) then
          some ((u0.length, u1.length), x)
        else none
      else none
    have hcheck : ComputableInPolyTime check (encList encBits) (encOption encT) := by
      have hlen3 : ComputableInPolyTime (fun xs : List (List Bool) => decide (xs.length = 3))
          (encList encBits) encBool :=
        ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_list encBits)
          (ComputableInPolyTime.const 3)
      have hu0 : ComputableInPolyTime (fun xs : List (List Bool) => xs.getD 0 [])
          (encList encBits) encBits :=
        (ComputableInPolyTime.listGetD (encA := encBits) []).comp
          (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))
      have hu1 : ComputableInPolyTime (fun xs : List (List Bool) => xs.getD 1 [])
          (encList encBits) encBits :=
        (ComputableInPolyTime.listGetD (encA := encBits) []).comp
          (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
      have hx : ComputableInPolyTime (fun xs : List (List Bool) => xs.getD 2 [])
          (encList encBits) encBits :=
        (ComputableInPolyTime.listGetD (encA := encBits) []).comp
          (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))
      have hall (f : List (List Bool) → List Bool)
          (hf : ComputableInPolyTime f (encList encBits) encBits) :
          ComputableInPolyTime (fun xs => (f xs).all (fun b => !b)) (encList encBits) encBool :=
        ComputableInPolyTime.allWithEncoding
          (encA := encBool) (encL := encBits)
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encBool encBool))
          (ComputableInPolyTime.const true) hf
      have hpos0 : ComputableInPolyTime (fun xs : List (List Bool) =>
          decide (1 ≤ (xs.getD 0 []).length)) (encList encBits) encBool :=
        ComputableInPolyTime.unary_le.comp
          ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.length_bits.comp hu0))
      have hcond : ComputableInPolyTime (fun xs : List (List Bool) =>
          (xs.getD 0 []).all (fun b => !b) && (xs.getD 1 []).all (fun b => !b) &&
            decide (1 ≤ (xs.getD 0 []).length)) (encList encBits) encBool :=
        ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp ((hall _ hu0).prod (hall _ hu1))).prod hpos0)
      have hsome : ComputableInPolyTime (fun xs : List (List Bool) =>
          some (((xs.getD 0 []).length, (xs.getD 1 []).length), xs.getD 2 []))
          (encList encBits) (encOption encT) :=
        (ComputableInPolyTime.optionSome encT).comp
          (((ComputableInPolyTime.length_bits.comp hu0).prod
              (ComputableInPolyTime.length_bits.comp hu1)).prod hx)
      exact hlen3.ite (hcond.ite hsome (ComputableInPolyTime.const none))
        (ComputableInPolyTime.const none)
    refine (ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : List Bool) (xs : List (List Bool)) => check xs)
      computableInPolyTime_tupleDecode (ComputableInPolyTime.const none)
      (hcheck.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun u => ?_
    unfold parse check
    cases tupleDecode u with
    | none => rfl
    | some xs =>
      match xs with
      | [u0, u1, x] => rfl
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp
  let V : List Bool × List Bool → Bool := fun uw =>
    match parse uw.1 with
    | none => false
    | some ((i, t), x) =>
      let w := uw.2.take (witLenM i t x)
      decide (oRunOutput O (decodeM i).1 (encPair encBits encBits (x, w))
        (verStepsM i t x) = [true])
  have hV : ComputableInPolyTimeWithOracle O V (encPair encBits encBits) encBool := by
    let P := List Bool × List Bool
    let encP : P ↪ List Bool := encPair encBits encBits
    let T := (ℕ × ℕ) × List Bool
    let encT : T ↪ List Bool := encPair (encPair encUnary encUnary) encBits
    have hparse_fst : ComputableInPolyTime (fun p : P => parse p.1) encP (encOption encT) :=
      hparse_poly.comp (ComputableInPolyTime.fst _ _)
    have hdef : ComputableInPolyTime (fun p : P => (parse p.1).getD ((0, 0), [])) encP encT :=
      ComputableInPolyTime.optionGetDWithInput hparse_fst (ComputableInPolyTime.const ((0, 0), []))
    have htake : ComputableInPolyTime
        (fun p : P =>
          let itx := (parse p.1).getD ((0, 0), [])
          (itx, p.2.take (witLenM itx.1.1 itx.1.2 itx.2)))
        encP (encPair encT encBits) :=
      hdef.prod (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _)
        (computableInPolyTime_witLenM.comp hdef))
    have hrun := (computableInPolyTimeWithOracle_pathVerWithin O).preprocess htake
    have hisSome : ComputableInPolyTime (fun p : P => (parse p.1).isSome) encP encBool :=
      ComputableInPolyTime.optionIsSome hparse_fst
    have hcomb := ((hisSome.computableInPolyTimeWithOracle O).prod hrun).map
      ComputableInPolyTime.bool_and
    refine computableInPolyTimeWithOracle_congr hcomb fun p => ?_
    dsimp only [V]
    cases hp : parse p.1 with
    | none => simp
    | some itx =>
      rcases itx with ⟨⟨i, t⟩, x⟩
      simp
  refine ⟨Polynomial.X, V, hV, fun u => ?_⟩
  simp only [Polynomial.eval_X, encBits_apply]
  constructor
  · rintro ⟨i, t, x, hi, rfl, w, hw_len, hw_out⟩
    have ht_le : t ≤ (pair3 (List.replicate i false) (List.replicate t false) x).length := by
      rw [length_pair3]
      simp
      omega
    have hwl_le : witLenM i t x ≤
        (pair3 (List.replicate i false) (List.replicate t false) x).length :=
      (witLenM_le i t x).trans ht_le
    refine ⟨w ++ List.replicate ((pair3 (List.replicate i false)
      (List.replicate t false) x).length - witLenM i t x) false, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, hw_len]
      omega
    · have hp : parse (pair3 (List.replicate i false) (List.replicate t false) x) =
          some ((i, t), x) := (hparse_spec _ i t x).mpr ⟨hi, rfl⟩
      simp only [V, hp, List.take_left' hw_len, hw_out, decide_true]
  · rintro ⟨w', hw'_len, hV_true⟩
    cases hp : parse u with
    | none => simp [V, hp] at hV_true
    | some itx =>
      rcases itx with ⟨⟨i, t⟩, x⟩
      obtain ⟨hi, rfl⟩ := (hparse_spec u i t x).mp hp
      have ht_le : t ≤ (pair3 (List.replicate i false) (List.replicate t false) x).length := by
        rw [length_pair3]
        simp
        omega
      have hwl_le : witLenM i t x ≤ w'.length := by
        rw [hw'_len]
        exact (witLenM_le i t x).trans ht_le
      simp only [V, hp, decide_eq_true_eq] at hV_true
      exact ⟨i, t, x, hi, rfl, w'.take (witLenM i t x), by simp [hwl_le], hV_true⟩

/-- Exact characterization of `K_lang O` on standard-clock encodings `⟨0^i, 0^{|x|^i + i}, x⟩`. -/
theorem pair3_mem_K_lang_iff {O : Set (List Bool)} {i : ℕ} (hi : 1 ≤ i) (x : List Bool) :
    pair3 (List.replicate i false) (List.replicate (x.length ^ i + i) false) x ∈ K_lang O ↔
      MAccepts O i x := by
  constructor
  · rintro ⟨i', t', x', _, heq, hacc⟩
    have heq' : tupleEncode [List.replicate i false, List.replicate (x.length ^ i + i) false, x] =
        tupleEncode [List.replicate i' false, List.replicate t' false, x'] := by
      simpa only [pair3_eq] using heq
    have hinj := tupleEncode_injective heq'
    simp only [List.cons.injEq, and_true] at hinj
    rcases hinj with ⟨hi_eq, ht_eq, rfl⟩
    have hi_val : i = i' := by
      have := congrArg List.length hi_eq
      simpa using this
    have ht_val : x.length ^ i + i = t' := by
      have := congrArg List.length ht_eq
      simpa using this
    subst hi_val
    subst ht_val
    exact hacc
  · intro hx
    exact ⟨i, clockM i x, x, hi, rfl, hx⟩

/-- `K_lang O` is `≤_m^{p,O}`-complete for `NP^O`. -/
theorem K_lang_npCompleteWithOracle (O : Set (List Bool)) :
    PolyTimeCompleteWithOracle O (NPWithOracle O encBits) (K_lang O) := by
  rw [polyTimeCompleteWithOracle_iff, polyTimeHardWithOracle_iff]
  refine ⟨K_lang_mem_NPWithOracle O, fun L hL => ?_⟩
  rw [polyTimeReducibleWithOracle_iff]
  obtain ⟨i, hi1, _, hML⟩ := exists_index_M_of_NPWithOracle O hL 1
  let r : List Bool → List Bool := fun x =>
    pair3 (List.replicate i false) (List.replicate (clockM i x) false) x
  have hr : ComputableInPolyTime r encBits encBits := by
    have hclk : ComputableInPolyTime (fun x : List Bool => clockM i x) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.unary_pow i).comp ComputableInPolyTime.length_bits).prod
          (ComputableInPolyTime.const i))
    have h1 : ComputableInPolyTime (fun _ : List Bool => List.replicate i false)
        encBits encBits := ComputableInPolyTime.const _
    have h2 : ComputableInPolyTime (fun x : List Bool => List.replicate (clockM i x) false)
        encBits encBits := (ComputableInPolyTime.bitsReplicate false).comp hclk
    have hlist : ComputableInPolyTime
        (fun x : List Bool => [List.replicate i false, List.replicate (clockM i x) false, x])
        encBits (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        (h1.prod ((ComputableInPolyTime.cons encBits).comp
          (h2.prod ((ComputableInPolyTime.cons encBits).comp
            (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))))))
    exact (computableInPolyTime_tupleEncode.comp hlist).of_enc_eq fun x => by
      simp [r, pair3_eq]
  refine ⟨r, hr.computableInPolyTimeWithOracle O, fun x => ?_⟩
  rw [← hML]
  constructor
  · intro hx
    exact ⟨i, clockM i x, x, hi1, rfl, hx⟩
  · rintro ⟨i', t', x', _, heq, hacc⟩
    have heq' : tupleEncode [List.replicate i false, List.replicate (clockM i x) false, x] =
        tupleEncode [List.replicate i' false, List.replicate t' false, x'] := by
      simpa only [r, pair3_eq] using heq
    have hinj := tupleEncode_injective heq'
    simp only [List.cons.injEq, and_true] at hinj
    rcases hinj with ⟨hi_eq, ht_eq, rfl⟩
    have hi_val : i = i' := by
      have := congrArg List.length hi_eq
      simpa using this
    have ht_val : clockM i x = t' := by
      have := congrArg List.length ht_eq
      simpa using this
    subst hi_val
    subst ht_val
    exact hacc

/-- `K_lang O` is nonempty for every oracle `O`. -/
theorem K_lang_nonempty (O : Set (List Bool)) : (K_lang O).Nonempty := by
  have huniv : (Set.univ : Set (List Bool)) ∈ NPWithOracle O encBits := by
    refine ⟨0, fun _ => true, (ComputableInPolyTime.const true).computableInPolyTimeWithOracle O,
      fun x => ?_⟩
    exact ⟨fun _ => ⟨[], by simp, rfl⟩, fun _ => trivial⟩
  have hhard := (polyTimeCompleteWithOracle_iff.mp (K_lang_npCompleteWithOracle O)).2
  obtain ⟨r, _, hr⟩ := polyTimeReducibleWithOracle_iff.mp
    ((polyTimeHardWithOracle_iff.mp hhard) Set.univ huniv)
  exact ⟨r [], (hr []).mp trivial⟩

/-! ### Finite partial oracles and Lemma 5 -/

/-- A finite partial oracle is a bit string specifying oracle membership in length-lexicographic
(`dyad`) order on all words `q` with `dyad q < w.length`. -/
abbrev PartialOracle := List Bool

/-- Total oracle obtained from a partial oracle `w` by answering `false` outside its domain. -/
def toOracle (w : PartialOracle) : Set (List Bool) :=
  {q | w.getD (dyad q) false = true}

/-- Prefix extension relation `w ⊑ v` on finite partial oracles. -/
def Extends (w v : PartialOracle) : Prop := w <+: v

/-- Total oracle `O` extends finite partial oracle `w`. -/
def TotalExtends (w : PartialOracle) (O : Set (List Bool)) : Prop :=
  ∀ q, dyad q < w.length → (q ∈ O ↔ w.getD (dyad q) false = true)

theorem toOracle_mem_iff (w : PartialOracle) (q : List Bool) :
    q ∈ toOracle w ↔ w.getD (dyad q) false = true := Iff.rfl

theorem toOracle_eq_false_of_le {w : PartialOracle} {q : List Bool} (h : w.length ≤ dyad q) :
    q ∉ toOracle w := by
  simp [toOracle, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem extends_refl (w : PartialOracle) : Extends w w := List.prefix_refl w

theorem extends_append (w u : PartialOracle) : Extends w (w ++ u) := List.prefix_append w u

theorem extends_iff_prefix {w v : PartialOracle} : Extends w v ↔ w <+: v := Iff.rfl

theorem extends_trans {w₁ w₂ w₃ : PartialOracle} (h12 : Extends w₁ w₂) (h23 : Extends w₂ w₃) :
    Extends w₁ w₃ := h12.trans h23

theorem extends_length_le {w v : PartialOracle} (h : Extends w v) : w.length ≤ v.length :=
  h.length_le

theorem totalExtends_iff {w : PartialOracle} {O : Set (List Bool)} :
    TotalExtends w O ↔ ∀ q, dyad q < w.length → (q ∈ O ↔ q ∈ toOracle w) := Iff.rfl

theorem totalExtends_apply {w : PartialOracle} {O : Set (List Bool)}
    (hO : TotalExtends w O) {q : List Bool} (hq : dyad q < w.length) :
    q ∈ O ↔ q ∈ toOracle w := hO q hq

theorem mem_toOracle_append_self (w : PartialOracle) :
    dyadInv w.length ∈ toOracle (w ++ [true]) := by
  simp [toOracle, dyad_dyadInv]

theorem totalExtends_toOracle (w : PartialOracle) : TotalExtends w (toOracle w) :=
  fun _ _ => Iff.rfl

theorem totalExtends_of_extends {w v : PartialOracle} {O : Set (List Bool)}
    (hwv : Extends w v) (hvO : TotalExtends v O) : TotalExtends w O := by
  intro q hq
  have hqv : dyad q < v.length := lt_of_lt_of_le hq hwv.length_le
  rw [hvO q hqv]
  obtain ⟨t, rfl⟩ := hwv
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]

theorem toOracle_mem_iff_of_extends {w v : PartialOracle} (hwv : Extends w v)
    {q : List Bool} (hq : dyad q < w.length) :
    q ∈ toOracle v ↔ q ∈ toOracle w :=
  totalExtends_of_extends hwv (totalExtends_toOracle v) q hq

theorem dyad_lt_two_pow_of_length_lt {q : List Bool} {m : ℕ} (h : q.length < m) :
    dyad q < 2 ^ m - 1 := by
  have h1 := dyad_lt_two_pow_succ_sub_one q
  have h2 : 2 ^ (q.length + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
  omega

/-- **Lemma 5** (Dose, MFCS 2019): whether `u ∈ K^O` depends only on oracle queries of length
strictly less than `|u|`. In particular, any two oracles agreeing on all words of length `< |u|`
(for instance any total oracle extending a partial oracle `w` with `|w| ≥ dyad u`) agree on
`u ∈ K^O`. -/
theorem lemma5_mem_K_iff_of_agree_lt {O₁ O₂ : Set (List Bool)} {u : List Bool}
    (h : ∀ q : List Bool, q.length < u.length → (q ∈ O₁ ↔ q ∈ O₂)) :
    u ∈ K_lang O₁ ↔ u ∈ K_lang O₂ := by
  have hdir (A B : Set (List Bool))
      (hab : ∀ q : List Bool, q.length < u.length → (q ∈ A ↔ q ∈ B))
      (hu : u ∈ K_lang A) : u ∈ K_lang B := by
    obtain ⟨i, t, x, hi, rfl, w, hw⟩ := hu
    refine ⟨i, t, x, hi, rfl, w, ?_⟩
    have hlt : t < (pair3 (List.replicate i false) (List.replicate t false) x).length := by
      rw [length_pair3]
      simp
      omega
    exact (pathAcceptsWithin_congr fun q hq =>
      (hab q (lt_of_le_of_lt (length_mem_pathQueriesWithin_le hq) hlt)).symm).1.mpr hw
  exact ⟨hdir O₁ O₂ h, hdir O₂ O₁ fun q hq => (h q hq).symm⟩

/-- Partial-oracle form of Lemma 5: if `dyad u ≤ w.length` and `TotalExtends w O`, then
`u ∈ K_lang O ↔ u ∈ K_lang (toOracle w)`. -/
theorem lemma5_mem_K_iff_partial {w : PartialOracle} {O : Set (List Bool)} {u : List Bool}
    (hw : dyad u ≤ w.length) (hO : TotalExtends w O) :
    u ∈ K_lang O ↔ u ∈ K_lang (toOracle w) := by
  apply lemma5_mem_K_iff_of_agree_lt
  intro q hq
  have hdyad : dyad q < w.length := lt_of_lt_of_le (dyad_lt_of_length_lt hq) hw
  exact hO q hdyad

/-! ### Codewords `c(i, x, y)` and Claim 7 -/

/-- Codeword `c(i, x, y) = ⟨0^i, 0^{|x|^i + i}, x, y⟩` used to encode proof-system computations
into the oracle. -/
def codeword (i : ℕ) (x y : List Bool) : List Bool :=
  pair4 (List.replicate i false) (List.replicate (x.length ^ i + i) false) x y

theorem codeword_eq_tupleEncode (i : ℕ) (x y : List Bool) :
    codeword i x y =
      tupleEncode [List.replicate i false, List.replicate (x.length ^ i + i) false, x, y] := by
  simp only [codeword, pair4_eq]

/-- **Claim 7(1)**: `codeword` is injective in `(i, x, y)`. -/
theorem claim7_codeword_inj {i₁ i₂ : ℕ} {x₁ x₂ y₁ y₂ : List Bool}
    (h : codeword i₁ x₁ y₁ = codeword i₂ x₂ y₂) :
    i₁ = i₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  have h' : tupleEncode [List.replicate i₁ false, List.replicate (x₁.length ^ i₁ + i₁) false,
      x₁, y₁] =
      tupleEncode [List.replicate i₂ false, List.replicate (x₂.length ^ i₂ + i₂) false,
      x₂, y₂] := by
    simpa only [codeword, pair4_eq] using h
  have hinj := tupleEncode_injective h'
  simp only [List.cons.injEq, and_true] at hinj
  rcases hinj with ⟨hi_eq, _, rfl, rfl⟩
  have hi : i₁ = i₂ := by
    have := congrArg List.length hi_eq
    simpa using this
  exact ⟨hi, rfl, rfl⟩

/-- Exact length of `codeword i x y`. -/
theorem length_codeword (i : ℕ) (x y : List Bool) :
    (codeword i x y).length = 2 * (i + (x.length ^ i + i) + x.length + y.length + 4) := by
  simp only [codeword, length_pair4, List.length_replicate]

/-- Every codeword has even length. -/
theorem even_length_codeword (i : ℕ) (x y : List Bool) : Even (codeword i x y).length := by
  rw [length_codeword]
  exact even_two_mul _

/-- **Claim 7(2)**: both the runtime bound `|x|^i + i` and `|y|` (even their sum!) are strictly
less than half the length of `codeword i x y`. -/
theorem claim7_codeword_bounds (i : ℕ) (x y : List Bool) :
    2 * ((x.length ^ i + i) + y.length) + 8 ≤ (codeword i x y).length := by
  rw [length_codeword]
  omega

/-- **Claim 7(3)**: no codeword has odd prime-power length `p^k` (`p` odd prime). -/
theorem claim7_codeword_ne_prime_pow (i : ℕ) (x y : List Bool) {p k : ℕ}
    (hodd : p % 2 = 1) :
    (codeword i x y).length ≠ p ^ k := by
  intro heq
  have heven : Even (p ^ k) := heq ▸ even_length_codeword i x y
  have h2dvd : 2 ∣ p ^ k := even_iff_two_dvd.mp heven
  have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  omega

/-- Every query of `F_i(x)` has `dyad` strictly less than `dyad (codeword i x y)`. -/
theorem dyad_query_lt_codeword {O : Set (List Bool)} {i : ℕ} {x y q : List Bool}
    (hq : q ∈ queriesF O i x) :
    dyad q < dyad (codeword i x y) := by
  have hqlen : q.length < (codeword i x y).length := by
    have h1 := length_mem_queriesF_le hq
    have h2 := claim7_codeword_bounds i x y
    omega
  exact dyad_lt_of_length_lt hqlen

/-- `y` has length strictly less than `codeword i x y`, so `dyad y < dyad (codeword i x y)`. -/
theorem dyad_target_lt_codeword (i : ℕ) (x y : List Bool) :
    dyad y < dyad (codeword i x y) := by
  have hylen : y.length < (codeword i x y).length := by
    have h2 := claim7_codeword_bounds i x y
    omega
  exact dyad_lt_of_length_lt hylen

end Papers.lipics_mfcs_2019_47
