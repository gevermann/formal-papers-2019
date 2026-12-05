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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Tape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Iteration
import Mathlib.Tactic.Linarith

/-!
# Universal Binary-Word Oracle Turing Machine Simulator

This module defines a concrete, decodable multi-tape binary-word oracle Turing machine description
`BitOracleDesc`, proves exact step-for-step equivalence with coin-fixed `Turing.MultiTapePTM`
machines (`ofMultiTapePTM`), establishes exact query-length-sum bounds (`sum_length_oRunQueries_le`)
and first-differing-query locality (`exists_common_diff_query_of_oRun_ne`), and certifies
polynomial-time universal oracle simulation (`computableInPolyTimeWithOracle_oRunOutput`) relative
to any oracle language `O : Set (List Bool)`.

## Main definitions

* `BitOracleDesc`, `encBitOracleDesc`, `decBitOracleDesc`: concrete binary-word oracle machine
  descriptions, encodings, and total polynomial-time decoders.
* `OConfig`, `oStepComp`, `oRunComp`, `oRunOutput`, `oRunQueries`: step-by-step execution and
  query-transcript extraction.
* `ofMultiTapePTM`: exact step-for-step compiler from `Turing.MultiTapePTM k Bool (Fin m) Unit`.

## Main results

* `length_oRunOutput_le`: output length after `t` steps is at most `t`.
* `sum_length_oRunQueries_le`: sum of lengths of all submitted oracle queries after `t` steps is
  at most `t`.
* `oRun_congr`, `exists_common_diff_query_of_oRun_ne`: oracle locality and first differing query.
* `oRunOutput_ofMultiTapePTM`: exact agreement with `MultiTapePTM.run (pure false)`.
* `computableInPolyTimeWithOracle_oRunOutput`: universal simulation in `FP^O` for unary step count.
-/

public section

namespace Papers.lipics_mfcs_2019_47

open Cslib Cslib.Complexity Cslib.Turing Turing Turing.MultiTapeTM Turing.MultiTapeMachine

/-! ### Machine descriptions, configurations, and encodings -/

/-- Decode a move code (`none ↦ 0`, `some true ↦ +1`, `some false ↦ -1`) to `SignType`. -/
def signOfCode : Option Bool → SignType
  | none => .zero
  | some true => .pos
  | some false => .neg

/-- Encode `SignType` as `Option Bool`. -/
def codeOfSign : SignType → Option Bool
  | .zero => none
  | .pos => some true
  | .neg => some false

@[simp]
theorem signOfCode_codeOfSign (s : SignType) : signOfCode (codeOfSign s) = s := by
  cases s <;> rfl

/-- Transition lookup key: `(state, inputSymbol, workTapeHeads, answerSymbol)`. -/
abbrev OKey := ℕ × Option Bool × List (Option Bool) × Option Bool

/-- Local transition action:
`(nextState, inputMove, workOps, outputBit, queryBit, answerMove)`. -/
abbrev OStepAct :=
  Option ℕ × Option Bool × List (Option (Option Bool) × Option Bool) ×
    Option Bool × Option Bool × Option Bool

/-- A machine instruction: either a local step (`Sum.inl`) or an oracle query (`Sum.inr next`). -/
abbrev OAction := OStepAct ⊕ ℕ

/-- Concrete description of a deterministic multi-tape binary-word oracle machine:
`(numWorkTapes, initialState, transitionTable)`. -/
abbrev BitOracleDesc := ℕ × ℕ × List (OKey × OAction)

/-- Configuration of a simulated binary-word oracle machine:
`(state, inputPos, workTapes, output, queryBuffer, answerTape)`. -/
abbrev OConfig :=
  Option ℕ × ℕ × List (BiTape Bool) × List Bool × List Bool × BiTape Bool

/-- Encoding of `OKey`. -/
abbrev encOKey : OKey ↪ List Bool :=
  encPair encNat
    (encPair (encOption encBool)
      (encPair (encList (encOption encBool)) (encOption encBool)))

/-- Encoding of `OStepAct`. -/
abbrev encOStepAct : OStepAct ↪ List Bool :=
  encPair (encOption encNat)
    (encPair (encOption encBool)
      (encPair (encList (encPair (encOption (encOption encBool)) (encOption encBool)))
        (encPair (encOption encBool) (encPair (encOption encBool) (encOption encBool)))))

/-- Encoding of `OAction`. -/
abbrev encOAction : OAction ↪ List Bool := encSum encOStepAct encNat

/-- Encoding of `BitOracleDesc` (`numWorkTapes` in unary, `initialState` and states in binary). -/
abbrev encBitOracleDesc : BitOracleDesc ↪ List Bool :=
  encPair encUnary (encPair encNat (encList (encPair encOKey encOAction)))

/-- Encoding of `OConfig`. -/
abbrev encOConfig : OConfig ↪ List Bool :=
  encPair (encOption encNat)
    (encPair encUnary
      (encPair (encList (encBiTape encBool))
        (encPair encBits (encPair encBits (encBiTape encBool)))))

/-- Total polynomial-time decoder for `BitOracleDesc`. -/
def decBitOracleDesc : Decoder encBitOracleDesc :=
  let decOptBool := Decoder.option Decoder.bool
  let decOKey := Decoder.nat.pair (decOptBool.pair ((Decoder.list decOptBool).pair decOptBool))
  let decWorkOp := (Decoder.option decOptBool).pair decOptBool
  let decOStepAct :=
    (Decoder.option Decoder.nat).pair
      (decOptBool.pair
        ((Decoder.list decWorkOp).pair (decOptBool.pair (decOptBool.pair decOptBool))))
  let decOAction := decOStepAct.sum Decoder.nat
  Decoder.unary.pair (Decoder.nat.pair (Decoder.list (decOKey.pair decOAction)))

/-! ### Step semantics and oracle-query execution -/

/-- Initial configuration of `d`. -/
def initOConfig (d : BitOracleDesc) : OConfig :=
  (some d.2.1, 1, List.replicate d.1 BiTape.nil, [], [], BiTape.nil)

/-- Read the input tape symbol at position `pos` (`0` and `x.length + 1` are blank). -/
def oInputSym (x : List Bool) (pos : ℕ) : Option Bool :=
  (none :: x.map some).getD pos none

/-- Clamped movement of the input head within `[0, xlen + 1]`. -/
def oMoveInput (xlen pos : ℕ) : Option Bool → ℕ
  | none => pos
  | some false => pos - 1
  | some true => min (pos + 1) (xlen + 1)

/-- Apply one local step operation to a `BiTape Bool`. -/
def applyOneWorkOp (t : BiTape Bool) (op : Option (Option Bool) × Option Bool) : BiTape Bool :=
  t.step (op.1, signOfCode op.2)

/-- Apply a list of work-tape operations, preserving the exact tape count. -/
def applyWorkOps (tapes : List (BiTape Bool))
    (ops : List (Option (Option Bool) × Option Bool)) : List (BiTape Bool) :=
  (tapes.zip ops).map (fun p => applyOneWorkOp p.1 p.2) ++ tapes.drop ops.length

theorem length_applyWorkOps (tapes : List (BiTape Bool))
    (ops : List (Option (Option Bool) × Option Bool)) :
    (applyWorkOps tapes ops).length = tapes.length := by
  simp only [applyWorkOps, List.length_append, List.length_map, List.length_zip, List.length_drop]
  omega

theorem spaceUsed_mem_applyWorkOps_le {tapes : List (BiTape Bool)}
    {ops : List (Option (Option Bool) × Option Bool)} {B : ℕ}
    (h : ∀ t ∈ tapes, t.spaceUsed ≤ B) :
    ∀ t ∈ applyWorkOps tapes ops, t.spaceUsed ≤ B + 1 := by
  intro t ht
  simp only [applyWorkOps, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨⟨t₀, op⟩, hmem, rfl⟩ | hdrop
  · have ht₀ : t₀ ∈ tapes := (List.of_mem_zip hmem).1
    exact (BiTape.spaceUsed_step_le t₀ _).trans (Nat.add_le_add_right (h t₀ ht₀) 1)
  · exact (h t (List.mem_of_mem_drop hdrop)).trans (Nat.le_succ B)

/-- Look up the transition action for `(d, x, cfg)` in `d.table`. -/
def oLookup (d : BitOracleDesc) (x : List Bool) (cfg : OConfig) : Option OAction :=
  match cfg.1 with
  | none => none
  | some q =>
    let key : OKey := (q, oInputSym x cfg.2.1, cfg.2.2.1.map BiTape.head, cfg.2.2.2.2.2.head)
    (d.2.2.find? fun e => decide (e.1 = key)).map Prod.snd

/-- Pending query next-state if `(d, x, cfg)` is about to submit an oracle query. -/
def oPendingQuery (d : BitOracleDesc) (x : List Bool) (cfg : OConfig) : Option ℕ :=
  match oLookup d x cfg with
  | some (.inr next) => some next
  | _ => none

/-- Execute a local transition action on `cfg`. -/
def oApplyStep (x : List Bool) (cfg : OConfig) (act : OStepAct) : OConfig :=
  (act.1, oMoveInput x.length cfg.2.1 act.2.1,
    applyWorkOps cfg.2.2.1 act.2.2.1,
    cfg.2.2.2.1 ++ act.2.2.2.1.toList,
    cfg.2.2.2.2.1 ++ act.2.2.2.2.1.toList,
    cfg.2.2.2.2.2.step (none, signOfCode act.2.2.2.2.2))

/-- Execute one local step (or halt if no entry matches); leaves query states unchanged. -/
def oLocalStep (d : BitOracleDesc) (x : List Bool) (cfg : OConfig) : OConfig :=
  match oLookup d x cfg with
  | none => (none, cfg.2)
  | some (.inl act) => oApplyStep x cfg act
  | some (.inr _) => cfg

/-- Install a one-bit oracle reply `b`, clear the query buffer, and enter state `next`. -/
def oReceive (next : ℕ) (cfg : OConfig) (b : Bool) : OConfig :=
  (some next, cfg.2.1, cfg.2.2.1, cfg.2.2.2.1, [], BiTape.mk₁ [b])

/-- One step of `d` on input `x` as a deterministic word-query program. -/
def oStepComp (d : BitOracleDesc) (x : List Bool) (cfg : OConfig) : WordQueryComp Unit OConfig :=
  if (oPendingQuery d x cfg).isSome then
    (fun b => oReceive ((oPendingQuery d x cfg).getD 0) cfg b) <$> queryBit cfg.2.2.2.2.1
  else
    pure (oLocalStep d x cfg)

/-- Run `d` on input `x` for `t` steps as a word-query program returning the final configuration. -/
def oRunComp (d : BitOracleDesc) (x : List Bool) (t : ℕ) : WordQueryComp Unit OConfig :=
  OracleComp.iterate t (oStepComp d x) (initOConfig d)

/-- Final configuration of `d` on input `x` after `t` steps against oracle `O`. -/
noncomputable def oRunCfg (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool) (t : ℕ) :
    OConfig :=
  OracleComp.interpret (m := Id) (languageOracle O) (oRunComp d x t)

/-- Output word of `d` on input `x` after `t` steps against oracle `O`. -/
noncomputable def oRunOutput (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool) (t : ℕ) :
    List Bool :=
  (oRunCfg O d x t).2.2.2.1

/-- List of oracle query words submitted by `d` on input `x` within `t` steps against oracle `O`. -/
noncomputable def oRunQueries (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool) (t : ℕ) :
    List (List Bool) :=
  (OracleComp.queriesWith (languageOracle O) (oRunComp d x t)).map Prod.snd

/-! ### Exact output-length, query-length-sum, and oracle-locality theorems -/

private theorem id_pure_eq {α : Type*} (a : α) : (pure a : Id α) = a := rfl
private theorem id_map_eq {α β : Type} (f : α → β) (a : Id α) : (f <$> a : Id β) = f a := rfl
private theorem id_bind_eq {α β : Type} (a : Id α) (f : α → Id β) : (a >>= f : Id β) = f a := rfl

private theorem oStepComp_output_le (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool)
    (cfg : OConfig) :
    (OracleComp.interpret (m := Id) (languageOracle O) (oStepComp d x cfg)).2.2.2.1.length ≤
      cfg.2.2.2.1.length + 1 := by
  unfold oStepComp
  split_ifs
  · simp only [OracleComp.interpret_map, id_map_eq, oReceive]
    omega
  · simp only [OracleComp.interpret_pure, id_pure_eq, oLocalStep]
    cases oLookup d x cfg with
    | none => simp
    | some act =>
      cases act with
      | inl s =>
        simp only [oApplyStep, List.length_append]
        have : s.2.2.2.1.toList.length ≤ 1 := by cases s.2.2.2.1 <;> simp
        omega
      | inr _ => dsimp only; omega

private theorem oRunComp_output_le_from (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool)
    (t : ℕ) (cfg : OConfig) :
    (OracleComp.interpret (m := Id) (languageOracle O)
      (OracleComp.iterate t (oStepComp d x) cfg)).2.2.2.1.length ≤ cfg.2.2.2.1.length + t := by
  induction t with
  | zero => simp [id_pure_eq]
  | succ t ih =>
    rw [OracleComp.iterate_succ, OracleComp.interpret_bind, id_bind_eq]
    have h1 := oStepComp_output_le O d x
      (OracleComp.interpret (m := Id) (languageOracle O) (OracleComp.iterate t (oStepComp d x) cfg))
    omega

theorem oRunOutput_zero (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool) :
    oRunOutput O d x 0 = [] := by
  simp [oRunOutput, oRunCfg, oRunComp, OracleComp.iterate, initOConfig, id_pure_eq]

theorem oRunQueries_zero (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool) :
    oRunQueries O d x 0 = [] := by
  simp [oRunQueries, oRunComp, OracleComp.iterate, OracleComp.queriesWith_pure]

/-- After `t` steps, the emitted output has length at most `t`. -/
theorem length_oRunOutput_le (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool) (t : ℕ) :
    (oRunOutput O d x t).length ≤ t := by
  simpa [oRunOutput, oRunCfg, oRunComp, initOConfig] using
    oRunComp_output_le_from O d x t (initOConfig d)

private theorem oStepComp_querySum_le (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool)
    (cfg : OConfig) :
    ((OracleComp.queriesWith (languageOracle O) (oStepComp d x cfg)).map
        (fun q => q.2.length)).sum +
      (OracleComp.interpret (m := Id) (languageOracle O) (oStepComp d x cfg)).2.2.2.2.1.length ≤
      cfg.2.2.2.2.1.length + 1 := by
  unfold oStepComp
  split_ifs
  · simp only [OracleComp.queriesWith_map, OracleComp.interpret_map, id_map_eq, oReceive,
      queriesWith_queryBit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_nil, add_zero]
    omega
  · simp only [OracleComp.queriesWith_pure, OracleComp.interpret_pure, id_pure_eq, List.map_nil,
      List.sum_nil, zero_add, oLocalStep]
    cases oLookup d x cfg with
    | none => simp
    | some act =>
      cases act with
      | inl s =>
        simp only [oApplyStep, List.length_append]
        have : s.2.2.2.2.1.toList.length ≤ 1 := by cases s.2.2.2.2.1 <;> simp
        omega
      | inr _ => dsimp only; omega

private theorem oRunComp_querySum_le_from (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool)
    (t : ℕ) (cfg : OConfig) :
    ((OracleComp.queriesWith (languageOracle O)
        (OracleComp.iterate t (oStepComp d x) cfg)).map (fun q => q.2.length)).sum +
      (OracleComp.interpret (m := Id) (languageOracle O)
        (OracleComp.iterate t (oStepComp d x) cfg)).2.2.2.2.1.length ≤
      cfg.2.2.2.2.1.length + t := by
  induction t with
  | zero => simp [id_pure_eq]
  | succ t ih =>
    rw [OracleComp.iterate_succ, OracleComp.queriesWith_bind, OracleComp.interpret_bind,
      id_bind_eq, List.map_append, List.sum_append]
    have hstep := oStepComp_querySum_le O d x
      (OracleComp.interpret (m := Id) (languageOracle O)
        (OracleComp.iterate t (oStepComp d x) cfg))
    omega

/-- **Exact sum-of-query-lengths bound**: the sum of lengths of all queries submitted in `t` steps
is at most `t` (since each query symbol takes one step to write and submission clears the buffer).
-/
theorem sum_length_oRunQueries_le (O : Set (List Bool)) (d : BitOracleDesc) (x : List Bool)
    (t : ℕ) :
    ((oRunQueries O d x t).map List.length).sum ≤ t := by
  have h := oRunComp_querySum_le_from O d x t (initOConfig d)
  simp only [oRunQueries, oRunComp, List.map_map, Function.comp_def, initOConfig,
    List.length_nil, zero_add] at h ⊢
  omega

/-- Every query submitted in `t` steps has length at most `t`. -/
theorem length_mem_oRunQueries_le {O : Set (List Bool)} {d : BitOracleDesc} {x : List Bool}
    {t : ℕ} {q : List Bool} (hq : q ∈ oRunQueries O d x t) :
    q.length ≤ t :=
  (List.le_sum_of_mem (List.mem_map_of_mem hq)).trans (sum_length_oRunQueries_le O d x t)

/-- **Oracle locality**: if `O₁` and `O₂` agree on all queries made by `d` on `x` in `t` steps
under `O₁`, then `O₁` and `O₂` yield the exact same output and query list. -/
theorem oRun_congr {O₁ O₂ : Set (List Bool)} {d : BitOracleDesc} {x : List Bool} {t : ℕ}
    (h : ∀ q ∈ oRunQueries O₁ d x t, q ∈ O₂ ↔ q ∈ O₁) :
    oRunOutput O₂ d x t = oRunOutput O₁ d x t ∧
      oRunQueries O₂ d x t = oRunQueries O₁ d x t := by
  have hq : ∀ q ∈ OracleComp.queriesWith (languageOracle O₁) (oRunComp d x t),
      q.2 ∈ O₂ ↔ q.2 ∈ O₁ := fun q hmem => h q.2 (List.mem_map_of_mem hmem)
  obtain ⟨hout, hqs⟩ := interpret_languageOracle_congr (oRunComp d x t) hq
  exact ⟨congrArg (fun c => c.2.2.2.1) hout, congrArg (List.map Prod.snd) hqs⟩

private theorem exists_common_diff_query_from {O₁ O₂ : Set (List Bool)} {d : BitOracleDesc}
    {x : List Bool} (t : ℕ) (cfg : OConfig)
    (hne : OracleComp.interpret (m := Id) (languageOracle O₁)
        (OracleComp.iterate t (oStepComp d x) cfg) ≠
      OracleComp.interpret (m := Id) (languageOracle O₂)
        (OracleComp.iterate t (oStepComp d x) cfg) ∨
      (OracleComp.queriesWith (languageOracle O₁)
        (OracleComp.iterate t (oStepComp d x) cfg)).map Prod.snd ≠
      (OracleComp.queriesWith (languageOracle O₂)
        (OracleComp.iterate t (oStepComp d x) cfg)).map Prod.snd) :
    ∃ q, q ∈ (OracleComp.queriesWith (languageOracle O₁)
        (OracleComp.iterate t (oStepComp d x) cfg)).map Prod.snd ∧
      q ∈ (OracleComp.queriesWith (languageOracle O₂)
        (OracleComp.iterate t (oStepComp d x) cfg)).map Prod.snd ∧
      ¬(q ∈ O₁ ↔ q ∈ O₂) := by
  induction t generalizing cfg with
  | zero => simp at hne
  | succ t ih =>
    have hiter :
        OracleComp.iterate (t + 1) (oStepComp d x) cfg =
          oStepComp d x cfg >>= OracleComp.iterate t (oStepComp d x) := by
      rw [OracleComp.iterate_succ_bind]
    simp only [hiter, OracleComp.interpret_bind, id_bind_eq, OracleComp.queriesWith_bind,
      List.map_append] at hne ⊢
    by_cases hstep :
        OracleComp.interpret (m := Id) (languageOracle O₁) (oStepComp d x cfg) =
          OracleComp.interpret (m := Id) (languageOracle O₂) (oStepComp d x cfg)
    · -- First step produced the same state (and same query word, if any); recurse on tail.
      have hqeq :
          (OracleComp.queriesWith (languageOracle O₁) (oStepComp d x cfg)).map Prod.snd =
            (OracleComp.queriesWith (languageOracle O₂) (oStepComp d x cfg)).map Prod.snd := by
        unfold oStepComp
        split_ifs <;> simp [queriesWith_queryBit]
      rw [hstep, hqeq] at hne
      have hne' :
          OracleComp.interpret (m := Id) (languageOracle O₁)
              (OracleComp.iterate t (oStepComp d x)
                (OracleComp.interpret (m := Id) (languageOracle O₂) (oStepComp d x cfg))) ≠
            OracleComp.interpret (m := Id) (languageOracle O₂)
              (OracleComp.iterate t (oStepComp d x)
                (OracleComp.interpret (m := Id) (languageOracle O₂) (oStepComp d x cfg))) ∨
          (OracleComp.queriesWith (languageOracle O₁)
              (OracleComp.iterate t (oStepComp d x)
                (OracleComp.interpret (m := Id) (languageOracle O₂) (oStepComp d x cfg)))).map
              Prod.snd ≠
            (OracleComp.queriesWith (languageOracle O₂)
              (OracleComp.iterate t (oStepComp d x)
                (OracleComp.interpret (m := Id) (languageOracle O₂) (oStepComp d x cfg)))).map
              Prod.snd := by
        rcases hne with h1 | h2
        · exact Or.inl h1
        · exact Or.inr fun heq => h2 (by rw [heq])
      obtain ⟨q, hq1, hq2, hdiff⟩ := ih _ hne'
      rw [hstep]
      exact ⟨q, List.mem_append_right _ hq1, List.mem_append_right _ hq2, hdiff⟩
    · -- First step differed: must be a query step where `O₁` and `O₂` disagree on `queryBuffer`.
      unfold oStepComp at hstep
      split_ifs at hstep with hq
      · refine ⟨cfg.2.2.2.2.1, ?_, ?_, ?_⟩
        · apply List.mem_append_left
          simp [oStepComp, hq, queriesWith_queryBit]
        · apply List.mem_append_left
          simp [oStepComp, hq, queriesWith_queryBit]
        · intro hiff
          apply hstep
          simp only [OracleComp.interpret_map, interpret_queryBit]
          rw [decide_eq_decide.mpr hiff]
      · simp at hstep

/-- **First differing query lemma**: if two oracles `O₁, O₂` produce different outputs or different
query lists on `(d, x, t)`, then there is a query word `q` asked by BOTH computations on which
`O₁` and `O₂` disagree. -/
theorem exists_common_diff_query_of_oRun_ne {O₁ O₂ : Set (List Bool)} {d : BitOracleDesc}
    {x : List Bool} {t : ℕ}
    (hne : oRunOutput O₁ d x t ≠ oRunOutput O₂ d x t ∨
      oRunQueries O₁ d x t ≠ oRunQueries O₂ d x t) :
    ∃ q, q ∈ oRunQueries O₁ d x t ∧ q ∈ oRunQueries O₂ d x t ∧ ¬(q ∈ O₁ ↔ q ∈ O₂) := by
  apply exists_common_diff_query_from t (initOConfig d)
  rcases hne with h1 | h2
  · exact Or.inl fun heq => h1 (congrArg (fun c => c.2.2.2.1) heq)
  · exact Or.inr h2

/-! ### Exact step-for-step compilation from `Turing.MultiTapePTM` -/

/-- Compile any finite-control binary-alphabet multi-tape oracle machine `MultiTapePTM` (with coins
fixed to `false`) into a `BitOracleDesc`. -/
noncomputable def ofMultiTapePTM {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit) :
    BitOracleDesc :=
  let keys : List (Fin m × Option Bool × (Fin k → Option Bool) × Option Bool) :=
    (Finset.univ : Finset (Fin m × Option Bool × (Fin k → Option Bool) × Option Bool)).toList
  let encodeEntry (e : Fin m × Option Bool × (Fin k → Option Bool) × Option Bool) :
      OKey × OAction :=
    let (q, inp, work, ans) := e
    let key : OKey := (q.val, inp, List.ofFn work, ans)
    let act : OAction :=
      match machine.tr q inp work (fun _ => ans) false with
      | .step a qsym amove =>
        .inl (a.state.map Fin.val, codeOfSign a.inputTape,
          List.ofFn (fun i => ((a.workTapes i).1, codeOfSign (a.workTapes i).2)),
          a.output, qsym (), codeOfSign (amove ()))
      | .query _ next => .inr next.val
    (key, act)
  (k, machine.initial.val, keys.map encodeEntry)

private def cfgToOConfig {k m : ℕ} (cfg : FiniteConfig k Bool (Fin m) Unit) : OConfig :=
  (cfg.tapes.state.map Fin.val, cfg.tapes.inputPos.val, List.ofFn cfg.tapes.workTapes,
    cfg.tapes.output, (cfg.channels ()).1, (cfg.channels ()).2)

private theorem ofMultiTapePTM_lookup {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (cfg : FiniteConfig k Bool (Fin m) Unit) :
    oLookup (ofMultiTapePTM machine) cfg.tapes.input (cfgToOConfig cfg) =
      match cfg.tapes.state with
      | none => none
      | some q =>
        some (match machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols false with
          | .step a qsym amove =>
            .inl (a.state.map Fin.val, codeOfSign a.inputTape,
              List.ofFn (fun i => ((a.workTapes i).1, codeOfSign (a.workTapes i).2)),
              a.output, qsym (), codeOfSign (amove ()))
          | .query _ next => .inr next.val) := by
  classical
  cases hs : cfg.tapes.state with
  | none => simp [oLookup, cfgToOConfig, hs]
  | some q =>
    have hinp : oInputSym cfg.tapes.input cfg.tapes.inputPos.val = cfg.tapes.inputSymbol := by
      simp only [oInputSym, FiniteCfg.inputSymbol_eq_getD, List.getD_eq_getElem?_getD]
    have hwork : (List.ofFn cfg.tapes.workTapes).map BiTape.head =
        List.ofFn cfg.tapes.workTapeSymbols := by
      simp only [List.map_ofFn]
      rfl
    have hans : (cfg.channels ()).2.head = cfg.answerSymbols () := rfl
    have hkey_inj : ∀ e₁ e₂ : Fin m × Option Bool × (Fin k → Option Bool) × Option Bool,
        (e₁.1.val, e₁.2.1, List.ofFn e₁.2.2.1, e₁.2.2.2) =
          (e₂.1.val, e₂.2.1, List.ofFn e₂.2.2.1, e₂.2.2.2) → e₁ = e₂ := by
      rintro ⟨q₁, i₁, w₁, a₁⟩ ⟨q₂, i₂, w₂, a₂⟩ h
      simp only [Prod.mk.injEq, Fin.val_inj, List.ofFn_inj] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    let target : Fin m × Option Bool × (Fin k → Option Bool) × Option Bool :=
      (q, cfg.tapes.inputSymbol, cfg.tapes.workTapeSymbols, cfg.answerSymbols ())
    let encodeEntry (e : Fin m × Option Bool × (Fin k → Option Bool) × Option Bool) :
        OKey × OAction :=
      let (q', inp, work, ans) := e
      ((q'.val, inp, List.ofFn work, ans),
        match machine.tr q' inp work (fun _ => ans) false with
        | .step a qsym amove =>
          .inl (a.state.map Fin.val, codeOfSign a.inputTape,
            List.ofFn (fun i => ((a.workTapes i).1, codeOfSign (a.workTapes i).2)),
            a.output, qsym (), codeOfSign (amove ()))
        | .query _ next => .inr next.val)
    have hmem : encodeEntry target ∈ (ofMultiTapePTM machine).2.2 := by
      exact List.mem_map.mpr ⟨target, Finset.mem_toList.mpr (Finset.mem_univ target), rfl⟩
    have hkey_match :
        (q.val, oInputSym cfg.tapes.input cfg.tapes.inputPos.val,
          (List.ofFn cfg.tapes.workTapes).map BiTape.head, (cfg.channels ()).2.head) =
        (encodeEntry target).1 := by
      simp only [encodeEntry, target, hinp, hwork, hans]
    have hfind :
        ((ofMultiTapePTM machine).2.2.find? fun e =>
          decide (e.1 = (encodeEntry target).1)) = some (encodeEntry target) := by
      cases hres : ((ofMultiTapePTM machine).2.2.find? fun e =>
          decide (e.1 = (encodeEntry target).1)) with
      | none =>
        have hfalse := List.find?_eq_none.mp hres (encodeEntry target) hmem
        simp at hfalse
      | some found =>
        have hmem_f := List.mem_of_find?_eq_some hres
        have hpred := List.find?_some hres
        simp only [decide_eq_true_eq] at hpred
        obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp hmem_f
        have heq := hkey_inj e₀ target hpred
        subst heq
        rfl
    have hans_fun : (fun _ : Unit => cfg.answerSymbols ()) = cfg.answerSymbols := by
      funext u; cases u; rfl
    simp only [oLookup, cfgToOConfig, hs, Option.map_some, hkey_match, hfind, Option.map_some]
    simp only [encodeEntry, target, hans_fun]

private theorem ofMultiTapePTM_step {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (O : Set (List Bool)) (cfg : FiniteConfig k Bool (Fin m) Unit) :
    OracleComp.interpret (m := Id) (languageOracle O)
        (oStepComp (ofMultiTapePTM machine) cfg.tapes.input (cfgToOConfig cfg)) =
      cfgToOConfig (machine.answerStep (languageOracle O) cfg) := by
  have hlook := ofMultiTapePTM_lookup machine cfg
  cases hs : cfg.tapes.state with
  | none =>
    simp only [oStepComp, oPendingQuery, oLocalStep, hlook, hs, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure, id_pure_eq,
      MultiTapePTM.answerStep]
    simp [cfgToOConfig, hs]
  | some q =>
    cases htr : machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols false with
    | step a qsym amove =>
      simp only [oStepComp, oPendingQuery, oLocalStep, hlook, hs, htr, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure, id_pure_eq,
        MultiTapePTM.answerStep]
      simp only [oApplyStep, cfgToOConfig, FiniteConfig.step, FiniteCfg.step]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))))
      · have hpos := Turing.val_moveInputPos_eq cfg.tapes.inputPos a.inputTape
        have hlt := cfg.tapes.inputPos.isLt
        cases hm : a.inputTape <;>
          simp only [codeOfSign, oMoveInput, hm, SignType.cast] at hpos ⊢ <;> omega
      · have hdrop : List.drop k (List.ofFn cfg.tapes.workTapes) = [] := by simp
        simp only [applyWorkOps, applyOneWorkOp, List.length_ofFn, hdrop, List.append_nil]
        apply List.ext_getElem
        · simp [List.length_ofFn]
        · intro i h1 h2
          simp [signOfCode_codeOfSign]
      · simp [signOfCode_codeOfSign]
    | query op next =>
      cases op
      have hans_eq : machine.answerStep (languageOracle O) cfg =
          cfg.receive () next (languageOracle O ((), (cfg.channels ()).1)) := by
        unfold MultiTapePTM.answerStep
        rw [hs]
        dsimp only
        rw [htr]
      rw [oStepComp, oPendingQuery, hlook, hans_eq]
      simp only [hs, htr, Option.isSome_some, ↓reduceIte, Option.getD_some,
        OracleComp.interpret_map, id_map_eq, interpret_queryBit, oReceive,
        cfgToOConfig, FiniteConfig.receive, languageOracle_apply, Function.update_self]
      rfl

/-- **Exact compilation theorem**: running `ofMultiTapePTM machine` for `t` steps against `O`
produces the exact same output as `machine.run (pure false) ... t x` against `languageOracle O`. -/
theorem oRunOutput_ofMultiTapePTM {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (O : Set (List Bool)) (x : List Bool) (t : ℕ) :
    oRunOutput O (ofMultiTapePTM machine) x t =
      OracleComp.interpret (m := Id) (languageOracle O)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word)) t x) := by
  rw [machine.interpret_run_pure_false (languageOracle O) t x]
  have hcfg : ∀ n,
      oRunCfg O (ofMultiTapePTM machine) x n =
        cfgToOConfig ((machine.answerStep (languageOracle O))^[n]
          (FiniteConfig.init machine.initial x)) := by
    intro n
    induction n with
    | zero =>
      simp [oRunCfg, oRunComp, id_pure_eq, initOConfig, ofMultiTapePTM, cfgToOConfig,
        FiniteConfig.init, FiniteCfg.init, List.ofFn_const]
    | succ n ih =>
      have hinp : ∀ cfg : FiniteConfig k Bool (Fin m) Unit,
          (machine.answerStep (languageOracle O) cfg).tapes.input = cfg.tapes.input := by
        intro cfg
        unfold MultiTapePTM.answerStep
        split
        · rfl
        · split <;> rfl
      have hinp_iter : ∀ j,
          ((machine.answerStep (languageOracle O))^[j]
            (FiniteConfig.init machine.initial x)).tapes.input = x := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj => rw [Function.iterate_succ_apply', hinp, ihj]
      simp only [oRunCfg, oRunComp] at ih ⊢
      rw [OracleComp.iterate_succ, OracleComp.interpret_bind, id_bind_eq, ih,
        Function.iterate_succ_apply']
      have hstep := ofMultiTapePTM_step machine O
        ((machine.answerStep (languageOracle O))^[n] (FiniteConfig.init machine.initial x))
      rw [hinp_iter n] at hstep
      exact hstep
  simpa [oRunOutput, cfgToOConfig] using congrArg (fun c => c.2.2.2.1) (hcfg t)

/-! ### Polynomial-time universal oracle simulation -/

private theorem length_encOption_le_of_mem_table {d : BitOracleDesc} {e : OKey × OAction}
    (he : e ∈ d.2.2) :
    (encOAction e.2).length ≤ (encBitOracleDesc d).length := by
  have hmem_len : (encPair encOKey encOAction e).length ≤
      (encList (encPair encOKey encOAction) d.2.2).length := by
    have : ∀ l : List (OKey × OAction), e ∈ l →
        (encPair encOKey encOAction e).length ≤
          (encList (encPair encOKey encOAction) l).length := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a l ih =>
        intro h
        simp only [encList_cons, List.length_append, length_frame]
        rcases List.mem_cons.mp h with rfl | hl
        · omega
        · have := ih hl; omega
    exact this d.2.2 he
  have h1 : (encOAction e.2).length ≤ (encPair encOKey encOAction e).length := by
    simp only [length_encPair]; omega
  have h2 : (encList (encPair encOKey encOAction) d.2.2).length ≤ (encBitOracleDesc d).length := by
    simp only [encBitOracleDesc, length_encPair]; omega
  exact h1.trans (hmem_len.trans h2)

/-- Space invariant bounding all components of `OConfig` along a `steps`-step run of `d` on `x`. -/
private structure OConfigSpace (d : BitOracleDesc) (x : List Bool) (steps : ℕ)
    (cfg : OConfig) : Prop where
  state_le : (encOption encNat cfg.1).length ≤ (encBitOracleDesc d).length + 2
  inputPos_le : cfg.2.1 ≤ x.length + 1
  tapes_len : cfg.2.2.1.length = d.1
  tapes_space : ∀ t ∈ cfg.2.2.1, t.spaceUsed ≤ steps + 2
  output_le : cfg.2.2.2.1.length ≤ steps
  query_le : cfg.2.2.2.2.1.length ≤ steps
  answer_space : cfg.2.2.2.2.2.spaceUsed ≤ steps + 2

private theorem oConfigSpace_init (d : BitOracleDesc) (x : List Bool) :
    OConfigSpace d x 0 (initOConfig d) where
  state_le := by
    have : (encNat d.2.1).length ≤ (encBitOracleDesc d).length := by
      simp only [encBitOracleDesc, length_encPair]; omega
    simp only [initOConfig, encOption_some, List.length_cons]
    omega
  inputPos_le := by simp [initOConfig]
  tapes_len := by simp [initOConfig]
  tapes_space := by
    intro t ht
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp ht
    have : (BiTape.nil (Symbol := Bool)).spaceUsed = 1 := rfl
    omega
  output_le := by simp [initOConfig]
  query_le := by simp [initOConfig]
  answer_space := by
    have hsp : (BiTape.nil (Symbol := Bool)).spaceUsed = 1 := rfl
    change (BiTape.nil (Symbol := Bool)).spaceUsed ≤ 0 + 2
    omega

private theorem oConfigSpace_step {d : BitOracleDesc} {x : List Bool} {steps : ℕ}
    {cfg next : OConfig} (hcfg : OConfigSpace d x steps cfg)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (oStepComp d x cfg))) :
    OConfigSpace d x (steps + 1) next := by
  unfold oStepComp at hnext
  split_ifs at hnext with hq
  · rw [OracleComp.interpret_map] at hnext
    obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    have hlook_eq : ∃ e ∈ d.2.2, e.2 = .inr ((oPendingQuery d x cfg).getD 0) := by
      unfold oPendingQuery at hq ⊢
      cases hl : oLookup d x cfg with
      | none => simp [hl] at hq
      | some act =>
        cases act with
        | inl _ => simp [hl] at hq
        | inr nxt =>
          simp only [Option.getD_some]
          unfold oLookup at hl
          cases hst : cfg.1 with
          | none => simp [hst] at hl
          | some q =>
            simp only [hst, Option.map_eq_some_iff] at hl
            obtain ⟨e, he_find, he_snd⟩ := hl
            exact ⟨e, List.mem_of_find?_eq_some he_find, he_snd⟩
    obtain ⟨e, he_mem, he_eq⟩ := hlook_eq
    have hlen_e := length_encOption_le_of_mem_table he_mem
    rw [he_eq, encOAction, length_encSum, Sum.elim_inr] at hlen_e
    exact {
      state_le := by
        simp only [oReceive, encOption_some, List.length_cons]
        omega
      inputPos_le := hcfg.inputPos_le
      tapes_len := hcfg.tapes_len
      tapes_space := fun t ht => (hcfg.tapes_space t ht).trans (Nat.le_succ _)
      output_le := hcfg.output_le.trans (Nat.le_succ _)
      query_le := by simp [oReceive]
      answer_space := by
        have hsp : (BiTape.mk₁ [b]).spaceUsed = 1 := by cases b <;> rfl
        simp only [oReceive, hsp]
        omega }
  · rw [OracleComp.interpret_pure] at hnext
    rw [OracleComp.eq_of_mem_supportWith_pure hnext]
    unfold oLocalStep
    cases hl : oLookup d x cfg with
    | none =>
      exact {
        state_le := by simp
        inputPos_le := hcfg.inputPos_le
        tapes_len := hcfg.tapes_len
        tapes_space := fun t ht => (hcfg.tapes_space t ht).trans (Nat.le_succ _)
        output_le := hcfg.output_le.trans (Nat.le_succ _)
        query_le := hcfg.query_le.trans (Nat.le_succ _)
        answer_space := hcfg.answer_space.trans (Nat.le_succ _) }
    | some act =>
      cases act with
      | inr _ =>
        exact {
          state_le := hcfg.state_le
          inputPos_le := hcfg.inputPos_le
          tapes_len := hcfg.tapes_len
          tapes_space := fun t ht => (hcfg.tapes_space t ht).trans (Nat.le_succ _)
          output_le := hcfg.output_le.trans (Nat.le_succ _)
          query_le := hcfg.query_le.trans (Nat.le_succ _)
          answer_space := hcfg.answer_space.trans (Nat.le_succ _) }
      | inl s =>
        have hmem_s : ∃ e ∈ d.2.2, e.2 = .inl s := by
          unfold oLookup at hl
          cases hst : cfg.1 with
          | none => simp [hst] at hl
          | some q =>
            simp only [hst, Option.map_eq_some_iff] at hl
            obtain ⟨e, he_find, he_snd⟩ := hl
            exact ⟨e, List.mem_of_find?_eq_some he_find, he_snd⟩
        obtain ⟨e, he_mem, he_eq⟩ := hmem_s
        have hlen_e := length_encOption_le_of_mem_table he_mem
        rw [he_eq, encOAction, length_encSum, Sum.elim_inl] at hlen_e
        have hst_le : (encOption encNat s.1).length ≤ (encOStepAct s).length := by
          simp only [encOStepAct, length_encPair]; omega
        exact {
          state_le := by dsimp only [oApplyStep]; omega
          inputPos_le := by
            dsimp only [oApplyStep]
            cases s.2.1 with
            | none => exact hcfg.inputPos_le
            | some b =>
              cases b
              · exact (Nat.sub_le _ _).trans hcfg.inputPos_le
              · exact Nat.min_le_right _ _
          tapes_len := (length_applyWorkOps _ _).trans hcfg.tapes_len
          tapes_space := spaceUsed_mem_applyWorkOps_le hcfg.tapes_space
          output_le := by
            simp only [oApplyStep, List.length_append]
            have : s.2.2.2.1.toList.length ≤ 1 := by cases s.2.2.2.1 <;> simp
            have := hcfg.output_le
            omega
          query_le := by
            simp only [oApplyStep, List.length_append]
            have : s.2.2.2.2.1.toList.length ≤ 1 := by cases s.2.2.2.2.1 <;> simp
            have := hcfg.query_le
            omega
          answer_space := by
            dsimp only [oApplyStep]
            exact (BiTape.spaceUsed_step_le _ _).trans (Nat.add_le_add_right hcfg.answer_space 1) }

private theorem length_encOConfig_le {d : BitOracleDesc} {x : List Bool} {steps : ℕ}
    {cfg : OConfig} (h : OConfigSpace d x steps cfg) :
    (encOConfig cfg).length ≤
      50 * ((encBitOracleDesc d).length + x.length + steps + 3) *
        ((encBitOracleDesc d).length + 2) := by
  set L := (encBitOracleDesc d).length
  have hd1 : d.1 ≤ L := by
    simp only [L, length_encPair, encUnary_apply, List.length_replicate]; omega
  have htape (t : BiTape Bool) (ht : t.spaceUsed ≤ steps + 2) :
      (encBiTape encBool t).length ≤ 12 * (steps + 2) :=
    (length_encBiTape_le encBool t (bound := 1) (by simp)).trans (Nat.mul_le_mul_left 12 ht)
  have htapes : (encList (encBiTape encBool) cfg.2.2.1).length ≤
      d.1 * (24 * (steps + 2) + 1) := by
    have h1 := length_encList_le (encBiTape encBool) cfg.2.2.1
      (b := 12 * (steps + 2)) (fun t ht => htape t (h.tapes_space t ht))
    rw [h.tapes_len] at h1
    exact h1.trans (Nat.mul_le_mul_left d.1 (by omega))
  have hans := htape cfg.2.2.2.2.2 h.answer_space
  simp only [encOConfig, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  have hst : (encOption encNat cfg.1).length ≤ L + 2 := h.state_le
  have hpos := h.inputPos_le
  have hout := h.output_le
  have hqry := h.query_le
  nlinarith

/-! ### Polynomial-time certificates for each step component -/

private theorem computableInPolyTime_oInputSym :
    ComputableInPolyTime (fun p : List Bool × ℕ => oInputSym p.1 p.2)
      (encPair encBits encUnary) (encOption encBool) := by
  have hlist : ComputableInPolyTime (fun p : List Bool × ℕ => none :: p.1.map some)
      (encPair encBits encUnary) (encList (encOption encBool)) := by
    have hsome : ComputableInPolyTime (some (α := Bool)) encBool (encOption encBool) :=
      ComputableInPolyTime.optionSome encBool
    exact (ComputableInPolyTime.cons (encOption encBool)).comp
      ((ComputableInPolyTime.const none).prod
        ((ComputableInPolyTime.map hsome).comp
          (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.fst _ _))))
  exact (ComputableInPolyTime.listGetD (encA := encOption encBool) none).comp
    (hlist.prod (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_oMoveInput :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Option Bool => oMoveInput p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encOption encBool)) encUnary := by
  refine (ComputableInPolyTime.finite_cases
    (tag := fun p : (ℕ × ℕ) × Option Bool => p.2)
    (tagEncoding := encOption encBool)
    (branch := fun m p => oMoveInput p.1.1 p.1.2 m)
    (ComputableInPolyTime.snd _ _) ?_).of_enc_eq (fun _ => rfl)
  rintro (_ | _ | _)
  · exact (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  · exact ComputableInPolyTime.unary_sub.comp
      (((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.const 1))
  · exact ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_add.comp
          (((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.const 1))).prod
        (ComputableInPolyTime.unary_add.comp
          (((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.const 1))))

private theorem computableInPolyTime_applyOneWorkOp :
    ComputableInPolyTime
      (fun p : BiTape Bool × (Option (Option Bool) × Option Bool) => applyOneWorkOp p.1 p.2)
      (encPair (encBiTape encBool) (encPair (encOption (encOption encBool)) (encOption encBool)))
      (encBiTape encBool) := by
  refine (ComputableInPolyTime.finite_cases
    (tag := fun p : BiTape Bool × (Option (Option Bool) × Option Bool) => p.2)
    (tagEncoding := encPair (encOption (encOption encBool)) (encOption encBool))
    (branch := fun op p => applyOneWorkOp p.1 op)
    (ComputableInPolyTime.snd _ _) ?_).of_enc_eq (fun _ => rfl)
  intro op
  exact ComputableInPolyTime.biTape_step (op.1, signOfCode op.2) (ComputableInPolyTime.fst _ _)

private theorem computableInPolyTime_applyWorkOps :
    ComputableInPolyTime
      (fun p : List (BiTape Bool) × List (Option (Option Bool) × Option Bool) =>
        applyWorkOps p.1 p.2)
      (encPair (encList (encBiTape encBool))
        (encList (encPair (encOption (encOption encBool)) (encOption encBool))))
      (encList (encBiTape encBool)) := by
  have hzip := ComputableInPolyTime.zip (encBiTape encBool)
    (encPair (encOption (encOption encBool)) (encOption encBool))
  have hmap := (ComputableInPolyTime.map computableInPolyTime_applyOneWorkOp).comp hzip
  have hdrop := ComputableInPolyTime.listDropWithInput
    (ComputableInPolyTime.fst (encList (encBiTape encBool))
      (encList (encPair (encOption (encOption encBool)) (encOption encBool))))
    ((ComputableInPolyTime.length_list
        (encPair (encOption (encOption encBool)) (encOption encBool))).comp
      (ComputableInPolyTime.snd (encList (encBiTape encBool))
        (encList (encPair (encOption (encOption encBool)) (encOption encBool)))))
  exact (ComputableInPolyTime.listAppend (encBiTape encBool)).comp (hmap.prod hdrop)

private theorem computableInPolyTime_oLookup :
    ComputableInPolyTime
      (fun p : (BitOracleDesc × List Bool) × OConfig => oLookup p.1.1 p.1.2 p.2)
      (encPair (encPair encBitOracleDesc encBits) encOConfig) (encOption encOAction) := by
  let P := (BitOracleDesc × List Bool) × OConfig
  let encP : P ↪ List Bool := encPair (encPair encBitOracleDesc encBits) encOConfig
  have hd : ComputableInPolyTime (fun p : P => p.1.1) encP encBitOracleDesc :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime (fun p : P => p.1.2) encP encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcfg : ComputableInPolyTime (fun p : P => p.2) encP encOConfig :=
    ComputableInPolyTime.snd _ _
  have hst : ComputableInPolyTime (fun p : P => p.2.1) encP (encOption encNat) :=
    (ComputableInPolyTime.fst _ _).comp hcfg
  have htable : ComputableInPolyTime (fun p : P => p.1.1.2.2) encP
      (encList (encPair encOKey encOAction)) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hd)
  have hbody : ComputableInPolyTime
      (fun pq : P × ℕ =>
        let key : OKey :=
          (pq.2, oInputSym pq.1.1.2 pq.1.2.2.1, pq.1.2.2.2.1.map BiTape.head,
            pq.1.2.2.2.2.2.2.head)
        (pq.1.1.1.2.2.find? fun e => decide (e.1 = key)).map Prod.snd)
      (encPair encP encNat) (encOption encOAction) := by
    have hkey : ComputableInPolyTime
        (fun pq : P × ℕ =>
          (pq.2, oInputSym pq.1.1.2 pq.1.2.2.1, pq.1.2.2.2.1.map BiTape.head,
            pq.1.2.2.2.2.2.2.head))
        (encPair encP encNat) encOKey := by
      have hp1 := ComputableInPolyTime.fst encP encNat
      have hpos : ComputableInPolyTime (fun pq : P × ℕ => pq.1.2.2.1) (encPair encP encNat)
          encUnary :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (hcfg.comp hp1))
      have hsym := computableInPolyTime_oInputSym.comp ((hx.comp hp1).prod hpos)
      have hheads : ComputableInPolyTime
          (fun pq : P × ℕ => pq.1.2.2.2.1.map BiTape.head)
          (encPair encP encNat) (encList (encOption encBool)) :=
        (ComputableInPolyTime.map (ComputableInPolyTime.biTape_head encBool)).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (hcfg.comp hp1))))
      have hans : ComputableInPolyTime
          (fun pq : P × ℕ => pq.1.2.2.2.2.2.2.head) (encPair encP encNat) (encOption encBool) :=
        (ComputableInPolyTime.biTape_head encBool).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
              ((ComputableInPolyTime.snd _ _).comp (hcfg.comp hp1))))))
      exact (ComputableInPolyTime.snd _ _).prod (hsym.prod (hheads.prod hans))
    have hfind : ComputableInPolyTime
        (fun pq : P × ℕ =>
          pq.1.1.1.2.2.find? fun e =>
            decide (e.1 = (pq.2, oInputSym pq.1.1.2 pq.1.2.2.1,
              pq.1.2.2.2.1.map BiTape.head, pq.1.2.2.2.2.2.2.head)))
        (encPair encP encNat) (encOption (encPair encOKey encOAction)) := by
      refine ComputableInPolyTime.findWith
        (test := fun ke : OKey × (OKey × OAction) => decide (ke.2.1 = ke.1))
        (par := fun pq : P × ℕ =>
          (pq.2, oInputSym pq.1.1.2 pq.1.2.2.1, pq.1.2.2.2.1.map BiTape.head,
            pq.1.2.2.2.2.2.2.head))
        (list := fun pq : P × ℕ => pq.1.1.1.2.2) ?_ hkey
        (htable.comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.optionMapWithInput hfind
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (p : P) (q : ℕ) =>
      let key : OKey :=
        (q, oInputSym p.1.2 p.2.2.1, p.2.2.2.1.map BiTape.head, p.2.2.2.2.2.2.head)
      (p.1.1.2.2.find? fun e => decide (e.1 = key)).map Prod.snd)
    hst (ComputableInPolyTime.const none) hbody).of_enc_eq fun p => ?_
  rcases p with ⟨⟨d, x⟩, _ | q, rest⟩ <;> rfl

private theorem computableInPolyTime_oPendingQuery :
    ComputableInPolyTime
      (fun p : (BitOracleDesc × List Bool) × OConfig => oPendingQuery p.1.1 p.1.2 p.2)
      (encPair (encPair encBitOracleDesc encBits) encOConfig) (encOption encNat) := by
  have hact : ComputableInPolyTime
      (fun a : OAction => match a with | .inl _ => (none : Option ℕ) | .inr nxt => some nxt)
      encOAction (encOption encNat) :=
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      (ComputableInPolyTime.optionSome encNat)).of_enc_eq fun a => by cases a <;> rfl
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : (BitOracleDesc × List Bool) × OConfig) (a : OAction) =>
      match a with | .inl _ => (none : Option ℕ) | .inr nxt => some nxt)
    computableInPolyTime_oLookup (ComputableInPolyTime.const none)
    (hact.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun p => ?_
  unfold oPendingQuery
  cases oLookup p.1.1 p.1.2 p.2 with
  | none => rfl
  | some a => cases a <;> rfl

private theorem computableInPolyTime_oApplyStep :
    ComputableInPolyTime
      (fun p : ((BitOracleDesc × List Bool) × OConfig) × OStepAct =>
        oApplyStep p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encBitOracleDesc encBits) encOConfig) encOStepAct) encOConfig := by
  let Q := ((BitOracleDesc × List Bool) × OConfig) × OStepAct
  let encQ : Q ↪ List Bool :=
    encPair (encPair (encPair encBitOracleDesc encBits) encOConfig) encOStepAct
  have hx : ComputableInPolyTime (fun q : Q => q.1.1.2) encQ encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcfg : ComputableInPolyTime (fun q : Q => q.1.2) encQ encOConfig :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hact : ComputableInPolyTime (fun q : Q => q.2) encQ encOStepAct :=
    ComputableInPolyTime.snd _ _
  have hst : ComputableInPolyTime (fun q : Q => q.2.1) encQ (encOption encNat) :=
    (ComputableInPolyTime.fst _ _).comp hact
  have hpos : ComputableInPolyTime
      (fun q : Q => oMoveInput q.1.1.2.length q.1.2.2.1 q.2.2.1) encQ encUnary :=
    computableInPolyTime_oMoveInput.comp
      (((ComputableInPolyTime.length_bits.comp hx).prod
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcfg))).prod
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hact)))
  have hwork : ComputableInPolyTime
      (fun q : Q => applyWorkOps q.1.2.2.2.1 q.2.2.2.1) encQ (encList (encBiTape encBool)) :=
    computableInPolyTime_applyWorkOps.comp
      (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp hcfg))).prod
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp hact))))
  have hoptToList : ComputableInPolyTime (Option.toList (α := Bool)) (encOption encBool) encBits :=
    ComputableInPolyTime.of_finite _
  have hout : ComputableInPolyTime
      (fun q : Q => q.1.2.2.2.2.1 ++ q.2.2.2.2.1.toList) encQ encBits :=
    ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcfg))))
      (hoptToList.comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hact)))))
  have hqry : ComputableInPolyTime
      (fun q : Q => q.1.2.2.2.2.2.1 ++ q.2.2.2.2.2.1.toList) encQ encBits :=
    ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp hcfg)))))
      (hoptToList.comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp hact))))))
  have hans : ComputableInPolyTime
      (fun q : Q => q.1.2.2.2.2.2.2.step (none, signOfCode q.2.2.2.2.2.2))
      encQ (encBiTape encBool) := by
    have ht : ComputableInPolyTime (fun q : Q => q.1.2.2.2.2.2.2) encQ (encBiTape encBool) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp hcfg))))
    have hm : ComputableInPolyTime (fun q : Q => ((none : Option (Option Bool)), q.2.2.2.2.2.2))
        encQ (encPair (encOption (encOption encBool)) (encOption encBool)) :=
      (ComputableInPolyTime.const none).prod
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp hact)))))
    exact computableInPolyTime_applyOneWorkOp.comp (ht.prod hm)
  exact hst.prod (hpos.prod (hwork.prod (hout.prod (hqry.prod hans))))

private theorem computableInPolyTime_oLocalStep :
    ComputableInPolyTime
      (fun p : (BitOracleDesc × List Bool) × OConfig => oLocalStep p.1.1 p.1.2 p.2)
      (encPair (encPair encBitOracleDesc encBits) encOConfig) encOConfig := by
  let P := (BitOracleDesc × List Bool) × OConfig
  let encP : P ↪ List Bool := encPair (encPair encBitOracleDesc encBits) encOConfig
  have hnone : ComputableInPolyTime (fun p : P => ((none : Option ℕ), p.2.2)) encP encOConfig :=
    (ComputableInPolyTime.const none).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hsome : ComputableInPolyTime
      (fun pa : P × OAction => pa.2.elim (oApplyStep pa.1.1.2 pa.1.2) (fun _ => pa.1.2))
      (encPair encP encOAction) encOConfig :=
    ComputableInPolyTime.sumElimSnd
      (left := fun (p : P) (s : OStepAct) => oApplyStep p.1.2 p.2 s)
      (right := fun (p : P) (_ : ℕ) => p.2)
      computableInPolyTime_oApplyStep
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (p : P) (a : OAction) => a.elim (oApplyStep p.1.2 p.2) (fun _ => p.2))
    computableInPolyTime_oLookup hnone hsome).of_enc_eq fun p => ?_
  unfold oLocalStep
  cases oLookup p.1.1 p.1.2 p.2 with
  | none => rfl
  | some a => cases a <;> rfl

private theorem computableInPolyTime_oReceive :
    ComputableInPolyTime
      (fun pb : ((BitOracleDesc × List Bool) × OConfig) × Bool =>
        oReceive ((oPendingQuery pb.1.1.1 pb.1.1.2 pb.1.2).getD 0) pb.1.2 pb.2)
      (encPair (encPair (encPair encBitOracleDesc encBits) encOConfig) encBool) encOConfig := by
  let R := ((BitOracleDesc × List Bool) × OConfig) × Bool
  let encR : R ↪ List Bool :=
    encPair (encPair (encPair encBitOracleDesc encBits) encOConfig) encBool
  have hp1 : ComputableInPolyTime (fun r : R => r.1) encR
      (encPair (encPair encBitOracleDesc encBits) encOConfig) := ComputableInPolyTime.fst _ _
  have hcfg : ComputableInPolyTime (fun r : R => r.1.2) encR encOConfig :=
    (ComputableInPolyTime.snd _ _).comp hp1
  have hst : ComputableInPolyTime
      (fun r : R => some ((oPendingQuery r.1.1.1 r.1.1.2 r.1.2).getD 0))
      encR (encOption encNat) :=
    (ComputableInPolyTime.optionSome encNat).comp
      (ComputableInPolyTime.optionGetDWithInput (computableInPolyTime_oPendingQuery.comp hp1)
        (ComputableInPolyTime.const 0))
  have hpos : ComputableInPolyTime (fun r : R => r.1.2.2.1) encR encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcfg)
  have hwork : ComputableInPolyTime (fun r : R => r.1.2.2.2.1) encR
      (encList (encBiTape encBool)) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hcfg))
  have hout : ComputableInPolyTime (fun r : R => r.1.2.2.2.2.1) encR encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcfg)))
  have hans : ComputableInPolyTime (fun r : R => BiTape.mk₁ [r.2]) encR (encBiTape encBool) :=
    (ComputableInPolyTime.biTape_mk₁ encBool).comp
      ((ComputableInPolyTime.cons encBool).comp
        ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const [])))
  exact hst.prod (hpos.prod (hwork.prod (hout.prod ((ComputableInPolyTime.const []).prod hans))))

private theorem isOraclePPTOn_oStepComp :
    Probability.IsOraclePPTOn
      (encPair (encPair encBitOracleDesc encBits) encOConfig) encOConfig
      (fun p : (BitOracleDesc × List Bool) × OConfig =>
        OracleComp.interpret ProbOracleComp.query (oStepComp p.1.1 p.1.2 p.2)) := by
  have heq :
      (fun p : (BitOracleDesc × List Bool) × OConfig =>
        OracleComp.interpret ProbOracleComp.query (oStepComp p.1.1 p.1.2 p.2)) =
      (fun p =>
        if (oPendingQuery p.1.1 p.1.2 p.2).isSome then
          (fun b => oReceive ((oPendingQuery p.1.1 p.1.2 p.2).getD 0) p.2 b) <$>
            OracleComp.interpret ProbOracleComp.query (queryBit p.2.2.2.2.2.1)
        else
          pure (oLocalStep p.1.1 p.1.2 p.2)) := by
    funext p
    unfold oStepComp
    split_ifs <;> simp [OracleComp.interpret_map]
  rw [heq]
  have hcond : ComputableInPolyTime
      (fun p : (BitOracleDesc × List Bool) × OConfig => (oPendingQuery p.1.1 p.1.2 p.2).isSome)
      (encPair (encPair encBitOracleDesc encBits) encOConfig) encBool :=
    ComputableInPolyTime.optionIsSome computableInPolyTime_oPendingQuery
  have hqbuf : ComputableInPolyTime
      (fun p : (BitOracleDesc × List Bool) × OConfig => p.2.2.2.2.2.1)
      (encPair (encPair encBitOracleDesc encBits) encOConfig) encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))))
  exact Probability.IsOraclePPTOn.cond hcond
    ((isOraclePPTOn_queryBit hqbuf).map_with computableInPolyTime_oReceive)
    computableInPolyTime_oLocalStep.isOraclePPTOn

/-- **Universal binary-word oracle simulation in `FP^O`**: given `(d, x, t)` with `t` in unary,
simulating `d` on `x` for `t` steps relative to `O` is computable in polynomial time relative to
`O`. -/
theorem computableInPolyTimeWithOracle_oRunOutput (O : Set (List Bool)) :
    ComputableInPolyTimeWithOracle O
      (fun p : (BitOracleDesc × List Bool) × ℕ => oRunOutput O p.1.1 p.1.2 p.2)
      (encPair (encPair encBitOracleDesc encBits) encUnary) encBits := by
  let Inp := (BitOracleDesc × List Bool) × ℕ
  let encInp : Inp ↪ List Bool := encPair (encPair encBitOracleDesc encBits) encUnary
  have hcount : ComputableInPolyTime (fun p : Inp => p.2) encInp encUnary :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime (fun p : Inp => initOConfig p.1.1) encInp encOConfig := by
    have hd : ComputableInPolyTime (fun p : Inp => p.1.1) encInp encBitOracleDesc :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hst : ComputableInPolyTime (fun p : Inp => some p.1.1.2.1) encInp (encOption encNat) :=
      (ComputableInPolyTime.optionSome encNat).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hd))
    have hrep : ComputableInPolyTime (fun p : Inp => List.replicate p.1.1.1 BiTape.nil)
        encInp (encList (encBiTape encBool)) :=
      ComputableInPolyTime.replicate ((ComputableInPolyTime.fst _ _).comp hd)
        (ComputableInPolyTime.const BiTape.nil)
    exact hst.prod ((ComputableInPolyTime.const 1).prod (hrep.prod
      ((ComputableInPolyTime.const []).prod
        ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const BiTape.nil)))))
  have hstep : Probability.IsOraclePPTOn (encPair encInp encOConfig) encOConfig
      (fun q : Inp × OConfig =>
        OracleComp.interpret ProbOracleComp.query (oStepComp q.1.1.1 q.1.1.2 q.2)) :=
    isOraclePPTOn_oStepComp.preprocess
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hsize : PolyBounded (fun p : Inp => (encInp p).length)
      (fun p : Inp => 50 * ((encInp p).length + 3) * ((encInp p).length + 2)) := by
    growth_poly
  have hit := (Probability.IsOraclePPTOn.iterateWith_spec hcount hinit hstep
    (fun p i cfg => OConfigSpace p.1.1 p.1.2 i cfg)
    (fun p => oConfigSpace_init p.1.1 p.1.2)
    (fun p i cfg _ hinv next hnext => oConfigSpace_step hinv hnext)
    hsize
    (fun p i cfg hi hinv => by
      have hlen := length_encOConfig_le hinv
      have h1 : (encBitOracleDesc p.1.1).length + p.1.2.length + p.2 ≤ (encInp p).length := by
        have hlen_inp : (encInp p).length =
            2 * (2 * (encBitOracleDesc p.1.1).length + 1 + p.1.2.length) + 1 + p.2 := by
          change (encPair (encPair encBitOracleDesc encBits) encUnary p).length = _
          rw [length_encPair, length_encPair]
          simp [encUnary_apply]
        omega
      have h2 : (encBitOracleDesc p.1.1).length ≤ (encInp p).length := by omega
      have h3 : (encBitOracleDesc p.1.1).length + p.1.2.length + i + 3 ≤ (encInp p).length + 3 :=
        by omega
      exact hlen.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 50 h3) (by omega)))).1
  refine ⟨fun p => (fun cfg => cfg.2.2.2.1) <$> oRunComp p.1.1 p.1.2 p.2, ?_, fun p => ?_⟩
  · simp only [oRunComp, OracleComp.interpret_map, OracleComp.interpret_iterate]
    exact hit.map ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  · simp only [oRunOutput, oRunCfg, OracleComp.interpret_map]
    rfl

end Papers.lipics_mfcs_2019_47
