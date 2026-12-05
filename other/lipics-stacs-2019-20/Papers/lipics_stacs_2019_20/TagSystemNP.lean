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

public import Papers.lipics_stacs_2019_20.DistNPToBinaryNTM
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# Prefix-Free Tuples, Universal 2-Tag Encoding, and NP Verification

This module provides:
- Prefix-free word and tuple encodings (`pfWord`, `pf2`, `pf3`) with polynomial-time encoders and
  decoders (`parsePfWord`, `unpf2`, `unpf3`), and `wordsOfLen`;
- Total universal binary encodings of finite nondeterministic 2-tag systems (`FinTagSystem2`,
  `decodeFinTagSystem2`, `encodeFinTagSystem2`) and binary NTMs (`decodeFinBinaryNTM`);
- Polynomial-time NP verification of 2-tag bounded halting (`tag2BoundedHaltingLang_mem_NP`);
- Compilation of `combinedTagSystem M` to a concrete binary description
  (`exists_finTagEncoding_combined`).
-/

public section

namespace Papers.lipics_stacs_2019_20

open Turing.MultiTapeTM Cslib.Complexity

/-! ## 1. Prefix-Free Tuple Encodings and Binary Words of Length `n` -/

/-- Prefix-free encoding of a single binary word: framed length header followed by the word. -/
@[expose] def pfWord (w : List Bool) : List Bool :=
  frame (BoundedHalting.lenWord w.length) ++ w

/-- Prefix-free encoding of a pair of binary words. -/
@[expose] def pf2 (w₁ w₂ : List Bool) : List Bool :=
  pfWord w₁ ++ pfWord w₂

/-- Prefix-free encoding of a triple of binary words. -/
@[expose] def pf3 (w₁ w₂ w₃ : List Bool) : List Bool :=
  pfWord w₁ ++ pfWord w₂ ++ pfWord w₃

/-- Parse one prefix-free word from the front of `u`, returning `(word, remainder)`. -/
@[expose] def parsePfWord (u : List Bool) : List Bool × List Bool :=
  let n := min (Cslib.BitString.binaryValue (unframe u)) u.length
  let r := dropFrame u
  (r.take n, r.drop n)

/-- Parse a prefix-free pair `(w₁, w₂)`. -/
@[expose] def unpf2 (u : List Bool) : List Bool × List Bool :=
  let p₁ := parsePfWord u
  let p₂ := parsePfWord p₁.2
  (p₁.1, p₂.1)

/-- Parse a prefix-free triple `(w₁, w₂, w₃)`. -/
@[expose] def unpf3 (u : List Bool) : List Bool × List Bool × List Bool :=
  let p₁ := parsePfWord u
  let p₂ := parsePfWord p₁.2
  let p₃ := parsePfWord p₂.2
  (p₁.1, p₂.1, p₃.1)

theorem parsePfWord_pfWord_append (w rest : List Bool) :
    parsePfWord (pfWord w ++ rest) = (w, rest) := by
  have hle : w.length ≤ (pfWord w ++ rest).length := by
    simp only [pfWord, List.length_append]
    omega
  simp only [parsePfWord, pfWord, List.append_assoc, unframe_frame_append,
    dropFrame_frame_append, BoundedHalting.binaryValue_lenWord]
  rw [min_eq_left (by simpa only [pfWord, List.append_assoc] using hle)]
  simp

theorem pfWord_append_inj {w₁ w₂ r₁ r₂ : List Bool}
    (h : pfWord w₁ ++ r₁ = pfWord w₂ ++ r₂) : w₁ = w₂ ∧ r₁ = r₂ := by
  have hp := congrArg parsePfWord h
  rw [parsePfWord_pfWord_append, parsePfWord_pfWord_append] at hp
  exact Prod.mk.inj hp

theorem unpf2_pf2 (w₁ w₂ : List Bool) : unpf2 (pf2 w₁ w₂) = (w₁, w₂) := by
  unfold unpf2 pf2
  dsimp only
  rw [parsePfWord_pfWord_append]
  have h2 : parsePfWord (pfWord w₂) = (w₂, []) := by
    simpa using parsePfWord_pfWord_append w₂ []
  rw [h2]

theorem unpf3_pf3 (w₁ w₂ w₃ : List Bool) : unpf3 (pf3 w₁ w₂ w₃) = (w₁, w₂, w₃) := by
  unfold unpf3 pf3
  dsimp only
  rw [List.append_assoc, parsePfWord_pfWord_append, parsePfWord_pfWord_append]
  have h3 : parsePfWord (pfWord w₃) = (w₃, []) := by
    simpa using parsePfWord_pfWord_append w₃ []
  rw [h3]

theorem pf2_injective {a₁ b₁ a₂ b₂ : List Bool} (h : pf2 a₁ b₁ = pf2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hp := congrArg unpf2 h
  rw [unpf2_pf2, unpf2_pf2] at hp
  exact Prod.mk.inj hp

theorem pf3_injective {a₁ b₁ c₁ a₂ b₂ c₂ : List Bool} (h : pf3 a₁ b₁ c₁ = pf3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hp := congrArg unpf3 h
  rw [unpf3_pf3, unpf3_pf3] at hp
  have h1 := Prod.mk.inj hp
  exact ⟨h1.1, Prod.mk.inj h1.2⟩

theorem pfWord_polyTime : ComputableInPolyTime pfWord encBits encBits := by
  have hlen : ComputableInPolyTime (fun w : List Bool => BoundedHalting.lenWord w.length)
      encBits encBits :=
    BoundedHalting.lenWord_polyTime.comp ComputableInPolyTime.length_bits
  have hfr : ComputableInPolyTime (fun w : List Bool => frame (BoundedHalting.lenWord w.length))
      encBits encBits :=
    (ComputableInPolyTime.bitsFrame encBits).comp hlen
  exact ComputableInPolyTime.bitsAppend hfr .id'

theorem pf2_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => pf2 p.1 p.2)
      (encPair encBits encBits) encBits :=
  ComputableInPolyTime.bitsAppend
    (pfWord_polyTime.comp (ComputableInPolyTime.fst encBits encBits))
    (pfWord_polyTime.comp (ComputableInPolyTime.snd encBits encBits))

theorem pf3_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => pf3 p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := by
  have h1 := pfWord_polyTime.comp (ComputableInPolyTime.fst encBits (encPair encBits encBits))
  have h23 := ComputableInPolyTime.snd encBits (encPair encBits encBits)
  have h2 := pfWord_polyTime.comp ((ComputableInPolyTime.fst encBits encBits).comp h23)
  have h3 := pfWord_polyTime.comp ((ComputableInPolyTime.snd encBits encBits).comp h23)
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend h1 h2) h3

theorem parsePfWord_polyTime :
    ComputableInPolyTime parsePfWord encBits (encPair encBits encBits) := by
  have hval : ComputableInPolyTime
      (fun u : List Bool => Cslib.BitString.binaryValue (unframe u)) encBits encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp ComputableInPolyTime.unframe
  have hlen : ComputableInPolyTime (fun u : List Bool => u.length) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.length_bits
  have hmin_bin : ComputableInPolyTime
      (fun u : List Bool => min (Cslib.BitString.binaryValue (unframe u)) u.length)
      encBits encNat := by
    have h := (ComputableInPolyTime.binary_le' hval hlen).ite_decide hval hlen
    have heq :
        (fun u : List Bool => min (Cslib.BitString.binaryValue (unframe u)) u.length) =
        fun u => if Cslib.BitString.binaryValue (unframe u) ≤ u.length then
          Cslib.BitString.binaryValue (unframe u) else u.length := by
      funext u; simp [min_def]
    rw [heq]; exact h
  have hmin_u : ComputableInPolyTime
      (fun u : List Bool => min (Cslib.BitString.binaryValue (unframe u)) u.length)
      encBits encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hmin_bin ComputableInPolyTime.length_bits
      (fun u => Nat.min_le_right _ _)
  have hr : ComputableInPolyTime dropFrame encBits encBits := ComputableInPolyTime.dropFrame
  exact (ComputableInPolyTime.bitsTakeWithInput hr hmin_u).prod
    (ComputableInPolyTime.bitsDropWithInput hr hmin_u)

theorem unpf2_polyTime :
    ComputableInPolyTime unpf2 encBits (encPair encBits encBits) := by
  have hp1 := parsePfWord_polyTime
  have hp2 := parsePfWord_polyTime.comp ((ComputableInPolyTime.snd encBits encBits).comp hp1)
  exact ((ComputableInPolyTime.fst encBits encBits).comp hp1).prod
    ((ComputableInPolyTime.fst encBits encBits).comp hp2)

theorem unpf3_polyTime :
    ComputableInPolyTime unpf3 encBits (encPair encBits (encPair encBits encBits)) := by
  have hp1 := parsePfWord_polyTime
  have hp2 := parsePfWord_polyTime.comp ((ComputableInPolyTime.snd encBits encBits).comp hp1)
  have hp3 := parsePfWord_polyTime.comp ((ComputableInPolyTime.snd encBits encBits).comp hp2)
  exact ((ComputableInPolyTime.fst encBits encBits).comp hp1).prod
    (((ComputableInPolyTime.fst encBits encBits).comp hp2).prod
      ((ComputableInPolyTime.fst encBits encBits).comp hp3))

/-- All binary words of exact length `n`, as a `Finset`. -/
def wordsOfLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (wordsOfLen n).image (false :: ·) ∪ (wordsOfLen n).image (true :: ·)

theorem mem_wordsOfLen {n : ℕ} {w : List Bool} : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b tl =>
      cases b <;> simp [wordsOfLen, ih]

theorem wordsOfLen_nonempty (n : ℕ) : (wordsOfLen n).Nonempty :=
  ⟨List.replicate n false, mem_wordsOfLen.mpr (List.length_replicate)⟩

theorem card_wordsOfLen (n : ℕ) : (wordsOfLen n).card = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    have hdisj : Disjoint ((wordsOfLen n).image (false :: ·))
        ((wordsOfLen n).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, h⟩ := hx2
      simp at h
    rw [wordsOfLen, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
      Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2), ih, pow_succ]
    omega

/-! ## 2. Universal Finite 2-Tag System & Binary NTM Encodings -/

/-- A concrete finite nondeterministic 2-tag system over `ℕ`, represented as a list of rule lists
indexed by symbol `a : ℕ` (with `a ≥ T.length` halting). -/
abbrev FinTagSystem2 := List (List (List ℕ))

/-- Interpret a concrete finite 2-tag system as a `TagSystem2 ℕ`. -/
@[expose] def FinTagSystem2.toTagSystem2 (T : FinTagSystem2) : TagSystem2 ℕ where
  rules a := T.getD a []

/-- Single parsing step for `splitFrames`. -/
private def splitFramesStep (p : List (List Bool) × List Bool) : List (List Bool) × List Bool :=
  if p.2.isEmpty then p else (p.1 ++ [unframe p.2], dropFrame p.2)

/-- Split a concatenated framed bitstring into its list of unframed bitstrings. -/
def splitFrames (s : List Bool) : List (List Bool) :=
  (splitFramesStep^[s.length] ([], s)).1

private theorem unframe_dropFrame_len_le :
    ∀ s : List Bool, 2 * (unframe s).length + (dropFrame s).length ≤ s.length
  | [] => by simp [unframe, dropFrame]
  | [true] => by simp [unframe, dropFrame]
  | false :: v => by simp [unframe, dropFrame]
  | true :: b :: v => by
    have ih := unframe_dropFrame_len_le v
    simp only [unframe, dropFrame, List.length_cons]
    omega

private theorem splitFramesStep_iter_encList (L : List (List Bool)) (acc : List (List Bool))
    (n : ℕ) (hn : L.length ≤ n) :
    splitFramesStep^[n] (acc, encList encBits L) = (acc ++ L, []) := by
  induction L generalizing acc n with
  | nil =>
    simp only [encList_nil, List.append_nil]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      simpa [splitFramesStep] using ih
  | cons a rest ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Function.iterate_succ_apply]
      have hstep : splitFramesStep (acc, encList encBits (a :: rest)) =
          (acc ++ [a], encList encBits rest) := by
        simp [splitFramesStep, encList_cons]
      rw [hstep, ih (acc ++ [a]) n (by simpa using hn)]
      simp [List.append_assoc]

private theorem length_le_encList_bits (L : List (List Bool)) :
    L.length ≤ (encList encBits L).length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [encList_cons, List.length_cons, List.length_append, length_frame]
    omega

theorem splitFrames_encList (L : List (List Bool)) :
    splitFrames (encList encBits L) = L := by
  unfold splitFrames
  rw [splitFramesStep_iter_encList L [] (encList encBits L).length (length_le_encList_bits L)]
  simp

private theorem splitFramesStep_polyTime :
    ComputableInPolyTime splitFramesStep
      (encPair (encList encBits) encBits) (encPair (encList encBits) encBits) := by
  let encS := encPair (encList encBits) encBits
  have h1 := ComputableInPolyTime.fst (encList encBits) encBits
  have h2 := ComputableInPolyTime.snd (encList encBits) encBits
  have hcond : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.2.isEmpty)
      encS encBool :=
    (ComputableInPolyTime.decide_eq' h2 (.const [])) |> fun h => by
      have heq : (fun p : List (List Bool) × List Bool => p.2.isEmpty) =
          fun p => decide (p.2 = []) := by funext p; cases p.2 <;> simp
      rw [heq]; exact h
  have hsingle : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => [unframe p.2]) encS (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp
      ((ComputableInPolyTime.unframe.comp h2).prod (.const []))
  have hnext1 : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => p.1 ++ [unframe p.2]) encS (encList encBits) :=
    (ComputableInPolyTime.listAppend encBits).comp (h1.prod hsingle)
  have hnext2 : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => dropFrame p.2) encS encBits :=
    ComputableInPolyTime.dropFrame.comp h2
  have hite := hcond.ite .id' (hnext1.prod hnext2)
  have heq : splitFramesStep = fun p : List (List Bool) × List Bool =>
      if p.2.isEmpty then p else (p.1 ++ [unframe p.2], dropFrame p.2) := rfl
  rw [heq]; exact hite

theorem splitFrames_polyTime :
    ComputableInPolyTime splitFrames encBits (encList encBits) := by
  let encS := encPair (encList encBits) encBits
  have hiter := (ComputableInPolyTime.iterate_spec
    (encIn := encBits) (encState := encS)
    ComputableInPolyTime.length_bits
    ((ComputableInPolyTime.const ([] : List (List Bool))).prod .id')
    splitFramesStep_polyTime
    (fun x i st => (encList encBits st.1).length + st.2.length ≤ x.length + i)
    (fun x => by simp)
    (fun x i st _ hst => by
      unfold splitFramesStep
      split_ifs
      · omega
      · have h := unframe_dropFrame_len_le st.2
        simp only [encList_append, encList_cons, encList_nil, List.append_nil,
          List.length_append, length_frame, encBits_apply]
        omega)
    (size := fun x => 4 * x.length + 1)
    (PolyBounded.of_forall_le 4 1 (fun x => by simp))
    (fun x i st hi hst => by
      simp only [encS, encPair_apply, List.length_append, length_frame, encBits_apply]
      omega)).1
  exact (ComputableInPolyTime.fst (encList encBits) encBits).comp hiter

/-- Decode a binary string into a list of natural numbers (symbols or rule indices). -/
def decodeNatList (b : List Bool) : List ℕ :=
  (splitFrames b).map Cslib.BitString.binaryValue

/-- Encode a list of natural numbers into a binary string (inverse to `decodeNatList`). -/
def encodeNatList (ns : List ℕ) : List Bool :=
  encList encBits (ns.map fun n => n.bits.reverse)

theorem decodeNatList_encodeNatList (ns : List ℕ) :
    decodeNatList (encodeNatList ns) = ns := by
  simp only [decodeNatList, encodeNatList, splitFrames_encList, List.map_map]
  have h : (Cslib.BitString.binaryValue ∘ fun n : ℕ => n.bits.reverse) = id := by
    funext n; exact Cslib.BitString.binaryValue_reverse_bits n
  simp [h]

theorem decodeNatList_polyTime :
    ComputableInPolyTime decodeNatList encBits (encList encNat) :=
  (ComputableInPolyTime.map ComputableInPolyTime.bitsBinaryValue).comp splitFrames_polyTime

/-- Total universal decoder mapping any binary string to a finite nondeterministic 2-tag system. -/
def decodeFinTagSystem2 (b : List Bool) : FinTagSystem2 :=
  (splitFrames b).map fun rs => (splitFrames rs).map decodeNatList

/-- Encode any concrete finite nondeterministic 2-tag system into a binary string. -/
def encodeFinTagSystem2 (T : FinTagSystem2) : List Bool :=
  encList encBits (T.map fun rs => encList encBits (rs.map encodeNatList))

theorem decodeFinTagSystem2_encodeFinTagSystem2 (T : FinTagSystem2) :
    decodeFinTagSystem2 (encodeFinTagSystem2 T) = T := by
  simp only [decodeFinTagSystem2, encodeFinTagSystem2, splitFrames_encList, List.map_map]
  refine List.map_id'' ?_ T
  intro rs
  simp only [Function.comp_apply, splitFrames_encList, List.map_map]
  exact List.map_id'' (fun app => decodeNatList_encodeNatList app) rs

theorem length_encodeFinTagSystem2_pos {T : FinTagSystem2} (hT : T ≠ []) :
    1 ≤ (encodeFinTagSystem2 T).length := by
  cases T with
  | nil => exact absurd rfl hT
  | cons rs rest =>
    simp only [encodeFinTagSystem2, List.map_cons, encList_cons, List.length_append, length_frame]
    omega

theorem decodeFinTagSystem2_polyTime :
    ComputableInPolyTime decodeFinTagSystem2 encBits (encList (encList (encList encNat))) := by
  have h1 : ComputableInPolyTime (fun rs => (splitFrames rs).map decodeNatList)
      encBits (encList (encList encNat)) :=
    (ComputableInPolyTime.map decodeNatList_polyTime).comp splitFrames_polyTime
  exact (ComputableInPolyTime.map h1).comp splitFrames_polyTime

/-- Total universal decoder mapping any binary string to a `BinaryNTM` (for Definition 9). -/
def decodeFinBinaryNTM (b : List Bool) : BinaryNTM :=
  let raw := decodeFinTagSystem2 b
  let Q := max 1 (raw.length / 2)
  { numStates := Q
    hpos := by omega
    tr := fun q sym =>
      (raw.getD (2 * q.val + sym.toNat) []).map fun triple =>
        let w := triple.getD 0 0 ≠ 0
        let d := triple.getD 1 0 ≠ 0
        let qn := triple.getD 2 Q
        (decide w, if d then TMDir.right else TMDir.left,
          if h : qn < Q then some ⟨qn, h⟩ else none) }

/-! ## 3. Canonical Bounded-Halting Tuples and `NP` Membership -/

/-- Validity predicate for a canonical bounded-halting instance `pf3 iBits w 1^t`
with `1 ≤ |iBits|`, `1 ≤ |w|`, and `1 ≤ t`. -/
def isValidHaltingTuple (y : List Bool) : Prop :=
  let t := unpf3 y
  1 ≤ t.1.length ∧ 1 ≤ t.2.1.length ∧ 1 ≤ t.2.2.length ∧
    t.2.2 = List.replicate t.2.2.length true ∧ y = pf3 t.1 t.2.1 t.2.2

/-- Boolean recognizer for `isValidHaltingTuple`. -/
def isValidHaltingTupleBool (y : List Bool) : Bool :=
  let t := unpf3 y
  decide (1 ≤ t.1.length) && decide (1 ≤ t.2.1.length) && decide (1 ≤ t.2.2.length) &&
    decide (t.2.2 = List.replicate t.2.2.length true) && decide (y = pf3 t.1 t.2.1 t.2.2)

theorem isValidHaltingTupleBool_eq_true (y : List Bool) :
    isValidHaltingTupleBool y = true ↔ isValidHaltingTuple y := by
  simp [isValidHaltingTupleBool, isValidHaltingTuple, Bool.and_eq_true, and_assoc]

theorem isValidHaltingTuple_pf3 {iBits w : List Bool} {t : ℕ}
    (hi : 1 ≤ iBits.length) (hw : 1 ≤ w.length) (ht : 1 ≤ t) :
    isValidHaltingTuple (pf3 iBits w (List.replicate t true)) := by
  simp [isValidHaltingTuple, unpf3_pf3, hi, hw, ht]

theorem isValidHaltingTupleBool_polyTime :
    ComputableInPolyTime isValidHaltingTupleBool encBits encBool := by
  have hu := unpf3_polyTime
  have h1 := (ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp hu
  have h23 := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hu
  have h2 := (ComputableInPolyTime.fst encBits encBits).comp h23
  have h3 := (ComputableInPolyTime.snd encBits encBits).comp h23
  have hl1 := ComputableInPolyTime.length_bits.comp h1
  have hl2 := ComputableInPolyTime.length_bits.comp h2
  have hl3 := ComputableInPolyTime.length_bits.comp h3
  have hc1 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hl1)
  have hc2 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hl2)
  have hc3 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hl3)
  have hrep := (ComputableInPolyTime.bitsReplicate true).comp hl3
  have hc4 := ComputableInPolyTime.decide_eq' h3 hrep
  have hc5 := ComputableInPolyTime.decide_eq' .id' (pf3_polyTime.comp hu)
  have hall := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4) hc5
  have heq : isValidHaltingTupleBool = fun y =>
      ((((decide (1 ≤ (unpf3 y).1.length) && decide (1 ≤ (unpf3 y).2.1.length)) &&
        decide (1 ≤ (unpf3 y).2.2.length)) &&
        decide ((unpf3 y).2.2 = List.replicate (unpf3 y).2.2.length true)) &&
        decide (y = pf3 (unpf3 y).1 (unpf3 y).2.1 (unpf3 y).2.2)) := by
    funext y; simp [isValidHaltingTupleBool]
  rw [heq]; exact hall

/-- Single guided step of `T : FinTagSystem2` on `(ok, word)` using rule index `c : ℕ`. -/
private def tagVerifyStep (T : FinTagSystem2) (st : Bool × List ℕ) (c : ℕ) : Bool × List ℕ :=
  if st.1 && decide (2 ≤ st.2.length) then
    let a := st.2.getD 0 0
    let rs := if a < T.length then T.getD (min a T.length) [] else []
    if c < rs.length then
      (true, st.2.tail.tail ++ rs.getD (min c rs.length) [])
    else (false, [])
  else (false, [])

private def tagIsHaltingBool (T : FinTagSystem2) (w : List ℕ) : Bool :=
  decide (w.length < 2) ||
    (if w.getD 0 0 < T.length then (T.getD (min (w.getD 0 0) T.length) []).isEmpty else true)

private theorem tagIsHaltingBool_eq_true (T : FinTagSystem2) (w : List ℕ) :
    tagIsHaltingBool T w = true ↔ T.toTagSystem2.IsHalting w := by
  rw [TagSystem2.isHalting_iff]
  unfold tagIsHaltingBool
  cases w with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b rest =>
      simp only [List.length_cons, List.getD_cons_zero, FinTagSystem2.toTagSystem2,
        Bool.or_eq_true, decide_eq_true_eq]
      have hnotlt : ¬ (rest.length + 1 + 1 < 2) := by omega
      simp only [hnotlt, false_or]
      by_cases ha : a < T.length
      · simp only [ha, ↓reduceIte, min_eq_left (le_of_lt ha), List.isEmpty_iff]
      · simp [ha, List.getD_eq_getElem?_getD]

private theorem tagVerifyStep_eq_true_iff (T : FinTagSystem2) (w w' : List ℕ) (c : ℕ) :
    tagVerifyStep T (true, w) c = (true, w') ↔
      ∃ a b rest, w = a :: b :: rest ∧ c < (T.getD a []).length ∧
        w' = rest ++ (T.getD a []).getD c [] := by
  unfold tagVerifyStep
  cases w with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b rest =>
      have hge : 2 ≤ (a :: b :: rest).length := by simp
      simp only [hge, decide_true, Bool.and_self, ↓reduceIte, List.getD_cons_zero, List.tail_cons]
      have hrs : (if a < T.length then T.getD (min a T.length) [] else []) = T.getD a [] := by
        split_ifs with ha
        · rw [min_eq_left (le_of_lt ha)]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hrs]
      split_ifs with hc
      · rw [min_eq_left (le_of_lt hc)]
        constructor
        · intro h; exact ⟨a, b, rest, rfl, hc, (Prod.mk.inj h).2.symm⟩
        · rintro ⟨a', b', rest', hcons, _, rfl⟩
          have ⟨h1, h2⟩ := List.cons.inj hcons
          have ⟨_, h3⟩ := List.cons.inj h2
          subst h1; subst h3; rfl
      · constructor
        · intro h; simp at h
        · rintro ⟨a', b', rest', hcons, hc', _⟩
          have h1 := (List.cons.inj hcons).1
          subst h1; exact absurd hc' hc

private theorem tagVerifyStep_false (T : FinTagSystem2) (w : List ℕ) (c : ℕ) :
    tagVerifyStep T (false, w) c = (false, []) := by
  simp [tagVerifyStep]

private theorem foldl_tagVerifyStep_false (T : FinTagSystem2) (cs : List ℕ) (w : List ℕ) :
    cs.foldl (tagVerifyStep T) (false, w) = (false, []) ∨
      (cs = [] ∧ cs.foldl (tagVerifyStep T) (false, w) = (false, w)) := by
  cases cs with
  | nil => exact Or.inr ⟨rfl, rfl⟩
  | cons c rest =>
    left
    simp only [List.foldl_cons, tagVerifyStep_false]
    induction rest with
    | nil => rfl
    | cons c' rest' ih => simpa [List.foldl_cons, tagVerifyStep_false] using ih

private theorem foldl_tagVerifyStep_sound (T : FinTagSystem2) :
    ∀ (cs : List ℕ) (w w' : List ℕ),
      cs.foldl (tagVerifyStep T) (true, w) = (true, w') →
      T.toTagSystem2.ReachesIn cs.length w w' := by
  intro cs
  induction cs with
  | nil =>
    intro w w' h
    simp only [List.foldl_nil, Prod.mk.injEq, true_and] at h
    subst h
    exact .zero _
  | cons c rest ih =>
    intro w w' h
    simp only [List.foldl_cons] at h
    cases hst : tagVerifyStep T (true, w) c with
    | mk ok w1 =>
      rw [hst] at h
      cases ok with
      | false =>
        rcases foldl_tagVerifyStep_false T rest w1 with h1 | ⟨_, h1⟩ <;> rw [h1] at h <;> simp at h
      | true =>
        obtain ⟨a, b, tail, rfl, hc, rfl⟩ := (tagVerifyStep_eq_true_iff T w w1 c).mp hst
        have hmem : (T.getD a []).getD c [] ∈ T.toTagSystem2.rules a := by
          simp only [FinTagSystem2.toTagSystem2, List.getD_eq_getElem _ _ hc]
          exact List.getElem_mem hc
        exact .succ (TagSystem2.Step.mk hmem) (ih _ _ h)

private theorem exists_choices_of_reachesIn (T : FinTagSystem2) :
    ∀ {k : ℕ} {w w' : List ℕ},
      T.toTagSystem2.ReachesIn k w w' →
      ∃ cs : List ℕ, cs.length = k ∧
        (∀ c ∈ cs, ∃ rs ∈ T, c < rs.length) ∧
        cs.foldl (tagVerifyStep T) (true, w) = (true, w') := by
  intro k w w' hr
  induction hr with
  | zero u => exact ⟨[], rfl, by simp, rfl⟩
  | succ hstep _ ih =>
    obtain ⟨cs, hlen, hbd, hfold⟩ := ih
    cases hstep with
    | @mk a b rest app hmem =>
      simp only [FinTagSystem2.toTagSystem2] at hmem
      obtain ⟨c, hc, hget⟩ := List.getElem_of_mem hmem
      have hstep' : tagVerifyStep T (true, a :: b :: rest) c = (true, rest ++ app) := by
        rw [tagVerifyStep_eq_true_iff]
        refine ⟨a, b, rest, rfl, hc, ?_⟩
        rw [List.getD_eq_getElem _ _ hc, hget]
      have ha_lt : a < T.length := by
        by_contra hge
        have hnil : T.getD a [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hnil] at hc; simp at hc
      have hrs_mem : T.getD a [] ∈ T := by
        rw [List.getD_eq_getElem _ _ ha_lt]; exact List.getElem_mem ha_lt
      refine ⟨c :: cs, by simp [hlen], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨T.getD a [], hrs_mem, hc⟩
        · exact hbd x hx
      · simp only [List.foldl_cons, hstep', hfold]

private theorem length_enc_le_encList {α : Type} (enc : α ↪ List Bool) {a : α} {L : List α}
    (h : a ∈ L) : (enc a).length ≤ (encList enc L).length := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm; omega

private theorem length_encList_tail_le {α : Type} (enc : α ↪ List Bool) (L : List α) :
    (encList enc L.tail).length ≤ (encList enc L).length := by
  cases L with
  | nil => simp
  | cons x xs =>
    simp only [List.tail_cons, encList_cons, List.length_append, length_frame]
    omega

private theorem tagVerifyStep_polyTime :
    ComputableInPolyTime
      (fun p : (FinTagSystem2 × (Bool × List ℕ)) × ℕ => tagVerifyStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList (encList encNat))) (encPair encBool (encList encNat)))
        encNat)
      (encPair encBool (encList encNat)) := by
  let encT := encList (encList (encList encNat))
  let encSt := encPair encBool (encList encNat)
  let encP := encPair encT encSt
  let encA := encPair encP encNat
  have hT := (ComputableInPolyTime.fst encT encSt).comp (ComputableInPolyTime.fst encP encNat)
  have hSt := (ComputableInPolyTime.snd encT encSt).comp (ComputableInPolyTime.fst encP encNat)
  have hok := (ComputableInPolyTime.fst encBool (encList encNat)).comp hSt
  have hw := (ComputableInPolyTime.snd encBool (encList encNat)).comp hSt
  have hc := ComputableInPolyTime.snd encP encNat
  have hlenW := (ComputableInPolyTime.length_list encNat).comp hw
  have hcond1 := ComputableInPolyTime.bool_and' hok
    (ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 2).prod hlenW))
  have ha : ComputableInPolyTime (fun p : (FinTagSystem2 × (Bool × List ℕ)) × ℕ =>
      p.1.2.2.getD 0 0) encA encNat :=
    ComputableInPolyTime.listGetDWithInput hw (.const 0) 0
  have hlenT_u := (ComputableInPolyTime.length_list (encList (encList encNat))).comp hT
  have hlenT_b := ComputableInPolyTime.unary_to_binary.comp hlenT_u
  have ha_lt := ComputableInPolyTime.binary_lt' ha hlenT_b
  have ha_min_b : ComputableInPolyTime
      (fun p : (FinTagSystem2 × (Bool × List ℕ)) × ℕ => min (p.1.2.2.getD 0 0) p.1.1.length)
      encA encNat := by
    have h := (ComputableInPolyTime.binary_le' ha hlenT_b).ite_decide ha hlenT_b
    have heq :
        (fun p : (FinTagSystem2 × (Bool × List ℕ)) × ℕ => min (p.1.2.2.getD 0 0) p.1.1.length) =
        fun p => if p.1.2.2.getD 0 0 ≤ p.1.1.length then p.1.2.2.getD 0 0 else p.1.1.length := by
      funext p; simp [min_def]
    rw [heq]; exact h
  have ha_min_u := ComputableInPolyTime.binary_to_unary_bounded ha_min_b hlenT_u
    (fun _ => Nat.min_le_right _ _)
  have hrs_get := ComputableInPolyTime.listGetDWithInput hT ha_min_u []
  have hrs := ha_lt.ite_decide hrs_get (.const ([] : List (List ℕ)))
  have hlenR_u := (ComputableInPolyTime.length_list (encList encNat)).comp hrs
  have hlenR_b := ComputableInPolyTime.unary_to_binary.comp hlenR_u
  have hc_lt := ComputableInPolyTime.binary_lt' hc hlenR_b
  have hc_min_b : ComputableInPolyTime
      (fun p : (FinTagSystem2 × (Bool × List ℕ)) × ℕ =>
        min p.2 (if p.1.2.2.getD 0 0 < p.1.1.length then
          p.1.1.getD (min (p.1.2.2.getD 0 0) p.1.1.length) [] else []).length)
      encA encNat := by
    have h := (ComputableInPolyTime.binary_le' hc hlenR_b).ite_decide hc hlenR_b
    have heq :
        (fun p : (FinTagSystem2 × (Bool × List ℕ)) × ℕ =>
          min p.2 (if p.1.2.2.getD 0 0 < p.1.1.length then
            p.1.1.getD (min (p.1.2.2.getD 0 0) p.1.1.length) [] else []).length) =
        fun p =>
          if p.2 ≤ (if p.1.2.2.getD 0 0 < p.1.1.length then
              p.1.1.getD (min (p.1.2.2.getD 0 0) p.1.1.length) [] else []).length then
            p.2
          else (if p.1.2.2.getD 0 0 < p.1.1.length then
              p.1.1.getD (min (p.1.2.2.getD 0 0) p.1.1.length) [] else []).length := by
      funext p; simp [min_def]
    rw [heq]; exact h
  have hc_min_u := ComputableInPolyTime.binary_to_unary_bounded hc_min_b hlenR_u
    (fun _ => Nat.min_le_right _ _)
  have happ := ComputableInPolyTime.listGetDWithInput hrs hc_min_u []
  have htail2 := (ComputableInPolyTime.listTail encNat).comp
    ((ComputableInPolyTime.listTail encNat).comp hw)
  have hnewW := (ComputableInPolyTime.listAppend encNat).comp (htail2.prod happ)
  have htrueSt : ComputableInPolyTime
      (fun p : (FinTagSystem2 × (Bool × List ℕ)) × ℕ =>
        (true, p.1.2.2.tail.tail ++
          (if p.1.2.2.getD 0 0 < p.1.1.length then
            p.1.1.getD (min (p.1.2.2.getD 0 0) p.1.1.length) [] else []).getD
            (min p.2 (if p.1.2.2.getD 0 0 < p.1.1.length then
              p.1.1.getD (min (p.1.2.2.getD 0 0) p.1.1.length) [] else []).length) []))
      encA encSt :=
    (ComputableInPolyTime.const (encOut := encBool) true).prod hnewW
  have hfalseSt : ComputableInPolyTime
      (fun _ : (FinTagSystem2 × (Bool × List ℕ)) × ℕ => (false, ([] : List ℕ))) encA encSt :=
    ComputableInPolyTime.const (encOut := encSt) (false, [])
  have hinner := hc_lt.ite_decide htrueSt hfalseSt
  have hfull := hcond1.ite hinner hfalseSt
  have heq : (fun p : (FinTagSystem2 × (Bool × List ℕ)) × ℕ => tagVerifyStep p.1.1 p.1.2 p.2) =
      fun p =>
        if p.1.2.1 && decide (2 ≤ p.1.2.2.length) then
          if p.2 < (if p.1.2.2.getD 0 0 < p.1.1.length then
              p.1.1.getD (min (p.1.2.2.getD 0 0) p.1.1.length) [] else []).length then
            (true, p.1.2.2.tail.tail ++
              (if p.1.2.2.getD 0 0 < p.1.1.length then
                p.1.1.getD (min (p.1.2.2.getD 0 0) p.1.1.length) [] else []).getD
                (min p.2 (if p.1.2.2.getD 0 0 < p.1.1.length then
                  p.1.1.getD (min (p.1.2.2.getD 0 0) p.1.1.length) [] else []).length) [])
          else (false, [])
        else (false, []) := by
    funext p; rfl
  rw [heq]; exact hfull

private theorem tagIsHaltingBool_polyTime :
    ComputableInPolyTime (fun p : FinTagSystem2 × List ℕ => tagIsHaltingBool p.1 p.2)
      (encPair (encList (encList (encList encNat))) (encList encNat)) encBool := by
  let encT := encList (encList (encList encNat))
  let encA := encPair encT (encList encNat)
  have hT := ComputableInPolyTime.fst encT (encList encNat)
  have hw := ComputableInPolyTime.snd encT (encList encNat)
  have hlenW := (ComputableInPolyTime.length_list encNat).comp hw
  have hlt2 := ComputableInPolyTime.unary_lt.comp (hlenW.prod (.const 2))
  have ha := ComputableInPolyTime.listGetDWithInput hw (.const 0) 0
  have hlenT_u := (ComputableInPolyTime.length_list (encList (encList encNat))).comp hT
  have hlenT_b := ComputableInPolyTime.unary_to_binary.comp hlenT_u
  have ha_lt := ComputableInPolyTime.binary_lt' ha hlenT_b
  have ha_min_b : ComputableInPolyTime
      (fun p : FinTagSystem2 × List ℕ => min (p.2.getD 0 0) p.1.length) encA encNat := by
    have h := (ComputableInPolyTime.binary_le' ha hlenT_b).ite_decide ha hlenT_b
    have heq : (fun p : FinTagSystem2 × List ℕ => min (p.2.getD 0 0) p.1.length) =
        fun p => if p.2.getD 0 0 ≤ p.1.length then p.2.getD 0 0 else p.1.length := by
      funext p; simp [min_def]
    rw [heq]; exact h
  have ha_min_u := ComputableInPolyTime.binary_to_unary_bounded ha_min_b hlenT_u
    (fun _ => Nat.min_le_right _ _)
  have hrs := ComputableInPolyTime.listGetDWithInput hT ha_min_u []
  have hempty := (ComputableInPolyTime.listIsEmpty' (encList encNat)).comp hrs
  have hcond := ha_lt.ite_decide hempty (.const true)
  exact ComputableInPolyTime.bool_or' hlt2 hcond

/-- Polynomial-time NP verifier for 2-tag bounded halting. -/
private def tag2Verifier (yw : List Bool × List Bool) : Bool :=
  let y := yw.1
  let cert := unframe yw.2
  let t := unpf3 y
  let T := decodeFinTagSystem2 t.1
  let choices := decodeNatList cert
  let initWord := t.2.1.map Bool.toNat
  let finalSt := choices.foldl (tagVerifyStep T) (true, initWord)
  isValidHaltingTupleBool y && decide (choices.length ≤ t.2.2.length) &&
    finalSt.1 && tagIsHaltingBool T finalSt.2

private theorem tag2Verifier_polyTime :
    ComputableInPolyTime tag2Verifier (encPair encBits encBits) encBool := by
  let encA := encPair encBits encBits
  let encT := encList (encList (encList encNat))
  let encSt := encPair encBool (encList encNat)
  have hy := ComputableInPolyTime.fst encBits encBits
  have hcert := ComputableInPolyTime.unframe.comp (ComputableInPolyTime.snd encBits encBits)
  have hu := unpf3_polyTime.comp hy
  have hiBits := (ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp hu
  have h23 := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hu
  have hwBits := (ComputableInPolyTime.fst encBits encBits).comp h23
  have htBits := (ComputableInPolyTime.snd encBits encBits).comp h23
  have hT : ComputableInPolyTime
      (fun yw : List Bool × List Bool => decodeFinTagSystem2 (unpf3 yw.1).1) encA encT :=
    decodeFinTagSystem2_polyTime.comp hiBits
  have hchoices : ComputableInPolyTime
      (fun yw : List Bool × List Bool => decodeNatList (unframe yw.2)) encA (encList encNat) :=
    decodeNatList_polyTime.comp hcert
  have hboolToNat : ComputableInPolyTime Bool.toNat encBool encNat :=
    ComputableInPolyTime.ite .id' (.const 1) (.const 0) |> fun h => by
      have heq : Bool.toNat = fun b : Bool => if b then 1 else 0 := by
        funext b; cases b <;> rfl
      rw [heq]; exact h
  have hinitWord : ComputableInPolyTime
      (fun yw : List Bool × List Bool => (unpf3 yw.1).2.1.map Bool.toNat) encA (encList encNat) :=
    (ComputableInPolyTime.map hboolToNat).comp (ComputableInPolyTime.bitsToList.comp hwBits)
  have hinitSt : ComputableInPolyTime
      (fun yw : List Bool × List Bool => (true, (unpf3 yw.1).2.1.map Bool.toNat)) encA encSt :=
    (ComputableInPolyTime.const true).prod hinitWord
  have hfinal : ComputableInPolyTime
      (fun yw : List Bool × List Bool =>
        (decodeNatList (unframe yw.2)).foldl
          (tagVerifyStep (decodeFinTagSystem2 (unpf3 yw.1).1))
          (true, (unpf3 yw.1).2.1.map Bool.toNat))
      encA encSt :=
    ComputableInPolyTime.foldlWith_of_bounded_growth hT hchoices hinitSt tagVerifyStep_polyTime
      (growth := fun yw => (encT (decodeFinTagSystem2 (unpf3 yw.1).1)).length)
      hT.polyBounded_length (fun yw st c _ => by
        unfold tagVerifyStep
        by_cases h1 : (st.1 && decide (2 ≤ st.2.length)) = true
        · simp only [h1, ↓reduceIte]
          set T := decodeFinTagSystem2 (unpf3 yw.1).1
          set a := st.2.getD 0 0
          set rs := if a < T.length then T.getD (min a T.length) [] else []
          by_cases h2 : c < rs.length
          · simp only [h2, ↓reduceIte, encSt, encT, encPair_apply, List.length_append, length_frame,
              encList_append, encBool_apply, List.length_cons, List.length_nil]
            have htail := (length_encList_tail_le encNat st.2.tail).trans
              (length_encList_tail_le encNat st.2)
            have ha_lt : a < T.length := by
              by_contra hge
              simp only [rs, hge, ↓reduceIte, List.length_nil] at h2
              omega
            have hrs_eq : rs = T.getD a [] := by
              simp only [rs, ha_lt, ↓reduceIte, min_eq_left (le_of_lt ha_lt)]
            have hrs_mem : rs ∈ T := by
              rw [hrs_eq, List.getD_eq_getElem _ _ ha_lt]
              exact List.getElem_mem ha_lt
            have happ_mem : rs.getD (min c rs.length) [] ∈ rs := by
              rw [min_eq_left (le_of_lt h2), List.getD_eq_getElem _ _ h2]
              exact List.getElem_mem h2
            have hle1 := length_enc_le_encList (encList encNat) happ_mem
            have hle2 := length_enc_le_encList (encList (encList encNat)) hrs_mem
            omega
          · simp only [h2, ↓reduceIte, encSt, encPair_apply, List.length_append, length_frame,
              encBool_apply, encList_nil, List.length_cons, List.length_nil]
            omega
        · have h1f : (st.1 && decide (2 ≤ st.2.length)) = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte, encSt, encPair_apply, List.length_append,
            length_frame, encBool_apply, encList_nil, List.length_cons, List.length_nil]
          omega)
  have hc1 := isValidHaltingTupleBool_polyTime.comp hy
  have hc2 := ComputableInPolyTime.unary_le.comp
    (((ComputableInPolyTime.length_list encNat).comp hchoices).prod
      (ComputableInPolyTime.length_bits.comp htBits))
  have hc3 := (ComputableInPolyTime.fst encBool (encList encNat)).comp hfinal
  have hc4 := tagIsHaltingBool_polyTime.comp
    (hT.prod ((ComputableInPolyTime.snd encBool (encList encNat)).comp hfinal))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4

private theorem length_encodeNatList_le (cs : List ℕ) (B : ℕ) (hcs : ∀ c ∈ cs, c ≤ B) :
    (encodeNatList cs).length ≤ cs.length * (2 * B + 1) := by
  induction cs with
  | nil => simp [encodeNatList]
  | cons c rest ih =>
    have hc : c ≤ B := hcs c (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    have hbits : c.bits.length ≤ c := by rw [Nat.size_eq_bits_len]; exact Nat.size_le_self c
    have hcons : (encodeNatList (c :: rest)).length =
        2 * c.bits.length + 1 + (encodeNatList rest).length := by
      simp [encodeNatList]
    rw [hcons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem mem_splitFrames_length_le :
    ∀ (s : List Bool) (n : ℕ) (acc : List (List Bool)),
      (∀ u ∈ acc, u.length ≤ s.length) →
      ∀ rem : List Bool, rem.length ≤ s.length →
      ∀ u ∈ (splitFramesStep^[n] (acc, rem)).1, u.length ≤ s.length := by
  intro s n
  induction n with
  | zero =>
    intro acc hacc _ _ u hu
    exact hacc u hu
  | succ n ih =>
    intro acc hacc rem hrem u hu
    rw [Function.iterate_succ_apply] at hu
    unfold splitFramesStep at hu
    split_ifs at hu with he
    · exact ih acc hacc rem hrem u hu
    · have hlen := unframe_dropFrame_len_le rem
      refine ih (acc ++ [unframe rem]) ?_ (dropFrame rem) (by omega) u hu
      intro v hv
      rw [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hacc v hv
      · omega

private theorem length_splitFrames_le (s : List Bool) :
    (splitFrames s).length ≤ s.length := by
  have h : ∀ (n : ℕ) (acc : List (List Bool)) (rem : List Bool),
      (splitFramesStep^[n] (acc, rem)).1.length ≤ acc.length + n := by
    intro n
    induction n with
    | zero => intro acc rem; simp
    | succ n ih =>
      intro acc rem
      rw [Function.iterate_succ_apply]
      by_cases he : rem.isEmpty = true
      · have hs : splitFramesStep (acc, rem) = (acc, rem) := by simp [splitFramesStep, he]
        rw [hs]
        have := ih acc rem
        omega
      · have hs : splitFramesStep (acc, rem) = (acc ++ [unframe rem], dropFrame rem) := by
          simp [splitFramesStep, he]
        rw [hs]
        have := ih (acc ++ [unframe rem]) (dropFrame rem)
        simp only [List.length_append, List.length_singleton] at this
        omega
  simpa [splitFrames] using h s.length [] s

/-- The bounded halting language for nondeterministic 2-tag systems lies in `NP`. -/
theorem tag2BoundedHaltingLang_mem_NP :
    {y : List Bool | isValidHaltingTuple y ∧
      let t := unpf3 y
      (decodeFinTagSystem2 t.1).toTagSystem2.HaltsWithin t.2.2.length (t.2.1.map Bool.toNat)} ∈
      Cslib.Complexity.NP encBits := by
  let p : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 1
  refine ⟨p, tag2Verifier, tag2Verifier_polyTime, IsVerifier.of_padding ?_ ?_⟩
  · intro y cert _ hV
    simp only [tag2Verifier, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨hval, hlen⟩, hok⟩, hhalt⟩ := hV
    rw [isValidHaltingTupleBool_eq_true] at hval
    cases hf : (decodeNatList (unframe cert)).foldl
        (tagVerifyStep (decodeFinTagSystem2 (unpf3 y).1))
        (true, (unpf3 y).2.1.map Bool.toNat) with
    | mk ok w_end =>
      rw [hf] at hok hhalt
      simp only at hok hhalt
      subst hok
      have hreach := foldl_tagVerifyStep_sound _ _ _ _ hf
      have hishalt := (tagIsHaltingBool_eq_true _ _).mp hhalt
      exact ⟨hval, (decodeNatList (unframe cert)).length, hlen, w_end, hreach, hishalt⟩
  · rintro y ⟨hval, k, hk_le, w_end, hreach, hishalt⟩
    obtain ⟨cs, hcs_len, hcs_bd, hfold⟩ :=
      exists_choices_of_reachesIn (decodeFinTagSystem2 (unpf3 y).1) hreach
    let u := frame (encodeNatList cs)
    refine ⟨u, ?_, fun pad => ?_⟩
    · have hy_len : y.length =
          (pfWord (unpf3 y).1).length + (pfWord (unpf3 y).2.1).length +
            (pfWord (unpf3 y).2.2).length := by
        have hy := hval.2.2.2.2
        conv_lhs => rw [hy]
        simp [pf3, List.length_append, Nat.add_assoc]
      have hlen_i : (unpf3 y).1.length ≤ y.length := by
        have : (unpf3 y).1.length ≤ (pfWord (unpf3 y).1).length := by
          simp [pfWord, List.length_append]
        omega
      have hlen_t : (unpf3 y).2.2.length ≤ y.length := by
        have : (unpf3 y).2.2.length ≤ (pfWord (unpf3 y).2.2).length := by
          simp [pfWord, List.length_append]
        omega
      have hbd_y : ∀ c ∈ cs, c ≤ y.length := by
        intro c hc
        obtain ⟨rs, hrs_mem, hc_lt⟩ := hcs_bd c hc
        simp only [decodeFinTagSystem2, List.mem_map] at hrs_mem
        obtain ⟨rsBits, hrsBits_mem, rfl⟩ := hrs_mem
        have hrs_le : rsBits.length ≤ (unpf3 y).1.length :=
          mem_splitFrames_length_le (unpf3 y).1 (unpf3 y).1.length [] (by simp) (unpf3 y).1
            le_rfl rsBits hrsBits_mem
        have hlen_rs : ((splitFrames rsBits).map decodeNatList).length ≤ rsBits.length := by
          rw [List.length_map]; exact length_splitFrames_le rsBits
        omega
      have henc_le := length_encodeNatList_le cs y.length hbd_y
      have hcs_le_y : cs.length ≤ y.length := by omega
      have hmul_le : cs.length * (2 * y.length + 1) ≤ y.length * (2 * y.length + 1) :=
        Nat.mul_le_mul_right _ hcs_le_y
      simp only [u, length_frame, encBits_apply, p, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
    · simp only [tag2Verifier, u, unframe_frame_append, decodeNatList_encodeNatList, hfold,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨(isValidHaltingTupleBool_eq_true y).mpr hval, by omega⟩, trivial⟩,
        (tagIsHaltingBool_eq_true _ _).mpr hishalt⟩

/-! ## 4. Finite Encoding of `combinedTagSystem M` -/

private def decSymList : List DecSym :=
  [false, true].map .A ++ [false, true].map .aP ++ [false, true].map .aM ++ [.semi] ++
  [false, true].map .B ++ [false, true].map .bP ++ [false, true].map .bM ++ [.comma] ++
  [false, true].map .C ++ [false, true].map .cP ++ [false, true].map .cM ++ [.dot, .iTok] ++
  [false, true].map .D ++ [false, true].map .d ++ [.e]

private theorem mem_decSymList (s : DecSym) : s ∈ decSymList := by
  cases s with
  | A b | aP b | aM b | B b | bP b | bM b | C b | cP b | cM b | D b | d b =>
    cases b <;> simp [decSymList]
  | semi | comma | dot | iTok | e => simp [decSymList]

private theorem finite_decSym : Finite DecSym :=
  Finite.of_surjective (fun i : Fin decSymList.length => decSymList[i]) fun s => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_decSymList s)
    exact ⟨⟨i, hi⟩, rfl⟩

private def boolPairMap {α : Type} (f : Bool → Bool → α) : List α :=
  [f false false, f false true, f true false, f true true]

private def boolFinMap {Q : ℕ} {α : Type} (f : Bool → Fin Q → α) : List α :=
  (List.finRange Q).map (f false) ++ (List.finRange Q).map (f true)

private def finBoolMap {Q : ℕ} {α : Type} (f : Fin Q → Bool → α) : List α :=
  (List.finRange Q).map (fun q => f q false) ++ (List.finRange Q).map (fun q => f q true)

private theorem mem_boolPairMap {α : Type} (f : Bool → Bool → α) (b1 b2 : Bool) :
    f b1 b2 ∈ boolPairMap f := by
  cases b1 <;> cases b2 <;> simp [boolPairMap]

private theorem mem_boolFinMap {Q : ℕ} {α : Type} (f : Bool → Fin Q → α) (b : Bool) (q : Fin Q) :
    f b q ∈ boolFinMap f := by
  cases b <;> simp [boolFinMap, List.mem_finRange]

private theorem mem_finBoolMap {Q : ℕ} {α : Type} (f : Fin Q → Bool → α) (q : Fin Q) (b : Bool) :
    f q b ∈ finBoolMap f := by
  cases b <;> simp [finBoolMap, List.mem_finRange]

private def tmSymInit (Q : ℕ) : List (TMSym Q) :=
  [false, true].map .InitHead ++ [false, true].map .InitCell ++ [.InitA, .InitP] ++
  [false, true].map .InitHead1 ++ [false, true].map .InitCell1 ++ [.InitA1, .InitP1] ++
  [false, true].map .InitHead2 ++ [false, true].map .InitCell2 ++
  [.InitA2O, .InitA2E, .InitP2, .InitFin] ++ [false, true].map .InitCellFin ++
  [.InitAFin, .InitPFin]

private def tmSymCore (Q : ℕ) : List (TMSym Q) :=
  finBoolMap .Head ++ [.HaltHead, .Loop] ++ [false, true].map .Cell ++ [.SepR, .a, .SepL] ++
  (List.finRange Q).map .GoR1 ++ (List.finRange Q).map .GoR2 ++
  (List.finRange Q).map .GoL1 ++ (List.finRange Q).map .GoL2 ++
  boolPairMap .NewCell1 ++ boolPairMap .NewCell2 ++
  [false, true].map .CellW ++ [.SepRW, .aW, .SepLW]

private def tmSymHalv1 (Q : ℕ) : List (TMSym Q) :=
  boolFinMap .CtrlA ++ boolPairMap .NewCell ++ boolPairMap .Act ++ boolPairMap .Pass ++
  [false, true].map .SepRAct ++ [false, true].map .SepLAct ++
  [false, true].map .aAct ++ [false, true].map .aPass ++
  boolFinMap .CtrlB ++ boolPairMap .NewCellB ++ boolPairMap .ActB ++ boolPairMap .PassB ++
  [false, true].map .SepRB ++ [false, true].map .SepLB ++
  [false, true].map .aB ++ [false, true].map .aPB

private def tmSymHalv2 (Q : ℕ) : List (TMSym Q) :=
  boolFinMap .CtrlB2 ++ boolPairMap .NewCellB2 ++ boolPairMap .ActB2 ++ boolPairMap .PassB2 ++
  [false, true].map .SepRB2 ++ [false, true].map .SepLB2 ++
  [false, true].map .aBO ++ [false, true].map .aBE ++ [false, true].map .aPB2 ++
  boolFinMap .CtrlC ++ boolPairMap .NewCellC ++ boolPairMap .ActC ++ boolPairMap .PassC ++
  [false, true].map .SepRC ++ [false, true].map .SepLC ++
  [false, true].map .aC ++ [false, true].map .aPC

private def tmSymHalv3 (Q : ℕ) : List (TMSym Q) :=
  boolFinMap .CtrlD ++ boolPairMap .NewCellD ++ boolPairMap .ActO ++ boolPairMap .ActE ++
  boolPairMap .PassD ++ [false, true].map .SepRD ++ [false, true].map .SepLD ++
  [false, true].map .aD ++ [false, true].map .aPD ++
  boolFinMap .CtrlTest ++ boolPairMap .NewCellTest ++ boolPairMap .ActTest ++
  boolPairMap .PassTest ++ [false, true].map .SepRTest ++ [false, true].map .SepLTest ++
  [false, true].map .aTest ++ [false, true].map .aPTest

private def tmSymFin (Q : ℕ) : List (TMSym Q) :=
  boolFinMap .CtrlDec ++ boolPairMap .NewCellDec ++ boolPairMap .ActDec ++
  boolPairMap .PassDec ++ [false, true].map .SepRDec ++ [false, true].map .SepLDec ++
  [false, true].map .aDec ++ [false, true].map .aPDec ++
  [.SendZero, .SendLast] ++ (List.finRange Q).map .SendA ++ (List.finRange Q).map .SendB ++
  [false, true].map .CellFin ++ [.SepRFin, .aFin, .SepLFin] ++ finBoolMap .RecvHeadA ++
  [false, true].map .CellFinB ++ [.SepRFinB, .aFinB, .SepLFinB] ++ finBoolMap .RecvHeadB

private def tmSymList (Q : ℕ) : List (TMSym Q) :=
  tmSymInit Q ++ tmSymCore Q ++ tmSymHalv1 Q ++ tmSymHalv2 Q ++ tmSymHalv3 Q ++ tmSymFin Q

private theorem mem_tmSymList {Q : ℕ} (s : TMSym Q) : s ∈ tmSymList Q := by
  unfold tmSymList
  have h1 : ∀ x ∈ tmSymInit Q,
      x ∈ tmSymInit Q ++ tmSymCore Q ++ tmSymHalv1 Q ++ tmSymHalv2 Q ++ tmSymHalv3 Q ++
        tmSymFin Q := fun _ hx => by simp [hx]
  have h2 : ∀ x ∈ tmSymCore Q,
      x ∈ tmSymInit Q ++ tmSymCore Q ++ tmSymHalv1 Q ++ tmSymHalv2 Q ++ tmSymHalv3 Q ++
        tmSymFin Q := fun _ hx => by simp [hx]
  have h3 : ∀ x ∈ tmSymHalv1 Q,
      x ∈ tmSymInit Q ++ tmSymCore Q ++ tmSymHalv1 Q ++ tmSymHalv2 Q ++ tmSymHalv3 Q ++
        tmSymFin Q := fun _ hx => by simp [hx]
  have h4 : ∀ x ∈ tmSymHalv2 Q,
      x ∈ tmSymInit Q ++ tmSymCore Q ++ tmSymHalv1 Q ++ tmSymHalv2 Q ++ tmSymHalv3 Q ++
        tmSymFin Q := fun _ hx => by simp [hx]
  have h5 : ∀ x ∈ tmSymHalv3 Q,
      x ∈ tmSymInit Q ++ tmSymCore Q ++ tmSymHalv1 Q ++ tmSymHalv2 Q ++ tmSymHalv3 Q ++
        tmSymFin Q := fun _ hx => by simp [hx]
  have h6 : ∀ x ∈ tmSymFin Q,
      x ∈ tmSymInit Q ++ tmSymCore Q ++ tmSymHalv1 Q ++ tmSymHalv2 Q ++ tmSymHalv3 Q ++
        tmSymFin Q := fun _ hx => by simp [hx]
  cases s with
  | InitHead b | InitCell b | InitHead1 b | InitCell1 b | InitHead2 b | InitCell2 b
  | InitCellFin b => exact h1 _ (by cases b <;> simp [tmSymInit])
  | InitA | InitP | InitA1 | InitP1 | InitA2O | InitA2E | InitP2 | InitFin | InitAFin
  | InitPFin => exact h1 _ (by simp [tmSymInit])
  | Head q b => exact h2 _ (by simp [tmSymCore, mem_finBoolMap])
  | HaltHead | Loop | SepR | a | SepL | SepRW | aW | SepLW => exact h2 _ (by simp [tmSymCore])
  | Cell b | CellW b => exact h2 _ (by cases b <;> simp [tmSymCore])
  | GoR1 q | GoR2 q | GoL1 q | GoL2 q => exact h2 _ (by simp [tmSymCore, List.mem_finRange])
  | NewCell1 b1 b2 | NewCell2 b1 b2 => exact h2 _ (by simp [tmSymCore, mem_boolPairMap])
  | CtrlA b q | CtrlB b q => exact h3 _ (by simp [tmSymHalv1, mem_boolFinMap])
  | NewCell b1 b2 | Act b1 b2 | Pass b1 b2 | NewCellB b1 b2 | ActB b1 b2 | PassB b1 b2 =>
    exact h3 _ (by simp [tmSymHalv1, mem_boolPairMap])
  | SepRAct b | SepLAct b | aAct b | aPass b | SepRB b | SepLB b | aB b | aPB b =>
    exact h3 _ (by cases b <;> simp [tmSymHalv1])
  | CtrlB2 b q | CtrlC b q => exact h4 _ (by simp [tmSymHalv2, mem_boolFinMap])
  | NewCellB2 b1 b2 | ActB2 b1 b2 | PassB2 b1 b2 | NewCellC b1 b2 | ActC b1 b2 | PassC b1 b2 =>
    exact h4 _ (by simp [tmSymHalv2, mem_boolPairMap])
  | SepRB2 b | SepLB2 b | aBO b | aBE b | aPB2 b | SepRC b | SepLC b | aC b | aPC b =>
    exact h4 _ (by cases b <;> simp [tmSymHalv2])
  | CtrlD b q | CtrlTest b q => exact h5 _ (by simp [tmSymHalv3, mem_boolFinMap])
  | NewCellD b1 b2 | ActO b1 b2 | ActE b1 b2 | PassD b1 b2
  | NewCellTest b1 b2 | ActTest b1 b2 | PassTest b1 b2 =>
    exact h5 _ (by simp [tmSymHalv3, mem_boolPairMap])
  | SepRD b | SepLD b | aD b | aPD b | SepRTest b | SepLTest b | aTest b | aPTest b =>
    exact h5 _ (by cases b <;> simp [tmSymHalv3])
  | CtrlDec b q => exact h6 _ (by simp [tmSymFin, mem_boolFinMap])
  | NewCellDec b1 b2 | ActDec b1 b2 | PassDec b1 b2 =>
    exact h6 _ (by simp [tmSymFin, mem_boolPairMap])
  | SepRDec b | SepLDec b | aDec b | aPDec b | CellFin b | CellFinB b =>
    exact h6 _ (by cases b <;> simp [tmSymFin])
  | SendZero | SendLast | SepRFin | aFin | SepLFin | SepRFinB | aFinB | SepLFinB =>
    exact h6 _ (by simp [tmSymFin])
  | SendA q | SendB q => exact h6 _ (by simp [tmSymFin, List.mem_finRange])
  | RecvHeadA q b | RecvHeadB q b => exact h6 _ (by simp [tmSymFin, mem_finBoolMap])

private theorem finite_tmSym (Q : ℕ) : Finite (TMSym Q) :=
  Finite.of_surjective (fun i : Fin (tmSymList Q).length => (tmSymList Q)[i]) fun s => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_tmSymList s)
    exact ⟨⟨i, hi⟩, rfl⟩

private theorem finite_combSym (Q : ℕ) : Finite (CombSym Q) := by
  let _ : Finite DecSym := finite_decSym
  let _ : Finite (TMSym Q) := finite_tmSym Q
  exact Finite.of_surjective
    (fun s : DecSym ⊕ TMSym Q => match s with | .inl d => .dec d | .inr t => .tm t)
    (fun x => by cases x with | dec d => exact ⟨.inl d, rfl⟩ | tm t => exact ⟨.inr t, rfl⟩)

/-- Every `combinedTagSystem M` compiles to a concrete binary description `iBits : List Bool`
(`1 ≤ iBits.length`) whose decoded finite 2-tag system simulates `combinedTagSystem M` with exact
step count on every concise-encoded input word `conciseEncodeBits w s`. -/
theorem exists_finTagEncoding_combined (M : BinaryNTM) :
    ∃ iBits : List Bool, 1 ≤ iBits.length ∧
      ∀ (B : ℕ) (w s : List Bool),
        (decodeFinTagSystem2 iBits).toTagSystem2.HaltsWithin B
          ((conciseEncodeBits w s).map Bool.toNat) ↔
        (combinedTagSystem M).HaltsWithin B (combConciseInput M.numStates w s) := by
  classical
  let _ : Finite (CombSym M.numStates) := finite_combSym M.numStates
  let α := PairedSym (CombSym M.numStates)
  let _ : Fintype α := Fintype.ofFinite α
  let a0 : α := some (.dec (.A false), false)
  let a1 : α := some (.dec (.A true), false)
  have hne : a0 ≠ a1 := fun h => by
    have h' := congrArg (fun x : PairedSym (CombSym M.numStates) =>
      match x with | some (.dec (.A b), _) => b | _ => false) h
    exact Bool.false_ne_true h'
  have hcard : 2 ≤ Fintype.card α := by
    have h := Fintype.one_lt_card_iff.mpr ⟨a0, a1, hne⟩
    omega
  let N := Fintype.card α
  let e0 : α ≃ Fin N := Fintype.equivFin α
  let f0 : Fin N := ⟨0, by omega⟩
  let f1 : Fin N := ⟨1, by omega⟩
  let e1 : α ≃ Fin N := e0.trans (Equiv.swap (e0 a0) f0)
  have he1_0 : e1 a0 = f0 := by simp [e1]
  have he1_1_ne : e1 a1 ≠ f0 := by
    intro h; exact hne (e1.injective (he1_0.trans h.symm))
  have hf01 : f0 ≠ f1 := by
    intro h; have := congrArg Fin.val h; simp [f0, f1] at this
  let e : α ≃ Fin N := e1.trans (Equiv.swap (e1 a1) f1)
  have he0 : (e a0).val = 0 := by
    have h : e a0 = f0 := by
      simp only [e, Equiv.trans_apply, he1_0]
      exact Equiv.swap_apply_of_ne_of_ne he1_1_ne.symm hf01
    simp [h, f0]
  have he1 : (e a1).val = 1 := by
    have h : e a1 = f1 := by simp [e]
    simp [h, f1]
  let T : FinTagSystem2 :=
    (List.finRange N).map fun i =>
      ((combinedTagSystem M).rules (e.symm i)).map (List.map fun x => (e x).val)
  have hT_ne : T ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [T, List.length_map, List.length_finRange, List.length_nil] at hlen
    omega
  let iBits := encodeFinTagSystem2 T
  have hT_dec : decodeFinTagSystem2 iBits = T := decodeFinTagSystem2_encodeFinTagSystem2 T
  have hrules_e : ∀ x : α,
      T.toTagSystem2.rules (e x).val =
        ((combinedTagSystem M).rules x).map (List.map fun y => (e y).val) := by
    intro x
    have hlt : (e x).val < T.length := by simp [T]
    simp only [FinTagSystem2.toTagSystem2, List.getD_eq_getElem _ _ hlt, T, List.getElem_map,
      List.getElem_finRange, Fin.cast_mk]
    have hfin : (⟨(e x).val, (e x).isLt⟩ : Fin N) = e x := Fin.eta _ _
    rw [hfin, Equiv.symm_apply_apply]
  have hfwd : ∀ {k u v}, (combinedTagSystem M).ReachesIn k u v →
      T.toTagSystem2.ReachesIn k (u.map fun x => (e x).val) (v.map fun x => (e x).val) :=
    TagSystem2.reachesIn_map (fun x => (e x).val) fun x app hmem => by
      rw [hrules_e x]; exact List.mem_map.mpr ⟨app, hmem, rfl⟩
  have hhalt_map : ∀ {v}, (combinedTagSystem M).IsHalting v ↔
      T.toTagSystem2.IsHalting (v.map fun x => (e x).val) := by
    intro v
    rw [TagSystem2.isHalting_iff, TagSystem2.isHalting_iff]
    cases v with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys => simp [hrules_e x]
  have hbwd : ∀ (k : ℕ) (u : List α) (v : List ℕ),
      T.toTagSystem2.ReachesIn k (u.map fun x => (e x).val) v →
      ∃ v' : List α, v = v'.map (fun x => (e x).val) ∧ (combinedTagSystem M).ReachesIn k u v' := by
    intro k
    induction k with
    | zero => intro u v hr; cases hr; exact ⟨u, rfl, .zero _⟩
    | succ k ih =>
      intro u v hr
      cases hr with
      | succ hstep hrest =>
        cases u with
        | nil => simp only [List.map_nil] at hstep; cases hstep
        | cons x xs =>
          cases xs with
          | nil => simp only [List.map_cons, List.map_nil] at hstep; cases hstep
          | cons y ys =>
            simp only [List.map_cons] at hstep
            cases hstep with
            | mk hmem =>
              rename_i app
              rw [hrules_e x, List.mem_map] at hmem
              obtain ⟨app', happ', rfl⟩ := hmem
              have hstep' : (combinedTagSystem M).Step (x :: y :: ys) (ys ++ app') :=
                TagSystem2.Step.mk happ'
              obtain ⟨v', rfl, hr'⟩ := ih (ys ++ app') v (by simpa [List.map_append] using hrest)
              exact ⟨v', rfl, .succ hstep' hr'⟩
  refine ⟨iBits, length_encodeFinTagSystem2_pos hT_ne, fun B w s => ?_⟩
  rw [hT_dec]
  have hword : (conciseEncodeBits w s).map Bool.toNat =
      (combConciseInput M.numStates w s).map (fun x => (e x).val) := by
    simp only [combConciseInput_val, encodeConciseInput_val, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    cases b
    · simpa [Function.comp_apply, embedDecPSym_some, embedDecSym_A, a0] using he0.symm
    · simpa [Function.comp_apply, embedDecPSym_some, embedDecSym_A, a1] using he1.symm
  rw [hword]
  constructor
  · rintro ⟨k, hk, v, hr, hh⟩
    obtain ⟨v', rfl, hr'⟩ := hbwd k _ v hr
    exact ⟨k, hk, v', hr', hhalt_map.mpr hh⟩
  · rintro ⟨k, hk, v, hr, hh⟩
    exact ⟨k, hk, v.map (fun x => (e x).val), hfwd hr, hhalt_map.mp hh⟩


theorem pfWord_val (w : List Bool) :
    pfWord w = frame (BoundedHalting.lenWord w.length) ++ w := rfl

theorem pf3_val (w₁ w₂ w₃ : List Bool) :
    pf3 w₁ w₂ w₃ = pfWord w₁ ++ pfWord w₂ ++ pfWord w₃ := rfl

end Papers.lipics_stacs_2019_20
