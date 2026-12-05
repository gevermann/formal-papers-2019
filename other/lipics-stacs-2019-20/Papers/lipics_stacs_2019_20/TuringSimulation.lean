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
public import Papers.lipics_stacs_2019_20.ConciseEncoding
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time 2-Tag Simulation of Binary Turing Machines (Theorem 2 & Corollary 12)

This file formalizes binary deterministic and nondeterministic single-tape Turing machines
(`BinaryDTM`, `BinaryNTM`), longevity guards, and a unified 2-tag simulator (`tmTagSystem`)
that achieves:
* **Theorem 2** (`theorem2_deterministic_simulation`): deterministic 2-tag simulation of any
  `BinaryDTM` running in time `t` on input `w` (`n = |w| ≥ 1`) in `O((n + t)^2 log(n + t))`
  2-tag steps (hence `O(t^2 log t)` when `t ≥ n`).
* **Corollary 12** (`corollary12_nondeterministic_longevity_guard`): combined decoder + simulator
  2-tag system (`combinedTagSystem M`) for any `BinaryNTM M` with a longevity guard `l`, halting
  on the concise input `encodeConciseInput w s` within a polynomial bound `B_M(|w|, l(w))` if and
  only if `M` halts on `w` within `l(w)` steps.
-/

public section

namespace Papers.lipics_stacs_2019_20

/-! ## 1. Deterministic Paths for Backward Soundness -/

/-- A deterministic path of `k` steps in a 2-tag system `T`: every non-final configuration has a
unique successor in `T` (and therefore is non-halting). -/
inductive DetPath {Γ : Type*} (T : TagSystem2 Γ) : ℕ → List Γ → List Γ → Prop
  | zero (w : List Γ) : DetPath T 0 w w
  | step {k : ℕ} {w w' w'' : List Γ} :
      T.Step w w' → (∀ u, T.Step w u → u = w') → DetPath T k w' w'' → DetPath T (k + 1) w w''

theorem DetPath.toReachesIn {Γ : Type*} {T : TagSystem2 Γ} {k : ℕ} {w w' : List Γ}
    (h : DetPath T k w w') : T.ReachesIn k w w' := by
  induction h with
  | zero w => exact .zero w
  | step h1 _ _ ih => exact .succ h1 ih

theorem DetPath.trans {Γ : Type*} {T : TagSystem2 Γ} {k₁ k₂ : ℕ} {w₁ w₂ w₃ : List Γ}
    (h₁ : DetPath T k₁ w₁ w₂) (h₂ : DetPath T k₂ w₂ w₃) : DetPath T (k₁ + k₂) w₁ w₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hstep huniq _ ih =>
    rw [Nat.add_right_comm]
    exact .step hstep huniq (ih h₂)

/-- Any halting run starting from the beginning of a deterministic path must traverse the entire
path first. -/
theorem DetPath.split_halting {Γ : Type*} {T : TagSystem2 Γ} {k s : ℕ} {w w_mid w_halt : List Γ}
    (hp : DetPath T k w w_mid) (hr : T.ReachesIn s w w_halt) (hh : T.IsHalting w_halt) :
    k ≤ s ∧ T.ReachesIn (s - k) w_mid w_halt := by
  induction hp generalizing s with
  | zero _ => exact ⟨Nat.zero_le s, by simpa using hr⟩
  | step hstep huniq _ ih =>
    cases hr with
    | zero => exact False.elim ((T.isHalting_iff_no_step _).mp hh _ hstep)
    | succ hstep' hrest =>
      have heq := huniq _ hstep'
      subst heq
      obtain ⟨hle, hrem⟩ := ih hrest
      exact ⟨Nat.succ_le_succ hle, by simpa using hrem⟩

/-- Lifting a `ReachesIn` in a deterministic subsystem `T₁` whose active rules agree with `T₂`
gives a `DetPath` in `T₂`. -/
theorem detPath_of_sub_det {Γ : Type*} {T₁ T₂ : TagSystem2 Γ}
    (hdet : T₁.IsDeterministic) (hsub : ∀ x, T₁.rules x ≠ [] → T₂.rules x = T₁.rules x)
    {k : ℕ} {w w' : List Γ} (h : T₁.ReachesIn k w w') : DetPath T₂ k w w' := by
  induction h with
  | zero w => exact .zero w
  | succ hstep _ ih =>
    cases hstep with
    | @mk a b rest app hmem =>
      have hne : T₁.rules a ≠ [] := List.ne_nil_of_mem hmem
      have heq : T₂.rules a = T₁.rules a := hsub a hne
      have hstep₂ : T₂.Step (a :: b :: rest) (rest ++ app) :=
        TagSystem2.Step.mk (heq.symm ▸ hmem)
      refine .step hstep₂ ?_ ih
      intro u hu
      cases hu with
      | mk hmem' =>
        rw [heq] at hmem'
        have hlen := (T₁.isDeterministic_iff).mp hdet a
        cases hr : T₁.rules a with
        | nil => simp [hr] at hmem
        | cons r rs =>
          rw [hr] at hlen hmem hmem'
          cases rs with
          | nil =>
            simp only [List.mem_singleton] at hmem hmem'
            rw [hmem', hmem]
          | cons _ _ => simp at hlen

/-- Lifting a `DetPath` along an injective symbol map whose image preserves rules. -/
theorem DetPath.map {Γ₁ Γ₂ : Type*} {T₁ : TagSystem2 Γ₁} {T₂ : TagSystem2 Γ₂}
    (f : Γ₁ → Γ₂)
    (hrule : ∀ a, T₁.rules a ≠ [] → T₂.rules (f a) = (T₁.rules a).map (List.map f))
    {k : ℕ} {w w' : List Γ₁} (h : DetPath T₁ k w w') :
    DetPath T₂ k (w.map f) (w'.map f) := by
  induction h with
  | zero w => exact .zero _
  | step hstep huniq _ ih =>
    cases hstep with
    | @mk a b rest app hmem =>
      have hne : T₁.rules a ≠ [] := List.ne_nil_of_mem hmem
      have hreq := hrule a hne
      have hmem₂ : app.map f ∈ T₂.rules (f a) := by
        rw [hreq]; exact List.mem_map.mpr ⟨app, hmem, rfl⟩
      have hstep₂ : T₂.Step (f a :: f b :: rest.map f) (rest.map f ++ app.map f) :=
        TagSystem2.Step.mk hmem₂
      refine .step (by simpa using hstep₂) ?_ ih
      intro u hu
      simp only [List.map_cons] at hu
      cases hu with
      | mk hmem' =>
        rw [hreq, List.mem_map] at hmem'
        obtain ⟨app', happ', rfl⟩ := hmem'
        have hstep₁' : T₁.Step (a :: b :: rest) (rest ++ app') := TagSystem2.Step.mk happ'
        have := huniq _ hstep₁'
        have happ_eq : app' = app := List.append_cancel_left this
        simp [happ_eq]

/-- A `pairedRound` in any 2-tag system whose rules on all encountered symbols are singletons
yields a `DetPath`. -/
theorem pairedRound_detPath {A : Type*} {T : TagSystem2 (PairedSym A)}
    {r0 r1 : A → List (PairedToken A)}
    (hlam : T.rules none = [[]])
    (ts : List (PairedToken A)) (p : Bool)
    (hr0 : ∀ a, some a ∈ ts → T.rules (some (a, false)) = [encodeTokens (r0 a)])
    (hr1 : ∀ a, some a ∈ ts → T.rules (some (a, true)) = [encodeTokens (r1 a)])
    (hsafe : PairedSafe r0 r1 p ts false) :
    DetPath T (pairedRound r0 r1 p ts).2.2
      (tailIf p (encodeTokens ts))
      (tailIf (pairedRound r0 r1 p ts).2.1 (encodeTokens (pairedRound r0 r1 p ts).1)) := by
  have henc_empty : ∀ l : List (PairedToken A), (encodeTokens l).isEmpty = l.isEmpty := by
    intro l; cases l with
    | nil => simp
    | cons t _ => cases t <;> simp
  have haux : ∀ (ts : List (PairedToken A)) (p : Bool) (acc : List (PairedSym A)),
      (∀ a, some a ∈ ts → T.rules (some (a, false)) = [encodeTokens (r0 a)]) →
      (∀ a, some a ∈ ts → T.rules (some (a, true)) = [encodeTokens (r1 a)]) →
      PairedSafe r0 r1 p ts (!acc.isEmpty) →
      DetPath T (pairedRound r0 r1 p ts).2.2
        (tailIf p (encodeTokens ts ++ acc))
        (tailIf (pairedRound r0 r1 p ts).2.1
          (acc ++ encodeTokens (pairedRound r0 r1 p ts).1)) := by
    intro ts
    induction ts with
    | nil =>
      intro p acc _ _ _
      simp only [pairedRound_nil, encodeTokens_nil, List.nil_append, List.append_nil]
      exact .zero _
    | cons tok rest ih =>
      intro p acc hr0' hr1' hsafe'
      cases tok with
      | none =>
        cases p with
        | false =>
          rw [pairedSafe_cons_none_false] at hsafe'
          rcases hsafe' with ⟨hne, hsafe_rest⟩
          have hne_enc : encodeTokens rest ++ acc ≠ [] := by
            rcases hne with hrest | hacc
            · simp [encodeTokens_eq_nil_iff, hrest]
            · simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hacc
              simp [hacc]
          obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hne_enc
          have hstep : T.Step (none :: (encodeTokens rest ++ acc))
              (tailIf true (encodeTokens rest ++ acc)) := by
            rw [tailIf_true, hbs, List.tail_cons]
            simpa using TagSystem2.Step.mk (T := T) (a := none) (b := b) (rest := bs) (w := [])
              (by rw [hlam]; simp)
          have huniq : ∀ u, T.Step (none :: (encodeTokens rest ++ acc)) u →
              u = tailIf true (encodeTokens rest ++ acc) := by
            intro u hu
            rw [tailIf_true, hbs, List.tail_cons]
            rw [hbs] at hu
            cases hu with
            | mk hm => rw [hlam, List.mem_singleton] at hm; subst hm; simp
          have hih := ih true acc
            (fun a ha => hr0' a (List.mem_cons_of_mem _ ha))
            (fun a ha => hr1' a (List.mem_cons_of_mem _ ha)) hsafe_rest
          simp only [pairedRound_cons_none_false, encodeTokens_cons_none, List.cons_append,
            tailIf_false]
          exact .step hstep huniq hih
        | true =>
          rw [pairedSafe_cons_none_true] at hsafe'
          have hih := ih false acc
            (fun a ha => hr0' a (List.mem_cons_of_mem _ ha))
            (fun a ha => hr1' a (List.mem_cons_of_mem _ ha)) hsafe'
          simpa [pairedRound_cons_none_true, encodeTokens_cons_none, tailIf_true, tailIf_false]
            using hih
      | some a =>
        cases p with
        | false =>
          rw [pairedSafe_cons_some_false] at hsafe'
          have hrule : T.rules (some (a, false)) = [encodeTokens (r0 a)] :=
            hr0' a (List.mem_cons_self ..)
          have hstep : T.Step
              (some (a, false) :: some (a, true) :: (encodeTokens rest ++ acc))
              (encodeTokens rest ++ (acc ++ encodeTokens (r0 a))) := by
            simpa [List.append_assoc] using
              TagSystem2.Step.mk (T := T) (a := some (a, false)) (b := some (a, true))
                (rest := encodeTokens rest ++ acc) (by rw [hrule]; simp)
          have huniq : ∀ u, T.Step
              (some (a, false) :: some (a, true) :: (encodeTokens rest ++ acc)) u →
              u = encodeTokens rest ++ (acc ++ encodeTokens (r0 a)) := by
            intro u hu; cases hu with
            | mk hm => rw [hrule, List.mem_singleton] at hm; subst hm; simp [List.append_assoc]
          have hsafe_rest : PairedSafe r0 r1 false rest
              (!(acc ++ encodeTokens (r0 a)).isEmpty) := by
            have h1 : (!(acc ++ encodeTokens (r0 a)).isEmpty) =
                ((!acc.isEmpty) || !(r0 a).isEmpty) := by
              cases acc <;> simp [henc_empty]
            rw [h1]; exact hsafe'
          have hih := ih false (acc ++ encodeTokens (r0 a))
            (fun x hx => hr0' x (List.mem_cons_of_mem _ hx))
            (fun x hx => hr1' x (List.mem_cons_of_mem _ hx)) hsafe_rest
          simp only [pairedRound_cons_some_false, encodeTokens_cons_some, List.cons_append,
            tailIf_false, encodeTokens_append, List.append_assoc] at hih ⊢
          exact .step hstep huniq hih
        | true =>
          rw [pairedSafe_cons_some_true] at hsafe'
          have hrule : T.rules (some (a, true)) = [encodeTokens (r1 a)] :=
            hr1' a (List.mem_cons_self ..)
          rcases hsafe' with ⟨hne, hsafe_rest⟩
          have hne_enc : encodeTokens rest ++ acc ≠ [] := by
            rcases hne with hrest | hacc
            · simp [encodeTokens_eq_nil_iff, hrest]
            · simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hacc
              simp [hacc]
          obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hne_enc
          have hstep : T.Step
              (some (a, true) :: (encodeTokens rest ++ acc))
              (tailIf true (encodeTokens rest ++ (acc ++ encodeTokens (r1 a)))) := by
            have htl : bs ++ encodeTokens (r1 a) =
                tailIf true (encodeTokens rest ++ (acc ++ encodeTokens (r1 a))) := by
              rw [tailIf_true, ← List.append_assoc, hbs]; simp
            rw [hbs, ← htl]
            exact TagSystem2.Step.mk (by rw [hrule]; simp)
          have huniq : ∀ u, T.Step (some (a, true) :: (encodeTokens rest ++ acc)) u →
              u = tailIf true (encodeTokens rest ++ (acc ++ encodeTokens (r1 a))) := by
            intro u hu
            have htl : bs ++ encodeTokens (r1 a) =
                tailIf true (encodeTokens rest ++ (acc ++ encodeTokens (r1 a))) := by
              rw [tailIf_true, ← List.append_assoc, hbs]; simp
            rw [hbs] at hu
            cases hu with
            | mk hm => rw [hrule, List.mem_singleton] at hm; subst hm; exact htl
          have hsafe_rest' : PairedSafe r0 r1 true rest
              (!(acc ++ encodeTokens (r1 a)).isEmpty) := by
            have h1 : (!(acc ++ encodeTokens (r1 a)).isEmpty) =
                ((!acc.isEmpty) || !(r1 a).isEmpty) := by
              cases acc <;> simp [henc_empty]
            rw [h1]; exact hsafe_rest
          have hih := ih true (acc ++ encodeTokens (r1 a))
            (fun x hx => hr0' x (List.mem_cons_of_mem _ hx))
            (fun x hx => hr1' x (List.mem_cons_of_mem _ hx)) hsafe_rest'
          simp only [pairedRound_cons_some_true, encodeTokens_cons_some, List.cons_append,
            tailIf_true, List.tail_cons, encodeTokens_append]
          exact .step hstep huniq (by simpa [List.append_assoc] using hih)
  simpa using haux ts p [] hr0 hr1 hsafe

/-- Deterministic idle rotation: if every symbol in `xs` has the unique identity rule
`[encodeTokens [some a]]` at parity `false`, rotating `xs` to the back is a `DetPath`. -/
theorem detPath_rotate_idle {A : Type*} {T : TagSystem2 (PairedSym A)}
    (xs ys : List (PairedToken A))
    (hxs : ∀ tok ∈ xs, ∃ a, tok = some a ∧ T.rules (some (a, false)) = [encodeTokens [some a]]) :
    DetPath T xs.length (encodeTokens (xs ++ ys)) (encodeTokens (ys ++ xs)) := by
  have hgen : ∀ (xs acc : List (PairedToken A)),
      (∀ tok ∈ xs, ∃ a, tok = some a ∧ T.rules (some (a, false)) = [encodeTokens [some a]]) →
      DetPath T xs.length (encodeTokens (xs ++ ys ++ acc)) (encodeTokens (ys ++ acc ++ xs)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _
      simp only [List.length_nil, List.nil_append, List.append_nil]
      exact .zero _
    | cons tok rest ih =>
      intro acc hxs'
      obtain ⟨a, rfl, hrule⟩ := hxs' tok (List.mem_cons_self ..)
      have hstep : T.Step
          (some (a, false) :: some (a, true) :: encodeTokens (rest ++ ys ++ acc))
          (encodeTokens (rest ++ ys ++ acc) ++ encodeTokens [some a]) :=
        TagSystem2.Step.mk (by rw [hrule]; simp)
      have huniq : ∀ u, T.Step
          (some (a, false) :: some (a, true) :: encodeTokens (rest ++ ys ++ acc)) u →
          u = encodeTokens (rest ++ ys ++ acc) ++ encodeTokens [some a] := by
        intro u hu; cases hu with
        | mk hm => rw [hrule, List.mem_singleton] at hm; subst hm; rfl
      have hih := ih (acc ++ [some a]) (fun t ht => hxs' t (List.mem_cons_of_mem _ ht))
      simp only [List.cons_append, encodeTokens_cons_some, List.length_cons]
      refine .step hstep huniq ?_
      simpa [encodeTokens_append, List.append_assoc] using hih
  simpa using hgen xs [] hxs

/-! ## 2. Binary Turing Machines and Longevity Guards -/

/-- Head movement direction of a single-tape binary Turing machine. -/
inductive TMDir : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Signed displacement associated with a head movement. -/
@[expose] def TMDir.toInt : TMDir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Nondeterministic single-tape binary Turing machine with `numStates > 0` states (`Fin numStates`)
and initial state `0`. Transition outputs `(w, d, q')` write `w`, move `d`, and enter `q'`
(`none` = halt). -/
structure BinaryNTM where
  /-- Number of control states. -/ numStates : ℕ
  /-- Positivity of `numStates`. -/ hpos : 0 < numStates
  /-- Nondeterministic transition table. -/
  tr : Fin numStates → Bool → List (Bool × TMDir × Option (Fin numStates))

/-- Deterministic single-tape binary Turing machine. -/
structure BinaryDTM where
  /-- Number of control states. -/ numStates : ℕ
  /-- Positivity of `numStates`. -/ hpos : 0 < numStates
  /-- Deterministic transition table. -/
  tr : Fin numStates → Bool → Option (Bool × TMDir × Option (Fin numStates))

/-- View a deterministic binary TM as a nondeterministic binary TM. -/
@[expose] def BinaryDTM.toNTM (M : BinaryDTM) : BinaryNTM where
  numStates := M.numStates
  hpos := M.hpos
  tr q c := (M.tr q c).toList

/-- Configuration of a binary TM on a bi-infinite tape `ℤ → Bool`. `state = none` means halted. -/
structure TMCfg (Q : ℕ) where
  /-- Current control state (`none` = halted). -/ state : Option (Fin Q)
  /-- Bi-infinite binary tape contents. -/ tape : ℤ → Bool
  /-- Integer head position. -/ pos : ℤ

/-- Initial configuration of `M` on binary input `w` (placed at cells `0, ..., |w|-1`, blank
`false` elsewhere, head at cell `0` in state `0`). -/
@[expose] def BinaryNTM.initCfg (M : BinaryNTM) (w : List Bool) : TMCfg M.numStates where
  state := some ⟨0, M.hpos⟩
  tape i := if 0 ≤ i then w.getD i.toNat false else false
  pos := 0

/-- Single-step transition relation of `BinaryNTM`. -/
inductive BinaryNTM.Step (M : BinaryNTM) : TMCfg M.numStates → TMCfg M.numStates → Prop
  | mk {q : Fin M.numStates} {tape : ℤ → Bool} {pos : ℤ}
      {w : Bool} {d : TMDir} {q' : Option (Fin M.numStates)} :
      (w, d, q') ∈ M.tr q (tape pos) →
      M.Step ⟨some q, tape, pos⟩
        ⟨q', Function.update tape pos w, pos + d.toInt⟩

/-- Exact `t`-step reachability of a `BinaryNTM`. -/
inductive BinaryNTM.ReachesIn (M : BinaryNTM) :
    ℕ → TMCfg M.numStates → TMCfg M.numStates → Prop
  | zero (cfg : TMCfg M.numStates) : M.ReachesIn 0 cfg cfg
  | step {t : ℕ} {c₁ c₂ c₃ : TMCfg M.numStates} :
      M.Step c₁ c₂ → M.ReachesIn t c₂ c₃ → M.ReachesIn (t + 1) c₁ c₃

theorem BinaryNTM.ReachesIn.trans {M : BinaryNTM} {t₁ t₂ : ℕ} {c₁ c₂ c₃ : TMCfg M.numStates}
    (h₁ : M.ReachesIn t₁ c₁ c₂) (h₂ : M.ReachesIn t₂ c₂ c₃) :
    M.ReachesIn (t₁ + t₂) c₁ c₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hs _ ih => rw [Nat.add_right_comm]; exact .step hs (ih h₂)

/-- `M` halts from configuration `cfg` in exactly `t` steps. -/
@[expose] def BinaryNTM.HaltsFromIn (M : BinaryNTM) (cfg : TMCfg M.numStates) (t : ℕ) : Prop :=
  ∃ cfg', M.ReachesIn t cfg cfg' ∧ cfg'.state = none

/-- `M` halts on input `w` in exactly `t` steps. -/
@[expose] def BinaryNTM.HaltsIn (M : BinaryNTM) (w : List Bool) (t : ℕ) : Prop :=
  M.HaltsFromIn (M.initCfg w) t

/-- `M` halts on input `w` within at most `t` steps. -/
@[expose] def BinaryNTM.HaltsWithin (M : BinaryNTM) (w : List Bool) (t : ℕ) : Prop :=
  ∃ t' ≤ t, M.HaltsIn w t'

/-- `M` halts on input `w` in some finite number of steps. -/
@[expose] def BinaryNTM.Halts (M : BinaryNTM) (w : List Bool) : Prop :=
  ∃ t, M.HaltsIn w t

/-- **Longevity guard** (Cook–Neary 2019, Section 3): if `M` halts on `w`, it halts within
`l w` steps (equivalently, every halting branch finishes within `l w` steps or any halting input
has a halting branch of length `≤ l w`). -/
@[expose] def BinaryNTM.HasLongevityGuard (M : BinaryNTM) (l : List Bool → ℕ) : Prop :=
  ∀ w, M.Halts w → M.HaltsWithin w (l w)

/-! ## 3. Unified 2-Tag Turing Machine Simulator (`TMSym`, `tmTagSystem`) -/

/-- Paired-token symbol alphabet of the unified 2-tag Turing machine simulator for `Q` TM states. -/
inductive TMSym (Q : ℕ) : Type
  -- Startup phase (from `decoderTargetWord`: `InitHead`, `InitCell`, `InitA`)
  | InitHead (b : Bool)
  | InitCell (b : Bool)
  | InitA
  | InitP
  | InitHead1 (b : Bool)
  | InitCell1 (b : Bool)
  | InitA1
  | InitP1
  | InitHead2 (b : Bool)
  | InitCell2 (b : Bool)
  | InitA2O
  | InitA2E
  | InitP2
  | InitFin
  | InitCellFin (b : Bool)
  | InitAFin
  | InitPFin
  -- Idle & halting symbols
  | Head (q : Fin Q) (c : Bool)
  | HaltHead
  | Loop
  | Cell (b : Bool)
  | SepR
  | a
  | SepL
  -- 2-bit Right/Left dispatch
  | GoR1 (q : Fin Q)
  | GoR2 (q : Fin Q)
  | GoL1 (q : Fin Q)
  | GoL2 (q : Fin Q)
  | NewCell1 (side : Bool) (b : Bool)
  | NewCell2 (side : Bool) (b : Bool)
  | CellW (b : Bool)
  | SepRW
  | aW
  | SepLW
  -- Halving loop phases A, B, B2, C, D (`side = false` Right, `side = true` Left)
  | CtrlA (side : Bool) (q : Fin Q)
  | NewCell (side : Bool) (b : Bool)
  | Act (side : Bool) (b : Bool)
  | Pass (side : Bool) (b : Bool)
  | SepRAct (side : Bool)
  | SepLAct (side : Bool)
  | aAct (side : Bool)
  | aPass (side : Bool)
  | CtrlB (side : Bool) (q : Fin Q)
  | NewCellB (side : Bool) (b : Bool)
  | ActB (side : Bool) (b : Bool)
  | PassB (side : Bool) (b : Bool)
  | SepRB (side : Bool)
  | SepLB (side : Bool)
  | aB (side : Bool)
  | aPB (side : Bool)
  | CtrlB2 (side : Bool) (q : Fin Q)
  | NewCellB2 (side : Bool) (b : Bool)
  | ActB2 (side : Bool) (b : Bool)
  | PassB2 (side : Bool) (b : Bool)
  | SepRB2 (side : Bool)
  | SepLB2 (side : Bool)
  | aBO (side : Bool)
  | aBE (side : Bool)
  | aPB2 (side : Bool)
  | CtrlC (side : Bool) (q : Fin Q)
  | NewCellC (side : Bool) (b : Bool)
  | ActC (side : Bool) (b : Bool)
  | PassC (side : Bool) (b : Bool)
  | SepRC (side : Bool)
  | SepLC (side : Bool)
  | aC (side : Bool)
  | aPC (side : Bool)
  | CtrlD (side : Bool) (q : Fin Q)
  | NewCellD (side : Bool) (b : Bool)
  | ActO (side : Bool) (b : Bool)
  | ActE (side : Bool) (b : Bool)
  | PassD (side : Bool) (b : Bool)
  | SepRD (side : Bool)
  | SepLD (side : Bool)
  | aD (side : Bool)
  | aPD (side : Bool)
  -- Termination test & doubling / commit
  | CtrlTest (side : Bool) (q : Fin Q)
  | NewCellTest (side : Bool) (b : Bool)
  | ActTest (side : Bool) (b : Bool)
  | PassTest (side : Bool) (b : Bool)
  | SepRTest (side : Bool)
  | SepLTest (side : Bool)
  | aTest (side : Bool)
  | aPTest (side : Bool)
  | CtrlDec (side : Bool) (q : Fin Q)
  | NewCellDec (side : Bool) (b : Bool)
  | ActDec (side : Bool) (b : Bool)
  | PassDec (side : Bool) (b : Bool)
  | SepRDec (side : Bool)
  | SepLDec (side : Bool)
  | aDec (side : Bool)
  | aPDec (side : Bool)
  -- State transfer (`SendA` / `SendB` -> `RecvHeadA` / `RecvHeadB` -> `Head`)
  | SendZero
  | SendLast
  | SendA (k : Fin Q)
  | SendB (k : Fin Q)
  | CellFin (b : Bool)
  | SepRFin
  | aFin
  | SepLFin
  | RecvHeadA (j : Fin Q) (b : Bool)
  | CellFinB (b : Bool)
  | SepRFinB
  | aFinB
  | SepLFinB
  | RecvHeadB (j : Fin Q) (b : Bool)
  deriving DecidableEq

/-- Plain (`p = false`) deterministic paired-token rules for all non-`Head`, non-`HaltHead`
simulator symbols. -/
@[simp, expose] def tmR0 {Q : ℕ} (hpos : 0 < Q) : TMSym Q → List (PairedToken (TMSym Q))
  -- Startup
  | .InitHead b => [some (.InitHead1 b)]
  | .InitCell b => [some (.InitCell1 b)]
  | .InitA => [some .InitA1, none]
  | .InitP => [some .InitP1]
  | .InitHead1 b => [some (.InitHead2 b)]
  | .InitCell1 b => [some (.InitCell2 b)]
  | .InitA1 => [some .InitA2O]
  | .InitP1 => [some .InitP2]
  | .InitHead2 b => [some (.InitHead b)]
  | .InitCell2 b => [some (.InitCell b)]
  | .InitA2O => [some .InitA]
  | .InitA2E => [some .InitP]
  | .InitP2 => [some .InitP]
  | .InitCellFin b => [some (.Cell b)]
  | .InitAFin => [some (.Cell false), some .SepR, some .a, some .a]
  | .InitPFin => [some .a, some .a]
  -- Idle
  | .Cell b => [some (.Cell b)]
  | .SepR => [some .SepR]
  | .a => [some .a]
  | .SepL => [some .SepL]
  | .Loop => [some .Loop]
  -- Dispatch
  | .GoR1 q => [some (.GoR2 q), none]
  | .GoL1 q => [some (.GoL2 q)]
  | .NewCell1 s b => [some (.NewCell2 s b)]
  | .NewCell2 s b => [some (.NewCell s b)]
  | .CellW b => [some (.Act false b)]
  | .SepRW => [some (.Act false false), some (.SepRAct false)]
  | .aW => [some (.aAct false)]
  | .SepLW => [some (.SepLAct false)]
  -- Halving A (p = false)
  | .CtrlA s q => [some (.CtrlB s q)]
  | .NewCell s b => [some (.NewCellB s b)]
  | .Act s b => [some (.ActB s b)]
  | .Pass s b => [some (.PassB s b)]
  | .SepRAct s => [some (.SepRB s)]
  | .SepLAct s => [some (.SepLB s)]
  | .aAct s => [some (.aB s), none]
  | .aPass s => [some (.aPB s)]
  -- Halving B (p = false)
  | .CtrlB s q => [some (.CtrlB2 s q)]
  | .NewCellB s b => [some (.NewCellB2 s b)]
  | .ActB s b => [some (.ActB2 s b)]
  | .PassB s b => [some (.PassB2 s b)]
  | .SepRB s => [some (.SepRB2 s)]
  | .SepLB s => [some (.SepLB2 s)]
  | .aB s => [some (.aBO s)]
  | .aPB s => [some (.aPB2 s)]
  -- Halving B2 (p = false => M >= 2 even)
  | .CtrlB2 s q => [some (.CtrlC s q)]
  | .NewCellB2 s b => [some (.NewCellC s b)]
  | .ActB2 s b => [some (.ActC s b), none]
  | .PassB2 s b => [some (.PassC s b)]
  | .SepRB2 s => [some (.SepRC s)]
  | .SepLB2 s => [some (.SepLC s)]
  | .aBO s => [some (.aC s)]
  | .aBE s => [some (.aPC s)]
  | .aPB2 s => [some (.aPC s)]
  -- Halving C (p = false)
  | .CtrlC s q => [some (.CtrlD s q)]
  | .NewCellC s b => [some (.NewCellD s b)]
  | .ActC s b => [some (.ActO s b)]
  | .PassC s b => [some (.PassD s b)]
  | .SepRC s => [some (.SepRD s)]
  | .SepLC s => [some (.SepLD s)]
  | .aC s => [some (.aD s)]
  | .aPC s => [some (.aPD s)]
  -- Halving D (p = false => A even)
  | .CtrlD s q => [some (.CtrlA s q)]
  | .NewCellD s b => [some (.NewCell s b)]
  | .ActO s b => if s then [some (.Pass true b)] else [some (.Act false b)]
  | .ActE s b => if s then [some (.Act true b)] else [some (.Pass false b)]
  | .PassD s b => [some (.Pass s b)]
  | .SepRD s => [some (.SepRAct s)]
  | .SepLD s => [some (.SepLAct s)]
  | .aD s => [some (.aAct s)]
  | .aPD s => [some (.aPass s)]
  -- Test T1 (p = false)
  | .CtrlTest s q => [some (.CtrlDec s q)]
  | .NewCellTest s b => [some (.NewCellDec s b)]
  | .ActTest s b => [some (.ActDec s b)]
  | .PassTest s b => [some (.PassDec s b)]
  | .SepRTest s => [some (.SepRDec s)]
  | .SepLTest s => [some (.SepLDec s)]
  | .aTest s => [some (.aDec s)]
  | .aPTest s => [some (.aPDec s)]
  -- Decide T2 (p = false => A = 2, double N and restart)
  | .CtrlDec s q => [some (.CtrlA s q)]
  | .NewCellDec s b => [some (.NewCell s b)]
  | .ActDec s b => [some (.Act s b)]
  | .PassDec s b => [some (.Act s b)]
  | .SepRDec s => [some (.SepRAct s)]
  | .SepLDec s => [some (.SepLAct s)]
  | .aDec s => [some (.aAct s), some (.aAct s)]
  | .aPDec s => [some (.aAct s), some (.aAct s)]
  -- Finalize (p = false => commit to Idle)
  | .CellFin b => [some (.Cell b)]
  | .SepRFin => [some .SepR]
  | .aFin => [some .a]
  | .SepLFin => [some .SepL]
  | .RecvHeadA j b => [some (.Head j b)]
  | .CellFinB b => [some (.Cell b)]
  | .SepRFinB => [some .SepR]
  | .aFinB => [some .a]
  | .SepLFinB => [some .SepL]
  | .RecvHeadB j b => [some (.Head ⟨(j.val + 1) % Q, Nat.mod_lt _ hpos⟩ b)]
  -- Unused at p = false (default to Loop so every non-HaltHead symbol has a rule)
  | _ => [some .Loop]

/-- Flipped (`p = true`) deterministic paired-token rules for simulator symbols. -/
@[simp, expose] def tmR1 {Q : ℕ} (hpos : 0 < Q) : TMSym Q → List (PairedToken (TMSym Q))
  -- Startup
  | .InitA1 => [some .InitA2E]
  | .InitP1 => [some .InitP2]
  | .InitHead2 b =>
      [some .InitFin, none, some .SepLFin, some (.CellFin false),
        some (.RecvHeadA ⟨0, hpos⟩ b)]
  | .InitCell2 b => [some (.InitCellFin b)]
  | .InitA2O => [some .InitAFin]
  | .InitP2 => [some .InitPFin]
  | .InitFin => []
  -- Idle -> W
  | .Cell b => [some (.CellW b)]
  | .SepR => [some .SepRW]
  | .a => [some .aW]
  | .SepL => [some .SepLW]
  -- Dispatch
  | .GoR2 q => [some (.CtrlA false q)]
  | .GoL2 q => [some (.CtrlA true q), none]
  | .NewCell2 s b => [some (.NewCell s b)]
  | .CellW b => [some (.Act true b)]
  | .SepRW => [some (.SepRAct true)]
  | .aW => [some (.aAct true)]
  | .SepLW => [some (.SepLAct true), some (.Act true false)]
  -- CtrlA parity reset from p = true
  | .CtrlA s q => [some (.CtrlB s q)]
  -- Halving B (p = true during aB alternation / after M=1)
  | .aB s => [some (.aBE s)]
  | .aPB s => [some (.aPB2 s)]
  | .SepLB s => [some (.SepLB2 s)]
  | .ActB s b => [some (.ActB2 s b)]
  | .PassB s b => [some (.PassB2 s b)]
  -- Halving B2 (p = true => M = 1, enter Test mode)
  | .CtrlB2 s q => [some (.CtrlTest s q), none]
  | .NewCellB2 s b => [some (.NewCellTest s b)]
  | .ActB2 s b => [some (.ActTest s b), none]
  | .PassB2 s b => [some (.PassTest s b)]
  | .SepRB2 s => [some (.SepRTest s)]
  | .SepLB2 s => [some (.SepLTest s)]
  | .aBO s => [some (.aTest s)]
  | .aPB2 s => [some (.aPTest s)]
  -- Halving C (p = true during ActC alternation)
  | .ActC s b => [some (.ActE s b)]
  | .PassC s b => [some (.PassD s b)]
  | .SepRC s => [some (.SepRD s)]
  | .SepLC s => [some (.SepLD s)]
  | .aC s => [some (.aD s)]
  | .aPC s => [some (.aPD s)]
  -- Halving D (p = true => A odd, keep ActO for both R and L, reset p via none)
  | .CtrlD s q => [some (.CtrlA s q), none]
  | .NewCellD s b => [some (.NewCell s b)]
  | .ActO s b => [some (.Act s b)]
  | .ActE s b => [some (.Pass s b)]
  | .PassD s b => [some (.Pass s b)]
  | .SepRD s => [some (.SepRAct s)]
  | .SepLD s => [some (.SepLAct s)]
  | .aD s => [some (.aAct s)]
  | .aPD s => [some (.aPass s)]
  -- Test T1 (p = true)
  | .CtrlTest s q => [some (.CtrlDec s q)]
  | .ActTest s b => [some (.ActDec s b)]
  | .PassTest s b => [some (.PassDec s b)]
  | .SepRTest s => [some (.SepRDec s)]
  | .SepLTest s => [some (.SepLDec s)]
  | .aTest s => [some (.aDec s)]
  | .aPTest s => [some (.aPDec s)]
  -- Decide T2 (p = true => A = 1, commit and enter Send loop!)
  | .CtrlDec _ q =>
      if q.val = 0 then [some .SendZero, none] else [some (.SendA q)]
  | .NewCellDec _ b => [some (.CellFin b)]
  | .ActDec _ b => [some (.RecvHeadA ⟨0, hpos⟩ b)]
  | .PassDec _ b => [some (.CellFin b)]
  | .SepRDec _ => [some .SepRFin]
  | .SepLDec _ => [some .SepLFin]
  | .aDec _ => [some .aFin]
  | .aPDec _ => [some .aFin]
  -- Send loop (p = true)
  | .SendZero => []
  | .SendLast => []
  | .SendA k =>
      if k.val = 1 then [some .SendLast, none]
      else [some (.SendB ⟨k.val - 1, by omega⟩)]
  | .SendB k => [some (.SendA k)]
  | .CellFin b => [some (.CellFinB b)]
  | .SepRFin => [some .SepRFinB]
  | .aFin => [some .aFinB]
  | .SepLFin => [some .SepLFinB]
  | .RecvHeadA j b => [some (.RecvHeadB j b)]
  | .CellFinB b => [some (.CellFin b)]
  | .SepRFinB => [some .SepRFin]
  | .aFinB => [some .aFin]
  | .SepLFinB => [some .SepLFin]
  | .RecvHeadB j b => [some (.RecvHeadA ⟨(j.val + 1) % Q, Nat.mod_lt _ hpos⟩ b)]
  | _ => [some .Loop]

/-- Paired-token encoding of a single TM transition `(w, d, q')`. -/
@[expose] def headActionTokens {Q : ℕ} (act : Bool × TMDir × Option (Fin Q)) :
    List (PairedToken (TMSym Q)) :=
  match act with
  | (_, _, none) => [some .HaltHead]
  | (w, .stay, some q') => [some (.Head q' w)]
  | (w, .right, some q') => [some (.GoR1 q'), some (.NewCell1 false w), none]
  | (w, .left, some q') => [some (.GoL1 q'), some (.NewCell1 true w), none]

/-- The 2-tag system `tmTagSystem M` simulating a binary nondeterministic TM `M`.
Its unique halting symbol is `some (.HaltHead, false)` (and `some (.HaltHead, true)`).
If `M.tr q c = []`, `Head q c` transitions to `Loop`, which never halts. -/
@[expose] def tmTagSystem (M : BinaryNTM) : TagSystem2 (PairedSym (TMSym M.numStates)) where
  rules
    | none => [[]]
    | some (.HaltHead, _) => []
    | some (.Head q c, false) =>
        match M.tr q c with
        | [] => [encodeTokens [some .Loop]]
        | acts => acts.map (fun act => encodeTokens (headActionTokens act))
    | some (s, false) => [encodeTokens (tmR0 M.hpos s)]
    | some (s, true) => [encodeTokens (tmR1 M.hpos s)]

theorem tmTagSystem_isDeterministic_of_dtm (M : BinaryDTM) :
    (tmTagSystem M.toNTM).IsDeterministic := by
  rw [TagSystem2.isDeterministic_iff]
  intro x
  cases x with
  | none => simp [tmTagSystem]
  | some sp =>
    rcases sp with ⟨s, p⟩
    cases s with
    | HaltHead => simp [tmTagSystem]
    | Head q c =>
      cases p with
      | true => simp only [tmTagSystem, List.length_singleton, le_refl]
      | false =>
        simp only [tmTagSystem, BinaryDTM.toNTM]
        cases M.tr q c <;> simp
    | _ => cases p <;> simp only [tmTagSystem, List.length_singleton, le_refl]

/-! ## 4. Paired-Token Layouts and Simulation Invariant -/

/-- Startup token list corresponding to `decoderTargetWord w` (with `2^K` copies of `InitA`). -/
@[expose] def tmInitTokens (Q : ℕ) (w : List Bool) (K : ℕ) : List (PairedToken (TMSym Q)) :=
  [some (.InitHead (w.headD false))] ++
    w.tail.map (fun b => some (.InitCell b)) ++
    List.replicate (2 ^ K) (some .InitA)

/-- Startup word in `tmTagSystem M` for input `w` with `2^K` padding symbols. -/
@[expose] def tmInitWord (Q : ℕ) (w : List Bool) (K : ℕ) : List (PairedSym (TMSym Q)) :=
  encodeTokens (tmInitTokens Q w K)

/-- Idle paired-token list representing head `(q, c)`, right cells `R`, `N` counter symbols `a`,
and left cells `L` (farthest-left first, closest-to-head last). -/
@[expose] def idleTokens {Q : ℕ} (q : Fin Q) (c : Bool) (R L : List Bool) (N : ℕ) :
    List (PairedToken (TMSym Q)) :=
  [some (.Head q c)] ++ R.map (fun b => some (.Cell b)) ++ [some .SepR] ++
    List.replicate N (some .a) ++ [some .SepL] ++ L.map (fun b => some (.Cell b))

/-- Simulation invariant between a TM configuration `cfg` and cyclic tape `(R, L, N)`. -/
structure SimState (Q : ℕ) (cfg : TMCfg Q) (R L : List Bool) (N : ℕ) : Prop where
  right_tape : ∀ i : ℕ, cfg.tape (cfg.pos + (i + 1 : ℕ)) = R.getD i false
  left_tape : ∀ i : ℕ, cfg.tape (cfg.pos - (i + 1 : ℕ)) = L.reverse.getD i false
  hR : 1 ≤ R.length
  hL : 1 ≤ L.length
  hpow : ∃ k, 1 ≤ k ∧ N = 2 ^ k
  hbound : R.length + L.length ≤ N

theorem getD_append_false (l : List Bool) (i : ℕ) :
    (l ++ [false]).getD i false = l.getD i false := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa using ih i

theorem tmTagSystem_rules_nonHead {M : BinaryNTM} {s : TMSym M.numStates}
    (h1 : s ≠ .HaltHead) (h2 : ∀ q c, s ≠ .Head q c) :
    (tmTagSystem M).rules (some (s, false)) = [encodeTokens (tmR0 M.hpos s)] ∧
    (tmTagSystem M).rules (some (s, true)) = [encodeTokens (tmR1 M.hpos s)] := by
  cases s with
  | HaltHead => exact absurd rfl h1
  | Head q c => exact absurd rfl (h2 q c)
  | _ => exact ⟨rfl, rfl⟩

theorem tmTagSystem_rules_lam (M : BinaryNTM) :
    (tmTagSystem M).rules none = [[]] := by simp [tmTagSystem]

/-! ## 5. Generic Flag-Halving Lemmas -/

/-- Alternating parity filter: keeps odd-indexed `true` entries (starting from `p0 = false`)
when `keepOdd = true`, or even-indexed `true` entries when `keepOdd = false`. -/
@[expose] def halveFlagsAux (keepOdd : Bool) : Bool → List Bool → List Bool
  | _, [] => []
  | p, false :: xs => false :: halveFlagsAux keepOdd p xs
  | p, true :: xs => (if p then !keepOdd else keepOdd) :: halveFlagsAux keepOdd (!p) xs

/-- Number of `true` entries in a Boolean list. -/
@[expose] def countTrue (xs : List Bool) : ℕ := (xs.filter id).length

theorem countTrue_nil : countTrue [] = 0 := by simp [countTrue]

theorem countTrue_cons (b : Bool) (xs : List Bool) :
    countTrue (b :: xs) = (if b then 1 else 0) + countTrue xs := by
  cases b <;> simp [countTrue]; omega

theorem countTrue_append (xs ys : List Bool) :
    countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
  simp [countTrue, List.filter_append]

theorem length_halveFlagsAux (keepOdd p : Bool) (xs : List Bool) :
    (halveFlagsAux keepOdd p xs).length = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [halveFlagsAux, ih]

theorem countTrue_halveFlagsAux (keepOdd p : Bool) (xs : List Bool) :
    countTrue (halveFlagsAux keepOdd p xs) =
      if (p != keepOdd) then (countTrue xs + 1) / 2 else countTrue xs / 2 := by
  induction xs generalizing p with
  | nil => cases p <;> cases keepOdd <;> simp [halveFlagsAux, countTrue]
  | cons b xs ih =>
    cases b with
    | false =>
      simpa [halveFlagsAux, countTrue_cons] using ih p
    | true =>
      rw [halveFlagsAux, countTrue_cons, ih (!p), countTrue_cons]
      cases p <;> cases keepOdd <;> simp <;> omega

theorem head_halveFlagsAux_true (xs : List Bool) :
    halveFlagsAux true false (true :: xs) = true :: halveFlagsAux true true xs := by
  simp [halveFlagsAux]

theorem halveFlagsAux_append (keepOdd p : Bool) (xs ys : List Bool) :
    halveFlagsAux keepOdd p (xs ++ ys) =
      halveFlagsAux keepOdd p xs ++
        halveFlagsAux keepOdd (xor p (decide (countTrue xs % 2 = 1))) ys := by
  induction xs generalizing p with
  | nil => simp [halveFlagsAux, countTrue]
  | cons b xs ih =>
    cases b with
    | false => simpa [halveFlagsAux, countTrue_cons] using ih p
    | true =>
      rw [List.cons_append, halveFlagsAux, ih (!p), countTrue_cons]
      simp only [↓reduceIte, halveFlagsAux, List.cons_append]
      congr 2
      have h1 : (1 + countTrue xs) % 2 = 1 ↔ ¬ (countTrue xs % 2 = 1) := by omega
      cases p <;> by_cases h : countTrue xs % 2 = 1 <;> simp [h, h1]

theorem halveFlagsAux_last_true (xs : List Bool) :
    let keepOdd := decide ((countTrue xs + 1) % 2 = 1)
    halveFlagsAux keepOdd false (xs ++ [true]) =
      halveFlagsAux keepOdd false xs ++ [true] := by
  dsimp only
  rw [halveFlagsAux_append]
  by_cases h : countTrue xs % 2 = 1
  · have h2 : (countTrue xs + 1) % 2 ≠ 1 := by omega
    simp [h, h2, halveFlagsAux]
  · have h2 : (countTrue xs + 1) % 2 = 1 := by omega
    simp [h, h2, halveFlagsAux]

/-- Helper for `pairedRound` over a list mapped to single tokens that flip/don't-flip parity. -/
theorem pairedRound_map_const {A : Type*} (r0 r1 : A → List (PairedToken A))
    {α : Type*} (f : α → A) (g : α → List (PairedToken A))
    (p : Bool) (xs : List α)
    (h : ∀ x ∈ xs, (if p then r1 (f x) else r0 (f x)) = g x) :
    pairedRound r0 r1 p (xs.map fun x => some (f x)) =
      (xs.flatMap g, p, xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases p with
    | false =>
      simp only [List.map_cons, pairedRound_cons_some_false, hxs, List.flatMap_cons,
        List.length_cons]
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      rw [hx]
    | true =>
      simp only [List.map_cons, pairedRound_cons_some_true, hxs, List.flatMap_cons,
        List.length_cons]
      simp only [↓reduceIte] at hx
      rw [hx]

/-! ## 6. Startup Phase Proof (`InitHead`, `InitCell`, `InitA^{2^K}` -> `idleTokens`) -/

private def initStateToks (Q : ℕ) (b0 : Bool) (rest : List Bool) (as : List Bool) :
    List (PairedToken (TMSym Q)) :=
  [some (.InitHead b0)] ++ rest.map (fun b => some (.InitCell b)) ++
    as.map (fun act => some (if act then .InitA else .InitP))

/-- One startup halving cycle (`3` rounds): when `countTrue as = 2 * m` (`m ≥ 1`), halves `as`
via `halveFlagsAux true false as` in at most `3 * (rest.length + 2 * as.length + 1)` steps. -/
private theorem startup_halve_cycle (M : BinaryNTM) (b0 : Bool) (rest as : List Bool)
    (heven : countTrue as % 2 = 0) :
    ∃ s ≤ 3 * (rest.length + 2 * as.length + 1),
      DetPath (tmTagSystem M) s
        (encodeTokens (initStateToks M.numStates b0 rest as))
        (encodeTokens (initStateToks M.numStates b0 rest (halveFlagsAux true false as))) := by
  let T := tmTagSystem M
  let r0 := tmR0 M.hpos
  let r1 := tmR1 M.hpos
  have hlam := tmTagSystem_rules_lam M
  let t0 := initStateToks M.numStates b0 rest as
  let t1 : List (PairedToken (TMSym M.numStates)) :=
    [some (.InitHead1 b0)] ++ rest.map (fun b => some (.InitCell1 b)) ++
      as.flatMap (fun act => if act then [some .InitA1, none] else [some .InitP1])
  let t2 : List (PairedToken (TMSym M.numStates)) :=
    [some (.InitHead2 b0)] ++ rest.map (fun b => some (.InitCell2 b)) ++
      (as.zip (halveFlagsAux true false as)).map (fun q =>
        some (if q.1 then (if q.2 then .InitA2O else .InitA2E) else .InitP2))
  let t3 := initStateToks M.numStates b0 rest (halveFlagsAux true false as)
  have hflat_map : ∀ (f : Bool → PairedToken (TMSym M.numStates)) (xs : List Bool),
      xs.flatMap (fun b => [f b]) = xs.map f := by
    intro f xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  -- Round 1: t0 (p = false) -> t1 (p = false)
  have hR1 : pairedRound r0 r1 false t0 = (t1, false, 1 + rest.length + as.length) := by
    simp only [t0, t1, initStateToks, pairedRound_append, pairedRound_cons_some_false,
      pairedRound_nil, r0, tmR0]
    have hrest := pairedRound_map_const r0 r1 TMSym.InitCell (fun b => [some (.InitCell1 b)])
      false rest (fun _ _ => rfl)
    have has := pairedRound_map_const r0 r1 (fun act => if act then TMSym.InitA else .InitP)
      (fun act => if act then [some .InitA1, none] else [some .InitP1]) false as
      (fun x _ => by cases x <;> rfl)
    rw [hrest, has]
    simp only [List.append_nil]
    refine Prod.ext ?_ (Prod.ext rfl (by dsimp only))
    rw [hflat_map]
  -- Round 2: t1 (p = false) -> t2 (p = countTrue as % 2 = false)
  have hR2_as : ∀ (p : Bool) (xs : List Bool),
      pairedRound r0 r1 p
        (xs.flatMap fun act => if act then [some .InitA1, none] else [some .InitP1]) =
      ((xs.zip (halveFlagsAux true p xs)).map (fun q =>
        some (if q.1 then (if q.2 then .InitA2O else .InitA2E) else .InitP2)),
       xor p (decide (countTrue xs % 2 = 1)),
       xs.length + (countTrue xs + (if p then 0 else 1)) / 2) := by
    intro p xs
    induction xs generalizing p with
    | nil => cases p <;> simp [halveFlagsAux, countTrue]
    | cons x xs ih =>
      cases x with
      | false =>
        cases p <;> simp [halveFlagsAux, countTrue_cons, ih, r0, r1, tmR0, tmR1] <;> omega
      | true =>
        have hmod : (1 + countTrue xs) % 2 = 1 ↔ ¬ (countTrue xs % 2 = 1) := by omega
        cases p with
        | false =>
          simp only [List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            pairedRound_cons_some_false, pairedRound_cons_none_false, r0, tmR0, ih true,
            halveFlagsAux, List.zip_cons_cons, List.map_cons, countTrue_cons, Bool.false_xor,
            List.length_cons, Bool.false_eq_true]
          refine Prod.ext rfl (Prod.ext ?_ (by dsimp only; omega))
          by_cases h : countTrue xs % 2 = 1 <;> simp [h, hmod]
        | true =>
          simp only [List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            pairedRound_cons_some_true, pairedRound_cons_none_true, r1, tmR1, ih false,
            halveFlagsAux, List.zip_cons_cons, List.map_cons, countTrue_cons, Bool.true_xor,
            List.length_cons, Bool.false_eq_true]
          refine Prod.ext rfl (Prod.ext ?_ (by dsimp only; omega))
          by_cases h : countTrue xs % 2 = 1 <;> simp [h, hmod]
  have hR2 : pairedRound r0 r1 false t1 =
      (t2, false, 1 + rest.length + as.length + (countTrue as + 1) / 2) := by
    simp only [t1, t2, pairedRound_append, pairedRound_cons_some_false, pairedRound_nil, r0, tmR0]
    have hrest := pairedRound_map_const r0 r1 TMSym.InitCell1 (fun b => [some (.InitCell2 b)])
      false rest (fun _ _ => rfl)
    rw [hrest, hR2_as false as]
    have hne1 : ¬ (countTrue as % 2 = 1) := by omega
    simp only [hne1, decide_false, Bool.false_xor, List.append_nil, Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext ?_ (Prod.ext rfl (by dsimp only; omega))
    rw [hflat_map]
  -- Round 3: t2 (p = false) -> t3 (p = false)
  have hR3 : pairedRound r0 r1 false t2 = (t3, false, 1 + rest.length + as.length) := by
    simp only [t2, t3, initStateToks, pairedRound_append, pairedRound_cons_some_false,
      pairedRound_nil, r0, tmR0]
    have hrest := pairedRound_map_const r0 r1 TMSym.InitCell2 (fun b => [some (.InitCell b)])
      false rest (fun _ _ => rfl)
    have hzip : pairedRound r0 r1 false
        ((as.zip (halveFlagsAux true false as)).map (fun q =>
          some (if q.1 then (if q.2 then .InitA2O else .InitA2E) else .InitP2))) =
        ((halveFlagsAux true false as).map (fun act => some (if act then .InitA else .InitP)),
         false, as.length) := by
      have hlen : (halveFlagsAux true false as).length = as.length :=
        length_halveFlagsAux true false as
      have himp : ∀ q ∈ as.zip (halveFlagsAux true false as), q.1 = false → q.2 = false := by
        have hgen : ∀ (p : Bool) (xs : List Bool),
            ∀ q ∈ xs.zip (halveFlagsAux true p xs), q.1 = false → q.2 = false := by
          intro p xs
          induction xs generalizing p with
          | nil => simp
          | cons x xs ih =>
            intro q hq h1
            cases x with
            | false =>
              simp only [halveFlagsAux, List.zip_cons_cons, List.mem_cons] at hq
              rcases hq with rfl | hq
              · rfl
              · exact ih p q hq h1
            | true =>
              simp only [halveFlagsAux, List.zip_cons_cons, List.mem_cons] at hq
              rcases hq with rfl | hq
              · simp at h1
              · exact ih (!p) q hq h1
        exact hgen false as
      have hm := pairedRound_map_const r0 r1
        (fun q : Bool × Bool => if q.1 then (if q.2 then TMSym.InitA2O else .InitA2E) else .InitP2)
        (fun q : Bool × Bool => [some (if q.2 then TMSym.InitA else .InitP)]) false
        (as.zip (halveFlagsAux true false as))
        (fun q hq => by
          cases hq1 : q.1 with
          | true => cases hq2 : q.2 <;> simp [r0, tmR0]
          | false =>
            have hq2 := himp q hq hq1
            simp [hq2, r0, tmR0])
      rw [hm, List.length_zip, hlen, min_self]
      congr 1
      have hfl : (as.zip (halveFlagsAux true false as)).flatMap
          (fun q => ([some (if q.2 then .InitA else .InitP)] :
            List (PairedToken (TMSym M.numStates)))) =
          (halveFlagsAux true false as).map (fun act => some (if act then .InitA else .InitP)) := by
        have : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
            (l₁.zip l₂).flatMap (fun q => ([some (if q.2 then .InitA else .InitP)] :
              List (PairedToken (TMSym M.numStates)))) =
            l₂.map (fun act => some (if act then .InitA else .InitP)) := by
          intro l₁; induction l₁ with
          | nil => intro l₂ h; cases l₂ <;> simp_all
          | cons _ _ ih => intro l₂ h; cases l₂ with
            | nil => simp at h
            | cons _ _ => simp [ih _ (by simpa using h)]
        exact this _ _ hlen.symm
      rw [hfl]
    rw [hrest, hzip]
    simp only [List.append_nil]
    refine Prod.ext ?_ (Prod.ext rfl (by dsimp only))
    rw [hflat_map]
  -- Convert the 3 rounds into DetPaths
  have hmem0 : ∀ s, some s ∈ t0 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs; simp only [t0, initStateToks, List.mem_append, List.mem_singleton,
      List.mem_map] at hs
    rcases hs with (h | ⟨_, _, h⟩) | ⟨b, _, h⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; cases b <;> exact ⟨by simp, fun _ _ => by simp⟩
  have hmem1 : ∀ s, some s ∈ t1 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs; simp only [t1, List.mem_append, List.mem_singleton, List.mem_map,
      List.mem_flatMap] at hs
    rcases hs with (h | ⟨_, _, h⟩) | ⟨b, _, h⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          reduceCtorEq, Option.some.injEq] at h <;>
        (subst h; exact ⟨by simp, fun _ _ => by simp⟩)
  have hmem2 : ∀ s, some s ∈ t2 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs; simp only [t2, List.mem_append, List.mem_singleton, List.mem_map] at hs
    rcases hs with (h | ⟨_, _, h⟩) | ⟨q, _, h⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h
      cases q.1 <;> cases q.2 <;> exact ⟨by simp, fun _ _ => by simp⟩
  have hD1 : DetPath T (1 + rest.length + as.length) (encodeTokens t0) (encodeTokens t1) := by
    have hsafe : PairedSafe r0 r1 false t0 false := by
      simp only [t0, initStateToks, List.cons_append, List.nil_append,
        pairedSafe_cons_some_false, r0, tmR0, List.isEmpty_cons, Bool.not_false, Bool.or_true]
      exact pairedSafe_true r0 r1 false _
    have hp := pairedRound_detPath (T := T) hlam t0 false
      (fun s hs => (tmTagSystem_rules_nonHead (hmem0 s hs).1 (hmem0 s hs).2).1)
      (fun s hs => (tmTagSystem_rules_nonHead (hmem0 s hs).1 (hmem0 s hs).2).2) hsafe
    rw [hR1] at hp; simpa using hp
  have hD2 : DetPath T (1 + rest.length + as.length + (countTrue as + 1) / 2)
      (encodeTokens t1) (encodeTokens t2) := by
    have hsafe : PairedSafe r0 r1 false t1 false := by
      simp only [t1, List.cons_append, List.nil_append,
        pairedSafe_cons_some_false, r0, tmR0, List.isEmpty_cons, Bool.not_false, Bool.or_true]
      exact pairedSafe_true r0 r1 false _
    have hp := pairedRound_detPath (T := T) hlam t1 false
      (fun s hs => (tmTagSystem_rules_nonHead (hmem1 s hs).1 (hmem1 s hs).2).1)
      (fun s hs => (tmTagSystem_rules_nonHead (hmem1 s hs).1 (hmem1 s hs).2).2) hsafe
    rw [hR2] at hp; simpa using hp
  have hD3 : DetPath T (1 + rest.length + as.length) (encodeTokens t2) (encodeTokens t3) := by
    have hsafe : PairedSafe r0 r1 false t2 false := by
      simp only [t2, List.cons_append, List.nil_append,
        pairedSafe_cons_some_false, r0, tmR0, List.isEmpty_cons, Bool.not_false, Bool.or_true]
      exact pairedSafe_true r0 r1 false _
    have hp := pairedRound_detPath (T := T) hlam t2 false
      (fun s hs => (tmTagSystem_rules_nonHead (hmem2 s hs).1 (hmem2 s hs).2).1)
      (fun s hs => (tmTagSystem_rules_nonHead (hmem2 s hs).1 (hmem2 s hs).2).2) hsafe
    rw [hR3] at hp; simpa using hp
  have hct : countTrue as ≤ as.length := List.length_filter_le id as
  exact ⟨_, by omega, (hD1.trans hD2).trans hD3⟩

/-- Startup finalization: when `as = true :: List.replicate m false` (only the first `InitA`
remains active), 4 rounds + 2 idle-rotation steps produce the canonical idle configuration
`idleTokens ⟨0, M.hpos⟩ b0 (rest ++ [false]) [false] (2 * (m + 1))`. -/
private theorem startup_finish (M : BinaryNTM) (b0 : Bool) (rest : List Bool) (m : ℕ) :
    ∃ s ≤ 4 * (rest.length + m + 4) + 2,
      DetPath (tmTagSystem M) s
        (encodeTokens (initStateToks M.numStates b0 rest (true :: List.replicate m false)))
        (encodeTokens (idleTokens ⟨0, M.hpos⟩ b0 (rest ++ [false]) [false] (2 * (m + 1)))) := by
  let T := tmTagSystem M
  let r0 := tmR0 M.hpos
  let r1 := tmR1 M.hpos
  have hlam := tmTagSystem_rules_lam M
  let t0 := initStateToks M.numStates b0 rest (true :: List.replicate m false)
  let t1 : List (PairedToken (TMSym M.numStates)) :=
    [some (.InitHead1 b0)] ++ rest.map (fun b => some (.InitCell1 b)) ++
      ([some .InitA1, none] ++ List.replicate m (some .InitP1))
  let t2 : List (PairedToken (TMSym M.numStates)) :=
    [some (.InitHead2 b0)] ++ rest.map (fun b => some (.InitCell2 b)) ++
      ([some .InitA2O] ++ List.replicate m (some .InitP2))
  let t3 : List (PairedToken (TMSym M.numStates)) :=
    [some .InitFin, none, some .SepLFin, some (.CellFin false),
      some (.RecvHeadA ⟨0, M.hpos⟩ b0)] ++
    rest.map (fun b => some (.InitCellFin b)) ++
    ([some .InitAFin] ++ List.replicate m (some .InitPFin))
  let t4 : List (PairedToken (TMSym M.numStates)) :=
    [some .SepL, some (.Cell false), some (.Head ⟨0, M.hpos⟩ b0)] ++
    rest.map (fun b => some (.Cell b)) ++
    ([some (.Cell false), some .SepR] ++ List.replicate (2 * (m + 1)) (some .a))
  have hrep_const : ∀ (p : Bool) (sym : TMSym M.numStates)
      (out : List (PairedToken (TMSym M.numStates))) (k : ℕ),
      (if p then r1 sym else r0 sym) = out →
      pairedRound r0 r1 p (List.replicate k (some sym)) =
        ((List.replicate k out).flatten, p, k) := by
    intro p sym out k h
    induction k with
    | zero => simp
    | succ k ih =>
      cases p with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; simp [List.replicate_succ, ih, h]
      | true => simp only [↓reduceIte] at h; simp [List.replicate_succ, ih, h]
  have hflat1 : ∀ (k : ℕ) (x : PairedToken (TMSym M.numStates)),
      (List.replicate k [x]).flatten = List.replicate k x := by
    intro k x; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  have hflat2 : ∀ (k : ℕ) (x : PairedToken (TMSym M.numStates)),
      (List.replicate k [x, x]).flatten = List.replicate (2 * k) x := by
    intro k x; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ih,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
      rfl
  have hflat_map : ∀ (f : Bool → PairedToken (TMSym M.numStates)) (xs : List Bool),
      xs.flatMap (fun b => [f b]) = xs.map f := by
    intro f xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  -- Round 1: t0 (p = false) -> t1 (p = false)
  have hR1 : pairedRound r0 r1 false t0 = (t1, false, 1 + rest.length + (m + 1)) := by
    have hrest := pairedRound_map_const r0 r1 TMSym.InitCell (fun b => [some (.InitCell1 b)])
      false rest (fun _ _ => rfl)
    have hrep := hrep_const false .InitP [some .InitP1] m rfl
    simp only [t0, t1, initStateToks, List.map_cons, List.map_replicate, Bool.false_eq_true,
      ↓reduceIte, pairedRound_append, pairedRound_cons_some_false, hrest, hrep,
      hflat1, r0, tmR0, List.cons_append, List.nil_append]
    refine Prod.ext ?_ (Prod.ext rfl (by dsimp only; omega))
    rw [hflat_map]
  -- Round 2: t1 (p = false) -> t2 (p = true)
  have hR2 : pairedRound r0 r1 false t1 = (t2, true, 1 + rest.length + (m + 2)) := by
    have hrest := pairedRound_map_const r0 r1 TMSym.InitCell1 (fun b => [some (.InitCell2 b)])
      false rest (fun _ _ => rfl)
    have hrep := hrep_const true .InitP1 [some .InitP2] m rfl
    simp only [t1, t2, pairedRound_append, pairedRound_cons_some_false, pairedRound_cons_none_false,
      hrest, hrep, hflat1, r0, tmR0, List.cons_append, List.nil_append]
    refine Prod.ext ?_ (Prod.ext rfl (by dsimp only; omega))
    rw [hflat_map]
  -- Round 3: t2 (p = true) -> t3 (p = true)
  have hR3 : pairedRound r0 r1 true t2 = (t3, true, 1 + rest.length + (m + 1)) := by
    have hrest := pairedRound_map_const r0 r1 TMSym.InitCell2 (fun b => [some (.InitCellFin b)])
      true rest (fun _ _ => rfl)
    have hrep := hrep_const true .InitP2 [some .InitPFin] m rfl
    simp only [t2, t3, pairedRound_append, pairedRound_cons_some_true, hrest, hrep,
      hflat1, r1, tmR1, List.cons_append, List.nil_append]
    refine Prod.ext ?_ (Prod.ext rfl (by dsimp only; omega))
    rw [hflat_map]
  -- Round 4: t3 (p = true) -> t4 (p = false)
  have hR4 : pairedRound r0 r1 true t3 = (t4, false, 4 + rest.length + (m + 1)) := by
    have hrest := pairedRound_map_const r0 r1 TMSym.InitCellFin (fun b => [some (.Cell b)])
      false rest (fun _ _ => rfl)
    have hrep := hrep_const false .InitPFin [some .a, some .a] m rfl
    simp only [t3, t4, pairedRound_append, pairedRound_cons_some_true, pairedRound_cons_none_true,
      pairedRound_cons_some_false, hrest, hrep, hflat2, r0, r1, tmR0, tmR1,
      List.nil_append, List.cons_append]
    refine Prod.ext ?_ (Prod.ext rfl (by dsimp only; omega))
    rw [hflat_map]
    have ha2 : (some .a :: some .a :: List.replicate (2 * m) (some .a) :
        List (PairedToken (TMSym M.numStates))) = List.replicate (2 * (m + 1)) (some .a) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
    simp only [ha2]
  -- Build DetPaths for all 4 rounds + 2-step rotation
  have hmem0 : ∀ s, some s ∈ t0 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs; simp only [t0, initStateToks, List.mem_append, List.mem_singleton,
      List.mem_map] at hs
    rcases hs with (h | ⟨_, _, h⟩) | ⟨b, _, h⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; cases b <;> exact ⟨by simp, fun _ _ => by simp⟩
  have hmem1 : ∀ s, some s ∈ t1 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [t1, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hs
    rcases hs with (h | ⟨_, _, h⟩) | ((h | h) | ⟨_, h⟩)
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · simp at h
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
  have hmem2 : ∀ s, some s ∈ t2 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [t2, List.mem_append, List.mem_singleton, List.mem_map, List.mem_replicate] at hs
    rcases hs with (h | ⟨_, _, h⟩) | (h | ⟨_, h⟩)
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
  have hmem3 : ∀ s, some s ∈ t3 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [t3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_replicate] at hs
    rcases hs with (((h | h | h | h | h) | ⟨_, _, h⟩) | (h | ⟨_, h⟩))
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · simp at h
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
  have hD1 : DetPath T (1 + rest.length + (m + 1)) (encodeTokens t0) (encodeTokens t1) := by
    have hsafe : PairedSafe r0 r1 false t0 false := by
      simp only [t0, initStateToks, List.cons_append, List.nil_append,
        pairedSafe_cons_some_false, r0, tmR0, List.isEmpty_cons, Bool.not_false, Bool.or_true]
      exact pairedSafe_true r0 r1 false _
    have hp := pairedRound_detPath (T := T) hlam t0 false
      (fun s hs => (tmTagSystem_rules_nonHead (hmem0 s hs).1 (hmem0 s hs).2).1)
      (fun s hs => (tmTagSystem_rules_nonHead (hmem0 s hs).1 (hmem0 s hs).2).2) hsafe
    rw [hR1] at hp; simpa using hp
  have hD2 : DetPath T (1 + rest.length + (m + 2)) (encodeTokens t1)
      (tailIf true (encodeTokens t2)) := by
    have hsafe : PairedSafe r0 r1 false t1 false := by
      simp only [t1, List.cons_append, List.nil_append,
        pairedSafe_cons_some_false, r0, tmR0, List.isEmpty_cons, Bool.not_false, Bool.or_true]
      exact pairedSafe_true r0 r1 false _
    have hp := pairedRound_detPath (T := T) hlam t1 false
      (fun s hs => (tmTagSystem_rules_nonHead (hmem1 s hs).1 (hmem1 s hs).2).1)
      (fun s hs => (tmTagSystem_rules_nonHead (hmem1 s hs).1 (hmem1 s hs).2).2) hsafe
    rw [hR2] at hp; simpa using hp
  have hD3 : DetPath T (1 + rest.length + (m + 1)) (tailIf true (encodeTokens t2))
      (tailIf true (encodeTokens t3)) := by
    have hsafe : PairedSafe r0 r1 true t2 false := by
      simp only [t2, List.cons_append, List.nil_append]
      exact pairedSafe_cons_some_of_ne_nil r0 r1 (by simp) (by simp [r1, tmR1])
    have hp := pairedRound_detPath (T := T) hlam t2 true
      (fun s hs => (tmTagSystem_rules_nonHead (hmem2 s hs).1 (hmem2 s hs).2).1)
      (fun s hs => (tmTagSystem_rules_nonHead (hmem2 s hs).1 (hmem2 s hs).2).2) hsafe
    rw [hR3] at hp; exact hp
  have hD4 : DetPath T (4 + rest.length + (m + 1)) (tailIf true (encodeTokens t3))
      (encodeTokens t4) := by
    have hsafe : PairedSafe r0 r1 true t3 false := by
      simp only [t3, List.cons_append, List.nil_append, pairedSafe_cons_some_true,
        pairedSafe_cons_none_true, pairedSafe_cons_some_false, r0, r1, tmR0, tmR1,
        List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.not_false, Bool.or_false,
        Bool.or_true]
      exact ⟨Or.inl (by simp), pairedSafe_true r0 r1 false _⟩
    have hp := pairedRound_detPath (T := T) hlam t3 true
      (fun s hs => (tmTagSystem_rules_nonHead (hmem3 s hs).1 (hmem3 s hs).2).1)
      (fun s hs => (tmTagSystem_rules_nonHead (hmem3 s hs).1 (hmem3 s hs).2).2) hsafe
    rw [hR4] at hp; simpa using hp
  -- Rotate `[some .SepL, some (.Cell false)]` to the back in 2 steps
  let idle := idleTokens ⟨0, M.hpos⟩ b0 (rest ++ [false]) [false] (2 * (m + 1))
  have ht4_eq : t4 = [some .SepL, some (.Cell false)] ++
      ([some (.Head ⟨0, M.hpos⟩ b0)] ++ rest.map (fun b => some (.Cell b)) ++
        [some (.Cell false), some .SepR] ++ List.replicate (2 * (m + 1)) (some .a)) := by
    simp [t4, List.append_assoc]
  have hidle_eq : idle =
      ([some (.Head ⟨0, M.hpos⟩ b0)] ++ rest.map (fun b => some (.Cell b)) ++
        [some (.Cell false), some .SepR] ++ List.replicate (2 * (m + 1)) (some .a)) ++
      [some .SepL, some (.Cell false)] := by
    simp [idle, idleTokens, List.map_append, List.append_assoc]
  have hrot := detPath_rotate_idle (T := T) [some .SepL, some (.Cell false)]
    ([some (.Head ⟨0, M.hpos⟩ b0)] ++ rest.map (fun b => some (.Cell b)) ++
      [some (.Cell false), some .SepR] ++ List.replicate (2 * (m + 1)) (some .a))
    (by
      intro tok ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨.SepL, rfl, rfl⟩
      · exact ⟨.Cell false, rfl, rfl⟩)
  rw [← ht4_eq, ← hidle_eq] at hrot
  exact ⟨_, by simp only [List.length_cons, List.length_nil]; omega,
    (((hD1.trans hD2).trans hD3).trans hD4).trans hrot⟩

/-- Full startup simulation: from `tmInitWord M.numStates w K` (`1 ≤ |w| ≤ 2^K`, `1 ≤ K`),
`tmTagSystem M` deterministically reaches the initial `idleTokens` satisfying `SimState`. -/
theorem startup_detPath (M : BinaryNTM) {w : List Bool} {K : ℕ}
    (hn : 1 ≤ w.length) (hK : 1 ≤ K) (hKle : w.length ≤ 2 ^ K) :
    ∃ s ≤ 10 * (w.length + 2 ^ K + 4) * (K + 2),
      DetPath (tmTagSystem M) s
        (tmInitWord M.numStates w K)
        (encodeTokens (idleTokens ⟨0, M.hpos⟩ (w.headD false) (w.tail ++ [false]) [false]
          (2 ^ (K + 1)))) ∧
      SimState M.numStates (M.initCfg w) (w.tail ++ [false]) [false] (2 ^ (K + 1)) := by
  have hiter : ∀ k (as : List Bool),
      as.length = 2 ^ K → countTrue as = 2 ^ k → as.headD false = true →
      ∃ s ≤ 3 * (w.tail.length + 2 * 2 ^ K + 1) * k,
        DetPath (tmTagSystem M) s
          (encodeTokens (initStateToks M.numStates (w.headD false) w.tail as))
          (encodeTokens (initStateToks M.numStates (w.headD false) w.tail
            (true :: List.replicate (2 ^ K - 1) false))) := by
    intro k
    induction k with
    | zero =>
      intro as hlen hcnt hhd
      cases as with
      | nil => simp at hhd
      | cons b as' =>
        simp only [List.headD_cons] at hhd
        subst hhd
        have hcnt' : countTrue as' = 0 := by simp [countTrue_cons] at hcnt; omega
        have hall : as' = List.replicate (2 ^ K - 1) false := by
          have hlen' : as'.length = 2 ^ K - 1 := by simp at hlen; omega
          have hno : ∀ b ∈ as', b = false := by
            intro b hb
            cases b with
            | false => rfl
            | true =>
              have hmem : true ∈ as'.filter id := List.mem_filter.mpr ⟨hb, rfl⟩
              have hpos := List.length_pos_of_mem hmem
              unfold countTrue at hcnt'
              omega
          rw [← hlen']
          exact List.eq_replicate_iff.mpr ⟨rfl, hno⟩
        rw [hall]
        exact ⟨0, Nat.zero_le _, .zero _⟩
    | succ k ih =>
      intro as hlen hcnt hhd
      have heven : countTrue as % 2 = 0 := by rw [hcnt, pow_succ]; omega
      obtain ⟨s1, hs1, hD1⟩ := startup_halve_cycle M (w.headD false) w.tail as heven
      have hlen' : (halveFlagsAux true false as).length = 2 ^ K := by
        rw [length_halveFlagsAux, hlen]
      have hcnt' : countTrue (halveFlagsAux true false as) = 2 ^ k := by
        rw [countTrue_halveFlagsAux, hcnt]
        simp only [Bool.false_bne, ↓reduceIte, pow_succ]
        omega
      have hhd' : (halveFlagsAux true false as).headD false = true := by
        cases as with
        | nil => simp at hhd
        | cons b as' => simp only [List.headD_cons] at hhd; subst hhd; rfl
      obtain ⟨s2, hs2, hD2⟩ := ih _ hlen' hcnt' hhd'
      refine ⟨s1 + s2, ?_, hD1.trans hD2⟩
      rw [hlen] at hs1
      have hmul : 3 * (w.tail.length + 2 * 2 ^ K + 1) * (k + 1) =
          3 * (w.tail.length + 2 * 2 ^ K + 1) * k + 3 * (w.tail.length + 2 * 2 ^ K + 1) := by ring
      omega
  have hrep_cnt : countTrue (List.replicate (2 ^ K) true) = 2 ^ K := by
    simp [countTrue]
  have hrep_hd : (List.replicate (2 ^ K) true).headD false = true := by
    have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
    cases h : 2 ^ K with
    | zero => omega
    | succ m => rfl
  obtain ⟨s1, hs1, hD1⟩ :=
    hiter K (List.replicate (2 ^ K) true) (List.length_replicate) hrep_cnt hrep_hd
  obtain ⟨s2, hs2, hD2⟩ := startup_finish M (w.headD false) w.tail (2 ^ K - 1)
  have h2K : 2 * (2 ^ K - 1 + 1) = 2 ^ (K + 1) := by
    have := Nat.two_pow_pos K; rw [pow_succ]; omega
  rw [h2K] at hD2
  have hinit_eq : initStateToks M.numStates (w.headD false) w.tail (List.replicate (2 ^ K) true) =
      tmInitTokens M.numStates w K := by
    simp [initStateToks, tmInitTokens, List.map_replicate]
  rw [hinit_eq] at hD1
  refine ⟨s1 + s2, ?_, hD1.trans hD2, ?_⟩
  · have hwt : w.tail.length = w.length - 1 := List.length_tail
    have h1 : 3 * (w.tail.length + 2 * 2 ^ K + 1) * K ≤
        6 * (w.length + 2 ^ K + 4) * K := by
      have : w.tail.length + 2 * 2 ^ K + 1 ≤ 2 * (w.length + 2 ^ K + 4) := by omega
      have hmul := Nat.mul_le_mul_left 3 this
      have hmul2 := Nat.mul_le_mul_right K hmul
      have hring : 3 * (2 * (w.length + 2 ^ K + 4)) * K = 6 * (w.length + 2 ^ K + 4) * K := by ring
      omega
    have h2 : 4 * (w.tail.length + (2 ^ K - 1) + 4) + 2 ≤ 4 * (w.length + 2 ^ K + 4) := by
      have := Nat.two_pow_pos K; omega
    have h3 : 10 * (w.length + 2 ^ K + 4) * (K + 2) =
        10 * (w.length + 2 ^ K + 4) * K + 20 * (w.length + 2 ^ K + 4) := by ring
    have h4 : 6 * (w.length + 2 ^ K + 4) * K ≤ 10 * (w.length + 2 ^ K + 4) * K :=
      Nat.mul_le_mul_right K (Nat.mul_le_mul_right _ (by omega))
    omega
  · constructor
    · intro i
      simp only [BinaryNTM.initCfg]
      have hge : (0 : ℤ) ≤ 0 + (i + 1 : ℕ) := by omega
      simp only [hge, ↓reduceIte, getD_append_false]
      have hto : (0 + ((i + 1 : ℕ) : ℤ)).toNat = i + 1 := by omega
      rw [hto]
      cases w with
      | nil => simp at hn
      | cons b bs => rfl
    · intro i
      simp only [BinaryNTM.initCfg]
      have hlt : ¬ (0 : ℤ) ≤ 0 - (i + 1 : ℕ) := by omega
      simp only [hlt, ↓reduceIte, List.reverse_singleton]
      cases i <;> rfl
    · simp
    · simp
    · exact ⟨K + 1, by omega, rfl⟩
    · simp only [List.length_append, List.length_tail, List.length_singleton, pow_succ]
      omega

@[simp] theorem TMDir.toInt_left : TMDir.left.toInt = -1 := rfl
@[simp] theorem TMDir.toInt_stay : TMDir.stay.toInt = 0 := rfl
@[simp] theorem TMDir.toInt_right : TMDir.right.toInt = 1 := rfl

theorem BinaryNTM.initCfg_state (M : BinaryNTM) (w : List Bool) :
    (M.initCfg w).state = some ⟨0, M.hpos⟩ := rfl
theorem BinaryNTM.initCfg_tape (M : BinaryNTM) (w : List Bool) (i : ℤ) :
    (M.initCfg w).tape i = (if 0 ≤ i then w.getD i.toNat false else false) := rfl
theorem BinaryNTM.initCfg_pos (M : BinaryNTM) (w : List Bool) :
    (M.initCfg w).pos = 0 := rfl
theorem BinaryNTM.initCfg_val (M : BinaryNTM) (w : List Bool) :
    M.initCfg w = ⟨some ⟨0, M.hpos⟩, fun i => if 0 ≤ i then w.getD i.toNat false else false, 0⟩ :=
  rfl
theorem BinaryDTM.toNTM_tr (M : BinaryDTM) (q : Fin M.numStates) (c : Bool) :
    M.toNTM.tr q c = (M.tr q c).toList := rfl

theorem countTrue_val (xs : List Bool) : countTrue xs = (xs.filter id).length := rfl

@[simp] theorem halveFlagsAux_nil (keepOdd p : Bool) : halveFlagsAux keepOdd p [] = [] := rfl
@[simp] theorem halveFlagsAux_cons_false (keepOdd p : Bool) (xs : List Bool) :
    halveFlagsAux keepOdd p (false :: xs) = false :: halveFlagsAux keepOdd p xs := rfl
@[simp] theorem halveFlagsAux_cons_true (keepOdd p : Bool) (xs : List Bool) :
    halveFlagsAux keepOdd p (true :: xs) =
      (if p then !keepOdd else keepOdd) :: halveFlagsAux keepOdd (!p) xs := rfl

@[simp] theorem headActionTokens_halt {Q : ℕ} (w : Bool) (d : TMDir) :
    headActionTokens (Q := Q) (w, d, none) = [some .HaltHead] := rfl
@[simp] theorem headActionTokens_stay {Q : ℕ} (w : Bool) (q' : Fin Q) :
    headActionTokens (w, .stay, some q') = [some (.Head q' w)] := rfl
@[simp] theorem headActionTokens_right {Q : ℕ} (w : Bool) (q' : Fin Q) :
    headActionTokens (w, .right, some q') = [some (.GoR1 q'), some (.NewCell1 false w), none] := rfl
@[simp] theorem headActionTokens_left {Q : ℕ} (w : Bool) (q' : Fin Q) :
    headActionTokens (w, .left, some q') = [some (.GoL1 q'), some (.NewCell1 true w), none] := rfl

theorem idleTokens_val {Q : ℕ} (q : Fin Q) (c : Bool) (R L : List Bool) (N : ℕ) :
    idleTokens q c R L N = [some (.Head q c)] ++ R.map (fun b => some (.Cell b)) ++ [some .SepR] ++
      List.replicate N (some .a) ++ [some .SepL] ++ L.map (fun b => some (.Cell b)) := rfl
theorem tmInitTokens_val (Q : ℕ) (w : List Bool) (K : ℕ) :
    tmInitTokens Q w K = [some (.InitHead (w.headD false))] ++
      w.tail.map (fun b => some (.InitCell b)) ++ List.replicate (2 ^ K) (some .InitA) := rfl
theorem tmInitWord_val (Q : ℕ) (w : List Bool) (K : ℕ) :
    tmInitWord Q w K = encodeTokens (tmInitTokens Q w K) := rfl

theorem tmTagSystem_rules_halt (M : BinaryNTM) (p : Bool) :
    (tmTagSystem M).rules (some (.HaltHead, p)) = [] := by cases p <;> simp [tmTagSystem]
theorem tmTagSystem_rules_head_false (M : BinaryNTM) (q : Fin M.numStates) (c : Bool) :
    (tmTagSystem M).rules (some (.Head q c, false)) =
      match M.tr q c with
      | [] => [encodeTokens [some .Loop]]
      | acts => acts.map (fun act => encodeTokens (headActionTokens act)) := by
  simp [tmTagSystem]
theorem tmTagSystem_rules_head_true (M : BinaryNTM) (q : Fin M.numStates) (c : Bool) :
    (tmTagSystem M).rules (some (.Head q c, true)) = [encodeTokens (tmR1 M.hpos (.Head q c))] := by
  simp [tmTagSystem]
theorem tmTagSystem_rules_none (M : BinaryNTM) : (tmTagSystem M).rules none = [[]] := by
  simp [tmTagSystem]

end Papers.lipics_stacs_2019_20
