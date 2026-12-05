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

public import Papers.lipics_stacs_2019_20.TuringSimulation
import Mathlib.Tactic.Ring

/-!
# Halving, Doubling, Commit, and State-Transfer Gadgets for the 2-Tag TM Simulator

Completes the unified 2-tag Turing machine simulator proof from `TuringSimulation.lean`:
* Halving, doubling, commit, and `SendA`/`SendB` state-transfer `DetPath`s
* Single TM step forward simulation and backward soundness (`tm_sim_iff_halts`)
* **Theorem 2** (`theorem2_deterministic_simulation`): deterministic 2-tag simulation of any
  `BinaryDTM` in `O((n + t)^2 log(n + t))` (and `O(t^2 log t)` for `t ≥ n`) steps
* **Corollary 12** (`corollary12_nondeterministic_longevity_guard`): combined decoder + simulator
  2-tag system (`combinedTagSystem M`) for any `BinaryNTM` with longevity guard `l`.
-/

public section

namespace Papers.lipics_stacs_2019_20

/-! ## 1. Cell-List Halving Helpers -/
/-- Halve active flags in a `(active, bit)` cell list according to parity `keepOdd`. -/
@[expose] def halveCellList (keepOdd : Bool) : Bool → List (Bool × Bool) → List (Bool × Bool)
  | _, [] => []
  | p, (false, b) :: xs => (false, b) :: halveCellList keepOdd p xs
  | p, (true, b) :: xs =>
      (if p then !keepOdd else keepOdd, b) :: halveCellList keepOdd (!p) xs
/-- Number of active cells in a `(active, bit)` cell list. -/
@[expose] def countActiveCells (cs : List (Bool × Bool)) : ℕ := countTrue (cs.map Prod.fst)

theorem countActiveCells_append (cs₁ cs₂ : List (Bool × Bool)) :
    countActiveCells (cs₁ ++ cs₂) = countActiveCells cs₁ + countActiveCells cs₂ := by
  simp [countActiveCells, List.map_append, countTrue_append]
private theorem length_halveCellList (keepOdd p : Bool) (cs : List (Bool × Bool)) :
    (halveCellList keepOdd p cs).length = cs.length := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => rcases c with ⟨act, b⟩; cases act <;> simp [halveCellList, ih]
private theorem map_fst_halveCellList (keepOdd p : Bool) (cs : List (Bool × Bool)) :
    (halveCellList keepOdd p cs).map Prod.fst = halveFlagsAux keepOdd p (cs.map Prod.fst) := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => rcases c with ⟨act, b⟩; cases act <;> simp [halveCellList, ih]
private theorem map_snd_halveCellList (keepOdd p : Bool) (cs : List (Bool × Bool)) :
    (halveCellList keepOdd p cs).map Prod.snd = cs.map Prod.snd := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => rcases c with ⟨act, b⟩; cases act <;> simp [halveCellList, ih]
private theorem halveCellList_append (keepOdd p : Bool) (cs₁ cs₂ : List (Bool × Bool)) :
    halveCellList keepOdd p (cs₁ ++ cs₂) =
      halveCellList keepOdd p cs₁ ++
        halveCellList keepOdd (xor p (decide (countActiveCells cs₁ % 2 = 1))) cs₂ := by
  induction cs₁ generalizing p with
  | nil => simp [halveCellList, countActiveCells, countTrue_nil]
  | cons c cs ih =>
    rcases c with ⟨act, b⟩
    cases act with
    | false =>
      rw [List.cons_append, halveCellList, halveCellList, List.cons_append, ih p]
      simp [countActiveCells, countTrue_cons]; rfl
    | true =>
      rw [List.cons_append, halveCellList, ih (!p)]
      simp only [halveCellList, List.cons_append, countActiveCells, List.map_cons, countTrue_cons,
        ↓reduceIte]
      congr 2
      have hmod : (1 + countTrue (cs.map Prod.fst)) % 2 = 1 ↔
          ¬ (countTrue (cs.map Prod.fst) % 2 = 1) := by omega
      cases p <;> by_cases h : countTrue (cs.map Prod.fst) % 2 = 1 <;> simp [h, hmod]
private theorem countActiveCells_halve (keepOdd : Bool) (cs : List (Bool × Bool)) :
    countActiveCells (halveCellList keepOdd false cs) =
      if keepOdd then (countActiveCells cs + 1) / 2 else countActiveCells cs / 2 := by
  unfold countActiveCells
  rw [map_fst_halveCellList, countTrue_halveFlagsAux]
  cases keepOdd <;> simp
private theorem halveCellList_last_true (cs : List (Bool × Bool)) (b : Bool) :
    let keepOdd := decide ((countActiveCells cs + 1) % 2 = 1)
    halveCellList keepOdd false (cs ++ [(true, b)]) =
      halveCellList keepOdd false cs ++ [(true, b)] := by
  dsimp only
  rw [halveCellList_append]
  by_cases h : countActiveCells cs % 2 = 1
  · have h2 : (countActiveCells cs + 1) % 2 ≠ 1 := by omega
    simp [h, h2, halveCellList]
  · have h2 : (countActiveCells cs + 1) % 2 = 1 := by omega
    simp [h, h2, halveCellList]

/-- Token list at the start of a halving cycle (`CtrlA`), with optional parity-reset `none`
immediately after `CtrlA` when `pIn = true`. -/
@[expose] def halveToks {Q : ℕ} (side : Bool) (qn : Fin Q) (w : Bool) (pIn : Bool)
    (csR csL : List (Bool × Bool)) (as : List Bool) : List (PairedToken (TMSym Q)) :=
  [some (.CtrlA side qn)] ++ (if pIn then [none] else []) ++ [some (.NewCell side w)] ++
    csR.map (fun p => some (if p.1 then .Act side p.2 else .Pass side p.2)) ++
    [some (.SepRAct side)] ++
    as.map (fun act => some (if act then .aAct side else .aPass side)) ++
    [some (.SepLAct side)] ++
    csL.map (fun p => some (if p.1 then .Act side p.2 else .Pass side p.2))
private theorem flatMap_singleton_eq_map {α β : Type*} (f : α → β) (xs : List α) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem pairedRound_cells_const {M : BinaryNTM} {α : Type*}
    (f : α → TMSym M.numStates) (g : α → TMSym M.numStates) (p : Bool) (xs : List α)
    (h : ∀ x ∈ xs, (if p then tmR1 M.hpos (f x) else tmR0 M.hpos (f x)) = [some (g x)]) :
    pairedRound (tmR0 M.hpos) (tmR1 M.hpos) p (xs.map fun x => some (f x)) =
      (xs.map (fun x => some (g x)), p, xs.length) := by
  rw [pairedRound_map_const _ _ f (fun x => [some (g x)]) p xs h, flatMap_singleton_eq_map]

private theorem pairedRound_aB_flip {M : BinaryNTM} (side : Bool) (p : Bool) (as : List Bool) :
    pairedRound (tmR0 M.hpos) (tmR1 M.hpos) p
      (as.flatMap fun act => if act then [some (.aB side), none] else [some (.aPB side)]) =
    ((as.zip (halveFlagsAux true p as)).map (fun q =>
        some (if q.1 then (if q.2 then .aBO side else .aBE side) else .aPB2 side)),
      xor p (decide (countTrue as % 2 = 1)),
      as.length + (countTrue as + (if p then 0 else 1)) / 2) := by
  induction as generalizing p with
  | nil => cases p <;> simp [countTrue_nil]
  | cons a as ih =>
    cases a with
    | false =>
      cases p <;> simp [countTrue_cons, ih] <;> omega
    | true =>
      have hmod : (1 + countTrue as) % 2 = 1 ↔ ¬ (countTrue as % 2 = 1) := by omega
      cases p with
      | false =>
        refine Prod.ext (by simp [ih]) (Prod.ext ?_ ?_)
        · by_cases h : countTrue as % 2 = 1 <;> simp [countTrue_cons, ih, h, hmod]
        · simp only [List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            pairedRound_cons_some_false, pairedRound_cons_none_false, ih true, countTrue_cons,
            Bool.false_eq_true, List.length_cons]
          omega
      | true =>
        refine Prod.ext (by simp [ih]) (Prod.ext ?_ ?_)
        · by_cases h : countTrue as % 2 = 1 <;> simp [countTrue_cons, ih, h, hmod]
        · simp only [List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            pairedRound_cons_some_true, pairedRound_cons_none_true, ih false, countTrue_cons,
            Bool.false_eq_true, List.length_cons]
          omega

private theorem countActiveCells_cons_false (b : Bool) (cs : List (Bool × Bool)) :
    countActiveCells ((false, b) :: cs) = countActiveCells cs := by
  simp [countActiveCells, countTrue_cons]

private theorem pairedRound_actC_flip {M : BinaryNTM} (side : Bool) (p : Bool)
    (cs : List (Bool × Bool)) :
    pairedRound (tmR0 M.hpos) (tmR1 M.hpos) p
      (cs.flatMap fun c => if c.1 then [some (.ActC side c.2),
        none] else [some (.PassC side c.2)]) =
    ((cs.zip (halveCellList true p cs)).map (fun q =>
        some (if q.1.1 then (if q.2.1 then .ActO side q.1.2 else .ActE side q.1.2)
              else .PassD side q.1.2)),
      xor p (decide (countActiveCells cs % 2 = 1)),
      cs.length + (countActiveCells cs + (if p then 0 else 1)) / 2) := by
  induction cs generalizing p with
  | nil => cases p <;> simp [halveCellList, countActiveCells, countTrue_nil]
  | cons c cs ih =>
    rcases c with ⟨act, b⟩
    cases act with
    | false =>
      cases p with
      | false =>
        refine Prod.ext (by simp [ih, halveCellList])
          (Prod.ext (by simp [ih, countActiveCells_cons_false]) ?_)
        simp only [List.flatMap_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, pairedRound_cons_some_false, ih false,
          countActiveCells_cons_false, List.length_cons]
        omega
      | true =>
        refine Prod.ext (by simp [ih, halveCellList])
          (Prod.ext (by simp [ih, countActiveCells_cons_false]) ?_)
        simp only [List.flatMap_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, pairedRound_cons_some_true, ih true,
          countActiveCells_cons_false, List.length_cons]
        omega
    | true =>
      have hmod : (1 + countTrue (cs.map Prod.fst)) % 2 = 1 ↔
          ¬ (countTrue (cs.map Prod.fst) % 2 = 1) := by omega
      cases p with
      | false =>
        refine Prod.ext (by simp [ih, halveCellList]) (Prod.ext ?_ ?_)
        · by_cases h : countTrue (cs.map Prod.fst) % 2 = 1 <;>
            simp [ih, countActiveCells, countTrue_cons, h, hmod]
        · simp only [List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            pairedRound_cons_some_false, pairedRound_cons_none_false, ih true, List.map_cons,
            countActiveCells, countTrue_cons, Bool.false_eq_true, List.length_cons]
          omega
      | true =>
        refine Prod.ext (by simp [ih, halveCellList]) (Prod.ext ?_ ?_)
        · by_cases h : countTrue (cs.map Prod.fst) % 2 = 1 <;>
            simp [ih, countActiveCells, countTrue_cons, h, hmod]
        · simp only [List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            pairedRound_cons_some_true, pairedRound_cons_none_true, ih false, List.map_cons,
            countActiveCells, countTrue_cons, Bool.false_eq_true, List.length_cons]
          omega

private theorem pairedRound_actTest_flip {M : BinaryNTM} (side : Bool) (p : Bool)
    (cs : List (Bool × Bool)) :
    pairedRound (tmR0 M.hpos) (tmR1 M.hpos) p
      (cs.flatMap fun c =>
        if c.1 then [some (.ActTest side c.2), none] else [some (.PassTest side c.2)]) =
    (cs.map (fun c => some (if c.1 then .ActDec side c.2 else .PassDec side c.2)),
      xor p (decide (countActiveCells cs % 2 = 1)),
      cs.length + (countActiveCells cs + (if p then 0 else 1)) / 2) := by
  induction cs generalizing p with
  | nil => cases p <;> simp [countActiveCells, countTrue_nil]
  | cons c cs ih =>
    rcases c with ⟨act, b⟩
    cases act with
    | false =>
      cases p with
      | false =>
        refine Prod.ext (by simp [ih]) (Prod.ext (by simp [ih, countActiveCells_cons_false]) ?_)
        simp only [List.flatMap_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, pairedRound_cons_some_false, ih false,
          countActiveCells_cons_false, List.length_cons]
        omega
      | true =>
        refine Prod.ext (by simp [ih]) (Prod.ext (by simp [ih, countActiveCells_cons_false]) ?_)
        simp only [List.flatMap_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, pairedRound_cons_some_true, ih true,
          countActiveCells_cons_false, List.length_cons]
        omega
    | true =>
      have hmod : (1 + countTrue (cs.map Prod.fst)) % 2 = 1 ↔
          ¬ (countTrue (cs.map Prod.fst) % 2 = 1) := by omega
      cases p with
      | false =>
        refine Prod.ext (by simp [ih]) (Prod.ext ?_ ?_)
        · by_cases h : countTrue (cs.map Prod.fst) % 2 = 1 <;>
            simp [ih, countActiveCells, countTrue_cons, h, hmod]
        · simp only [List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            pairedRound_cons_some_false, pairedRound_cons_none_false, ih true, List.map_cons,
            countActiveCells, countTrue_cons, Bool.false_eq_true, List.length_cons]
          omega
      | true =>
        refine Prod.ext (by simp [ih]) (Prod.ext ?_ ?_)
        · by_cases h : countTrue (cs.map Prod.fst) % 2 = 1 <;>
            simp [ih, countActiveCells, countTrue_cons, h, hmod]
        · simp only [List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            pairedRound_cons_some_true, pairedRound_cons_none_true, ih false, List.map_cons,
            countActiveCells, countTrue_cons, Bool.false_eq_true, List.length_cons]
          omega

/-- Helper: `PairedSafe` for a token list starting with `some sym :: rest` when `sym` has a
nonempty rule at `p` and `rest ≠ []`. -/
theorem pairedSafe_head {Q : ℕ} (hpos : 0 < Q) (p : Bool) (sym : TMSym Q)
    (rest : List (PairedToken (TMSym Q)))
    (hrest : rest ≠ []) (hne : (if p then tmR1 hpos sym else tmR0 hpos sym) ≠ []) :
    PairedSafe (tmR0 hpos) (tmR1 hpos) p (some sym :: rest) false := by
  cases p with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hne
    exact pairedSafe_cons_some_of_ne_nil (tmR0 hpos) (tmR1 hpos) hrest hne
  | true =>
    simp only [↓reduceIte] at hne
    exact pairedSafe_cons_some_of_ne_nil (tmR0 hpos) (tmR1 hpos) hrest hne

/-- Helper: build `DetPath` from `pairedRound` when all tokens are non-`Head`, non-`HaltHead`. -/
theorem detPath_of_round {M : BinaryNTM} (ts out : List (PairedToken (TMSym M.numStates)))
    (p p' : Bool) (k : ℕ)
    (hround : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) p ts = (out, p', k))
    (hmem : ∀ s, some s ∈ ts → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c)
    (hsafe : PairedSafe (tmR0 M.hpos) (tmR1 M.hpos) p ts false) :
    DetPath (tmTagSystem M) k (tailIf p (encodeTokens ts)) (tailIf p' (encodeTokens out)) := by
  have h := pairedRound_detPath (T := tmTagSystem M) (tmTagSystem_rules_lam M) ts p
    (fun s hs => (tmTagSystem_rules_nonHead (hmem s hs).1 (hmem s hs).2).1)
    (fun s hs => (tmTagSystem_rules_nonHead (hmem s hs).1 (hmem s hs).2).2) hsafe
  rw [hround] at h
  exact h

/-- Helper: rounds A + B (from `halveToks` at `pIn` to `B2` state at
`p = (countTrue as % 2 = 1)`). -/
private theorem halving_AB_detPath (M : BinaryNTM) (side : Bool) (qn : Fin M.numStates)
    (w : Bool) (pIn : Bool) (csR csL : List (Bool × Bool)) (as : List Bool) :
    let pM := decide (countTrue as % 2 = 1)
    let tB2 : List (PairedToken (TMSym M.numStates)) :=
      [some (.CtrlB2 side qn), some (.NewCellB2 side w)] ++
      csR.map (fun c => some (if c.1 then .ActB2 side c.2 else .PassB2 side c.2)) ++
      [some (.SepRB2 side)] ++
      (as.zip (halveFlagsAux true false as)).map (fun q =>
        some (if q.1 then (if q.2 then .aBO side else .aBE side) else .aPB2 side)) ++
      [some (.SepLB2 side)] ++
      csL.map (fun c => some (if c.1 then .ActB2 side c.2 else .PassB2 side c.2))
    ∃ s ≤ 3 * (csR.length + csL.length + as.length + 5),
      DetPath (tmTagSystem M) s
        (tailIf pIn (encodeTokens (halveToks side qn w pIn csR csL as)))
        (tailIf pM (encodeTokens tB2)) := by
  dsimp only
  let r0 := tmR0 M.hpos
  let r1 := tmR1 M.hpos
  let tA := halveToks side qn w pIn csR csL as
  let tB : List (PairedToken (TMSym M.numStates)) :=
    [some (.CtrlB side qn), some (.NewCellB side w)] ++
    csR.map (fun c => some (if c.1 then .ActB side c.2 else .PassB side c.2)) ++
    [some (.SepRB side)] ++
    as.flatMap (fun act => if act then [some (.aB side), none] else [some (.aPB side)]) ++
    [some (.SepLB side)] ++
    csL.map (fun c => some (if c.1 then .ActB side c.2 else .PassB side c.2))
  let tB2 : List (PairedToken (TMSym M.numStates)) :=
    [some (.CtrlB2 side qn), some (.NewCellB2 side w)] ++
    csR.map (fun c => some (if c.1 then .ActB2 side c.2 else .PassB2 side c.2)) ++
    [some (.SepRB2 side)] ++
    (as.zip (halveFlagsAux true false as)).map (fun q =>
      some (if q.1 then (if q.2 then .aBO side else .aBE side) else .aPB2 side)) ++
    [some (.SepLB2 side)] ++
    csL.map (fun c => some (if c.1 then .ActB2 side c.2 else .PassB2 side c.2))
  have hRA : pairedRound r0 r1 pIn tA = (tB, false, csR.length + csL.length + as.length + 4) := by
    have hpre : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pIn
        ([some (.CtrlA side qn)] ++ (if pIn then [none] else []) ++ [some (.NewCell side w)]) =
        ([some (.CtrlB side qn), some (.NewCellB side w)], false, 2) := by
      cases pIn <;> simp
    have hR := pairedRound_cells_const (M := M)
      (fun c : Bool × Bool => if c.1 then .Act side c.2 else .Pass side c.2)
      (fun c : Bool × Bool => if c.1 then .ActB side c.2 else .PassB side c.2)
      false csR (fun c _ => by cases c.1 <;> rfl)
    have hL := pairedRound_cells_const (M := M)
      (fun c : Bool × Bool => if c.1 then .Act side c.2 else .Pass side c.2)
      (fun c : Bool × Bool => if c.1 then .ActB side c.2 else .PassB side c.2)
      false csL (fun c _ => by cases c.1 <;> rfl)
    have has := pairedRound_map_const (tmR0 M.hpos) (tmR1 M.hpos)
      (fun act => if act then TMSym.aAct side else .aPass side)
      (fun act => if act then [some (.aB side), none] else [some (.aPB side)])
      false as (fun act _ => by cases act <;> rfl)
    have htA_split : tA =
        (([some (.CtrlA side qn)] ++ (if pIn then [none] else []) ++ [some (.NewCell side w)]) ++
          csR.map (fun p => some (if p.1 then .Act side p.2 else .Pass side p.2)) ++
          [some (.SepRAct side)] ++
          as.map (fun act => some (if act then .aAct side else .aPass side)) ++
          [some (.SepLAct side)] ++
          csL.map (fun p => some (if p.1 then .Act side p.2 else .Pass side p.2))) := by
      simp [tA, halveToks, List.append_assoc]
    rw [htA_split]
    dsimp only [r0, r1]
    simp only [pairedRound_append, hpre, hR, has, hL, pairedRound_cons_some_false, pairedRound_nil,
      List.append_nil, Prod.mk.injEq, true_and]
    exact ⟨by simp [tB, List.append_assoc], by omega⟩
  have hRB : pairedRound r0 r1 false tB =
      (tB2, decide (countTrue as % 2 = 1),
        csR.length + csL.length + as.length + (countTrue as + 1) / 2 + 4) := by
    have hR := pairedRound_cells_const (M := M)
      (fun c : Bool × Bool => if c.1 then .ActB side c.2 else .PassB side c.2)
      (fun c : Bool × Bool => if c.1 then .ActB2 side c.2 else .PassB2 side c.2)
      false csR (fun c _ => by cases c.1 <;> rfl)
    have has := pairedRound_aB_flip (M := M) side false as
    have hL := pairedRound_cells_const (M := M)
      (fun c : Bool × Bool => if c.1 then .ActB side c.2 else .PassB side c.2)
      (fun c : Bool × Bool => if c.1 then .ActB2 side c.2 else .PassB2 side c.2)
      (decide (countTrue as % 2 = 1)) csL
      (fun c _ => by cases decide (countTrue as % 2 = 1) <;> cases c.1 <;> rfl)
    have hsepL : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) (decide (countTrue as % 2 = 1))
        [some (.SepLB side)] =
        ([some (.SepLB2 side)], decide (countTrue as % 2 = 1), 1) := by
      cases decide (countTrue as % 2 = 1) <;> simp
    dsimp only [r0, r1]
    simp only [tB, pairedRound_append, pairedRound_cons_some_false, pairedRound_nil,
      hR, has, Bool.false_xor, Bool.false_eq_true, ↓reduceIte, hsepL, hL,
      List.append_nil, Prod.mk.injEq, true_and]
    exact ⟨by simp [tB2, List.append_assoc], by omega⟩
  have hmemA : ∀ s, some s ∈ tA → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tA, halveToks, List.mem_append, List.mem_singleton, List.mem_map] at hs
    rcases hs with (((((((h | h) | h) | ⟨c, _, h⟩) | h) | ⟨a, _, h⟩) | h) | ⟨c, _, h⟩)
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · split_ifs at h <;> simp at h
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; cases c.1 <;> exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; cases a <;> exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; cases c.1 <;> exact ⟨by simp, fun _ _ => by simp⟩
  have hmemB : ∀ s, some s ∈ tB → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap] at hs
    rcases hs with (((((h | h) | ⟨c, _, h⟩) | h) | ⟨a, _, h⟩) | h) | ⟨c, _, h⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; cases c.1 <;> exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · cases a <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          reduceCtorEq, Option.some.injEq] at h <;>
        (subst h; exact ⟨by simp, fun _ _ => by simp⟩)
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; cases c.1 <;> exact ⟨by simp, fun _ _ => by simp⟩
  have hD1 := detPath_of_round (M := M) tA tB pIn false _ hRA hmemA (by
    simp only [tA, halveToks, List.cons_append]
    exact pairedSafe_head M.hpos pIn (.CtrlA side qn) _ (by cases pIn <;> simp)
      (by cases pIn <;> simp))
  have hD2 := detPath_of_round (M := M) tB tB2 false _ _ hRB hmemB (by
    simp only [tB, List.cons_append]
    exact pairedSafe_head M.hpos false (.CtrlB side qn) _ (by simp) (by simp))
  have hct : countTrue as ≤ as.length := List.length_filter_le id as
  exact ⟨_, by omega, hD1.trans hD2⟩

private abbrev halveB2Toks {Q : ℕ} (side : Bool) (qn : Fin Q) (w : Bool)
    (csR csL : List (Bool × Bool)) (as as' : List Bool) : List (PairedToken (TMSym Q)) :=
  [some (.CtrlB2 side qn), some (.NewCellB2 side w)] ++
  csR.map (fun c => some (if c.1 then .ActB2 side c.2 else .PassB2 side c.2)) ++
  [some (.SepRB2 side)] ++
  (as.zip as').map (fun q =>
    some (if q.1 then (if q.2 then .aBO side else .aBE side) else .aPB2 side)) ++
  [some (.SepLB2 side)] ++
  csL.map (fun c => some (if c.1 then .ActB2 side c.2 else .PassB2 side c.2))

/-- One full 5-round halving cycle when `countTrue as` is even (`M ≥ 2`): halves `as` and halves
`(csR, csL)` via `halveCellList`. -/
private theorem halving_cycle_even (M : BinaryNTM) (side : Bool) (qn : Fin M.numStates) (w : Bool)
    (pIn : Bool) (csR csL : List (Bool × Bool)) (as : List Bool) (heven : countTrue as % 2 = 0) :
    let keepOdd := if side then decide ((countActiveCells csR + countActiveCells csL) % 2 = 1)
      else true
    let pMid := decide (countActiveCells csR % 2 = 1)
    let pOut := decide ((countActiveCells csR + countActiveCells csL) % 2 = 1)
    let csR' := halveCellList keepOdd false csR
    let csL' := halveCellList keepOdd pMid csL
    let as' := halveFlagsAux true false as
    ∃ s ≤ 7 * (csR.length + csL.length + as.length + 5),
      DetPath (tmTagSystem M) s
        (tailIf pIn (encodeTokens (halveToks side qn w pIn csR csL as)))
        (tailIf pOut (encodeTokens (halveToks side qn w pOut csR' csL' as'))) := by
  dsimp only
  let r0 := tmR0 M.hpos
  let r1 := tmR1 M.hpos
  obtain ⟨sAB, hsAB, hDAB⟩ := halving_AB_detPath M side qn w pIn csR csL as
  have hpM : decide (countTrue as % 2 = 1) = false := by simp; omega
  rw [hpM] at hDAB
  let as' := halveFlagsAux true false as
  let pMid := decide (countActiveCells csR % 2 = 1)
  let pOut := decide ((countActiveCells csR + countActiveCells csL) % 2 = 1)
  let keepOdd := if side then pOut else true
  let csR' := halveCellList keepOdd false csR
  let csL' := halveCellList keepOdd pMid csL
  let tB2 : List (PairedToken (TMSym M.numStates)) := halveB2Toks side qn w csR csL as as'
  let tC : List (PairedToken (TMSym M.numStates)) :=
    [some (.CtrlC side qn), some (.NewCellC side w)] ++
    csR.flatMap (fun c => if c.1 then [some (.ActC side c.2),
      none] else [some (.PassC side c.2)]) ++
    [some (.SepRC side)] ++
    as'.map (fun act => some (if act then .aC side else .aPC side)) ++
    [some (.SepLC side)] ++
    csL.flatMap (fun c => if c.1 then [some (.ActC side c.2), none] else [some (.PassC side c.2)])
  let tD : List (PairedToken (TMSym M.numStates)) :=
    [some (.CtrlD side qn), some (.NewCellD side w)] ++
    (csR.zip (halveCellList true false csR)).map (fun q =>
      some (if q.1.1 then (if q.2.1 then .ActO side q.1.2 else .ActE side q.1.2)
            else .PassD side q.1.2)) ++
    [some (.SepRD side)] ++
    as'.map (fun act => some (if act then .aD side else .aPD side)) ++
    [some (.SepLD side)] ++
    (csL.zip (halveCellList true pMid csL)).map (fun q =>
      some (if q.1.1 then (if q.2.1 then .ActO side q.1.2 else .ActE side q.1.2)
            else .PassD side q.1.2))
  -- Helper: false in first component implies false in halved second component
  have has_imp : ∀ q ∈ as.zip as', q.1 = false → q.2 = false := by
    have hgen : ∀ (p : Bool) (xs : List Bool),
        ∀ q ∈ xs.zip (halveFlagsAux true p xs), q.1 = false → q.2 = false := by
      intro p xs; induction xs generalizing p with
      | nil => simp
      | cons x xs ih =>
        intro q hq h1; cases x with
        | false =>
          simp only [halveFlagsAux_cons_false, List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · rfl
          · exact ih p q hq h1
        | true =>
          simp only [halveFlagsAux_cons_true, List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp at h1
          · exact ih (!p) q hq h1
    exact hgen false as
  have hcs_imp : ∀ (p : Bool) (cs : List (Bool × Bool)) (q : (Bool × Bool) × (Bool × Bool)),
      q ∈ cs.zip (halveCellList true p cs) →
      (q.1.2 = q.2.2 ∧ (q.1.1 = false → q.2.1 = false)) := by
    intro p cs; induction cs generalizing p with
    | nil => simp
    | cons c cs ih =>
      rcases c with ⟨act, b⟩; intro q hq; cases act with
      | false =>
        simp only [halveCellList, List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨rfl, fun _ => rfl⟩
        · exact ih p q hq
      | true =>
        simp only [halveCellList, List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨rfl, by simp⟩
        · exact ih (!p) q hq
  -- Round B2 (p = false) -> tC (p = false)
  have hRB2 : pairedRound r0 r1 false tB2 =
    (tC, false, csR.length + csL.length + as.length + 4) := by
    have hR := pairedRound_map_const (tmR0 M.hpos) (tmR1 M.hpos)
      (fun c : Bool × Bool => if c.1 then TMSym.ActB2 side c.2 else .PassB2 side c.2)
      (fun c : Bool × Bool => if c.1 then [some (.ActC side c.2),
        none] else [some (.PassC side c.2)])
      false csR (fun c _ => by cases c.1 <;> rfl)
    have hL := pairedRound_map_const (tmR0 M.hpos) (tmR1 M.hpos)
      (fun c : Bool × Bool => if c.1 then TMSym.ActB2 side c.2 else .PassB2 side c.2)
      (fun c : Bool × Bool => if c.1 then [some (.ActC side c.2),
        none] else [some (.PassC side c.2)])
      false csL (fun c _ => by cases c.1 <;> rfl)
    have hlen_as : as'.length = as.length := length_halveFlagsAux true false as
    have has : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) false
        ((as.zip as').map (fun q =>
          some (if q.1 then (if q.2 then .aBO side else .aBE side) else .aPB2 side))) =
        (as'.map (fun act => some (if act then .aC side else .aPC side)), false, as.length) := by
      have hm := pairedRound_map_const (tmR0 M.hpos) (tmR1 M.hpos)
        (fun q : Bool × Bool =>
          if q.1 then (if q.2 then TMSym.aBO side else .aBE side) else .aPB2 side)
        (fun q : Bool × Bool => [some (if q.2 then TMSym.aC side else .aPC side)]) false
        (as.zip as') (fun q hq => by
          cases hq1 : q.1 with
          | true => cases q.2 <;> simp
          | false => simp [has_imp q hq hq1])
      rw [hm, List.length_zip, hlen_as, min_self, flatMap_singleton_eq_map]
      congr 1
      have hzip_map : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
          ((l₁.zip l₂).map (fun q => some (if q.2 then TMSym.aC side else .aPC side)) :
            List (PairedToken (TMSym M.numStates))) =
          l₂.map (fun act => some (if act then TMSym.aC side else .aPC side)) := by
        intro l₁; induction l₁ with
        | nil => intro l₂ h; cases l₂ <;> simp_all
        | cons _ _ ih => intro l₂ h; cases l₂ with
          | nil => simp at h
          | cons _ _ => simp [ih _ (by simpa using h)]
      exact hzip_map as as' hlen_as.symm
    dsimp only [r0, r1]
    simp only [tB2, pairedRound_append, pairedRound_cons_some_false, pairedRound_nil,
      hR, has, hL, List.append_nil, Prod.mk.injEq, true_and]
    exact ⟨by simp [tC, List.append_assoc], by omega⟩
  -- Round C (p = false) -> tD (p = pOut)
  have hRC : pairedRound r0 r1 false tC =
      (tD, pOut, csR.length + csL.length + as.length + 4 +
        (countActiveCells csR + 1) / 2 +
        (countActiveCells csL + (if pMid then 0 else 1)) / 2) := by
    have hR := pairedRound_actC_flip (M := M) side false csR
    have has := pairedRound_cells_const (M := M)
      (fun act => if act then .aC side else .aPC side)
      (fun act => if act then .aD side else .aPD side)
      pMid as' (fun act _ => by cases pMid <;> cases act <;> rfl)
    have hsepR : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid [some (.SepRC side)] =
        ([some (.SepRD side)], pMid, 1) := by
      cases pMid <;> simp
    have hsepL : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid [some (.SepLC side)] =
        ([some (.SepLD side)], pMid, 1) := by
      cases pMid <;> simp
    have hL := pairedRound_actC_flip (M := M) side pMid csL
    have hp_eq : xor pMid (decide (countActiveCells csL % 2 = 1)) = pOut := by
      simp only [pMid, pOut]
      by_cases h1 : countActiveCells csR % 2 = 1 <;>
        by_cases h2 : countActiveCells csL % 2 = 1 <;> simp [h1, h2] <;> omega
    have hlen_as : as'.length = as.length := length_halveFlagsAux true false as
    dsimp only [r0, r1]
    have hpMid : decide (countActiveCells csR % 2 = 1) = pMid := rfl
    simp only [tC, pairedRound_append, pairedRound_cons_some_false, pairedRound_nil,
      hR, Bool.false_xor, hpMid, Bool.false_eq_true, ↓reduceIte, hsepR, has, hsepL, hL, hp_eq,
      hlen_as, List.append_nil, Prod.mk.injEq, true_and]
    exact ⟨by simp [tD, List.append_assoc], by omega⟩
  -- Round D (p = pOut) -> halveToks side qn w pOut csR' csL' as' (p = pOut)
  have hRD_cells : ∀ (p0 : Bool) (cs : List (Bool × Bool)),
      pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pOut
        ((cs.zip (halveCellList true p0 cs)).map (fun q =>
          some (if q.1.1 then (if q.2.1 then .ActO side q.1.2 else .ActE side q.1.2)
                else .PassD side q.1.2))) =
      ((halveCellList keepOdd p0 cs).map (fun c =>
          some (if c.1 then .Act side c.2 else .Pass side c.2)), pOut, cs.length) := by
    intro p0 cs
    induction cs generalizing p0 with
    | nil => simp [halveCellList]
    | cons c cs ih =>
      rcases c with ⟨act, b⟩
      cases act with
      | false =>
        cases hpo : pOut <;>
          (simp only [hpo] at ih; simp [halveCellList, pairedRound_cons_some_false,
            pairedRound_cons_some_true, ih p0])
      | true =>
        cases hpo : pOut <;> cases hside : side <;> cases p0 <;>
          (simp only [keepOdd, hpo, hside] at ih ⊢; simp [halveCellList,
            pairedRound_cons_some_false, pairedRound_cons_some_true, ih])
  have hRD : pairedRound r0 r1 pOut tD =
      (halveToks side qn w pOut csR' csL' as', pOut, csR.length + csL.length + as.length + 4) := by
    have hpre : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pOut
        [some (.CtrlD side qn), some (.NewCellD side w)] =
        ([some (.CtrlA side qn)] ++ (if pOut then [none] else []) ++ [some (.NewCell side w)],
          pOut, 2) := by
      cases pOut <;> simp
    have hR := hRD_cells false csR
    have hL := hRD_cells pMid csL
    have has := pairedRound_cells_const (M := M)
      (fun act => if act then .aD side else .aPD side)
      (fun act => if act then .aAct side else .aPass side)
      pOut as' (fun act _ => by cases pOut <;> cases act <;> rfl)
    have hsepR : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pOut [some (.SepRD side)] =
        ([some (.SepRAct side)], pOut, 1) := by cases pOut <;> simp
    have hsepL : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pOut [some (.SepLD side)] =
        ([some (.SepLAct side)], pOut, 1) := by cases pOut <;> simp
    have hlen_as : as'.length = as.length := length_halveFlagsAux true false as
    dsimp only [r0, r1]
    simp only [tD, pairedRound_append, hpre, hR, hsepR, has, hsepL, hL, hlen_as,
      Prod.mk.injEq, true_and]
    exact ⟨by simp [halveToks, csR', csL', List.append_assoc], by omega⟩
  have hmemB2 : ∀ s, some s ∈ tB2 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tB2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hs
    rcases hs with (((((h | h) | ⟨c, _, h⟩) | h) | ⟨q, _, h⟩) | h) | ⟨c, _, h⟩ <;>
      ((injection h with h; try split_ifs at h) <;> (subst h; exact ⟨by simp, fun _ _ => by simp⟩))
  have hmemC : ∀ s, some s ∈ tC → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap] at hs
    rcases hs with (((((h | h) | ⟨c, _, h⟩) | h) | ⟨a, _, h⟩) | h) | ⟨c, _, h⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · cases hc1 : c.1 <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        Option.some.injEq, List.not_mem_nil, or_false, reduceCtorEq] at h <;>
        (subst h; exact ⟨by simp, fun _ _ => by simp⟩)
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; cases a <;> exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · cases hc1 : c.1 <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        Option.some.injEq, List.not_mem_nil, or_false, reduceCtorEq] at h <;>
        (subst h; exact ⟨by simp, fun _ _ => by simp⟩)
  have hmemD : ∀ s, some s ∈ tD → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hs
    rcases hs with (((((h | h) | ⟨q, _, h⟩) | h) | ⟨a, _, h⟩) | h) | ⟨q, _, h⟩ <;>
      ((injection h with h; try split_ifs at h) <;> (subst h; exact ⟨by simp, fun _ _ => by simp⟩))
  have hDB2 := detPath_of_round (M := M) tB2 tC false false _ hRB2 hmemB2 (by
    simp only [tB2]
    exact pairedSafe_head M.hpos false (.CtrlB2 side qn) _ (by simp) (by simp))
  have hDC := detPath_of_round (M := M) tC tD false pOut _ hRC hmemC (by
    simp only [tC, List.cons_append]
    exact pairedSafe_head M.hpos false (.CtrlC side qn) _ (by simp) (by simp))
  have hDD := detPath_of_round (M := M) tD _ pOut pOut _ hRD hmemD (by
    simp only [tD, List.cons_append]
    exact pairedSafe_head M.hpos pOut (.CtrlD side qn) _ (by simp)
      (by cases pOut <;> simp))
  have hcR : countActiveCells csR ≤ csR.length := by
    simpa [countActiveCells, countTrue_val] using List.length_filter_le id (csR.map Prod.fst)
  have hcL : countActiveCells csL ≤ csL.length := by
    simpa [countActiveCells, countTrue_val] using List.length_filter_le id (csL.map Prod.fst)
  exact ⟨_, by cases pMid <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega),
    ((hDAB.trans hDB2).trans hDC).trans hDD⟩

/-- Multi-cycle halving loop: reduces `M = 2^m` active `a`'s down to `M = 1` in `m` cycles,
preserving the target cell (first active cell if `side = false`, last active cell if `side = true`)
and maintaining `countActiveCells (csR ++ csL) = (A₀ + 2^m - 1) / 2^m`. -/
theorem halving_loop_detPath (M : BinaryNTM) (side : Bool) (qn : Fin M.numStates) (w : Bool)
    (m : ℕ) :
    ∀ (pIn : Bool) (csR csL : List (Bool × Bool)) (as : List Bool),
      countTrue as = 2 ^ m → as.headD false = true →
      ∃ (pOut : Bool) (csR' csL' : List (Bool × Bool)) (as' : List Bool)
        (s : ℕ),
        s ≤ 7 * (csR.length + csL.length + as.length + 5) * m ∧
        csR'.length = csR.length ∧ csL'.length = csL.length ∧ as'.length = as.length ∧
        csR'.map Prod.snd = csR.map Prod.snd ∧ csL'.map Prod.snd = csL.map Prod.snd ∧
        countTrue as' = 1 ∧ as'.headD false = true ∧
        countActiveCells (csR' ++ csL') =
          (countActiveCells (csR ++ csL) + 2 ^ m - 1) / 2 ^ m ∧
        (side = false → csR.headD (false, false) = (true, (csR.headD (false, false)).2) →
          csR'.headD (false, false) = (true, (csR.headD (false, false)).2)) ∧
        (side = true → ∀ pref b, csL = pref ++ [(true, b)] →
          ∃ pref', csL' = pref' ++ [(true, b)]) ∧
        DetPath (tmTagSystem M) s
          (tailIf pIn (encodeTokens (halveToks side qn w pIn csR csL as)))
          (tailIf pOut (encodeTokens (halveToks side qn w pOut csR' csL' as'))) := by
  induction m with
  | zero =>
    intro pIn csR csL as hcnt hhd
    refine ⟨pIn, csR, csL, as, 0, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, hcnt, hhd,
      by simp, fun _ h => h, fun _ pref b h => ⟨pref, h⟩, .zero _⟩
  | succ m ih =>
    intro pIn csR csL as hcnt hhd
    have heven : countTrue as % 2 = 0 := by rw [hcnt, pow_succ]; omega
    obtain ⟨s1, hs1, hD1⟩ := halving_cycle_even M side qn w pIn csR csL as heven
    let pMid := decide (countActiveCells csR % 2 = 1)
    let pOut1 := decide ((countActiveCells csR + countActiveCells csL) % 2 = 1)
    let keepOdd := if side then pOut1 else true
    let csR1 := halveCellList keepOdd false csR
    let csL1 := halveCellList keepOdd pMid csL
    let as1 := halveFlagsAux true false as
    have hcnt_as1 : countTrue as1 = 2 ^ m := by
      simp [as1, countTrue_halveFlagsAux, hcnt, pow_succ]; omega
    have hhd_as1 : as1.headD false = true := by
      cases as with
      | nil => simp at hhd
      | cons a as' => simp only [List.headD_cons] at hhd; subst hhd; rfl
    have hcat1 : csR1 ++ csL1 = halveCellList keepOdd false (csR ++ csL) := by
      simp only [csR1, csL1, pMid, halveCellList_append, Bool.false_xor]
    have hcnt_cs1 : countActiveCells (csR1 ++ csL1) =
        (countActiveCells (csR ++ csL) + 1) / 2 := by
      rw [hcat1, countActiveCells_halve]
      cases hside : side with
      | false => simp [keepOdd, hside]
      | true =>
        simp only [keepOdd, hside, ↓reduceIte, pOut1, countActiveCells_append]
        by_cases hodd : (countActiveCells csR + countActiveCells csL) % 2 = 1 <;>
          simp [hodd]; omega
    have hdiv_step : ((countActiveCells (csR ++ csL) + 1) / 2 + 2 ^ m - 1) / 2 ^ m =
        (countActiveCells (csR ++ csL) + 2 ^ (m + 1) - 1) / 2 ^ (m + 1) := by
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have h1 : (countActiveCells (csR ++ csL) + 1) / 2 + 2 ^ m - 1 =
          (countActiveCells (csR ++ csL) + 2 * 2 ^ m - 1) / 2 := by omega
      rw [h1, Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    obtain ⟨pOut, csR', csL', as', s2, hs2, hlenR, hlenL, hlenA, hsndR, hsndL,
      hcntA', hhdA', hcntC', hhdR', hlastL', hD2⟩ := ih pOut1 csR1 csL1 as1 hcnt_as1 hhd_as1
    refine ⟨pOut, csR', csL', as', s1 + s2, ?_,
      hlenR.trans (length_halveCellList ..), hlenL.trans (length_halveCellList ..),
      hlenA.trans (length_halveFlagsAux ..),
      hsndR.trans (map_snd_halveCellList ..), hsndL.trans (map_snd_halveCellList ..),
      hcntA', hhdA', ?_, ?_, ?_, hD1.trans hD2⟩
    · rw [length_halveCellList, length_halveCellList, length_halveFlagsAux] at hs2
      have hmul : 7 * (csR.length + csL.length + as.length + 5) * (m + 1) =
          7 * (csR.length + csL.length + as.length + 5) * m +
          7 * (csR.length + csL.length + as.length + 5) := by ring
      omega
    · rw [hcntC', hcnt_cs1, hdiv_step]
    · intro hside hhdR
      have hhdR1 : csR1.headD (false, false) = (true, (csR.headD (false, false)).2) := by
        cases csR with
        | nil => simp at hhdR
        | cons c cs =>
          rcases c with ⟨act, b⟩
          simp only [List.headD_cons, Prod.mk.injEq, and_true] at hhdR
          subst hhdR
          simp [csR1, keepOdd, hside, halveCellList]
      have hsnd_eq : (csR1.headD (false, false)).2 = (csR.headD (false, false)).2 := by
        rw [hhdR1]
      rw [← hsnd_eq] at hhdR1 ⊢
      exact hhdR' hside hhdR1
    · intro hside pref b hcsL
      have hlast1 : ∃ pref1, csL1 = pref1 ++ [(true, b)] := by
        have hcat_last : csR ++ csL = (csR ++ pref) ++ [(true, b)] := by
          rw [hcsL, List.append_assoc]
        have hko : keepOdd = decide ((countActiveCells (csR ++ pref) + 1) % 2 = 1) := by
          simp only [keepOdd, hside, ↓reduceIte, pOut1, hcsL, countActiveCells_append]
          simp only [countActiveCells, List.map_cons, List.map_nil, countTrue_cons, countTrue_nil,
            ↓reduceIte, Nat.add_zero]
          congr 1
        have hhl := halveCellList_last_true (csR ++ pref) b
        dsimp only at hhl
        rw [← hko, ← hcat_last, ← hcat1] at hhl
        have hsplit : halveCellList keepOdd false (csR ++ pref) =
            csR1 ++ halveCellList keepOdd pMid pref := by
          simp only [halveCellList_append, Bool.false_xor, csR1, pMid]
        rw [hsplit, List.append_assoc] at hhl
        exact ⟨halveCellList keepOdd pMid pref, List.append_cancel_left hhl⟩
      obtain ⟨pref1, hpref1⟩ := hlast1
      exact hlastL' hside pref1 b hpref1

/-! ## 2. Test/Decide (Doubling vs Commit) and `SendA`/`SendB` State Transfer -/

private theorem eq_cons_replicate_false {as : List Bool}
    (hcntA : countTrue as = 1) (hhdA : as.headD false = true) :
    as = true :: List.replicate (as.length - 1) false := by
  cases as with
  | nil => simp at hhdA
  | cons a as' =>
    simp only [List.headD_cons] at hhdA; subst hhdA
    have h0 : countTrue as' = 0 := by simp [countTrue_cons] at hcntA; omega
    have hall : as' = List.replicate as'.length false := List.eq_replicate_iff.mpr ⟨rfl, by
      intro b hb; cases b with
      | false => rfl
      | true =>
        have hmem : true ∈ as'.filter id := List.mem_filter.mpr ⟨hb, rfl⟩
        have := List.length_pos_of_mem hmem
        rw [countTrue_val] at h0; omega⟩
    simpa using congrArg (true :: ·) hall

private theorem zip_halveFlags_single {Q : ℕ} (side : Bool) {as : List Bool}
    (has_eq : as = true :: List.replicate (as.length - 1) false) :
    ((as.zip (halveFlagsAux true false as)).map (fun q =>
        some (if q.1 then (if q.2 then TMSym.aBO side else .aBE side) else .aPB2 side)) :
        List (PairedToken (TMSym Q))) =
      some (.aBO side) :: List.replicate (as.length - 1) (some (.aPB2 side)) := by
  have hrep : ∀ k, halveFlagsAux true true (List.replicate k false) = List.replicate k false := by
    intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ,
      ih]
  conv_lhs => rw [has_eq]
  simp [hrep]

private theorem pairedRound_replicate_const {M : BinaryNTM} (p : Bool)
    (sym tgt : TMSym M.numStates) (k : ℕ)
    (h : (if p then tmR1 M.hpos sym else tmR0 M.hpos sym) = [some tgt]) :
    pairedRound (tmR0 M.hpos) (tmR1 M.hpos) p (List.replicate k (some sym)) =
      (List.replicate k (some tgt), p, k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases p with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [List.replicate_succ, pairedRound_cons_some_false, h, ih, List.singleton_append]
    | true =>
      simp only [↓reduceIte] at h
      simp only [List.replicate_succ, pairedRound_cons_some_true, h, ih, List.singleton_append]

/-- When `countTrue as = 1` (and `as.headD false = true`, so `as = true :: replicate (N-1) false`)
and `countActiveCells (csR ++ csL) = 2`, 4 rounds double `N -> 2N` and reactivate all cells! -/
theorem halving_test_double (M : BinaryNTM) (side : Bool) (qn : Fin M.numStates) (w : Bool)
    (pIn : Bool) (csR csL : List (Bool × Bool)) (as : List Bool)
    (hcntA : countTrue as = 1) (hhdA : as.headD false = true)
    (hcntC : countActiveCells (csR ++ csL) = 2) :
    ∃ s ≤ 7 * (csR.length + csL.length + as.length + 5),
      DetPath (tmTagSystem M) s
        (tailIf pIn (encodeTokens (halveToks side qn w pIn csR csL as)))
        (encodeTokens (halveToks side qn w false
          (csR.map fun c => (true, c.2)) (csL.map fun c => (true, c.2))
          (List.replicate (2 * as.length) true))) := by
  let r0 := tmR0 M.hpos
  let r1 := tmR1 M.hpos
  obtain ⟨sAB, hsAB, hDAB⟩ := halving_AB_detPath M side qn w pIn csR csL as
  have hpM : decide (countTrue as % 2 = 1) = true := by rw [hcntA]; rfl
  rw [hpM] at hDAB
  have has_eq := eq_cons_replicate_false hcntA hhdA
  let as' := halveFlagsAux true false as
  have hzip_as := zip_halveFlags_single (Q := M.numStates) side has_eq
  let tB2 : List (PairedToken (TMSym M.numStates)) := halveB2Toks side qn w csR csL as as'
  let tTest : List (PairedToken (TMSym M.numStates)) :=
    [some (.CtrlTest side qn), none, some (.NewCellTest side w)] ++
    csR.flatMap (fun c => if c.1 then [some (.ActTest side c.2),
      none] else [some (.PassTest side c.2)]) ++
    [some (.SepRTest side)] ++
    (some (.aTest side) :: List.replicate (as.length - 1) (some (.aPTest side))) ++
    [some (.SepLTest side)] ++
    csL.flatMap (fun c => if c.1 then [some (.ActTest side c.2),
      none] else [some (.PassTest side c.2)])
  let tDec : List (PairedToken (TMSym M.numStates)) :=
    [some (.CtrlDec side qn), some (.NewCellDec side w)] ++
    csR.map (fun c => some (if c.1 then .ActDec side c.2 else .PassDec side c.2)) ++
    [some (.SepRDec side)] ++
    (some (.aDec side) :: List.replicate (as.length - 1) (some (.aPDec side))) ++
    [some (.SepLDec side)] ++
    csL.map (fun c => some (if c.1 then .ActDec side c.2 else .PassDec side c.2))
  have hrep2_round : ∀ (sym tgt : TMSym M.numStates) (k : ℕ),
      tmR0 M.hpos sym = [some tgt, some tgt] →
      pairedRound (tmR0 M.hpos) (tmR1 M.hpos) false (List.replicate k (some sym)) =
        (List.replicate (2 * k) (some tgt), false, k) := by
    intro sym tgt k h
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, pairedRound_cons_some_false, h, ih, Prod.mk.injEq, and_true]
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this]; simp [List.replicate_succ]
  have has_pos : 1 ≤ as.length := by rw [has_eq]; simp
  have hRB2 : pairedRound r0 r1 true tB2 =
    (tTest, true, csR.length + csL.length + as.length + 4) := by
    have hR := pairedRound_map_const (tmR0 M.hpos) (tmR1 M.hpos)
      (fun c : Bool × Bool => if c.1 then TMSym.ActB2 side c.2 else .PassB2 side c.2)
      (fun c : Bool × Bool => if c.1 then [some (.ActTest side c.2),
        none] else [some (.PassTest side c.2)])
      true csR (fun c _ => by cases c.1 <;> rfl)
    have hL := pairedRound_map_const (tmR0 M.hpos) (tmR1 M.hpos)
      (fun c : Bool × Bool => if c.1 then TMSym.ActB2 side c.2 else .PassB2 side c.2)
      (fun c : Bool × Bool => if c.1 then [some (.ActTest side c.2),
        none] else [some (.PassTest side c.2)])
      true csL (fun c _ => by cases c.1 <;> rfl)
    have hrep := pairedRound_replicate_const (M := M) true (.aPB2 side) (.aPTest side)
      (as.length - 1) rfl
    dsimp only [r0, r1]
    simp only [tB2, as', hzip_as, pairedRound_append, pairedRound_cons_some_true, pairedRound_nil,
      hR, hrep, hL, List.append_nil, List.cons_append, Prod.mk.injEq, true_and]
    exact ⟨by simp [tTest, List.append_assoc], by omega⟩
  have hRTest : pairedRound r0 r1 true tTest =
      (tDec, false, csR.length + csL.length + as.length + 5) := by
    have hR := pairedRound_actTest_flip (M := M) side false csR
    let pMid := decide (countActiveCells csR % 2 = 1)
    have hsepR : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid [some (.SepRTest side)] =
        ([some (.SepRDec side)], pMid, 1) := by cases pMid <;> simp
    have ha0 : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid [some (.aTest side)] =
        ([some (.aDec side)], pMid, 1) := by cases pMid <;> simp
    have hrep := pairedRound_replicate_const (M := M) pMid (.aPTest side) (.aPDec side)
      (as.length - 1) (by cases pMid <;> rfl)
    have hsepL : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid [some (.SepLTest side)] =
        ([some (.SepLDec side)], pMid, 1) := by cases pMid <;> simp
    have hL := pairedRound_actTest_flip (M := M) side pMid csL
    have hp_end : xor pMid (decide (countActiveCells csL % 2 = 1)) = false := by
      rw [countActiveCells_append] at hcntC
      simp only [pMid]
      by_cases h1 : countActiveCells csR % 2 = 1 <;>
        by_cases h2 : countActiveCells csL % 2 = 1 <;> simp [h1, h2] <;> omega
    have ha_cons : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid
        (some (.aTest side) :: List.replicate (as.length - 1) (some (.aPTest side))) =
        (some (.aDec side) :: List.replicate (as.length -
          1) (some (.aPDec side)), pMid, as.length) := by
      rw [← List.singleton_append, pairedRound_append, ha0, hrep]
      simp only [List.singleton_append, Prod.mk.injEq, true_and]; omega
    have hsteps_none : (countActiveCells csR + 1) / 2 +
        (countActiveCells csL + (if pMid then 0 else 1)) / 2 = 1 := by
      rw [countActiveCells_append] at hcntC
      simp only [pMid]
      by_cases h1 : countActiveCells csR % 2 = 1 <;> simp [h1] <;> omega
    dsimp only [r0, r1]
    have hpMid : decide (countActiveCells csR % 2 = 1) = pMid := rfl
    simp only [tTest, pairedRound_append, pairedRound_cons_some_true, pairedRound_cons_none_true,
      pairedRound_cons_some_false, pairedRound_nil, hR, Bool.false_xor, hpMid, Bool.false_eq_true,
      ↓reduceIte, hsepR, ha_cons, hsepL, hL, hp_end, List.append_nil,
      Prod.mk.injEq, true_and]
    exact ⟨by simp [tDec, List.append_assoc], by omega⟩
  have hRDec : pairedRound r0 r1 false tDec =
      (halveToks side qn w false (csR.map fun c => (true, c.2)) (csL.map fun c => (true, c.2))
        (List.replicate (2 * as.length) true), false, csR.length + csL.length + as.length + 4) := by
    have hR := pairedRound_cells_const (M := M)
      (fun c : Bool × Bool => if c.1 then .ActDec side c.2 else .PassDec side c.2)
      (fun c : Bool × Bool => .Act side c.2) false csR (fun c _ => by cases c.1 <;> rfl)
    have hL := pairedRound_cells_const (M := M)
      (fun c : Bool × Bool => if c.1 then .ActDec side c.2 else .PassDec side c.2)
      (fun c : Bool × Bool => .Act side c.2) false csL (fun c _ => by cases c.1 <;> rfl)
    have hrep := hrep2_round (.aPDec side) (.aAct side) (as.length - 1) rfl
    have ha_eq : [some (TMSym.aAct (Q := M.numStates) side), some (.aAct side)] ++
        List.replicate (2 * (as.length - 1)) (some (.aAct side)) =
        (List.replicate (2 * as.length) true).map (fun act =>
          some (if act then TMSym.aAct side else .aPass side)) := by
      rw [List.map_replicate]
      have : 2 * as.length = 2 * (as.length - 1) + 2 := by omega
      rw [this]; simp [List.replicate_succ]
    dsimp only [r0, r1]
    simp only [tDec, pairedRound_append, pairedRound_cons_some_false, pairedRound_nil,
      hR, hrep, hL, List.append_nil, List.cons_append, Prod.mk.injEq, true_and]
    refine ⟨?_, by omega⟩
    simp only [halveToks, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.map_map,
      Function.comp_def, ← ha_eq, List.append_assoc]; simp
  have hmemB2 : ∀ s, some s ∈ tB2 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tB2, as', hzip_as, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_replicate] at hs
    rcases hs with (((((h | h) | ⟨c, _, h⟩) | h) | (h | ⟨_, h⟩)) | h) | ⟨c, _, h⟩ <;>
      ((injection h with h; try split_ifs at h) <;> (subst h; exact ⟨by simp, fun _ _ => by simp⟩))
  have hmemTest : ∀ s, some s ∈ tTest → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tTest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_replicate] at hs
    rcases hs with (((((h | h | h) | ⟨c, _, h⟩) | h) | (h | ⟨_, h⟩)) | h) | ⟨c, _, h⟩ <;>
      first
      | (injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩)
      | exact absurd h (by simp)
      | (cases hc1 : c.1 <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          Option.some.injEq, List.not_mem_nil, or_false, reduceCtorEq] at h <;>
          (subst h; exact ⟨by simp, fun _ _ => by simp⟩))
  have hmemDec : ∀ s, some s ∈ tDec → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tDec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_replicate] at hs
    rcases hs with (((((h | h) | ⟨c, _, h⟩) | h) | (h | ⟨_, h⟩)) | h) | ⟨c, _, h⟩ <;>
      ((injection h with h; try split_ifs at h) <;> (subst h; exact ⟨by simp, fun _ _ => by simp⟩))
  have hDB2 := detPath_of_round (M := M) tB2 tTest true true _ hRB2 hmemB2 (by
    simp only [tB2]
    exact pairedSafe_head M.hpos true (.CtrlB2 side qn) _ (by simp) (by simp))
  have hDTest := detPath_of_round (M := M) tTest tDec true false _ hRTest hmemTest (by
    simp only [tTest, List.cons_append]
    exact pairedSafe_head M.hpos true (.CtrlTest side qn) _ (by simp) (by simp))
  have hDDec := detPath_of_round (M := M) tDec _ false false _ hRDec hmemDec (by
    simp only [tDec, List.cons_append]
    exact pairedSafe_head M.hpos false (.CtrlDec side qn) _ (by simp) (by simp))
  refine ⟨_, ?_, ((hDAB.trans hDB2).trans hDTest).trans (by simpa using hDDec)⟩
  omega

/-- Generic `Fin`-stage token descriptor for the `SendA`/`SendB` state-transfer loop. -/
private inductive FinBase : Type
  | cell (b : Bool)
  | sepR
  | a
  | sepL

private def FinBase.toFinA {Q : ℕ} : FinBase → TMSym Q
  | .cell b => .CellFin b
  | .sepR => .SepRFin
  | .a => .aFin
  | .sepL => .SepLFin

private def FinBase.toFinB {Q : ℕ} : FinBase → TMSym Q
  | .cell b => .CellFinB b
  | .sepR => .SepRFinB
  | .a => .aFinB
  | .sepL => .SepLFinB

private def FinBase.toIdle {Q : ℕ} : FinBase → TMSym Q
  | .cell b => .Cell b
  | .sepR => .SepR
  | .a => .a
  | .sepL => .SepL

/-- `SendA`/`SendB` state-transfer loop + final idle rotation: transfers target state `qn`
to the unique `RecvHeadA 0 c'` and rotates `pre` to the back, reaching `Head qn c' :: post ++ pre`
at parity `false` in `≤ (2 * M.numStates + 2) * (pre.length + post.length + 3)` steps. -/
private theorem send_and_rotate_detPath (M : BinaryNTM) (qn : Fin M.numStates) (c' : Bool)
    (pre post : List FinBase) :
    let initHdr : List (PairedToken (TMSym M.numStates)) :=
      if qn.val = 0 then [some .SendZero, none] else [some (.SendA qn)]
    ∃ s ≤ (2 * M.numStates + 2) * (pre.length + post.length + 3),
      DetPath (tmTagSystem M) s
        (tailIf true (encodeTokens (initHdr ++
          pre.map (fun x => some x.toFinA) ++ [some (.RecvHeadA ⟨0, M.hpos⟩ c')] ++
          post.map (fun x => some x.toFinA))))
        (encodeTokens ([some (.Head qn c')] ++
          post.map (fun x => some x.toIdle) ++ pre.map (fun x => some x.toIdle))) := by
  dsimp only
  let r0 := tmR0 M.hpos
  let r1 := tmR1 M.hpos
  have hrot := detPath_rotate_idle (T := tmTagSystem M)
    (pre.map fun x => some x.toIdle)
    ([some (.Head qn c')] ++ post.map (fun x => some x.toIdle))
    (by
      intro tok htok
      rw [List.mem_map] at htok
      obtain ⟨x, -, rfl⟩ := htok
      exact ⟨x.toIdle, rfl, by cases x <;> rfl⟩)
  have hmemA : ∀ (xs : List FinBase) (s : TMSym M.numStates),
      some s ∈ xs.map (fun x => some x.toFinA) → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro xs s hs; rw [List.mem_map] at hs; obtain ⟨x, -, h⟩ := hs
    injection h with h; subst h
    cases x <;> exact ⟨by simp [FinBase.toFinA], fun _ _ => by simp [FinBase.toFinA]⟩
  have hmemB : ∀ (xs : List FinBase) (s : TMSym M.numStates),
      some s ∈ xs.map (fun x => some x.toFinB) → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro xs s hs; rw [List.mem_map] at hs; obtain ⟨x, -, h⟩ := hs
    injection h with h; subst h
    cases x <;> exact ⟨by simp [FinBase.toFinB], fun _ _ => by simp [FinBase.toFinB]⟩
  by_cases hq0 : qn.val = 0
  · have hqeq : qn = ⟨0, M.hpos⟩ := Fin.ext hq0
    subst hqeq
    let t0 : List (PairedToken (TMSym M.numStates)) :=
      [some .SendZero, none] ++ pre.map (fun x => some x.toFinA) ++
      [some (.RecvHeadA ⟨0, M.hpos⟩ c')] ++ post.map (fun x => some x.toFinA)
    have hR : pairedRound r0 r1 true t0 =
        (pre.map (fun x => some x.toIdle) ++ [some (.Head ⟨0, M.hpos⟩ c')] ++
          post.map (fun x => some x.toIdle), false, pre.length + post.length + 2) := by
      have hpre := pairedRound_cells_const (M := M) FinBase.toFinA FinBase.toIdle false pre
        (fun x _ => by cases x <;> rfl)
      have hpost := pairedRound_cells_const (M := M) FinBase.toFinA FinBase.toIdle false post
        (fun x _ => by cases x <;> rfl)
      dsimp only [r0, r1]
      simp only [t0, pairedRound_append, pairedRound_cons_some_true, pairedRound_cons_none_true,
        pairedRound_cons_some_false, pairedRound_nil, hpre, hpost,
        List.append_nil, Prod.mk.injEq, true_and]
      exact ⟨by simp, by omega⟩
    have hD := detPath_of_round (M := M) t0 _ true false _ hR (by
      intro s hs
      simp only [t0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (((h | h) | h) | h) | h
      · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
      · exact absurd h (by simp)
      · exact hmemA pre s h
      · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
      · exact hmemA post s h) (by
      simp only [t0, List.cons_append, List.nil_append, pairedSafe_cons_some_true,
        pairedSafe_cons_none_true]
      refine ⟨by simp, ?_⟩
      cases pre with
      | nil => simp [pairedSafe_cons_some_false, pairedSafe_true]
      | cons x xs =>
        simp only [List.map_cons, List.cons_append, pairedSafe_cons_some_false]
        have hne : (tmR0 M.hpos x.toFinA).isEmpty = false := by cases x <;> rfl
        simp only [hne, Bool.not_false, Bool.or_true]
        exact pairedSafe_true (tmR0 M.hpos) (tmR1 M.hpos) false _)
    simp only [↓reduceIte]
    have hD' : DetPath (tmTagSystem M) (pre.length + post.length + 2)
        (tailIf true (encodeTokens t0))
        (encodeTokens (pre.map (fun x => some x.toIdle) ++
          ([some (.Head ⟨0, M.hpos⟩ c')] ++ post.map (fun x => some x.toIdle)))) := by
      simpa [List.append_assoc] using hD
    have hcomb := hD'.trans hrot
    refine ⟨_, ?_, by simpa [t0, List.append_assoc] using hcomb⟩
    have hMpos := M.hpos
    have : 2 * (pre.length + post.length + 3) ≤
      (2 * M.numStates + 2) * (pre.length + post.length + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · -- qn.val ≥ 1: induct on remaining increments `k ≥ 1` with `j + k = qn.val`
    have hloop : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hklt : k < M.numStates) (j : Fin M.numStates),
        j.val + k = qn.val →
        ∃ s ≤ (2 * k) * (pre.length + post.length + 2),
          DetPath (tmTagSystem M) s
            (tailIf true (encodeTokens ([some (.SendA ⟨k, hklt⟩)] ++
              pre.map (fun x => some x.toFinA) ++ [some (.RecvHeadA j c')] ++
              post.map (fun x => some x.toFinA))))
            (encodeTokens (pre.map (fun x => some x.toIdle) ++ [some (.Head qn c')] ++
              post.map (fun x => some x.toIdle))) := by
      intro k
      induction k with
      | zero => intro hk1; omega
      | succ k ih =>
        intro _ hklt j hj
        by_cases hk0 : k = 0
        · subst hk0
          let t1 : List (PairedToken (TMSym M.numStates)) :=
            [some (.SendA ⟨1, hklt⟩)] ++ pre.map (fun x => some x.toFinA) ++
            [some (.RecvHeadA j c')] ++ post.map (fun x => some x.toFinA)
          let t2 : List (PairedToken (TMSym M.numStates)) :=
            [some .SendLast, none] ++ pre.map (fun x => some x.toFinB) ++
            [some (.RecvHeadB j c')] ++ post.map (fun x => some x.toFinB)
          have hR1 : pairedRound r0 r1 true t1 = (t2, true, pre.length + post.length + 2) := by
            have hpre := pairedRound_cells_const (M := M) FinBase.toFinA FinBase.toFinB true pre
              (fun x _ => by cases x <;> rfl)
            have hpost := pairedRound_cells_const (M := M) FinBase.toFinA FinBase.toFinB true post
              (fun x _ => by cases x <;> rfl)
            dsimp only [r0, r1]
            simp only [t1, pairedRound_append, pairedRound_cons_some_true, pairedRound_nil,
              hpre, hpost, List.append_nil, Prod.mk.injEq, true_and]
            exact ⟨by simp [t2, List.append_assoc], by omega⟩
          have hqn_eq : (⟨(j.val + 1) % M.numStates, Nat.mod_lt _ M.hpos⟩ : Fin M.numStates) = qn :=
            Fin.ext (by dsimp only; rw [hj, Nat.mod_eq_of_lt qn.isLt])
          have hR2 : pairedRound r0 r1 true t2 =
              (pre.map (fun x => some x.toIdle) ++ [some (.Head qn c')] ++
                post.map (fun x => some x.toIdle), false, pre.length + post.length + 2) := by
            have hpre := pairedRound_cells_const (M := M) FinBase.toFinB FinBase.toIdle false pre
              (fun x _ => by cases x <;> rfl)
            have hpost := pairedRound_cells_const (M := M) FinBase.toFinB FinBase.toIdle false post
              (fun x _ => by cases x <;> rfl)
            dsimp only [r0, r1]
            simp only [t2, pairedRound_append, pairedRound_cons_some_true,
              pairedRound_cons_none_true, pairedRound_cons_some_false, pairedRound_nil,
              hpre, hpost, List.append_nil, Prod.mk.injEq, true_and]
            exact ⟨by simp [hqn_eq], by omega⟩
          have hD1 := detPath_of_round (M := M) t1 t2 true true _ hR1 (by
            intro s hs; simp only [t1, List.mem_append, List.mem_singleton] at hs
            rcases hs with ((h | h) | h) | h
            · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
            · exact hmemA pre s h
            · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
            · exact hmemA post s h) (by
            simp only [t1, List.cons_append]
            exact pairedSafe_head M.hpos true (.SendA ⟨1, hklt⟩) _ (by simp) (by simp))
          have hD2 := detPath_of_round (M := M) t2 _ true false _ hR2 (by
            intro s hs
            simp only [t2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with (((h | h) | h) | h) | h
            · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
            · exact absurd h (by simp)
            · exact hmemB pre s h
            · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
            · exact hmemB post s h) (by
            simp only [t2, List.cons_append, List.nil_append, pairedSafe_cons_some_true,
              pairedSafe_cons_none_true]
            refine ⟨by simp, ?_⟩
            cases pre with
            | nil => simp [pairedSafe_cons_some_false, pairedSafe_true]
            | cons x xs =>
              simp only [List.map_cons, List.cons_append, pairedSafe_cons_some_false]
              have hne : (tmR0 M.hpos x.toFinB).isEmpty = false := by cases x <;> rfl
              simp only [hne, Bool.not_false, Bool.or_true]
              exact pairedSafe_true (tmR0 M.hpos) (tmR1 M.hpos) false _)
          refine ⟨_, ?_, hD1.trans (by simpa using hD2)⟩
          omega
        · let j' : Fin M.numStates := ⟨(j.val + 1) % M.numStates, Nat.mod_lt _ M.hpos⟩
          have hj'_val : j'.val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          let t1 : List (PairedToken (TMSym M.numStates)) :=
            [some (.SendA ⟨k + 1, hklt⟩)] ++ pre.map (fun x => some x.toFinA) ++
            [some (.RecvHeadA j c')] ++ post.map (fun x => some x.toFinA)
          let t2 : List (PairedToken (TMSym M.numStates)) :=
            [some (.SendB ⟨k, by omega⟩)] ++ pre.map (fun x => some x.toFinB) ++
            [some (.RecvHeadB j c')] ++ post.map (fun x => some x.toFinB)
          let t3 : List (PairedToken (TMSym M.numStates)) :=
            [some (.SendA ⟨k, by omega⟩)] ++ pre.map (fun x => some x.toFinA) ++
            [some (.RecvHeadA j' c')] ++ post.map (fun x => some x.toFinA)
          have hne0 : k ≠ 0 := by omega
          have hR1 : pairedRound r0 r1 true t1 = (t2, true, pre.length + post.length + 2) := by
            have hpre := pairedRound_cells_const (M := M) FinBase.toFinA FinBase.toFinB true pre
              (fun x _ => by cases x <;> rfl)
            have hpost := pairedRound_cells_const (M := M) FinBase.toFinA FinBase.toFinB true post
              (fun x _ => by cases x <;> rfl)
            dsimp only [r0, r1]
            simp only [t1, pairedRound_append, pairedRound_cons_some_true, pairedRound_nil,
              hpre, hpost, List.append_nil, Prod.mk.injEq, true_and]
            exact ⟨by simp [t2, hne0, List.append_assoc], by omega⟩
          have hR2 : pairedRound r0 r1 true t2 = (t3, true, pre.length + post.length + 2) := by
            have hpre := pairedRound_cells_const (M := M) FinBase.toFinB FinBase.toFinA true pre
              (fun x _ => by cases x <;> rfl)
            have hpost := pairedRound_cells_const (M := M) FinBase.toFinB FinBase.toFinA true post
              (fun x _ => by cases x <;> rfl)
            dsimp only [r0, r1]
            simp only [t2, pairedRound_append, pairedRound_cons_some_true, pairedRound_nil,
              hpre, hpost, List.append_nil, Prod.mk.injEq, true_and]
            exact ⟨by simp [t3, j', List.append_assoc], by omega⟩
          have hD1 := detPath_of_round (M := M) t1 t2 true true _ hR1 (by
            intro s hs; simp only [t1, List.mem_append, List.mem_singleton] at hs
            rcases hs with ((h | h) | h) | h
            · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
            · exact hmemA pre s h
            · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
            · exact hmemA post s h) (by
            simp only [t1, List.cons_append]
            exact pairedSafe_head M.hpos true (.SendA ⟨k + 1, hklt⟩) _ (by simp)
              (by simp [hk0]))
          have hD2 := detPath_of_round (M := M) t2 t3 true true _ hR2 (by
            intro s hs; simp only [t2, List.mem_append, List.mem_singleton] at hs
            rcases hs with ((h | h) | h) | h
            · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
            · exact hmemB pre s h
            · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
            · exact hmemB post s h) (by
            simp only [t2, List.cons_append]
            exact pairedSafe_head M.hpos true (.SendB ⟨k, by omega⟩) _ (by simp) (by simp))
          obtain ⟨s_rest, hs_rest, hD_rest⟩ := ih (by omega) (by omega) j' (by omega)
          refine ⟨_, ?_, (hD1.trans hD2).trans hD_rest⟩
          have hmul : 2 * (k + 1) * (pre.length + post.length + 2) =
              2 * k * (pre.length + post.length + 2) + 2 * (pre.length + post.length + 2) := by ring
          omega
    obtain ⟨s_loop, hs_loop, hD_loop⟩ := hloop qn.val (by omega) qn.isLt ⟨0, M.hpos⟩ (by simp)
    simp only [hq0, ↓reduceIte]
    have hD_loop' : DetPath (tmTagSystem M) s_loop
        (tailIf true (encodeTokens ([some (.SendA qn)] ++
          pre.map (fun x => some x.toFinA) ++ [some (.RecvHeadA ⟨0, M.hpos⟩ c')] ++
          post.map (fun x => some x.toFinA))))
        (encodeTokens (pre.map (fun x => some x.toIdle) ++
          ([some (.Head qn c')] ++ post.map (fun x => some x.toIdle)))) := by
      simpa [List.append_assoc] using hD_loop
    have hcomb := hD_loop'.trans hrot
    refine ⟨_, ?_, by simpa [List.append_assoc] using hcomb⟩
    have hle1 : 2 * qn.val * (pre.length + post.length + 2) ≤
        2 * M.numStates * (pre.length + post.length + 3) := by
      exact Nat.mul_le_mul (by omega) (by omega)
    have hmul : (2 * M.numStates + 2) * (pre.length + post.length + 3) =
        2 * M.numStates * (pre.length + post.length + 3) + 2 * (pre.length + post.length + 3) := by
          ring
    omega

/-- Commit when `countTrue as = 1` and `countActiveCells (csR ++ csL) = 1`, for either Right
(`side = false`, unique active cell is head of `csR`) or Left (`side = true`, unique active cell
is last of `csL`), reaching the target `idleTokens` via `send_and_rotate_detPath`. -/
theorem halving_test_commit (M : BinaryNTM) (side : Bool) (qn : Fin M.numStates) (w : Bool)
    (pIn : Bool) (csR csL : List (Bool × Bool)) (as : List Bool)
    (hcntA : countTrue as = 1) (hhdA : as.headD false = true)
    (hcntC : countActiveCells (csR ++ csL) = 1)
    (htarget :
      (side = false → ∃ r1 restR, csR = (true, r1) :: restR) ∧
      (side = true → ∃ prefL lLast, csL = prefL ++ [(true, lLast)])) :
    ∃ s ≤ (2 * M.numStates + 8) * (csR.length + csL.length + as.length + 6),
      match side with
      | false =>
          DetPath (tmTagSystem M) s
            (tailIf pIn (encodeTokens (halveToks false qn w pIn csR csL as)))
            (encodeTokens (idleTokens qn (csR.headD (false, false)).2
              (csR.tail.map Prod.snd) (csL.map Prod.snd ++ [w]) as.length))
      | true =>
          DetPath (tmTagSystem M) s
            (tailIf pIn (encodeTokens (halveToks true qn w pIn csR csL as)))
            (encodeTokens (idleTokens qn ((csL.getLastD (false, false)).2)
              (w :: csR.map Prod.snd) (csL.dropLast.map Prod.snd) as.length)) := by
  let r0 := tmR0 M.hpos
  let r1 := tmR1 M.hpos
  obtain ⟨sAB, hsAB, hDAB⟩ := halving_AB_detPath M side qn w pIn csR csL as
  have hpM : decide (countTrue as % 2 = 1) = true := by rw [hcntA]; rfl
  rw [hpM] at hDAB
  have has_eq := eq_cons_replicate_false hcntA hhdA
  have has_pos : 1 ≤ as.length := by rw [has_eq]; simp
  let as' := halveFlagsAux true false as
  have hzip_as := zip_halveFlags_single (Q := M.numStates) side has_eq
  let tB2 : List (PairedToken (TMSym M.numStates)) := halveB2Toks side qn w csR csL as as'
  let tTest : List (PairedToken (TMSym M.numStates)) :=
    [some (.CtrlTest side qn), none, some (.NewCellTest side w)] ++
    csR.flatMap (fun c => if c.1 then [some (.ActTest side c.2),
      none] else [some (.PassTest side c.2)]) ++
    [some (.SepRTest side)] ++
    (some (.aTest side) :: List.replicate (as.length - 1) (some (.aPTest side))) ++
    [some (.SepLTest side)] ++
    csL.flatMap (fun c => if c.1 then [some (.ActTest side c.2),
      none] else [some (.PassTest side c.2)])
  let tDec : List (PairedToken (TMSym M.numStates)) :=
    [some (.CtrlDec side qn), some (.NewCellDec side w)] ++
    csR.map (fun c => some (if c.1 then .ActDec side c.2 else .PassDec side c.2)) ++
    [some (.SepRDec side)] ++
    (some (.aDec side) :: List.replicate (as.length - 1) (some (.aPDec side))) ++
    [some (.SepLDec side)] ++
    csL.map (fun c => some (if c.1 then .ActDec side c.2 else .PassDec side c.2))
  have hRB2 : pairedRound r0 r1 true tB2 =
    (tTest, true, csR.length + csL.length + as.length + 4) := by
    have hR := pairedRound_map_const (tmR0 M.hpos) (tmR1 M.hpos)
      (fun c : Bool × Bool => if c.1 then TMSym.ActB2 side c.2 else .PassB2 side c.2)
      (fun c : Bool × Bool => if c.1 then [some (.ActTest side c.2),
        none] else [some (.PassTest side c.2)])
      true csR (fun c _ => by cases c.1 <;> rfl)
    have hL := pairedRound_map_const (tmR0 M.hpos) (tmR1 M.hpos)
      (fun c : Bool × Bool => if c.1 then TMSym.ActB2 side c.2 else .PassB2 side c.2)
      (fun c : Bool × Bool => if c.1 then [some (.ActTest side c.2),
        none] else [some (.PassTest side c.2)])
      true csL (fun c _ => by cases c.1 <;> rfl)
    have hrep := pairedRound_replicate_const (M := M) true (.aPB2 side) (.aPTest side)
      (as.length - 1) rfl
    dsimp only [r0, r1]
    simp only [tB2, as', hzip_as, pairedRound_append, pairedRound_cons_some_true, pairedRound_nil,
      hR, hrep, hL, List.append_nil, List.cons_append, Prod.mk.injEq, true_and]
    exact ⟨by simp [tTest, List.append_assoc], by omega⟩
  have hRTest : pairedRound r0 r1 true tTest =
      (tDec, true, csR.length + csL.length + as.length + 5) := by
    have hR := pairedRound_actTest_flip (M := M) side false csR
    let pMid := decide (countActiveCells csR % 2 = 1)
    have hsepR : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid [some (.SepRTest side)] =
        ([some (.SepRDec side)], pMid, 1) := by cases pMid <;> simp
    have ha0 : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid [some (.aTest side)] =
        ([some (.aDec side)], pMid, 1) := by cases pMid <;> simp
    have hrep := pairedRound_replicate_const (M := M) pMid (.aPTest side) (.aPDec side)
      (as.length - 1) (by cases pMid <;> rfl)
    have hsepL : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid [some (.SepLTest side)] =
        ([some (.SepLDec side)], pMid, 1) := by cases pMid <;> simp
    have hL := pairedRound_actTest_flip (M := M) side pMid csL
    have hp_end : xor pMid (decide (countActiveCells csL % 2 = 1)) = true := by
      rw [countActiveCells_append] at hcntC
      simp only [pMid]
      by_cases h1 : countActiveCells csR % 2 = 1 <;>
        by_cases h2 : countActiveCells csL % 2 = 1 <;> simp [h1, h2] <;> omega
    have ha_cons : pairedRound (tmR0 M.hpos) (tmR1 M.hpos) pMid
        (some (.aTest side) :: List.replicate (as.length - 1) (some (.aPTest side))) =
        (some (.aDec side) :: List.replicate (as.length -
          1) (some (.aPDec side)), pMid, as.length) := by
      rw [← List.singleton_append, pairedRound_append, ha0, hrep]
      simp only [List.singleton_append, Prod.mk.injEq, true_and]; omega
    have hsteps_none : (countActiveCells csR + 1) / 2 +
        (countActiveCells csL + (if pMid then 0 else 1)) / 2 = 1 := by
      rw [countActiveCells_append] at hcntC
      simp only [pMid]
      by_cases h1 : countActiveCells csR % 2 = 1 <;> simp [h1] <;> omega
    dsimp only [r0, r1]
    have hpMid : decide (countActiveCells csR % 2 = 1) = pMid := rfl
    simp only [tTest, pairedRound_append, pairedRound_cons_some_true, pairedRound_cons_none_true,
      pairedRound_cons_some_false, pairedRound_nil, hR, Bool.false_xor, hpMid, Bool.false_eq_true,
      ↓reduceIte, hsepR, ha_cons, hsepL, hL, hp_end, List.append_nil,
      Prod.mk.injEq, true_and]
    exact ⟨by simp [tDec, List.append_assoc], by omega⟩
  let initHdr : List (PairedToken (TMSym M.numStates)) :=
    if qn.val = 0 then [some .SendZero, none] else [some (.SendA qn)]
  let tFin : List (PairedToken (TMSym M.numStates)) :=
    initHdr ++ [some (.CellFin w)] ++
    csR.map (fun c => some (if c.1 then .RecvHeadA ⟨0, M.hpos⟩ c.2 else .CellFin c.2)) ++
    [some .SepRFin] ++ List.replicate as.length (some .aFin) ++ [some .SepLFin] ++
    csL.map (fun c => some (if c.1 then .RecvHeadA ⟨0, M.hpos⟩ c.2 else .CellFin c.2))
  have hRDec : pairedRound r0 r1 true tDec =
    (tFin, true, csR.length + csL.length + as.length + 4) := by
    have hR := pairedRound_cells_const (M := M)
      (fun c : Bool × Bool => if c.1 then .ActDec side c.2 else .PassDec side c.2)
      (fun c : Bool × Bool => if c.1 then .RecvHeadA ⟨0, M.hpos⟩ c.2 else .CellFin c.2)
      true csR (fun c _ => by cases c.1 <;> rfl)
    have hL := pairedRound_cells_const (M := M)
      (fun c : Bool × Bool => if c.1 then .ActDec side c.2 else .PassDec side c.2)
      (fun c : Bool × Bool => if c.1 then .RecvHeadA ⟨0, M.hpos⟩ c.2 else .CellFin c.2)
      true csL (fun c _ => by cases c.1 <;> rfl)
    have hrep := pairedRound_replicate_const (M := M) true (.aPDec side) .aFin (as.length - 1) rfl
    have ha_eq : some (TMSym.aFin (Q := M.numStates)) ::
        List.replicate (as.length - 1) (some .aFin) = List.replicate as.length (some .aFin) := by
      have : as.length = (as.length - 1) + 1 := by omega
      conv_rhs => rw [this, List.replicate_succ]
    dsimp only [r0, r1]
    simp only [tDec, pairedRound_append, pairedRound_cons_some_true, pairedRound_nil,
      hR, hrep, hL, List.append_nil, List.cons_append, Prod.mk.injEq, true_and]
    exact ⟨by simp [tFin, initHdr, ← ha_eq, List.append_assoc], by omega⟩
  have hmemB2 : ∀ s, some s ∈ tB2 → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tB2, as', hzip_as, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_replicate] at hs
    rcases hs with (((((h | h) | ⟨c, _, h⟩) | h) | (h | ⟨_, h⟩)) | h) | ⟨c, _, h⟩ <;>
      ((injection h with h; try split_ifs at h) <;> (subst h; exact ⟨by simp, fun _ _ => by simp⟩))
  have hmemTest : ∀ s, some s ∈ tTest → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tTest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_replicate] at hs
    rcases hs with (((((h | h | h) | ⟨c, _, h⟩) | h) | (h | ⟨_, h⟩)) | h) | ⟨c, _, h⟩ <;>
      first
      | (injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩)
      | exact absurd h (by simp)
      | (cases hc1 : c.1 <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          Option.some.injEq, List.not_mem_nil, or_false, reduceCtorEq] at h <;>
          (subst h; exact ⟨by simp, fun _ _ => by simp⟩))
  have hmemDec : ∀ s, some s ∈ tDec → s ≠ .HaltHead ∧ ∀ q c, s ≠ .Head q c := by
    intro s hs
    simp only [tDec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_replicate] at hs
    rcases hs with (((((h | h) | ⟨c, _, h⟩) | h) | (h | ⟨_, h⟩)) | h) | ⟨c, _, h⟩ <;>
      ((injection h with h; try split_ifs at h) <;> (subst h; exact ⟨by simp, fun _ _ => by simp⟩))
  have hDB2 := detPath_of_round (M := M) tB2 tTest true true _ hRB2 hmemB2 (by
    simp only [tB2]
    exact pairedSafe_head M.hpos true (.CtrlB2 side qn) _ (by simp) (by simp))
  have hDTest := detPath_of_round (M := M) tTest tDec true true _ hRTest hmemTest (by
    simp only [tTest, List.cons_append]
    exact pairedSafe_head M.hpos true (.CtrlTest side qn) _ (by simp) (by simp))
  have hDDec := detPath_of_round (M := M) tDec tFin true true _ hRDec hmemDec (by
    simp only [tDec, List.cons_append]
    exact pairedSafe_head M.hpos true (.CtrlDec side qn) _ (by simp)
      (by by_cases hq : qn.val = 0 <;> cases side <;> simp [hq]))
  have hDpre := ((hDAB.trans hDB2).trans hDTest).trans hDDec
  have hall_false : ∀ (xs : List (Bool × Bool)), countActiveCells xs = 0 →
      xs.map (fun c => some (if c.1 then TMSym.RecvHeadA ⟨0, M.hpos⟩ c.2 else .CellFin c.2)) =
      (xs.map fun c => FinBase.cell c.2).map (fun x => some x.toFinA) := by
    intro xs h0
    induction xs with
    | nil => rfl
    | cons c xs ih =>
      rcases c with ⟨act, b⟩
      cases act with
      | false =>
        simp only [countActiveCells, List.map_cons, countTrue_cons, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add] at h0
        simp [FinBase.toFinA, ih h0]
      | true =>
        simp [countActiveCells, countTrue_cons] at h0
  cases side with
  | false =>
    obtain ⟨r1, restR, hcsR⟩ := htarget.1 rfl
    have h0_rest : countActiveCells restR = 0 ∧ countActiveCells csL = 0 := by
      rw [hcsR, List.cons_append, countActiveCells, List.map_cons, countTrue_cons] at hcntC
      simp only [↓reduceIte] at hcntC
      have : countActiveCells (restR ++ csL) = 0 := by
        unfold countActiveCells; omega
      rw [countActiveCells_append] at this; omega
    let pre : List FinBase := [.cell w]
    let post : List FinBase :=
      (restR.map fun c => .cell c.2) ++ [.sepR] ++ List.replicate as.length .a ++ [.sepL] ++
      (csL.map fun c => .cell c.2)
    obtain ⟨sSend, hsSend, hDSend⟩ := send_and_rotate_detPath M qn r1 pre post
    have htFin_eq : tFin = initHdr ++ pre.map (fun x => some x.toFinA) ++
        [some (.RecvHeadA ⟨0, M.hpos⟩ r1)] ++ post.map (fun x => some x.toFinA) := by
      simp only [tFin, hcsR, List.map_cons, List.map_nil, ↓reduceIte, hall_false restR h0_rest.1,
        hall_false csL h0_rest.2, pre, post, List.map_append, List.map_replicate,
        FinBase.toFinA, List.append_assoc, List.cons_append, List.nil_append]
    have hidle_eq : [some (.Head qn r1)] ++ post.map (fun x => some x.toIdle) ++
        pre.map (fun x => some x.toIdle) =
        idleTokens qn (csR.headD (false, false)).2
          (csR.tail.map Prod.snd) (csL.map Prod.snd ++ [w]) as.length := by
      simp only [hcsR, List.headD_cons, List.tail_cons, idleTokens_val, pre, post, List.map_append,
        List.map_map, List.map_replicate, Function.comp_def, FinBase.toIdle, List.append_assoc,
        List.map_cons, List.map_nil]
    rw [htFin_eq] at hDpre
    rw [hidle_eq] at hDSend
    refine ⟨_, ?_, hDpre.trans hDSend⟩
    have hplen : pre.length + post.length + 3 ≤ csR.length + csL.length + as.length + 6 := by
      simp [pre, post, hcsR]; omega
    have h1 := Nat.mul_le_mul_left (2 * M.numStates + 2) hplen
    have h2 : (2 * M.numStates + 8) * (csR.length + csL.length + as.length + 6) =
        (2 * M.numStates + 2) * (csR.length + csL.length + as.length + 6) +
        6 * (csR.length + csL.length + as.length + 6) := by ring
    omega
  | true =>
    obtain ⟨prefL, lLast, hcsL⟩ := htarget.2 rfl
    have h0_rest : countActiveCells csR = 0 ∧ countActiveCells prefL = 0 := by
      rw [countActiveCells_append, hcsL, countActiveCells_append] at hcntC
      simp only [countActiveCells, List.map_cons, List.map_nil, countTrue_cons, countTrue_nil,
        ↓reduceIte, Nat.add_zero] at hcntC
      unfold countActiveCells; omega
    let pre : List FinBase :=
      [.cell w] ++ (csR.map fun c => .cell c.2) ++ [.sepR] ++ List.replicate as.length .a ++
      [.sepL] ++ (prefL.map fun c => .cell c.2)
    let post : List FinBase := []
    obtain ⟨sSend, hsSend, hDSend⟩ := send_and_rotate_detPath M qn lLast pre post
    have htFin_eq : tFin = initHdr ++ pre.map (fun x => some x.toFinA) ++
        [some (.RecvHeadA ⟨0, M.hpos⟩ lLast)] ++ post.map (fun x => some x.toFinA) := by
      simp only [tFin, hcsL, List.map_append, List.map_cons, List.map_nil, ↓reduceIte,
        hall_false csR h0_rest.1, hall_false prefL h0_rest.2, pre, post, List.map_replicate,
        FinBase.toFinA, List.append_assoc, List.append_nil]
    have hidle_eq : [some (.Head qn lLast)] ++ post.map (fun x => some x.toIdle) ++
        pre.map (fun x => some x.toIdle) =
        idleTokens qn (csL.getLastD (false, false)).2
          (w :: csR.map Prod.snd) (csL.dropLast.map Prod.snd) as.length := by
      have hlast : csL.getLastD (false, false) = (true, lLast) := by
        rw [hcsL]; simp [List.getLastD_eq_getLast?]
      have hdrop : csL.dropLast = prefL := by rw [hcsL, List.dropLast_concat]
      simp only [hlast, hdrop, idleTokens_val, pre, post, List.map_append, List.map_map,
        List.map_replicate, Function.comp_def, FinBase.toIdle, List.append_assoc,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append]
    rw [htFin_eq] at hDpre
    rw [hidle_eq] at hDSend
    refine ⟨_, ?_, hDpre.trans hDSend⟩
    have hplen : pre.length + post.length + 3 ≤ csR.length + csL.length + as.length + 6 := by
      simp [pre, post, hcsL]; omega
    have h1 := Nat.mul_le_mul_left (2 * M.numStates + 2) hplen
    have h2 : (2 * M.numStates + 8) * (csR.length + csL.length + as.length + 6) =
        (2 * M.numStates + 2) * (csR.length + csL.length + as.length + 6) +
        6 * (csR.length + csL.length + as.length + 6) := by ring
    omega

theorem countActiveCells_val (cs : List (Bool × Bool)) :
    countActiveCells cs = countTrue (cs.map Prod.fst) := rfl
theorem halveToks_val {Q : ℕ} (side : Bool) (qn : Fin Q) (w pIn : Bool)
    (csR csL : List (Bool × Bool)) (as : List Bool) :
    halveToks side qn w pIn csR csL as =
      [some (.CtrlA side qn)] ++ (if pIn then [none] else []) ++ [some (.NewCell side w)] ++
      csR.map (fun p => some (if p.1 then .Act side p.2 else .Pass side p.2)) ++
      [some (.SepRAct side)] ++
      as.map (fun act => some (if act then .aAct side else .aPass side)) ++
      [some (.SepLAct side)] ++
      csL.map (fun p => some (if p.1 then .Act side p.2 else .Pass side p.2)) := rfl
end Papers.lipics_stacs_2019_20
