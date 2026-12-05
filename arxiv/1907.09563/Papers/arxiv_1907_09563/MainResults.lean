module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Gauwin, Anca Muscholl, Michael
   Raskin, "Minimization of visibly pushdown automata is NP-complete", arXiv:1907.09563,
   https://arxiv.org/abs/1907.09563, DOI: https://doi.org/10.23638/LMCS-16(1:14)2020. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1907_09563.ImmersionToVPA
public import Papers.arxiv_1907_09563.RepairedReductionPoly
public import Papers.arxiv_1907_09563.SourceSection3Audit
import CslibFrontier.Computability.Complexity.Problems.Coloring

/-!
# Main Results: NP-Completeness of `MinImmersion` and `MinVPA`

This module assembles the headline complexity theorems of Gauwin, Muscholl, and Raskin
("Minimization of visibly pushdown automata is NP-complete", `arXiv:1907.09563`):

* `minImmersion_npHard` and `minImmersion_npComplete` (Theorem at `main.tex:844-846`):
  `MinImmersion` is NP-complete, combining `MinImmersion_mem_NP` with the polynomial-time
  reduction `polyTimeReducible_threeColoring_minImmersion` from `ThreeColoring`.
* `minVPA_npHard` and `minVPA_npComplete` (Theorem `th:min`, `main.tex:322-324`):
  `MinVPA` is NP-complete, combining `MinVPA_mem_NP` with the polynomial-time reduction
  `prop_minImmersion_to_minVPA` from `MinImmersion`.
* Concrete non-degenerate YES and NO decision-problem witnesses for both `MinImmersion` and
  `MinVPA` based on Figure 1 (`L₁ = a⁺`, `L₂ = a*b`, minimal immersion size `3` and minimal
  DVPA size `5`).
-/

namespace Papers.arxiv_1907_09563

public section

/-! ### Headline NP-completeness theorems -/

/-- `MinImmersion` is NP-hard (Section 3, `main.tex:500-846`). -/
public theorem minImmersion_npHard :
    Cslib.Complexity.NPHard encMinImmersion MinImmersion :=
  Cslib.Complexity.ThreeColoring_npHard.trans polyTimeReducible_threeColoring_minImmersion

/-- Theorem (`main.tex:844-846`): `MinImmersion` is NP-complete. -/
public theorem minImmersion_npComplete :
    Cslib.Complexity.NPComplete encMinImmersion MinImmersion :=
  ⟨MinImmersion_mem_NP, minImmersion_npHard⟩

/-- `MinVPA` is NP-hard (Theorem `th:min`, `main.tex:322-334`). -/
public theorem minVPA_npHard :
    Cslib.Complexity.NPHard encMinVPA MinVPA :=
  minImmersion_npHard.trans prop_minImmersion_to_minVPA

/-- Theorem `th:min` (`main.tex:322-324`): `MinVPA` is NP-complete. -/
public theorem minVPA_npComplete :
    Cslib.Complexity.NPComplete encMinVPA MinVPA :=
  ⟨MinVPA_mem_NP, minVPA_npHard⟩

/-! ### Non-degenerate YES and NO witnesses for `MinImmersion` and `MinVPA` (Figure 1) -/

/-- Concrete 2-state `FinDFA` for `a⁺` (`0⁺`) from Figure 1 (`main.tex:365-437`). -/
@[expose]
public def fig1FinDFA1 : FinDFA :=
  { numAlpha := 2
    numStates := 2
    init := 0
    accept := [1]
    trans := [(0, 0, 1), (1, 0, 1)] }

/-- Concrete 2-state `FinDFA` for `a*b` (`0*1`) from Figure 1 (`main.tex:365-437`). -/
@[expose]
public def fig1FinDFA2 : FinDFA :=
  { numAlpha := 2
    numStates := 2
    init := 0
    accept := [1]
    trans := [(0, 0, 0), (0, 1, 1)] }

/-- Concrete `MinImmersionInstance` for the Figure 1 pair `(a⁺, a*b)` with size bound `N`. -/
@[expose]
public def fig1MinImmersion (N : ℕ) : MinImmersionInstance :=
  { numAlpha := 2
    dfas := [fig1FinDFA1, fig1FinDFA2]
    bound := N }

private lemma fig1FinDFA1_wellFormed : fig1FinDFA1.WellFormed := rfl

private lemma fig1FinDFA2_wellFormed : fig1FinDFA2.WellFormed := rfl

private lemma fig1MinImmersion_wellFormed (N : ℕ) : (fig1MinImmersion N).WellFormed := rfl

private lemma fig1FinDFA1_language :
    fig1FinDFA1.languageOf fig1FinDFA1_wellFormed (na := 2) rfl = pullBoolLang fig1L1 := by
  let G1 : TransitionGraph (Fin 2) (Fin 2) := fig1FinDFA1.toTransitionGraph fig1FinDFA1_wellFormed
  have h1_eval : ∀ u : List (Fin 2),
      (∃ q : Fin 2, G1.evalFrom ⟨1, by omega⟩ u = some q ∧ q.val ∈ fig1FinDFA1.accept) ↔
        ∃ k, u.map fin2ToBool = List.replicate k false := by
    intro u
    induction u with
    | nil =>
      refine ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨⟨1, by omega⟩, rfl, by simp [fig1FinDFA1]⟩⟩
    | cons a u ih =>
      fin_cases a
      · dsimp only
        have hstep : G1.evalFrom ⟨1, by omega⟩ (⟨0, by omega⟩ :: u) =
            G1.evalFrom ⟨1, by omega⟩ u := rfl
        rw [hstep, ih]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by simp [fin2ToBool_zero, hk, List.replicate_succ]⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp [fin2ToBool_zero] at hk
          | succ k =>
            simp only [List.map_cons, fin2ToBool_mk_zero, List.replicate_succ,
              List.cons.injEq] at hk
            exact ⟨k, hk.2⟩
      · dsimp only
        have hstep : G1.evalFrom ⟨1, by omega⟩ (⟨1, by omega⟩ :: u) = none := rfl
        rw [hstep]
        simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists]
        intro k hk
        cases k with
        | zero => simp [fin2ToBool_one] at hk
        | succ k => simp [fin2ToBool_one, List.replicate_succ] at hk
  ext w
  change (∃ q : Fin 2, G1.evalFrom ⟨0, by omega⟩ w = some q ∧ q.val ∈ fig1FinDFA1.accept) ↔
      ∃ k, w.map fin2ToBool = List.replicate (k + 1) false
  cases w with
  | nil =>
    simp [TransitionGraph.evalFrom_nil, fig1FinDFA1, List.replicate_succ]
  | cons a u =>
    fin_cases a
    · dsimp only
      have hstep : G1.evalFrom ⟨0, by omega⟩ (⟨0, by omega⟩ :: u) =
          G1.evalFrom ⟨1, by omega⟩ u := rfl
      rw [hstep, h1_eval u]
      simp [fin2ToBool_zero, List.replicate_succ]
    · dsimp only
      have hstep : G1.evalFrom ⟨0, by omega⟩ (⟨1, by omega⟩ :: u) = none := rfl
      rw [hstep]
      simp [fin2ToBool_one, List.replicate_succ]

private lemma fig1FinDFA2_language :
    fig1FinDFA2.languageOf fig1FinDFA2_wellFormed (na := 2) rfl = pullBoolLang fig1L2 := by
  let G2 : TransitionGraph (Fin 2) (Fin 2) := fig1FinDFA2.toTransitionGraph fig1FinDFA2_wellFormed
  ext w
  change (∃ q : Fin 2, G2.evalFrom ⟨0, by omega⟩ w = some q ∧ q.val ∈ fig1FinDFA2.accept) ↔
      ∃ k, w.map fin2ToBool = List.replicate k false ++ [true]
  induction w with
  | nil =>
    simp only [TransitionGraph.evalFrom_nil, Option.some.injEq, exists_eq_left', fig1FinDFA2,
      List.mem_singleton, zero_ne_one, false_iff, not_exists]
    intro k hk
    have := congrArg List.length hk
    simp at this
  | cons a u ih =>
    fin_cases a
    · dsimp only
      have hstep : G2.evalFrom ⟨0, by omega⟩ (⟨0, by omega⟩ :: u) =
          G2.evalFrom ⟨0, by omega⟩ u := rfl
      rw [hstep, ih]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by simp [fin2ToBool_zero, hk, List.replicate_succ]⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp [fin2ToBool_zero] at hk
        | succ k =>
          simp only [List.map_cons, fin2ToBool_mk_zero, List.replicate_succ,
            List.cons_append, List.cons.injEq] at hk
          exact ⟨k, hk.2⟩
    · dsimp only
      cases u with
      | nil =>
        have hstep : G2.evalFrom ⟨0, by omega⟩ [⟨1, by omega⟩] = some ⟨1, by omega⟩ := rfl
        rw [hstep]
        exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨⟨1, by omega⟩, rfl, by simp [fig1FinDFA2]⟩⟩
      | cons b u' =>
        have hstep : G2.evalFrom ⟨0, by omega⟩ (⟨1, by omega⟩ :: b :: u') = none := by
          fin_cases b <;> rfl
        rw [hstep]
        simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists]
        intro k hk
        cases k with
        | zero => simp [fin2ToBool_one] at hk
        | succ k => simp [fin2ToBool_one, List.replicate_succ] at hk

private lemma fig1MinImmersion_languages (N : ℕ) :
    (fig1MinImmersion N).languages (fig1MinImmersion_wellFormed N) =
      fun i : Fin 2 => pullBoolLang (fig1Langs i) := by
  funext i
  fin_cases i
  · exact fig1FinDFA1_language
  · exact fig1FinDFA2_language

private lemma transport_pullBoolLang_immersion {n : ℕ} {Q : Type*} (Ls : Fin n → Language Bool) :
    Nonempty (Immersion (fun i => pullBoolLang (Ls i)) Q) ↔ Nonempty (Immersion Ls Q) := by
  constructor
  · rintro ⟨I⟩
    refine ⟨{
      graph := ⟨fun q b => I.graph.step q (fin2EquivBool.symm b)⟩
      sub := fun i => ⟨(I.sub i).init, (I.sub i).accept⟩
      accepts := fun i => by
        have hev : ∀ (q : Q) (w : List Bool),
            (⟨fun q b => I.graph.step q (fin2EquivBool.symm b)⟩ :
              TransitionGraph Bool Q).evalFrom q w =
            I.graph.evalFrom q (w.map fin2EquivBool.symm) := by
          intro q w
          induction w generalizing q with
          | nil => rfl
          | cons b w ih =>
            simp only [List.map_cons, TransitionGraph.evalFrom_cons]
            cases I.graph.step q (fin2EquivBool.symm b) with
            | none => rfl
            | some q' => exact ih q'
        ext w
        rw [SubDFA.mem_language_iff]
        simp only [hev]
        have h1 : (∃ q, I.graph.evalFrom (I.sub i).init (w.map fin2EquivBool.symm) = some q ∧
            q ∈ (I.sub i).accept) ↔ w.map fin2EquivBool.symm ∈ pullBoolLang (Ls i) := by
          rw [← I.accepts i]; rfl
        rw [h1]
        change (w.map fin2EquivBool.symm).map fin2ToBool ∈ Ls i ↔ w ∈ Ls i
        rw [List.map_map]
        have hcomp : fin2ToBool ∘ fin2EquivBool.symm = id := by
          funext b; exact fin2EquivBool.apply_symm_apply b
        simp [hcomp]
    }⟩
  · rintro ⟨I⟩
    refine ⟨{
      graph := ⟨fun q a => I.graph.step q (fin2ToBool a)⟩
      sub := fun i => ⟨(I.sub i).init, (I.sub i).accept⟩
      accepts := fun i => by
        have hev : ∀ (q : Q) (w : List (Fin 2)),
            (⟨fun q a => I.graph.step q (fin2ToBool a)⟩ :
              TransitionGraph (Fin 2) Q).evalFrom q w =
            I.graph.evalFrom q (w.map fin2ToBool) := by
          intro q w
          induction w generalizing q with
          | nil => rfl
          | cons a w ih =>
            simp only [List.map_cons, TransitionGraph.evalFrom_cons]
            cases I.graph.step q (fin2ToBool a) with
            | none => rfl
            | some q' => exact ih q'
        ext w
        rw [SubDFA.mem_language_iff, mem_pullBoolLang_iff]
        simp only [hev]
        rw [← I.accepts i]; rfl
    }⟩

/-- Non-vacuity YES witness for `MinImmersion`: Figure 1 `(a⁺, a*b)` admits a 3-state immersion. -/
public theorem fig1MinImmersion_mem : fig1MinImmersion 3 ∈ MinImmersion := by
  refine ⟨fig1MinImmersion_wellFormed 3, 3, le_rfl, ?_⟩
  rw [fig1MinImmersion_languages]
  exact (transport_pullBoolLang_immersion fig1Langs).2 ⟨fig1Immersion3a⟩

/-- Non-vacuity NO witness for `MinImmersion`: Figure 1 `(a⁺, a*b)` admits no `≤ 2`-state
immersion. -/
public theorem fig1MinImmersion_not_mem : fig1MinImmersion 2 ∉ MinImmersion := by
  rintro ⟨hwf, k, hk, hI⟩
  have hlang : (fig1MinImmersion 2).languages hwf =
      fun i : Fin 2 => pullBoolLang (fig1Langs i) := fig1MinImmersion_languages 2
  rw [hlang] at hI
  obtain ⟨I⟩ := (transport_pullBoolLang_immersion fig1Langs).1 hI
  exact (fig1_no_immersion_le_two hk).false I

/-- Non-vacuity YES witness for `MinVPA`: the Figure 1 image with bound `5` belongs to `MinVPA`. -/
public theorem fig1MinVPA_mem : minImmersionToMinVPA (fig1MinImmersion 3) ∈ MinVPA :=
  (mem_MinImmersion_iff_minImmersionToMinVPA (fig1MinImmersion 3)).1 fig1MinImmersion_mem

/-- Non-vacuity NO witness for `MinVPA`: the Figure 1 image with bound `4` does not belong to
`MinVPA`. -/
public theorem fig1MinVPA_not_mem : minImmersionToMinVPA (fig1MinImmersion 2) ∉ MinVPA :=
  fun h => fig1MinImmersion_not_mem
    ((mem_MinImmersion_iff_minImmersionToMinVPA (fig1MinImmersion 2)).2 h)

end

end Papers.arxiv_1907_09563
