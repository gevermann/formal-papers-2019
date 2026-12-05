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

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1907_09563.Immersion
public import Papers.arxiv_1907_09563.RepairedReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Reduction `ThreeColoring ≤_p MinImmersion`

Implements the executable polynomial-time reduction
`threeColoringToMinImmersion : Cslib.Complexity.Graph → MinImmersionInstance` realizing the
repaired binary-alphabet Section 3 construction (`RepairedReduction.lean`), proves its membership
correctness (`mem_threeColoring_iff_threeColoringToMinImmersion`) and polynomial-time
computability (`computableInPolyTime_threeColoringToMinImmersion`), and exports
`polyTimeReducible_threeColoring_minImmersion`.
-/

public section

namespace Papers.arxiv_1907_09563

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Binary alphabet transport (`Fin 2 ≃ Bool`) and graph adjacency -/

/-- Canonical map `Fin 2 → Bool` sending `0 ↦ false` and `1 ↦ true`. -/
@[expose]
public def fin2ToBool (a : Fin 2) : Bool := decide (a.val = 1)

public theorem fin2ToBool_zero : fin2ToBool 0 = false := rfl

public theorem fin2ToBool_one : fin2ToBool 1 = true := rfl

public theorem fin2ToBool_mk_zero (h : 0 < 2) : fin2ToBool ⟨0, h⟩ = false := rfl

public theorem fin2ToBool_mk_one (h : 1 < 2) : fin2ToBool ⟨1, h⟩ = true := rfl

/-- Canonical equivalence `Fin 2 ≃ Bool` (`0 ↔ false`, `1 ↔ true`). -/
@[expose]
public def fin2EquivBool : Fin 2 ≃ Bool where
  toFun := fin2ToBool
  invFun b := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  left_inv a := by fin_cases a <;> rfl
  right_inv b := by cases b <;> rfl

/-- Pull back a language over `Bool` to a language over `Fin 2` via `fin2ToBool`. -/
@[expose]
public def pullBoolLang (L : Language Bool) : Language (Fin 2) :=
  { w | w.map fin2ToBool ∈ L }

public theorem mem_pullBoolLang_iff (L : Language Bool) (w : List (Fin 2)) :
    w ∈ pullBoolLang L ↔ w.map fin2ToBool ∈ L := Iff.rfl

private lemma immersion_pullBoolLang_iff {n : ℕ} {Q : Type*} (Ls : Fin n → Language Bool) :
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
            cases hst : I.graph.step q (fin2EquivBool.symm b) with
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
            (⟨fun q a => I.graph.step q (fin2ToBool a)⟩ : TransitionGraph (Fin 2) Q).evalFrom q w =
            I.graph.evalFrom q (w.map fin2ToBool) := by
          intro q w
          induction w generalizing q with
          | nil => rfl
          | cons a w ih =>
            simp only [List.map_cons, TransitionGraph.evalFrom_cons]
            cases hst : I.graph.step q (fin2ToBool a) with
            | none => rfl
            | some q' => exact ih q'
        ext w
        rw [SubDFA.mem_language_iff, mem_pullBoolLang_iff]
        simp only [hev]
        rw [← I.accepts i]; rfl
    }⟩

/-- Adjacency predicate on `Fin G.distinctVertices.length` from `Cslib.Complexity.Graph`. -/
@[expose]
public def graphAdj (G : Cslib.Complexity.Graph)
    (u v : Fin G.distinctVertices.length) : Bool :=
  G.adjBool (G.distinctVertices.getD u.val 0) (G.distinctVertices.getD v.val 0)

private lemma graphAdj_symm (G : Cslib.Complexity.Graph)
    (u v : Fin G.distinctVertices.length) :
    graphAdj G u v = graphAdj G v u := by
  unfold graphAdj
  cases h : G.adjBool (G.distinctVertices.getD u.val 0) (G.distinctVertices.getD v.val 0)
  · symm
    rw [Cslib.Complexity.Graph.adjBool_eq_false_iff] at h ⊢
    exact fun hadj => h hadj.symm
  · symm
    rw [Cslib.Complexity.Graph.adjBool_eq_true_iff] at h ⊢
    exact h.symm

private lemma graphAdj_irrefl (G : Cslib.Complexity.Graph)
    (u : Fin G.distinctVertices.length) :
    graphAdj G u u = false := by
  unfold graphAdj
  rw [Cslib.Complexity.Graph.adjBool_eq_false_iff]
  exact G.toSimpleGraph.loopless.irrefl _

private lemma mem_threeColoring_iff_graphAdj (G : Cslib.Complexity.Graph) :
    G ∈ Cslib.Complexity.ThreeColoring ↔
      ∃ χ : Fin G.distinctVertices.length → Fin 3,
        ∀ u v, graphAdj G u v = true → χ u ≠ χ v := by
  rw [Cslib.Complexity.ThreeColoring, Cslib.Complexity.mem_KColoring_iff]
  constructor
  · rintro ⟨c, hc, hadj⟩
    refine ⟨fun i => ⟨c (G.vertexEquiv i : ℕ), hc _ (G.vertexEquiv i).2⟩, ?_⟩
    intro u v huv hEq
    have hval : c (G.vertexEquiv u : ℕ) = c (G.vertexEquiv v : ℕ) := congrArg Fin.val hEq
    unfold graphAdj at huv
    rw [Cslib.Complexity.Graph.adjBool_eq_true_iff, ← G.vertexEquiv_apply u,
      ← G.vertexEquiv_apply v] at huv
    exact hadj _ (G.vertexEquiv u).2 _ (G.vertexEquiv v).2 huv hval
  · rintro ⟨χ, hχ⟩
    classical
    refine ⟨fun x => if h : x ∈ G.vertices then (χ (G.vertexEquiv.symm ⟨x, h⟩)).val else 0,
      fun v hv => by simp [hv, (χ _).isLt], ?_⟩
    intro u hu v hv huv heq
    simp only [hu, hv, ↓reduceDIte] at heq
    let iu := G.vertexEquiv.symm ⟨u, hu⟩
    let iv := G.vertexEquiv.symm ⟨v, hv⟩
    have hgu : G.distinctVertices.getD iu.val 0 = u := by
      rw [← G.vertexEquiv_apply iu]; simp [iu]
    have hgv : G.distinctVertices.getD iv.val 0 = v := by
      rw [← G.vertexEquiv_apply iv]; simp [iv]
    have hadj : graphAdj G iu iv = true := by
      unfold graphAdj
      rw [hgu, hgv, Cslib.Complexity.Graph.adjBool_eq_true_iff]
      exact huv
    exact hχ iu iv hadj (Fin.ext heq)

/-! ### Executable `FinDFA` construction for `threeColoringToMinImmersion` -/

/-- `0`-transitions (symbol `0`) of a cycle of length `len` on states `off, …, off + len - 1`. -/
@[expose]
public def cycleZeroTrans (off len : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range len).map fun j =>
    (off + j, 0, off + if j + 1 = len then 0 else j + 1)

/-- Half-count `(repM n - 2) / 2 = 1 + n + n² + 2K²`, enumerating the odd dispatch positions
`2t + 3` (`3, 5, …, repM n - 1`). -/
@[expose]
public def repHalf (n : ℕ) : ℕ :=
  1 + n + n * n + 2 * repK n * repK n

private lemma repM_eq_two_mul_repHalf_add_two (n : ℕ) :
    repM n = 2 * repHalf n + 2 := rfl

/-- `1`-transitions (symbol `1`) of the DFA `repairedFinDFA G i` out of the dispatch `m`-cycle
into its four counting cycles at offsets `off0, off1, off2, off3`. -/
@[expose]
public def repOneTrans (G : Cslib.Complexity.Graph) (i : ℕ) : List (ℕ × ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  let m := repM n
  let c0 := repPeriod n 0
  let c1 := repPeriod n 1
  let c2 := repPeriod n 2
  let off0 := m
  let off1 := m + c0
  let off2 := m + c0 + c1
  let off3 := m + c0 + c1 + c2
  [(0, 1, off0), (1, 1, off1)] ++
  ((List.range (repHalf n)).map fun t => (2 * t + 3, 1, off2)) ++
  [(2 * (1 + i), 1, off3)] ++
  ((List.range n).flatMap fun u =>
    (List.range n).flatMap fun v =>
      if decide (u < v) && (decide (i = u) || decide (i = v)) &&
          G.adjBool (V.getD u 0) (V.getD v 0) then
        [(2 * (1 + n + u * n + v), 1, off3)]
      else [])

/-- Concrete binary `FinDFA` for vertex `i` (`0 ≤ i < G.distinctVertices.length`) accepting
`pullBoolLang (repairedLangs (graphAdj G) i)`. -/
@[expose]
public def repairedFinDFA (G : Cslib.Complexity.Graph) (i : ℕ) : FinDFA :=
  let n := G.distinctVertices.length
  let m := repM n
  let c0 := repPeriod n 0
  let c1 := repPeriod n 1
  let c2 := repPeriod n 2
  let ci := repPeriod n (3 + i)
  let off0 := m
  let off1 := m + c0
  let off2 := m + c0 + c1
  let off3 := m + c0 + c1 + c2
  { numAlpha := 2
    numStates := off3 + ci
    init := 0
    accept := [off0, off1, off2, off3]
    trans :=
      cycleZeroTrans 0 m ++ cycleZeroTrans off0 c0 ++ cycleZeroTrans off1 c1 ++
      cycleZeroTrans off2 c2 ++ cycleZeroTrans off3 ci ++ repOneTrans G i }

/-- The polynomial-time many-one reduction from `ThreeColoring` to `MinImmersion`. -/
@[expose]
public def threeColoringToMinImmersion (G : Cslib.Complexity.Graph) : MinImmersionInstance :=
  if G.distinctVertices.isEmpty then
    ⟨2, [], 0⟩
  else
    ⟨2, (List.range G.distinctVertices.length).map (repairedFinDFA G),
     repBound G.distinctVertices.length⟩

/-! ### Correctness of `repairedFinDFA` and `threeColoringToMinImmersion` -/

private lemma mem_cycleZeroTrans_iff {off len : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ cycleZeroTrans off len ↔
      ∃ j < len, t = (off + j, 0, off + (j + 1) % len) := by
  simp only [cycleZeroTrans, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    congr 2
    by_cases h1 : j + 1 = len
    · simp [h1]
    · have hlt : j + 1 < len := by omega
      simp [h1, Nat.mod_eq_of_lt hlt]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    congr 2
    by_cases h1 : j + 1 = len
    · simp [h1]
    · have hlt : j + 1 < len := by omega
      simp [h1, Nat.mod_eq_of_lt hlt]

private lemma mem_repOneTrans_iff {G : Cslib.Complexity.Graph} {i : ℕ}
    (_hi : i < G.distinctVertices.length) {t : ℕ × ℕ × ℕ} :
    t ∈ repOneTrans G i ↔
      t = (0, 1, repM G.distinctVertices.length) ∨
      t = (1, 1, repM G.distinctVertices.length + repPeriod G.distinctVertices.length 0) ∨
      (∃ q, 3 ≤ q ∧ q < repM G.distinctVertices.length ∧ q % 2 = 1 ∧
        t = (q, 1, repM G.distinctVertices.length + repPeriod G.distinctVertices.length 0 +
          repPeriod G.distinctVertices.length 1)) ∨
      t = (vertexSlot i, 1, repM G.distinctVertices.length +
        repPeriod G.distinctVertices.length 0 + repPeriod G.distinctVertices.length 1 +
        repPeriod G.distinctVertices.length 2) ∨
      (∃ (u v : Fin G.distinctVertices.length), u.val < v.val ∧ (i = u.val ∨ i = v.val) ∧
        graphAdj G u v = true ∧
        t = (edgeSlot G.distinctVertices.length u.val v.val, 1,
          repM G.distinctVertices.length + repPeriod G.distinctVertices.length 0 +
            repPeriod G.distinctVertices.length 1 + repPeriod G.distinctVertices.length 2)) := by
  unfold repOneTrans
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range, List.mem_flatMap]
  constructor
  · rintro ((((rfl | rfl) | ⟨k, hk, rfl⟩) | rfl) | ⟨u, hu, v, hv, hif⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr (Or.inl ⟨2 * k + 3, by omega, ?_, by omega, rfl⟩))
      have hm : repM G.distinctVertices.length = 2 * repHalf G.distinctVertices.length + 2 := rfl
      omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · split_ifs at hif with hcond
      · simp only [List.mem_singleton] at hif
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨u, hu⟩, ⟨v, hv⟩, hcond.1.1, hcond.1.2,
          hcond.2, hif⟩)))
      · simp at hif
  · rintro (rfl | rfl | ⟨q, hq3, hqm, hqodd, rfl⟩ | rfl | ⟨u, v, huv, hiuv, hadj, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · refine Or.inl (Or.inl (Or.inr ⟨(q - 3) / 2, ?_, ?_⟩))
      · have hm : repM G.distinctVertices.length = 2 * repHalf G.distinctVertices.length + 2 := rfl
        omega
      · congr 1; omega
    · exact Or.inl (Or.inr rfl)
    · refine Or.inr ⟨u.val, u.isLt, v.val, v.isLt, ?_⟩
      have hcond : (decide (u.val < v.val) && (decide (i = u.val) || decide (i = v.val)) &&
          G.adjBool (G.distinctVertices.getD u.val 0)
            (G.distinctVertices.getD v.val 0)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨⟨huv, hiuv⟩, hadj⟩
      rw [ite_eq_left hcond]
      exact List.mem_singleton.2 rfl

private lemma repairedFinDFA_wellFormed {G : Cslib.Complexity.Graph} {i : ℕ}
    (hi : i < G.distinctVertices.length) :
    (repairedFinDFA G i).WellFormed := by
  set n := G.distinctVertices.length
  set m := repM n
  set c0 := repPeriod n 0
  set c1 := repPeriod n 1
  set c2 := repPeriod n 2
  set ci := repPeriod n (3 + i)
  set off0 := m
  set off1 := m + c0
  set off2 := m + c0 + c1
  set off3 := m + c0 + c1 + c2
  have hm_pos : 0 < m := repM_pos n
  have hc0_pos : 0 < c0 := repPeriod_pos n 0
  have hc1_pos : 0 < c1 := repPeriod_pos n 1
  have hc2_pos : 0 < c2 := repPeriod_pos n 2
  have hci_pos : 0 < ci := repPeriod_pos n (3 + i)
  have hns_eq : (repairedFinDFA G i).numStates = off3 + ci := rfl
  have hna_eq : (repairedFinDFA G i).numAlpha = 2 := rfl
  have htr_mem : ∀ t : ℕ × ℕ × ℕ, t ∈ (repairedFinDFA G i).trans ↔
      (∃ j < m, t = (j, 0, (j + 1) % m)) ∨
      (∃ j < c0, t = (off0 + j, 0, off0 + (j + 1) % c0)) ∨
      (∃ j < c1, t = (off1 + j, 0, off1 + (j + 1) % c1)) ∨
      (∃ j < c2, t = (off2 + j, 0, off2 + (j + 1) % c2)) ∨
      (∃ j < ci, t = (off3 + j, 0, off3 + (j + 1) % ci)) ∨
      t ∈ repOneTrans G i := by
    intro t
    change t ∈ cycleZeroTrans 0 m ++ cycleZeroTrans off0 c0 ++ cycleZeroTrans off1 c1 ++
        cycleZeroTrans off2 c2 ++ cycleZeroTrans off3 ci ++ repOneTrans G i ↔ _
    simp only [List.mem_append, mem_cycleZeroTrans_iff, Nat.zero_add, or_assoc]
  refine FinDFA.wellFormed_of (by rw [hns_eq]; omega)
    (by rw [hns_eq]; change 0 < off3 + ci; omega) ?_ ?_ ?_
  · intro q hq
    rw [hns_eq]
    change q ∈ [off0, off1, off2, off3] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  · intro t ht
    rw [hns_eq, hna_eq]
    rw [htr_mem] at ht
    rcases ht with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | hone
    · have := Nat.mod_lt (j + 1) hm_pos; dsimp only; exact ⟨by omega, by omega, by omega⟩
    · have := Nat.mod_lt (j + 1) hc0_pos; dsimp only; exact ⟨by omega, by omega, by omega⟩
    · have := Nat.mod_lt (j + 1) hc1_pos; dsimp only; exact ⟨by omega, by omega, by omega⟩
    · have := Nat.mod_lt (j + 1) hc2_pos; dsimp only; exact ⟨by omega, by omega, by omega⟩
    · have := Nat.mod_lt (j + 1) hci_pos; dsimp only; exact ⟨by omega, by omega, by omega⟩
    · rw [mem_repOneTrans_iff hi] at hone
      have hmeq : repM G.distinctVertices.length = m := rfl
      have hc0eq : repPeriod G.distinctVertices.length 0 = c0 := rfl
      have hc1eq : repPeriod G.distinctVertices.length 1 = c1 := rfl
      have hc2eq : repPeriod G.distinctVertices.length 2 = c2 := rfl
      rw [hmeq, hc0eq, hc1eq, hc2eq] at hone
      rcases hone with rfl | rfl | ⟨q, hq3, hqm, -, rfl⟩ | rfl | ⟨u, v, -, -, -, rfl⟩
      · dsimp only; exact ⟨by omega, by omega, by omega⟩
      · have h1m : 1 < m := repM_gt_one n
        dsimp only; exact ⟨by omega, by omega, by omega⟩
      · dsimp only; exact ⟨by omega, by omega, by omega⟩
      · have := vertexSlot_lt_repM hi; dsimp only; exact ⟨by omega, by omega, by omega⟩
      · have hlt := edgeSlot_lt_repM u.isLt v.isLt
        rw [hmeq] at hlt
        dsimp only; exact ⟨by omega, by omega, by omega⟩
  · intro t₁ ht₁ t₂ ht₂ h1 h2
    rw [htr_mem] at ht₁ ht₂
    -- Split by symbol `0` vs `1`.
    rcases ht₁ with ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ |
        ⟨j₁, hj₁, rfl⟩ | hone₁
    · rcases ht₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ |
          ⟨j₂, hj₂, rfl⟩ | hone₂
      · dsimp only at h1; subst h1; rfl
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · rw [mem_repOneTrans_iff hi] at hone₂
        rcases hone₂ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;>
          simp at h2
    · rcases ht₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ |
          ⟨j₂, hj₂, rfl⟩ | hone₂
      · dsimp only at h1; omega
      · dsimp only at h1; have : j₁ = j₂ := (by omega); subst this; rfl
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · rw [mem_repOneTrans_iff hi] at hone₂
        rcases hone₂ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;>
          simp at h2
    · rcases ht₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ |
          ⟨j₂, hj₂, rfl⟩ | hone₂
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; have : j₁ = j₂ := (by omega); subst this; rfl
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · rw [mem_repOneTrans_iff hi] at hone₂
        rcases hone₂ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;>
          simp at h2
    · rcases ht₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ |
          ⟨j₂, hj₂, rfl⟩ | hone₂
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; have : j₁ = j₂ := (by omega); subst this; rfl
      · dsimp only at h1; omega
      · rw [mem_repOneTrans_iff hi] at hone₂
        rcases hone₂ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;>
          simp at h2
    · rcases ht₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ |
          ⟨j₂, hj₂, rfl⟩ | hone₂
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; have : j₁ = j₂ := (by omega); subst this; rfl
      · rw [mem_repOneTrans_iff hi] at hone₂
        rcases hone₂ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;>
          simp at h2
    · rw [mem_repOneTrans_iff hi] at hone₁
      rcases ht₂ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | hone₂
      · rcases hone₁ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;> simp at h2
      · rcases hone₁ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;> simp at h2
      · rcases hone₁ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;> simp at h2
      · rcases hone₁ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;> simp at h2
      · rcases hone₁ with rfl | rfl | ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ <;> simp at h2
      · rw [mem_repOneTrans_iff hi] at hone₂
        rcases hone₁ with rfl | rfl | ⟨q₁, hq₁3, _, hq₁o, rfl⟩ | rfl | ⟨u₁, v₁, _, _, _, rfl⟩ <;>
        rcases hone₂ with rfl | rfl | ⟨q₂, hq₂3, _, hq₂o, rfl⟩ | rfl | ⟨u₂, v₂, _, _, _, rfl⟩ <;>
        first
        | (simp only [vertexSlot_eq, edgeSlot_eq] at h1; omega)
        | rfl

private abbrev fourPeriods (c0 c1 c2 ci : ℕ) : Fin 4 → ℕ := ![c0, c1, c2, ci]

private lemma fourPeriods_pos {c0 c1 c2 ci : ℕ}
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (hi : 0 < ci) (t : Fin 4) :
    0 < fourPeriods c0 c1 c2 ci t := by
  fin_cases t <;> assumption

private def fourStateMap {m c0 c1 c2 ci : ℕ} :
    DispatchCountingState 1 m 4 (fourPeriods c0 c1 c2 ci) → Fin (m + c0 + c1 + c2 + ci)
  | Sum.inl (_, j) => ⟨j.val, by have := j.isLt; omega⟩
  | Sum.inr ⟨⟨0, _⟩, j⟩ => ⟨m + j.val, by have := j.isLt; dsimp [fourPeriods] at this; omega⟩
  | Sum.inr ⟨⟨1, _⟩, j⟩ =>
    ⟨m + c0 + j.val, by have := j.isLt; dsimp [fourPeriods] at this; omega⟩
  | Sum.inr ⟨⟨2, _⟩, j⟩ =>
    ⟨m + c0 + c1 + j.val, by have := j.isLt; dsimp [fourPeriods] at this; omega⟩
  | Sum.inr ⟨⟨3, _⟩, j⟩ =>
    ⟨m + c0 + c1 + c2 + j.val, by have := j.isLt; dsimp [fourPeriods] at this; omega⟩

private lemma fourStateMap_inl_val {m c0 c1 c2 ci : ℕ} (c : Fin 1) (j : Fin m) :
    (fourStateMap (c0 := c0) (c1 := c1) (c2 := c2) (ci := ci) (Sum.inl (c, j))).val = j.val := rfl

private lemma finDFA_language_eq_dispatchCounting {A : FinDFA} (hwf : A.WellFormed)
    {m c0 c1 c2 ci : ℕ} (hm : 0 < m) (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (hci : 0 < ci)
    (target : Fin 1 → Fin m → Option (Fin 4))
    (hna : A.numAlpha = 2) (hns : A.numStates = m + c0 + c1 + c2 + ci)
    (hinit : A.init = 0) (hacc : A.accept = [m, m + c0, m + c0 + c1, m + c0 + c1 + c2])
    (hzero : ∀ q q' : ℕ, (q, 0, q') ∈ A.trans ↔
      (∃ j < m, q = j ∧ q' = (j + 1) % m) ∨
      (∃ j < c0, q = m + j ∧ q' = m + (j + 1) % c0) ∨
      (∃ j < c1, q = m + c0 + j ∧ q' = m + c0 + (j + 1) % c1) ∨
      (∃ j < c2, q = m + c0 + c1 + j ∧ q' = m + c0 + c1 + (j + 1) % c2) ∨
      (∃ j < ci, q = m + c0 + c1 + c2 + j ∧ q' = m + c0 + c1 + c2 + (j + 1) % ci))
    (hone : ∀ (j : Fin m) (q' : Fin (m + c0 + c1 + c2 + ci)),
      (j.val, 1, q'.val) ∈ A.trans ↔
        (target 0 j).map (fun t =>
          fourStateMap (m := m) (c0 := c0) (c1 := c1) (c2 := c2) (ci := ci)
            (Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩)) = some q')
    (hone_none : ∀ (q q' : ℕ), m ≤ q → (q, 1, q') ∉ A.trans) :
    A.languageOf hwf hna =
      pullBoolLang (SubDFA.mk
        (A := dispatchCountingGraph hm (fourPeriods c0 c1 c2 ci)
          (fourPeriods_pos h0 h1 h2 hci) target)
        (Sum.inl (0, ⟨0, hm⟩))
        { q | ∃ t ∈ (Set.univ : Set (Fin 4)),
          q = Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩ }).language := by
  let Gdc := dispatchCountingGraph hm (fourPeriods c0 c1 c2 ci)
    (fourPeriods_pos h0 h1 h2 hci) target
  let eFun : DispatchCountingState 1 m 4 (fourPeriods c0 c1 c2 ci) → Fin A.numStates :=
    fun s => Fin.cast hns.symm (fourStateMap s)
  let T : TransitionGraph Bool (Fin A.numStates) :=
    ⟨fun q b => (A.toTransitionGraph hwf).step q (Fin.cast hna.symm (fin2EquivBool.symm b))⟩
  have hstep_sim : ∀ (s : DispatchCountingState 1 m 4 (fourPeriods c0 c1 c2 ci)) (b : Bool),
      T.step (eFun s) b = (Gdc.step s b).map eFun := by
    intro s b
    have hfalse_val : (fin2EquivBool.symm false).val = 0 := rfl
    have htrue_val : (fin2EquivBool.symm true).val = 1 := rfl
    cases b with
    | false =>
      cases s with
      | inl cj =>
        rcases cj with ⟨c, j⟩
        have hc0 : c = 0 := Subsingleton.elim c 0
        subst hc0
        dsimp only [T, Gdc]
        rw [dispatchCountingGraph_step_false_inl, Option.map_some,
          FinDFA.toTransitionGraph_step_eq_some_iff hwf]
        simp only [eFun, Fin.val_cast, fourStateMap_inl_val, hfalse_val, hzero]
        exact Or.inl ⟨j.val, j.isLt, rfl, rfl⟩
      | inr tj =>
        rcases tj with ⟨t, j⟩
        dsimp only [T, Gdc]
        rw [dispatchCountingGraph_step_false_inr, Option.map_some,
          FinDFA.toTransitionGraph_step_eq_some_iff hwf]
        simp only [eFun, Fin.val_cast, hfalse_val, hzero]
        fin_cases t
        · dsimp only [fourStateMap, fourPeriods]
          exact Or.inr (Or.inl ⟨j.val, j.isLt, rfl, rfl⟩)
        · dsimp only [fourStateMap, fourPeriods]
          exact Or.inr (Or.inr (Or.inl ⟨j.val, j.isLt, rfl, rfl⟩))
        · dsimp only [fourStateMap, fourPeriods]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j.val, j.isLt, rfl, rfl⟩)))
        · dsimp only [fourStateMap, fourPeriods]
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j.val, j.isLt, rfl, rfl⟩)))
    | true =>
      cases s with
      | inl cj =>
        rcases cj with ⟨c, j⟩
        have hc0 : c = 0 := Subsingleton.elim c 0
        subst hc0
        dsimp only [T, Gdc]
        rw [dispatchCountingGraph_step_true_inl, Option.map_map]
        cases hres : (target 0 j).map (fun t =>
            fourStateMap (m := m) (c0 := c0) (c1 := c1) (c2 := c2) (ci := ci)
              (Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩)) with
        | none =>
          have hmap_none : Option.map (eFun ∘ fun t =>
              Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩) (target 0 j) = none := by
            have hcmp : (eFun ∘ fun t => Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩) =
                Fin.cast hns.symm ∘ (fun t => fourStateMap
                  (Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩)) := rfl
            rw [hcmp, ← Option.map_map, hres]; rfl
          rw [hmap_none]
          cases htr : (A.toTransitionGraph hwf).step (eFun (Sum.inl (0, j)))
              (Fin.cast hna.symm (fin2EquivBool.symm true)) with
          | none => rfl
          | some q' =>
            have hmem := (FinDFA.toTransitionGraph_step_eq_some_iff hwf _ _ q').1 htr
            simp only [eFun, Fin.val_cast, fourStateMap_inl_val, htrue_val] at hmem
            have hq' : (j.val, 1, (Fin.cast hns q').val) ∈ A.trans := by simpa using hmem
            have hsome := (hone j (Fin.cast hns q')).1 hq'
            rw [hres] at hsome; cases hsome
        | some q' =>
          have hmap_some : Option.map (eFun ∘ fun t =>
              Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩) (target 0 j) =
              some (Fin.cast hns.symm q') := by
            have hcmp : (eFun ∘ fun t => Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩) =
                Fin.cast hns.symm ∘ (fun t => fourStateMap
                  (Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩)) := rfl
            rw [hcmp, ← Option.map_map, hres]; rfl
          rw [hmap_some, FinDFA.toTransitionGraph_step_eq_some_iff hwf]
          simp only [eFun, Fin.val_cast, fourStateMap_inl_val, htrue_val]
          exact (hone j q').2 hres
      | inr tj =>
        rcases tj with ⟨t, j⟩
        dsimp only [T, Gdc]
        rw [dispatchCountingGraph_step_true_inr, Option.map_none]
        cases htr : (A.toTransitionGraph hwf).step (eFun (Sum.inr ⟨t, j⟩))
            (Fin.cast hna.symm (fin2EquivBool.symm true)) with
        | none => rfl
        | some q' =>
          have hmem := (FinDFA.toTransitionGraph_step_eq_some_iff hwf _ _ q').1 htr
          simp only [eFun, Fin.val_cast, htrue_val] at hmem
          have hge : m ≤ (fourStateMap (m := m) (c0 := c0) (c1 := c1) (c2 := c2) (ci := ci)
              (Sum.inr ⟨t, j⟩)).val := by
            fin_cases t <;> dsimp only [fourStateMap] <;> omega
          exact (hone_none _ _ hge hmem).elim
  have heval_sim : ∀ (s : DispatchCountingState 1 m 4 (fourPeriods c0 c1 c2 ci)) (w : List Bool),
      T.evalFrom (eFun s) w = (Gdc.evalFrom s w).map eFun := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
      simp only [TransitionGraph.evalFrom_cons, hstep_sim]
      cases hst : Gdc.step s b with
      | none => rfl
      | some s' => exact ih s'
  have hacc_iff : ∀ s : DispatchCountingState 1 m 4 (fourPeriods c0 c1 c2 ci),
      (eFun s).val ∈ A.accept ↔ ∃ t ∈ (Set.univ : Set (Fin 4)),
        s = Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩ := by
    intro s
    rw [hacc]
    simp only [eFun, Fin.val_cast, List.mem_cons, List.not_mem_nil, or_false, Set.mem_univ,
      true_and]
    cases s with
    | inl cj =>
      rcases cj with ⟨c, j⟩
      have := j.isLt
      rw [fourStateMap_inl_val]
      simp only [reduceCtorEq, exists_false, iff_false]
      omega
    | inr tj =>
      rcases tj with ⟨t, j⟩
      fin_cases t <;>
      · dsimp only [fourStateMap]
        simp only [Sum.inr.injEq, Sigma.mk.inj_iff]
        have hjlt := j.isLt
        simp [fourPeriods] at hjlt
        refine ⟨fun h => ⟨_, rfl, heq_of_eq (Fin.ext (show j.val = 0 by omega))⟩, ?_⟩
        rintro ⟨_, rfl, hf⟩
        have hj : j.val = 0 := congrArg Fin.val (eq_of_heq hf)
        simp [hj]
  ext w
  rw [FinDFA.mem_languageOf_iff, mem_pullBoolLang_iff, SubDFA.mem_language_iff]
  have hev_map : (A.toTransitionGraph hwf).evalFrom ⟨A.init, hwf.init_lt⟩
        (w.map (Fin.cast hna.symm)) =
      T.evalFrom (eFun (Sum.inl (0, ⟨0, hm⟩))) (w.map fin2ToBool) := by
    have hinit_eq : (⟨A.init, hwf.init_lt⟩ : Fin A.numStates) = eFun (Sum.inl (0, ⟨0, hm⟩)) :=
      Fin.ext (by simp [eFun, fourStateMap_inl_val, hinit])
    rw [hinit_eq]
    clear hinit_eq
    generalize eFun (Sum.inl (0, ⟨0, hm⟩)) = q
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simp only [List.map_cons, TransitionGraph.evalFrom_cons, T]
      have ha : fin2EquivBool.symm (fin2ToBool a) = a := fin2EquivBool.symm_apply_apply a
      rw [ha]
      cases (A.toTransitionGraph hwf).step q (Fin.cast hna.symm a) with
      | none => rfl
      | some q' => exact ih q'
  rw [hev_map, heval_sim]
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨q, ⟨s, hs, rfl⟩, hqa⟩
    exact ⟨s, hs, (hacc_iff s).1 hqa⟩
  · rintro ⟨s, hs, hsa⟩
    exact ⟨eFun s, ⟨s, hs, rfl⟩, (hacc_iff s).2 hsa⟩

private def repIdxMap (i n : ℕ) (t : Fin (repK n)) : Option (Fin 4) :=
  if t.val = 0 then some 0
  else if t.val = 1 then some 1
  else if t.val = 2 then some 2
  else if t.val = 3 + i then some 3
  else none

private def repTarget (G : Cslib.Complexity.Graph) {i : ℕ} (hi : i < G.distinctVertices.length) :
    Fin 1 → Fin (repM G.distinctVertices.length) → Option (Fin 4) :=
  fun _ pos => (repPosIdx (graphAdj G) ⟨i, hi⟩ pos.val).bind (repIdxMap i G.distinctVertices.length)

private lemma repairedFinDFA_language {G : Cslib.Complexity.Graph} {i : ℕ}
    (hi : i < G.distinctVertices.length) :
    (repairedFinDFA G i).languageOf (repairedFinDFA_wellFormed hi) (na := 2) rfl =
      pullBoolLang (repairedLangs (graphAdj G) ⟨i, hi⟩) := by
  set n := G.distinctVertices.length
  set m := repM n
  set c0 := repPeriod n 0
  set c1 := repPeriod n 1
  set c2 := repPeriod n 2
  set ci := repPeriod n (3 + i)
  have hm : 0 < m := repM_pos n
  have h0 : 0 < c0 := repPeriod_pos n 0
  have h1 : 0 < c1 := repPeriod_pos n 1
  have h2 : 0 < c2 := repPeriod_pos n 2
  have hci : 0 < ci := repPeriod_pos n (3 + i)
  have htr_mem : ∀ tr : ℕ × ℕ × ℕ, tr ∈ (repairedFinDFA G i).trans ↔
      (∃ j < m, tr = (j, 0, (j + 1) % m)) ∨
      (∃ j < c0, tr = (m + j, 0, m + (j + 1) % c0)) ∨
      (∃ j < c1, tr = (m + c0 + j, 0, m + c0 + (j + 1) % c1)) ∨
      (∃ j < c2, tr = (m + c0 + c1 + j, 0, m + c0 + c1 + (j + 1) % c2)) ∨
      (∃ j < ci, tr = (m + c0 + c1 + c2 + j, 0, m + c0 + c1 + c2 + (j + 1) % ci)) ∨
      tr ∈ repOneTrans G i := by
    intro tr
    change tr ∈ cycleZeroTrans 0 m ++ cycleZeroTrans m c0 ++ cycleZeroTrans (m + c0) c1 ++
        cycleZeroTrans (m + c0 + c1) c2 ++ cycleZeroTrans (m + c0 + c1 + c2) ci ++
        repOneTrans G i ↔ _
    simp only [List.mem_append, mem_cycleZeroTrans_iff, Nat.zero_add, or_assoc]
  have hzero : ∀ q q' : ℕ, (q, 0, q') ∈ (repairedFinDFA G i).trans ↔
      (∃ j < m, q = j ∧ q' = (j + 1) % m) ∨
      (∃ j < c0, q = m + j ∧ q' = m + (j + 1) % c0) ∨
      (∃ j < c1, q = m + c0 + j ∧ q' = m + c0 + (j + 1) % c1) ∨
      (∃ j < c2, q = m + c0 + c1 + j ∧ q' = m + c0 + c1 + (j + 1) % c2) ∨
      (∃ j < ci, q = m + c0 + c1 + c2 + j ∧ q' = m + c0 + c1 + c2 + (j + 1) % ci) := by
    intro q q'
    rw [htr_mem]
    have hnot1 : (q, 0, q') ∉ repOneTrans G i := by
      intro hone
      rw [mem_repOneTrans_iff hi] at hone
      rcases hone with h | h | ⟨_, _, _, _, h⟩ | h | ⟨_, _, _, _, _, h⟩ <;> simp at h
    simp only [hnot1, or_false, Prod.mk.injEq, true_and]
  have hone : ∀ (j : Fin m) (q' : Fin (m + c0 + c1 + c2 + ci)),
      (j.val, 1, q'.val) ∈ (repairedFinDFA G i).trans ↔
        (repTarget G hi 0 j).map (fun t =>
          fourStateMap (m := m) (c0 := c0) (c1 := c1) (c2 := c2) (ci := ci)
            (Sum.inr ⟨t, ⟨0, fourPeriods_pos h0 h1 h2 hci t⟩⟩)) = some q' := by
    intro j q'
    rw [htr_mem]
    have hmem_one : (j.val, 1, q'.val) ∈ (repairedFinDFA G i).trans ↔
        (j.val, 1, q'.val) ∈ repOneTrans G i := by
      rw [htr_mem]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | hone)
        · simp at h
        · simp at h
        · simp at h
        · simp at h
        · simp at h
        · exact hone
      · intro hone; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hone))))
    rw [← htr_mem, hmem_one, mem_repOneTrans_iff hi]
    have hKeq : repK G.distinctVertices.length = G.distinctVertices.length + 3 := rfl
    have hf0 : (fourStateMap (m := m) (c0 := c0) (c1 := c1) (c2 := c2) (ci := ci)
        (Sum.inr ⟨0, ⟨0, fourPeriods_pos h0 h1 h2 hci 0⟩⟩)).val = m := rfl
    have hf1 : (fourStateMap (m := m) (c0 := c0) (c1 := c1) (c2 := c2) (ci := ci)
        (Sum.inr ⟨1, ⟨0, fourPeriods_pos h0 h1 h2 hci 1⟩⟩)).val = m + c0 := rfl
    have hf2 : (fourStateMap (m := m) (c0 := c0) (c1 := c1) (c2 := c2) (ci := ci)
        (Sum.inr ⟨2, ⟨0, fourPeriods_pos h0 h1 h2 hci 2⟩⟩)).val = m + c0 + c1 := rfl
    have hf3 : (fourStateMap (m := m) (c0 := c0) (c1 := c1) (c2 := c2) (ci := ci)
        (Sum.inr ⟨3, ⟨0, fourPeriods_pos h0 h1 h2 hci 3⟩⟩)).val = m + c0 + c1 + c2 := rfl
    dsimp only [repTarget]
    rw [Option.map_eq_some_iff]
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro (h | h | ⟨q, hq3, hqm, hqodd, h⟩ | h | ⟨u, v, huv, hiuv, hadj, h⟩)
      · simp only [Prod.mk.injEq, true_and] at h
        refine ⟨0, ⟨⟨0, by omega⟩, (repPosIdx_eq_some_iff_lt (graphAdj G) ⟨i, hi⟩ j.isLt _).2
          (Or.inl ⟨h.1, rfl⟩), rfl⟩, Fin.ext (by rw [hf0]; exact h.2.symm)⟩
      · simp only [Prod.mk.injEq, true_and] at h
        refine ⟨1, ⟨⟨1, by omega⟩, (repPosIdx_eq_some_iff_lt (graphAdj G) ⟨i, hi⟩ j.isLt _).2
          (Or.inr (Or.inl ⟨h.1, rfl⟩)), rfl⟩, Fin.ext (by rw [hf1]; exact h.2.symm)⟩
      · simp only [Prod.mk.injEq, true_and] at h
        refine ⟨2, ⟨⟨2, by omega⟩, (repPosIdx_eq_some_iff_lt (graphAdj G) ⟨i, hi⟩ j.isLt _).2
          (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))), rfl⟩,
          Fin.ext (by rw [hf2]; exact h.2.symm)⟩
      · simp only [Prod.mk.injEq, true_and] at h
        refine ⟨3, ⟨⟨3 + i, by omega⟩, (repPosIdx_eq_some_iff_lt (graphAdj G) ⟨i, hi⟩ j.isLt _).2
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, rfl⟩)))), ?_⟩,
          Fin.ext (by rw [hf3]; exact h.2.symm)⟩
        simp [repIdxMap, show 3 + i ≠ 1 by omega, show 3 + i ≠ 2 by omega]
      · simp only [Prod.mk.injEq, true_and] at h
        refine ⟨3, ⟨⟨3 + i, by omega⟩, (repPosIdx_eq_some_iff_lt (graphAdj G) ⟨i, hi⟩ j.isLt _).2
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, v, huv, hiuv, hadj, h.1, rfl⟩)))), ?_⟩,
          Fin.ext (by rw [hf3]; exact h.2.symm)⟩
        simp [repIdxMap, show 3 + i ≠ 1 by omega, show 3 + i ≠ 2 by omega]
    · rintro ⟨t4, ⟨tK, hpos, hidx⟩, hq'⟩
      rw [repPosIdx_eq_some_iff_lt (graphAdj G) ⟨i, hi⟩ j.isLt tK] at hpos
      rcases hpos with ⟨hj0, ht0⟩ | ⟨hj1, ht1⟩ | ⟨hj3, hjodd, ht2⟩ | ⟨hjv, hti⟩ |
        ⟨u, v, huv, hiuv, hadj, hje, hti⟩
      · simp only [repIdxMap, ht0, ↓reduceIte, Option.some.injEq] at hidx
        subst hidx; exact Or.inl (by rw [← hq', hf0, hj0])
      · simp only [repIdxMap, ht1, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hidx
        subst hidx; exact Or.inr (Or.inl (by rw [← hq', hf1, hj1]))
      · simp only [repIdxMap, ht2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
          Option.some.injEq] at hidx
        subst hidx
        exact Or.inr (Or.inr (Or.inl ⟨j.val, hj3, j.isLt, hjodd, by rw [← hq', hf2]⟩))
      · simp only [repIdxMap, hti, show 3 + i ≠ 0 by omega, show 3 + i ≠ 1 by omega,
          show 3 + i ≠ 2 by omega, ↓reduceIte, Option.some.injEq] at hidx
        subst hidx; exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hq', hf3, hjv]))))
      · simp only [repIdxMap, hti, show 3 + i ≠ 0 by omega, show 3 + i ≠ 1 by omega,
          show 3 + i ≠ 2 by omega, ↓reduceIte, Option.some.injEq] at hidx
        subst hidx
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, v, huv, hiuv, hadj, by rw [← hq', hf3, hje]⟩)))
  have hone_none : ∀ (q q' : ℕ), m ≤ q → (q, 1, q') ∉ (repairedFinDFA G i).trans := by
    intro q q' hge hmem
    rw [htr_mem] at hmem
    rcases hmem with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | hone
    · simp at h
    · simp at h
    · simp at h
    · simp at h
    · simp at h
    · rw [mem_repOneTrans_iff hi] at hone
      have hmeq : repM G.distinctVertices.length = m := rfl
      rw [hmeq] at hone
      rcases hone with h | h | ⟨_, _, hqm, _, h⟩ | h | ⟨u, v, _, _, _, h⟩
      · have := congrArg Prod.fst h; dsimp at this; omega
      · have := congrArg Prod.fst h; dsimp at this; have := repM_gt_one n; omega
      · have := congrArg Prod.fst h; dsimp at this; omega
      · have := congrArg Prod.fst h; dsimp at this; have := vertexSlot_lt_repM hi; omega
      · have := congrArg Prod.fst h; dsimp at this
        have hlt := edgeSlot_lt_repM u.isLt v.isLt; rw [hmeq] at hlt; omega
  rw [finDFA_language_eq_dispatchCounting (repairedFinDFA_wellFormed hi) hm h0 h1 h2 hci
    (repTarget G hi) rfl rfl rfl rfl hzero hone hone_none,
    dispatchCountingGraph_subDFA_language]
  ext w
  change (∃ a b t, repTarget G hi 0 ⟨a % m, Nat.mod_lt a hm⟩ = some t ∧ t ∈ Set.univ ∧
      fourPeriods c0 c1 c2 ci t ∣ b ∧
      w.map fin2ToBool = List.replicate a false ++ true :: List.replicate b false) ↔
    ∃ a b t, repPosIdx (graphAdj G) ⟨i, hi⟩ a = some t ∧ repPeriod n t.val ∣ b ∧
      w.map fin2ToBool = List.replicate a false ++ true :: List.replicate b false
  constructor
  · rintro ⟨a, b, t4, htar, -, hdvd, hw⟩
    unfold repTarget at htar
    rw [repPosIdx_mod] at htar
    cases hpos : repPosIdx (graphAdj G) ⟨i, hi⟩ a with
    | none => simp [hpos] at htar
    | some tK =>
      rw [hpos] at htar
      simp only [Option.bind_some, repIdxMap] at htar
      rcases repPosIdx_mem_four (graphAdj G) ⟨i, hi⟩ a tK hpos with h0' | h1' | h2' | h3'
      · simp only [h0', ↓reduceIte, Option.some.injEq] at htar; subst htar
        exact ⟨a, b, tK, hpos, by rwa [h0'], hw⟩
      · simp only [h1', Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at htar; subst htar
        exact ⟨a, b, tK, hpos, by rwa [h1'], hw⟩
      · simp only [h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
          Option.some.injEq] at htar; subst htar
        exact ⟨a, b, tK, hpos, by rwa [h2'], hw⟩
      · simp only [h3', show 3 + i ≠ 0 by omega, show 3 + i ≠ 1 by omega, show 3 + i ≠ 2 by omega,
          ↓reduceIte, Option.some.injEq] at htar; subst htar
        exact ⟨a, b, tK, hpos, by rwa [h3'], hw⟩
  · rintro ⟨a, b, tK, hpos, hdvd, hw⟩
    have htar_eq : repTarget G hi 0 ⟨a % m, Nat.mod_lt a hm⟩ = repIdxMap i n tK := by
      unfold repTarget; rw [repPosIdx_mod, hpos]; rfl
    rcases repPosIdx_mem_four (graphAdj G) ⟨i, hi⟩ a tK hpos with h0' | h1' | h2' | h3'
    · refine ⟨a, b, 0, ?_, trivial, by simpa [fourPeriods, c0, h0'] using hdvd, hw⟩
      rw [htar_eq]; simp [repIdxMap, h0']
    · refine ⟨a, b, 1, ?_, trivial, by simpa [fourPeriods, c1, h1'] using hdvd, hw⟩
      rw [htar_eq]; simp [repIdxMap, h1']
    · refine ⟨a, b, 2, ?_, trivial, by simpa [fourPeriods, c2, h2'] using hdvd, hw⟩
      rw [htar_eq]; simp [repIdxMap, h2']
    · refine ⟨a, b, 3, ?_, trivial, by simpa [fourPeriods, ci, h3'] using hdvd, hw⟩
      rw [htar_eq]; simp [repIdxMap, h3', show 3 + i ≠ 1 by omega, show 3 + i ≠ 2 by omega]

/-- Membership correctness of `threeColoringToMinImmersion`. -/
public theorem mem_threeColoring_iff_threeColoringToMinImmersion (G : Cslib.Complexity.Graph) :
    G ∈ Cslib.Complexity.ThreeColoring ↔ threeColoringToMinImmersion G ∈ MinImmersion := by
  unfold threeColoringToMinImmersion
  by_cases hempty : G.distinctVertices.isEmpty
  · simp only [hempty, ↓reduceIte]
    have hnil : G.distinctVertices = [] := List.isEmpty_iff.1 hempty
    have hvnil : G.vertices = [] := by
      cases hv : G.vertices with
      | nil => rfl
      | cons x xs =>
        have hmem : x ∈ G.distinctVertices := G.mem_distinctVertices.2 (by simp [hv])
        rw [hnil] at hmem; cases hmem
    constructor
    · intro _
      have hwf : (⟨2, [], 0⟩ : MinImmersionInstance).WellFormed := rfl
      exact ⟨hwf, 0, le_rfl, ⟨{
        graph := ⟨fun q => Fin.elim0 q⟩
        sub := fun i => Fin.elim0 i
        accepts := fun i => Fin.elim0 i
      }⟩⟩
    · intro _
      rw [Cslib.Complexity.ThreeColoring, Cslib.Complexity.mem_KColoring_iff]
      exact ⟨fun _ => 0, fun v hv => by simp [hvnil] at hv, fun u hu => by simp [hvnil] at hu⟩
  · have hempty' : G.distinctVertices.isEmpty = false := Bool.eq_false_iff.2 hempty
    simp only [hempty', Bool.false_eq_true, ↓reduceIte]
    have hn_pos : 0 < G.distinctVertices.length := by
      cases h : G.distinctVertices with
      | nil => simp [h] at hempty
      | cons _ _ => simp
    have hwf : (⟨2, (List.range G.distinctVertices.length).map (repairedFinDFA G),
        repBound G.distinctVertices.length⟩ : MinImmersionInstance).WellFormed := by
      rw [MinImmersionInstance.wellFormed_iff]
      simp only [List.mem_map, List.mem_range]
      rintro A ⟨i, hi, rfl⟩
      exact ⟨repairedFinDFA_wellFormed hi, rfl⟩
    have hlangs : (⟨2, (List.range G.distinctVertices.length).map (repairedFinDFA G),
        repBound G.distinctVertices.length⟩ : MinImmersionInstance).languages hwf =
        fun i : Fin ((List.range G.distinctVertices.length).map (repairedFinDFA G)).length =>
          pullBoolLang (repairedLangs (graphAdj G)
            ⟨i.val, by simpa using i.isLt⟩) := by
      funext i
      have hi : i.val < G.distinctVertices.length := by simpa using i.isLt
      have hget : ((List.range G.distinctVertices.length).map (repairedFinDFA G))[i.val] =
          repairedFinDFA G i.val := by simp
      rw [MinImmersionInstance.languages_apply]
      simpa [hget] using repairedFinDFA_language hi
    rw [mem_threeColoring_iff_graphAdj,
      repaired_lem_red hn_pos (graphAdj_symm G) (graphAdj_irrefl G), mem_MinImmersion_iff]
    have hlen_eq : ((List.range G.distinctVertices.length).map (repairedFinDFA G)).length =
        G.distinctVertices.length := by simp
    constructor
    · rintro ⟨k, hk, hI⟩
      refine ⟨hwf, k, hk, ?_⟩
      rw [hlangs]
      obtain ⟨I⟩ := (immersion_pullBoolLang_iff (repairedLangs (graphAdj G))).2 hI
      exact ⟨{
        graph := I.graph
        sub := fun i => I.sub ⟨i.val, lt_of_lt_of_eq i.isLt hlen_eq⟩
        accepts := fun i => I.accepts ⟨i.val, lt_of_lt_of_eq i.isLt hlen_eq⟩
      }⟩
    · rintro ⟨hwf', k, hk, ⟨I⟩⟩
      have hwf_eq : hwf' = hwf := Subsingleton.elim _ _
      subst hwf_eq
      rw [hlangs] at I
      refine ⟨k, hk, (immersion_pullBoolLang_iff (repairedLangs (graphAdj G))).1 ⟨{
        graph := I.graph
        sub := fun i => I.sub ⟨i.val, lt_of_lt_of_eq i.isLt hlen_eq.symm⟩
        accepts := fun i => I.accepts ⟨i.val, lt_of_lt_of_eq i.isLt hlen_eq.symm⟩
      }⟩⟩

/-! ### Polynomial-time computability of `threeColoringToMinImmersion` -/

private theorem computableInPolyTime_repK :
    ComputableInPolyTime repK encUnary encUnary := by
  have hres := unary_add' (id' (encIn := encUnary)) (const 3)
  exact hres

private theorem computableInPolyTime_repHalf :
    ComputableInPolyTime repHalf encUnary encUnary := by
  unfold repHalf
  have hn := id' (encIn := encUnary)
  have hK := computableInPolyTime_repK
  exact unary_add' (unary_add' (unary_add' (const 1) hn) (unary_mul' hn hn))
    (unary_mul' (unary_mul' (const 2) hK) hK)

private theorem computableInPolyTime_repM :
    ComputableInPolyTime repM encUnary encUnary := by
  have heq : repM = fun n => 2 * repHalf n + 2 := funext repM_eq_two_mul_repHalf_add_two
  rw [heq]
  exact unary_add' (unary_mul' (const 2) computableInPolyTime_repHalf) (const 2)

private theorem computableInPolyTime_repPeriod :
    ComputableInPolyTime (fun p : ℕ × ℕ => repPeriod p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hn := fst encUnary encUnary
  have ht := snd encUnary encUnary
  have hK := computableInPolyTime_repK.comp hn
  have hm := computableInPolyTime_repM.comp hn
  have hres := unary_add' (unary_mul' (unary_mul' (const 4) hK) hm)
    (unary_mul' (const 2) (unary_add' ht (const 1)))
  exact hres

private theorem computableInPolyTime_repBound :
    ComputableInPolyTime repBound encUnary encNat := by
  have hK := unary_to_binary.comp computableInPolyTime_repK
  have hm := unary_to_binary.comp computableInPolyTime_repM
  have hres := binary_add'
    (binary_add' (binary_mul' (const 3) hm)
      (binary_mul' (binary_mul' (binary_mul' (const 4) hK) hK) hm))
    (binary_mul' hK (binary_add' hK (const 1)))
  exact hres

private theorem computableInPolyTime_cycleZeroTrans :
    ComputableInPolyTime (fun p : ℕ × ℕ => cycleZeroTrans p.1 p.2)
      (encPair encUnary encUnary) (encList FinDFA.encTriple) := by
  unfold cycleZeroTrans
  refine mapWithInput (range.comp (snd encUnary encUnary)) ?_
  let E := encPair (encPair encUnary encUnary) encUnary
  have hoff : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) E encNat :=
    unary_to_binary.comp (fst (encPair encUnary encUnary) encUnary).fst'
  have hlen : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) E encNat :=
    unary_to_binary.comp (fst (encPair encUnary encUnary) encUnary).snd'
  have hj : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) E encNat :=
    unary_to_binary.comp (snd (encPair encUnary encUnary) encUnary)
  have hj1 := binary_add' hj (const 1)
  have hnext := ite_decide (decide_eq' hj1 hlen) (const 0) hj1
  exact (binary_add' hoff hj).prod ((const 0).prod (binary_add' hoff hnext))

private theorem computableInPolyTime_repOneTrans_edges :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (List.range p.1.distinctVertices.length).flatMap fun u =>
        (List.range p.1.distinctVertices.length).flatMap fun v =>
          if decide (u < v) && (decide (p.2 = u) || decide (p.2 = v)) &&
              p.1.adjBool (p.1.distinctVertices.getD u 0) (p.1.distinctVertices.getD v 0) then
            [(2 * (1 + p.1.distinctVertices.length + u * p.1.distinctVertices.length + v), 1,
              repM p.1.distinctVertices.length + repPeriod p.1.distinctVertices.length 0 +
                repPeriod p.1.distinctVertices.length 1 +
                repPeriod p.1.distinctVertices.length 2)]
          else [])
      (encPair Cslib.Complexity.encGraph encUnary) (encList FinDFA.encTriple) := by
  let E := encPair Cslib.Complexity.encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      E Cslib.Complexity.encGraph := fst _ _
  have hiU : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) E encUnary := snd _ _
  have hiB : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) E encNat :=
    unary_to_binary.comp hiU
  have hV : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices)
      E (encList encNat) := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG
  have hnU :
      ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
      E encUnary := (length_list encNat).comp hV
  have hnB :
      ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
      E encNat := unary_to_binary.comp hnU
  have hmU := computableInPolyTime_repM.comp hnU
  have hc0U := computableInPolyTime_repPeriod.comp (hnU.prod (const (encOut := encUnary) 0))
  have hc1U := computableInPolyTime_repPeriod.comp (hnU.prod (const (encOut := encUnary) 1))
  have hc2U := computableInPolyTime_repPeriod.comp (hnU.prod (const (encOut := encUnary) 2))
  have hoff3B := unary_to_binary.comp (unary_add' (unary_add' (unary_add' hmU hc0U) hc1U) hc2U)
  refine flatMapWithInput (range.comp hnU) ?_
  let E1 := encPair E encUnary
  have hp1 : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1) E1 E :=
    fst _ _
  have huU : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.2) E1 encUnary :=
    snd _ _
  refine flatMapWithInput (range.comp (hnU.comp hp1)) ?_
  let E2 := encPair E1 encUnary
  have hq2 : ComputableInPolyTime (fun r : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => r.1)
      E2 E1 := fst _ _
  have hp2 := hp1.comp hq2
  have huU2 := huU.comp hq2
  have hvU2 : ComputableInPolyTime (fun r : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => r.2)
      E2 encUnary := snd _ _
  have huB2 := unary_to_binary.comp huU2
  have hvB2 := unary_to_binary.comp hvU2
  have hiB2 := hiB.comp hp2
  have hnB2 := hnB.comp hp2
  have hV2 := hV.comp hp2
  have hG2 := hG.comp hp2
  have hVu := listGetDWithInput hV2 huU2 0
  have hVv := listGetDWithInput hV2 hvU2 0
  have hadj := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG2 hVu hVv
  have hcond := bool_and'
    (bool_and' (binary_lt' huB2 hvB2) (bool_or' (decide_eq' hiB2 huB2) (decide_eq' hiB2 hvB2)))
    hadj
  have hsrc := binary_mul' (const 2)
    (binary_add' (binary_add' (binary_add' (const 1) hnB2) (binary_mul' huB2 hnB2)) hvB2)
  have hsingle := (cons FinDFA.encTriple).comp
    ((hsrc.prod ((const (encOut := encNat) 1).prod (hoff3B.comp hp2))).prod
      (const (encOut := encList FinDFA.encTriple) []))
  exact ite' hcond hsingle (const (encOut := encList FinDFA.encTriple) [])

private theorem computableInPolyTime_repOneTrans :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => repOneTrans p.1 p.2)
      (encPair Cslib.Complexity.encGraph encUnary) (encList FinDFA.encTriple) := by
  unfold repOneTrans
  let E := encPair Cslib.Complexity.encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      E Cslib.Complexity.encGraph := fst _ _
  have hiU : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) E encUnary := snd _ _
  have hiB : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) E encNat :=
    unary_to_binary.comp hiU
  have hV : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices)
      E (encList encNat) := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG
  have hnU :
      ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
      E encUnary := (length_list encNat).comp hV
  have hmU := computableInPolyTime_repM.comp hnU
  have hc0U := computableInPolyTime_repPeriod.comp (hnU.prod (const (encOut := encUnary) 0))
  have hc1U := computableInPolyTime_repPeriod.comp (hnU.prod (const (encOut := encUnary) 1))
  have hc2U := computableInPolyTime_repPeriod.comp (hnU.prod (const (encOut := encUnary) 2))
  have hoff0B := unary_to_binary.comp hmU
  have hoff1B := unary_to_binary.comp (unary_add' hmU hc0U)
  have hoff2B := unary_to_binary.comp (unary_add' (unary_add' hmU hc0U) hc1U)
  have hoff3B := unary_to_binary.comp (unary_add' (unary_add' (unary_add' hmU hc0U) hc1U) hc2U)
  have hpart1 :=
    (cons FinDFA.encTriple).comp
      (((const (encIn := E) (encOut := encNat) 0).prod
        ((const (encIn := E) (encOut := encNat) 1).prod hoff0B)).prod
        ((cons FinDFA.encTriple).comp
          (((const (encIn := E) (encOut := encNat) 1).prod
            ((const (encIn := E) (encOut := encNat) 1).prod hoff1B)).prod
            (const (encIn := E) (encOut := encList FinDFA.encTriple) []))))
  have hpart2 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (List.range (repHalf p.1.distinctVertices.length)).map fun t =>
        (2 * t + 3, 1, repM p.1.distinctVertices.length +
          repPeriod p.1.distinctVertices.length 0 + repPeriod p.1.distinctVertices.length 1))
      E (encList FinDFA.encTriple) := by
    refine mapWithInput (range.comp (computableInPolyTime_repHalf.comp hnU)) ?_
    have hp := fst E encUnary
    have htB := unary_to_binary.comp (snd E encUnary)
    have hres := (binary_add' (binary_mul' (const 2) htB) (const 3)).prod
      ((const (encIn := encPair E encUnary) (encOut := encNat) 1).prod (hoff2B.comp hp))
    exact hres
  have hpart3 :=
    (cons FinDFA.encTriple).comp
      (((binary_mul' (const 2) (binary_add' (const 1) hiB)).prod
        ((const (encIn := E) (encOut := encNat) 1).prod hoff3B)).prod
          (const (encIn := E) (encOut := encList FinDFA.encTriple) []))
  have happ := listAppend FinDFA.encTriple
  have hres := happ.comp ((happ.comp ((happ.comp (hpart1.prod hpart2)).prod hpart3)).prod
    computableInPolyTime_repOneTrans_edges)
  exact hres

private theorem computableInPolyTime_repairedFinDFA :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => repairedFinDFA p.1 p.2)
      (encPair Cslib.Complexity.encGraph encUnary) FinDFA.encFinDFA := by
  unfold repairedFinDFA
  let E := encPair Cslib.Complexity.encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      E Cslib.Complexity.encGraph := fst _ _
  have hiU : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) E encUnary := snd _ _
  have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG
  have hnU :
      ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
      E encUnary := (length_list encNat).comp hV
  have hmU := computableInPolyTime_repM.comp hnU
  have hc0U := computableInPolyTime_repPeriod.comp (hnU.prod (const (encOut := encUnary) 0))
  have hc1U := computableInPolyTime_repPeriod.comp (hnU.prod (const (encOut := encUnary) 1))
  have hc2U := computableInPolyTime_repPeriod.comp (hnU.prod (const (encOut := encUnary) 2))
  have hciU := computableInPolyTime_repPeriod.comp (hnU.prod (unary_add' (const 3) hiU))
  have hoff0U := hmU
  have hoff1U := unary_add' hmU hc0U
  have hoff2U := unary_add' hoff1U hc1U
  have hoff3U := unary_add' hoff2U hc2U
  have hnsU := unary_add' hoff3U hciU
  have hacc :=
    (cons encNat).comp ((unary_to_binary.comp hoff0U).prod
      ((cons encNat).comp ((unary_to_binary.comp hoff1U).prod
        ((cons encNat).comp ((unary_to_binary.comp hoff2U).prod
          ((cons encNat).comp ((unary_to_binary.comp hoff3U).prod
            (const (encIn := E) (encOut := encList encNat) []))))))))
  have hz0 := computableInPolyTime_cycleZeroTrans.comp
    ((const (encIn := E) (encOut := encUnary) 0).prod hmU)
  have hz1 := computableInPolyTime_cycleZeroTrans.comp (hoff0U.prod hc0U)
  have hz2 := computableInPolyTime_cycleZeroTrans.comp (hoff1U.prod hc1U)
  have hz3 := computableInPolyTime_cycleZeroTrans.comp (hoff2U.prod hc2U)
  have hz4 := computableInPolyTime_cycleZeroTrans.comp (hoff3U.prod hciU)
  have happ := listAppend FinDFA.encTriple
  have htr := happ.comp ((happ.comp ((happ.comp ((happ.comp
    ((happ.comp (hz0.prod hz1)).prod hz2)).prod hz3)).prod hz4)).prod
    computableInPolyTime_repOneTrans)
  have hres := FinDFA.computableInPolyTime_mk
    (const (encIn := E) (encOut := encUnary) 2) hnsU
    (const (encIn := E) (encOut := encNat) 0) hacc htr
  exact hres

/-- `threeColoringToMinImmersion` is computable in polynomial time. -/
public theorem computableInPolyTime_threeColoringToMinImmersion :
    ComputableInPolyTime threeColoringToMinImmersion
      Cslib.Complexity.encGraph encMinImmersion := by
  unfold threeColoringToMinImmersion
  have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hempty : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.isEmpty)
      Cslib.Complexity.encGraph encBool := (listIsEmpty' encNat).comp hV
  have hnU : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      Cslib.Complexity.encGraph encUnary := (length_list encNat).comp hV
  have hds : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).map (repairedFinDFA G))
      Cslib.Complexity.encGraph (encList FinDFA.encFinDFA) :=
    mapWithInput (range.comp hnU) computableInPolyTime_repairedFinDFA
  have hb := computableInPolyTime_repBound.comp hnU
  exact ite' hempty (const (⟨2, [], 0⟩ : MinImmersionInstance))
    (computableInPolyTime_minImmersion_mk (const 2) hds hb)

/-- Polynomial-time reduction `ThreeColoring ≤_p MinImmersion` (Section 3 of
Gauwin–Muscholl–Raskin, using the repaired binary-alphabet construction). -/
public theorem polyTimeReducible_threeColoring_minImmersion :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encGraph encMinImmersion
      Cslib.Complexity.ThreeColoring MinImmersion :=
  ⟨threeColoringToMinImmersion, computableInPolyTime_threeColoringToMinImmersion,
    mem_threeColoring_iff_threeColoringToMinImmersion⟩

end Papers.arxiv_1907_09563
