module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Loff and Sagnik Mukhopadhyay, "Lifting
   Theorems for Equality", lipics-stacs-2019-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_50.Defs
public import CslibFrontier.Computability.DecisionTree.Prune
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Complexity Measures, Counterexample, and Tea-Break Lower Bound

Formalization of query complexity relations and explicit lower/upper bounds in
`lipics-stacs-2019-50` ("Lifting Theorems for Equality"):
* Pruning and leaf-count bounds for `0`-depth `zeroDepth`,
* Lemma 11 (equivalence of `D_0^{dt}` and `D_{AND}^{dt}` up to `⌈log₂(p+1)⌉`),
* Lemma 12 (relation between `D_0^{dt}` and `L^{dt}`, including the binary entropy bound),
* Refutation of Conjecture 4 and Remark 14 (`D^{dt} ≥ p`, `D_0^{dt} = 1`, `D^{cc}(f ∘ Eq_n) ≤ n+1`),
* Lower bound `D_0^{dt}(F) ≥ p` for Bob's tea-break puzzle `F`.
-/

public section

namespace Papers.lipics_stacs_2019_50

open Finset Cslib Cslib.Communication Cslib.BitString

/-! ### Pruning and leaf count bounds for 0-depth -/

/-- Pruning never increases the `0`-depth of a decision tree. -/
theorem zeroDepth_prune_le {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    (ρ : PartialAssignment ι) : zeroDepth (t.prune ρ) ≤ zeroDepth t := by
  induction t generalizing ρ with
  | leaf b => simp [DecisionTree.prune]
  | node i left right ihl ihr =>
    simp only [DecisionTree.prune]
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        have := ihl ρ
        simp only [zeroDepth_node]
        omega
      | true =>
        have := ihr ρ
        simp only [zeroDepth_node]
        omega
    | none =>
      have hl := ihl (Function.update ρ i (some false))
      have hr := ihr (Function.update ρ i (some true))
      simp only [zeroDepth_node]
      omega

/-- A decision tree of depth `≤ d` and `0`-depth `≤ q` has at most `∑_{j=0}^q C(d, j)` leaves. -/
theorem leafCount_le_sum_choose_zeroDepth {ι β : Type*} (t : DecisionTree ι β) {q d : ℕ}
    (hq : zeroDepth t ≤ q) (hd : t.depth ≤ d) :
    t.leafCount ≤ ∑ j ∈ Finset.range (q + 1), d.choose j := by
  induction t generalizing q d with
  | leaf =>
    rw [Finset.sum_range_succ']
    simp [DecisionTree.leafCount]
  | node i left right ihl ihr =>
    simp only [DecisionTree.depth_node, zeroDepth_node] at hd hq
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hl := ihl (q := q') (d := d') (by omega) (by omega)
    have hr := ihr (q := q' + 1) (d := d') (by omega) (by omega)
    have hsum :
        (∑ j ∈ Finset.range (q' + 1 + 1), d'.choose j) +
          (∑ j ∈ Finset.range (q' + 1), d'.choose j) =
          ∑ j ∈ Finset.range (q' + 1 + 1), (d' + 1).choose j := by
      simpa only [BitString.ballSize] using (BitString.ballSize_succ_succ d' q').symm
    change left.leafCount + right.leafCount ≤ _
    omega

/-- A tree with `0`-depth `0` is a single leaf. -/
theorem leafCount_eq_one_of_zeroDepth_eq_zero {ι β : Type*} {t : DecisionTree ι β}
    (h : zeroDepth t = 0) : t.leafCount = 1 := by
  cases t with
  | leaf => rfl
  | node i l r =>
    simp only [zeroDepth_node] at h
    omega

/-! ### Lemma 11: Equivalence of `D_0^{dt}` and `D_{AND}^{dt}` -/

private def queryAndList {ι β : Type*} :
    List ι → DecisionTree ι β → DecisionTree ι β → DecisionTree ι β
  | [], _, t₁ => t₁
  | i :: l, t₀, t₁ => DecisionTree.node i t₀ (queryAndList l t₀ t₁)

private theorem eval_queryAndList {ι β : Type*} (l : List ι)
    (t₀ t₁ : DecisionTree ι β) (z : ι → Bool) :
    (queryAndList l t₀ t₁).eval z =
      cond (decide (∀ i ∈ l, z i = true)) (t₁.eval z) (t₀.eval z) := by
  induction l with
  | nil => simp [queryAndList]
  | cons i l ih =>
    simp only [queryAndList, DecisionTree.eval_node, ih, List.mem_cons, forall_eq_or_imp]
    cases hzi : z i
    · simp
    · simp

private theorem zeroDepth_queryAndList_le {ι β : Type*} (l : List ι)
    (t₀ t₁ : DecisionTree ι β) :
    zeroDepth (queryAndList l t₀ t₁) ≤ max (zeroDepth t₀ + 1) (zeroDepth t₁) := by
  induction l with
  | nil =>
    simp only [queryAndList]
    omega
  | cons i l ih =>
    simp only [queryAndList, zeroDepth_node]
    omega

/-- Convert an AND decision tree into an ordinary decision tree with `0`-depth at most its
AND-depth. -/
noncomputable def andTreeToDecisionTree {ι β : Type*} : AndDecisionTree ι β → DecisionTree ι β
  | .leaf b => .leaf b
  | .node Q t₀ t₁ => queryAndList Q.toList (andTreeToDecisionTree t₀) (andTreeToDecisionTree t₁)

theorem eval_andTreeToDecisionTree {ι β : Type*} (t : AndDecisionTree ι β) (z : ι → Bool) :
    (andTreeToDecisionTree t).eval z = t.eval z := by
  induction t with
  | leaf b => simp [andTreeToDecisionTree]
  | node Q t₀ t₁ ih₀ ih₁ =>
    simp only [andTreeToDecisionTree, eval_queryAndList, AndDecisionTree.eval_node, ih₀, ih₁]
    simp [Finset.mem_toList]

theorem zeroDepth_andTreeToDecisionTree_le {ι β : Type*} (t : AndDecisionTree ι β) :
    zeroDepth (andTreeToDecisionTree t) ≤ t.depth := by
  induction t with
  | leaf b => simp [andTreeToDecisionTree]
  | node Q t₀ t₁ ih₀ ih₁ =>
    simp only [andTreeToDecisionTree, AndDecisionTree.depth_node]
    have h := zeroDepth_queryAndList_le Q.toList (andTreeToDecisionTree t₀)
      (andTreeToDecisionTree t₁)
    omega

/-- **Lemma 11 (Part 1).** For any Boolean relation `f`, `D_0^{dt}(f) ≤ D_{AND}^{dt}(f)`. -/
theorem lemma_11_eD0_le_eDand {p : ℕ} {C : Type*} (f : BoolRel p C) :
    eD0 f ≤ eDand f := by
  rw [le_eDand_iff]
  intro t ht
  have hsol : SolvesTree (andTreeToDecisionTree t) f :=
    (solvesTree_iff _ _).mpr fun z hz => by
      rw [eval_andTreeToDecisionTree]
      exact (AndDecisionTree.solves_iff t f).mp ht z hz
  exact (eD0_le_zeroDepth hsol).trans (by exact_mod_cast zeroDepth_andTreeToDecisionTree_le t)

private def trueSpine {ι β : Type*} : DecisionTree ι β → List (ι × DecisionTree ι β) × β
  | .leaf b => ([], b)
  | .node i t₀ t₁ =>
    let res := trueSpine t₁
    ((i, t₀) :: res.1, res.2)

private theorem trueSpine_length_le_depth {ι β : Type*} (t : DecisionTree ι β) :
    (trueSpine t).1.length ≤ t.depth := by
  induction t with
  | leaf => simp [trueSpine]
  | node i t₀ t₁ _ ih₁ =>
    simp only [trueSpine, List.length_cons, DecisionTree.depth_node]
    omega

private theorem trueSpine_zeroDepth_lt {ι β : Type*} (t : DecisionTree ι β) :
    ∀ e ∈ (trueSpine t).1, zeroDepth e.2 + 1 ≤ zeroDepth t := by
  induction t with
  | leaf => simp [trueSpine]
  | node i t₀ t₁ _ ih₁ =>
    intro e he
    simp only [trueSpine, List.mem_cons] at he
    simp only [zeroDepth_node]
    rcases he with rfl | he'
    · dsimp only
      omega
    · have := ih₁ e he'
      omega

private def evalSpine {ι β : Type*} :
    List (ι × AndDecisionTree ι β) → AndDecisionTree ι β → (ι → Bool) → β
  | [], fallback, z => fallback.eval z
  | (i, a) :: l, fallback, z => cond (z i) (evalSpine l fallback z) (a.eval z)

private theorem evalSpine_append {ι β : Type*} (l₁ l₂ : List (ι × AndDecisionTree ι β))
    (fallback : AndDecisionTree ι β) (z : ι → Bool) :
    evalSpine (l₁ ++ l₂) fallback z =
      cond (decide (∀ e ∈ l₁, z e.1 = true))
        (evalSpine l₂ fallback z) (evalSpine l₁ fallback z) := by
  induction l₁ with
  | nil => simp [evalSpine]
  | cons e l₁ ih =>
    simp only [List.cons_append, evalSpine, List.mem_cons, forall_eq_or_imp, ih]
    cases hze : z e.1
    · simp
    · simp

private theorem evalSpine_eq_of_exists_false {ι β : Type*}
    (l : List (ι × AndDecisionTree ι β)) (f₁ f₂ : AndDecisionTree ι β) (z : ι → Bool)
    (h : ∃ e ∈ l, z e.1 = false) :
    evalSpine l f₁ z = evalSpine l f₂ z := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    simp only [evalSpine]
    cases hze : z e.1
    · simp
    · simp only [Bool.cond_true]
      apply ih
      rcases h with ⟨e', he', hze'⟩
      rcases List.mem_cons.mp he' with rfl | hl
      · exact absurd (hze.symm.trans hze') (by decide)
      · exact ⟨e', hl, hze'⟩

private def spineBinarySearch {ι β : Type*} [DecidableEq ι] :
    ℕ → List (ι × AndDecisionTree ι β) → AndDecisionTree ι β → AndDecisionTree ι β
  | 0, _, fallback => fallback
  | b + 1, l, fallback =>
    if l.length = 0 then fallback
    else
      let m := (l.length + 1) / 2
      let l₁ := l.take m
      let l₂ := l.drop m
      let Q : Finset ι := (l₁.map Prod.fst).toFinset
      let tTrue := spineBinarySearch b l₂ fallback
      let tFalse := match l₁.getLast? with
        | none => fallback
        | some (_, aLast) => spineBinarySearch b l₁.dropLast aLast
      AndDecisionTree.node Q tFalse tTrue

private theorem eval_spineBinarySearch {ι β : Type*} [DecidableEq ι] :
    ∀ (b : ℕ) (l : List (ι × AndDecisionTree ι β)) (fallback : AndDecisionTree ι β),
      l.length + 1 ≤ 2 ^ b → ∀ (z : ι → Bool),
      (spineBinarySearch b l fallback).eval z = evalSpine l fallback z := by
  intro b
  induction b with
  | zero =>
    intro l fallback hlen z
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    rfl
  | succ b ih =>
    intro l fallback hlen z
    simp only [spineBinarySearch]
    split_ifs with h0
    · have hl : l = [] := List.eq_nil_of_length_eq_zero h0
      subst hl
      rfl
    · set m := (l.length + 1) / 2
      set l₁ := l.take m
      set l₂ := l.drop m
      have hm_pos : 1 ≤ m := by omega
      have hm_le : m ≤ l.length := by omega
      have hl₁_len : l₁.length = m := by simp [l₁, hm_le]
      have hl₂_len : l₂.length = l.length - m := by simp [l₂]
      have hl₁_ne : l₁ ≠ [] := by intro h; rw [h] at hl₁_len; simp at hl₁_len; omega
      have hQ_iff : (∀ i ∈ (l₁.map Prod.fst).toFinset, z i = true) ↔
          (∀ e ∈ l₁, z e.1 = true) := by
        simp only [List.mem_toFinset, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
      have hsplit : l = l₁ ++ l₂ := (List.take_append_drop m l).symm
      rw [AndDecisionTree.eval_node]
      conv_rhs => rw [hsplit, evalSpine_append]
      have hdec : decide (∀ i ∈ (l₁.map Prod.fst).toFinset, z i = true) =
          decide (∀ e ∈ l₁, z e.1 = true) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [decide_eq_true_eq] using hQ_iff
      rw [hdec]
      cases hall : decide (∀ e ∈ l₁, z e.1 = true)
      · simp only [Bool.cond_false]
        have hex : ∃ e ∈ l₁, z e.1 = false := by
          rw [decide_eq_false_iff_not] at hall
          push Not at hall
          obtain ⟨e, he, hze⟩ := hall
          exact ⟨e, he, Bool.eq_false_iff.mpr hze⟩
        obtain ⟨aLast_i, aLast, hlast⟩ : ∃ i a, l₁.getLast? = some (i, a) := by
          cases h : l₁.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp h) hl₁_ne
          | some p => exact ⟨p.1, p.2, rfl⟩
        rw [hlast]
        have hdrop_len : l₁.dropLast.length + 1 ≤ 2 ^ b := by
          rw [List.length_dropLast, hl₁_len]
          have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
          omega
        rw [ih l₁.dropLast aLast hdrop_len z]
        have hl₁_eq : l₁ = l₁.dropLast ++ [(aLast_i, aLast)] := by
          have := List.dropLast_append_getLast hl₁_ne
          have hgl : l₁.getLast hl₁_ne = (aLast_i, aLast) := by
            rw [List.getLast?_eq_some_getLast hl₁_ne] at hlast
            exact Option.some.inj hlast
          rw [hgl] at this
          exact this.symm
        conv_rhs => rw [hl₁_eq, evalSpine_append]
        by_cases hinit : ∀ e ∈ l₁.dropLast, z e.1 = true
        · have hfalse_last : z aLast_i = false := by
            rcases hex with ⟨e, he, hze⟩
            rw [hl₁_eq, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact absurd ((hinit e he).symm.trans hze) (by decide)
            · exact hze
          have hinit_eval : evalSpine l₁.dropLast aLast z = aLast.eval z := by
            have := evalSpine_append l₁.dropLast [] aLast z
            simp only [List.append_nil, evalSpine, decide_eq_true hinit, Bool.cond_true] at this
            exact this
          simp [decide_eq_true hinit, evalSpine, hfalse_last, hinit_eval]
        · have hex_init : ∃ e ∈ l₁.dropLast, z e.1 = false := by
            push Not at hinit
            obtain ⟨e, he, hze⟩ := hinit
            exact ⟨e, he, Bool.eq_false_iff.mpr hze⟩
          simp only [decide_eq_false hinit, Bool.cond_false]
          exact evalSpine_eq_of_exists_false l₁.dropLast aLast fallback z hex_init
      · simp only [Bool.cond_true]
        have hl₂_bd : l₂.length + 1 ≤ 2 ^ b := by
          have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
          omega
        exact ih l₂ fallback hl₂_bd z

private theorem depth_spineBinarySearch_le {ι β : Type*} [DecidableEq ι] :
    ∀ (b : ℕ) (l : List (ι × AndDecisionTree ι β)) (fallback : AndDecisionTree ι β) (D : ℕ),
      fallback.depth ≤ D → (∀ e ∈ l, e.2.depth ≤ D) →
      (spineBinarySearch b l fallback).depth ≤ b + D := by
  intro b
  induction b with
  | zero =>
    intro l fallback D hfb _
    simpa [spineBinarySearch] using hfb
  | succ b ih =>
    intro l fallback D hfb hl
    simp only [spineBinarySearch]
    split_ifs with h0
    · omega
    · simp only [AndDecisionTree.depth_node]
      set m := (l.length + 1) / 2
      set l₁ := l.take m
      set l₂ := l.drop m
      have htrue : (spineBinarySearch b l₂ fallback).depth ≤ b + D :=
        ih l₂ fallback D hfb fun e he => hl e (List.mem_of_mem_drop he)
      have hfalse : (match l₁.getLast? with
          | none => fallback
          | some (_, aLast) => spineBinarySearch b l₁.dropLast aLast).depth ≤ b + D := by
        cases hlast : l₁.getLast? with
        | none =>
          dsimp only
          omega
        | some p =>
          have hp_mem : p ∈ l₁ := List.mem_of_getLast? hlast
          have hp_l : p ∈ l := List.mem_of_mem_take hp_mem
          exact ih l₁.dropLast p.2 D (hl p hp_l) fun e he =>
            hl e (List.mem_of_mem_take (List.dropLast_subset l₁ he))
      omega

private theorem exists_andTree_of_decisionTree {p : ℕ} {C : Type*} :
    ∀ (d : ℕ) (t : DecisionTree (Fin p) C),
      zeroDepth t ≤ d → t.depth ≤ p →
      ∃ a : AndDecisionTree (Fin p) C,
        (∀ z, a.eval z = t.eval z) ∧ a.depth ≤ d * Nat.clog 2 (p + 1) := by
  intro d
  induction d with
  | zero =>
    intro t ht _
    cases t with
    | leaf c => exact ⟨AndDecisionTree.leaf c, fun _ => by simp, by simp⟩
    | node i t₀ t₁ =>
      simp only [zeroDepth_node] at ht
      omega
  | succ d ih =>
    intro t ht hdep
    let sp := trueSpine t
    have hsp_len : sp.1.length ≤ p := (trueSpine_length_le_depth t).trans hdep
    have hsp_sub : ∀ e ∈ sp.1, ∃ a : AndDecisionTree (Fin p) C,
        (∀ z, a.eval z = e.2.eval z) ∧ a.depth ≤ d * Nat.clog 2 (p + 1) := by
      intro e he
      have hz := trueSpine_zeroDepth_lt t e he
      let hpr := e.2.prune PartialAssignment.empty
      have hpr_z : zeroDepth hpr ≤ d := (zeroDepth_prune_le e.2 _).trans (by omega)
      have hpr_d : hpr.depth ≤ p := by
        simpa [hpr, Fintype.card_fin] using DecisionTree.depth_prune_empty_le_card e.2
      obtain ⟨a, ha_eval, ha_dep⟩ := ih hpr hpr_z hpr_d
      refine ⟨a, fun z => (ha_eval z).trans (DecisionTree.eval_prune_empty e.2 z), ha_dep⟩
    let lA : List (Fin p × AndDecisionTree (Fin p) C) :=
      sp.1.attach.map fun ⟨e, he⟩ => (e.1, (hsp_sub e he).choose)
    let a := spineBinarySearch (Nat.clog 2 (p + 1)) lA (AndDecisionTree.leaf sp.2)
    have hlA_len : lA.length + 1 ≤ 2 ^ Nat.clog 2 (p + 1) := by
      have : lA.length = sp.1.length := by simp [lA]
      rw [this]
      exact (Nat.add_le_add_right hsp_len 1).trans (Nat.le_pow_clog (by decide) (p + 1))
    refine ⟨a, fun z => ?_, ?_⟩
    · rw [eval_spineBinarySearch (Nat.clog 2 (p + 1)) lA (AndDecisionTree.leaf sp.2) hlA_len z]
      have hspine_eval : ∀ (u : DecisionTree (Fin p) C)
          (fA : ∀ e ∈ (trueSpine u).1, AndDecisionTree (Fin p) C),
          (∀ e (he : e ∈ (trueSpine u).1), (fA e he).eval z = e.2.eval z) →
          evalSpine ((trueSpine u).1.attach.map fun ⟨e, he⟩ => (e.1, fA e he))
            (AndDecisionTree.leaf (trueSpine u).2) z = u.eval z := by
        intro u
        induction u with
        | leaf c =>
          intro fA _
          simp [trueSpine, evalSpine]
        | node i t₀ t₁ _ ih₁ =>
          intro fA hf
          simp only [trueSpine, List.attach_cons, List.map_cons, evalSpine,
            DecisionTree.eval_node]
          cases hzi : z i
          · simp only [Bool.cond_false]
            exact hf (i, t₀) (List.mem_cons_self ..)
          · simp only [Bool.cond_true]
            have hmap :
                List.map (fun x : {x // x ∈ (i, t₀) :: (trueSpine t₁).1} => (x.1.1, fA x.1 x.2))
                  (List.map (fun x : {x // x ∈ (trueSpine t₁).1} =>
                    (⟨x.1, List.mem_cons_of_mem _ x.2⟩ :
                      {x // x ∈ (i, t₀) :: (trueSpine t₁).1})) (trueSpine t₁).1.attach) =
                (trueSpine t₁).1.attach.map
                  fun x => (x.1.1, fA x.1 (List.mem_cons_of_mem _ x.2)) := by
              rw [List.map_map]
              rfl
            rw [hmap]
            exact ih₁ (fun e he => fA e (List.mem_cons_of_mem _ he))
              (fun e he => hf e (List.mem_cons_of_mem _ he))
      exact hspine_eval t (fun e he => (hsp_sub e he).choose)
        (fun e he => (hsp_sub e he).choose_spec.1 z)
    · have hdep_le := depth_spineBinarySearch_le (Nat.clog 2 (p + 1)) lA
        (AndDecisionTree.leaf sp.2) (d * Nat.clog 2 (p + 1)) (by simp) (by
          intro e he
          simp only [lA, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
          obtain ⟨e', he', rfl⟩ := he
          exact (hsp_sub e' he').choose_spec.2)
      rw [Nat.succ_mul, Nat.add_comm]
      exact hdep_le

/-- **Lemma 11 (Part 2).** For any Boolean relation `f` on `p` bits with nonempty output type `C`,
`D_{AND}^{dt}(f) ≤ ⌈log₂(p + 1)⌉ · D_0^{dt}(f)`. -/
theorem lemma_11_eDand_le_clog_mul_eD0 {p : ℕ} {C : Type*} [Nonempty C] (f : BoolRel p C) :
    eDand f ≤ (Nat.clog 2 (p + 1) : ℕ∞) * eD0 f := by
  generalize hd : eD0 f = d
  induction d using ENat.recTopCoe with
  | top =>
    by_cases hp : p = 0
    · subst hp
      have hd_top : (⊤ : ℕ∞) ≤ eD0 f := hd.symm.le
      rw [le_eD0_iff] at hd_top
      obtain ⟨c₀⟩ := ‹Nonempty C›
      exfalso
      by_cases hex : ∃ c, f Fin.elim0 c
      · obtain ⟨c, hc⟩ := hex
        have hleaf : SolvesTree (DecisionTree.leaf c : DecisionTree (Fin 0) C) f :=
          (solvesTree_iff _ _).mpr fun z _ => by
            have hz : z = Fin.elim0 := Subsingleton.elim z Fin.elim0
            simpa [hz] using hc
        have := hd_top (.leaf c) hleaf
        simp at this
      · have hleaf : SolvesTree (DecisionTree.leaf c₀ : DecisionTree (Fin 0) C) f :=
          (solvesTree_iff _ _).mpr fun z hz => by
            have : z = Fin.elim0 := Subsingleton.elim z Fin.elim0
            exact absurd (this ▸ hz) hex
        have := hd_top (.leaf c₀) hleaf
        simp at this
    · have hpos : 0 < Nat.clog 2 (p + 1) := Nat.clog_pos (by decide) (by omega)
      simp [show (Nat.clog 2 (p + 1) : ℕ∞) ≠ 0 by exact_mod_cast hpos.ne']
  | coe d =>
    obtain ⟨t, ht, htz⟩ := eD0_le_nat_iff.mp hd.le
    let t' := t.prune PartialAssignment.empty
    have ht' : SolvesTree t' f := (solvesTree_iff _ _).mpr fun z hz => by
      simpa [t', DecisionTree.eval_prune_empty] using (solvesTree_iff t f).mp ht z hz
    have ht'_z : zeroDepth t' ≤ d := (zeroDepth_prune_le t _).trans htz
    have ht'_d : t'.depth ≤ p := by
      simpa [t', Fintype.card_fin] using DecisionTree.depth_prune_empty_le_card t
    obtain ⟨a, ha_eval, ha_dep⟩ := exists_andTree_of_decisionTree d t' ht'_z ht'_d
    have ha_sol : a.Solves f := (AndDecisionTree.solves_iff a f).mpr fun z hz => by
      rw [ha_eval]
      exact (solvesTree_iff t' f).mp ht' z hz
    exact (eDand_le_depth ha_sol).trans (by exact_mod_cast (by rw [mul_comm]; exact ha_dep))

/-! ### Lemma 12: Leaf complexity and 0-query complexity -/

/-- For `p ≥ 2`, `∑_{j=0}^d C(p, j) ≤ p^{d + 1}`. -/
theorem sum_choose_le_pow {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), p.choose j ≤ p ^ (d + 1) := by
  have h1 : ∀ j, p.choose j ≤ p ^ j := fun j => by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow p j)
  have hgeom : (p - 1) * ∑ j ∈ Finset.range (d + 1), p ^ j = p ^ (d + 1) - 1 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hpow : 1 ≤ p ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      have hmul : (p - 1) * p ^ (d + 1) = p ^ (d + 1 + 1) - p ^ (d + 1) := by
        rw [Nat.sub_mul, one_mul, pow_succ' p (d + 1)]
      rw [hmul]
      have hle : p ^ (d + 1) ≤ p ^ (d + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hsum_le : ∑ j ∈ Finset.range (d + 1), p.choose j ≤ ∑ j ∈ Finset.range (d + 1), p ^ j :=
    Finset.sum_le_sum fun j _ => h1 j
  have hp1 : 1 ≤ p - 1 := by omega
  have hmul_le : ∑ j ∈ Finset.range (d + 1), p ^ j ≤
      (p - 1) * ∑ j ∈ Finset.range (d + 1), p ^ j :=
    Nat.le_mul_of_pos_left _ hp1
  omega

/-- **Lemma 12 (Counting form).** For `p ≥ 2` and any tree `t` solving `f`,
`L^{dt}(f) ≤ p^{zeroDepth t + 1}`. -/
theorem lemma_12_eLdt_le_pow {p : ℕ} {C : Type*} (hp : 2 ≤ p) (f : BoolRel p C)
    {t : DecisionTree (Fin p) C} (ht : SolvesTree t f) :
    eLdt f ≤ (p ^ (zeroDepth t + 1) : ℕ) := by
  let t' := t.prune PartialAssignment.empty
  have ht' : SolvesTree t' f := (solvesTree_iff _ _).mpr fun z hz => by
    simpa [t', DecisionTree.eval_prune_empty] using (solvesTree_iff t f).mp ht z hz
  have ht'_z : zeroDepth t' ≤ zeroDepth t := zeroDepth_prune_le t _
  have ht'_d : t'.depth ≤ p := by
    simpa [t', Fintype.card_fin] using DecisionTree.depth_prune_empty_le_card t
  have hleaf := (leafCount_le_sum_choose_zeroDepth t' ht'_z ht'_d).trans
    (sum_choose_le_pow hp (zeroDepth t))
  exact (eLdt_le_leafCount ht').trans (by exact_mod_cast hleaf)

/-- **Lemma 12 (Logarithmic form).** For `p ≥ 2` and finite `d = D_0^{dt}(f)`, `L = L^{dt}(f)`,
`D_0^{dt}(f) ≥ (log₂ L^{dt}(f)) / (log₂ p) - 1`. -/
theorem lemma_12_log_eLdt_div_log_sub_one_le {p : ℕ} {C : Type*} (hp : 2 ≤ p)
    (f : BoolRel p C) {d L : ℕ} (hd : eD0 f = d) (hL : eLdt f = L) :
    Real.logb 2 (L : ℝ) / Real.logb 2 (p : ℝ) - 1 ≤ (d : ℝ) := by
  obtain ⟨t, ht, htz⟩ := eD0_le_nat_iff.mp hd.le
  have hle_enat : (L : ℕ∞) ≤ (p ^ (zeroDepth t + 1) : ℕ) := hL ▸ lemma_12_eLdt_le_pow hp f ht
  have hle_nat : L ≤ p ^ (d + 1) :=
    (Nat.cast_le (α := ℕ∞).mp hle_enat).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlogp_pos : 0 < Real.logb 2 (p : ℝ) := Real.logb_pos (by norm_num) hp_gt1
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · simp only [Nat.cast_zero, Real.logb_zero, zero_div]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  · have hlog_le : Real.logb 2 (L : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * Real.logb 2 (p : ℝ) := by
      calc Real.logb 2 (L : ℝ) ≤ Real.logb 2 ((p ^ (d + 1) : ℕ) : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hLpos)
              (by exact_mod_cast hle_nat)
        _ = Real.logb 2 ((p : ℝ) ^ (d + 1)) := by rw [Nat.cast_pow]
        _ = ((d + 1 : ℕ) : ℝ) * Real.logb 2 (p : ℝ) := Real.logb_pow 2 (p : ℝ) (d + 1)
    rw [sub_le_iff_le_add, div_le_iff₀ hlogp_pos]
    push_cast at hlog_le
    linarith

/-- Stronger bound for Theorem 8: for `p ≥ 2` and finite `d = D_0^{dt}(f)`, `L = L^{dt}(f)`,
`Real.logb 2 L / Real.logb 2 p ≤ 2 * d`. -/
theorem log_eLdt_div_log_le_two_mul_eD0 {p : ℕ} {C : Type*} (hp : 2 ≤ p)
    (f : BoolRel p C) {d L : ℕ} (hd : eD0 f = d) (hL : eLdt f = L) :
    Real.logb 2 (L : ℝ) / Real.logb 2 (p : ℝ) ≤ 2 * (d : ℝ) := by
  have h1 := lemma_12_log_eLdt_div_log_sub_one_le hp f hd hL
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · obtain ⟨t, ht, htz⟩ := eD0_le_nat_iff.mp hd.le
    have hlc : t.leafCount = 1 := leafCount_eq_one_of_zeroDepth_eq_zero (Nat.le_zero.mp htz)
    have hL1 : L ≤ 1 := by
      have : (L : ℕ∞) ≤ 1 := by simpa [hL, hlc] using eLdt_le_leafCount ht
      exact_mod_cast this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL1 with rfl | rfl <;> simp
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
    linarith

/-- Binary entropy function `H₂(α) = -α log₂ α - (1 - α) log₂(1 - α)`. -/
noncomputable def binaryEntropy (α : ℝ) : ℝ :=
  -(α * Real.logb 2 α + (1 - α) * Real.logb 2 (1 - α))

/-- Standard binary-entropy upper bound on the Hamming ball volume: for `0 < d` and `2 d ≤ p`,
`∑_{j=0}^d C(p, j) ≤ 2^{H₂(d / p) · p}`. -/
theorem sum_choose_le_two_pow_binaryEntropy {p d : ℕ} (hd : 0 < d) (hdp : 2 * d ≤ p) :
    ((∑ j ∈ Finset.range (d + 1), p.choose j : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (binaryEntropy ((d : ℝ) / p) * p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  set α : ℝ := (d : ℝ) / p
  have hα0 : 0 < α := div_pos (by exact_mod_cast hd) hp_pos
  have hαhalf : α ≤ 1 / 2 := by
    rw [div_le_iff₀ hp_pos]
    have : (2 * d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdp
    linarith
  have h1mα : 0 < 1 - α := by linarith
  have hbinom : (1 : ℝ) =
      ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * α ^ j * (1 - α) ^ (p - j) := by
    have h := add_pow α (1 - α) p
    rw [add_sub_cancel, one_pow] at h
    exact h.trans (Finset.sum_congr rfl fun j _ => by ring)
  have hsub : Finset.range (d + 1) ⊆ Finset.range (p + 1) :=
    Finset.range_mono (by omega)
  have hterm_ge : ∀ j ∈ Finset.range (d + 1),
      (p.choose j : ℝ) * (α ^ d * (1 - α) ^ (p - d)) ≤
        (p.choose j : ℝ) * α ^ j * (1 - α) ^ (p - j) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : α ^ d * (1 - α) ^ (p - d) ≤ α ^ j * (1 - α) ^ (p - j) := by
      have h1 : α ^ d = α ^ j * α ^ (d - j) := by rw [← pow_add, Nat.add_sub_of_le hjd]
      have h2 : (1 - α) ^ (p - j) = (1 - α) ^ (p - d) * (1 - α) ^ (d - j) := by
        rw [← pow_add, show p - d + (d - j) = p - j by omega]
      rw [h1, h2]
      have h3 : α ^ (d - j) ≤ (1 - α) ^ (d - j) :=
        pow_le_pow_left₀ hα0.le (by linarith) (d - j)
      have h4 : 0 ≤ α ^ j * (1 - α) ^ (p - d) := by positivity
      nlinarith
    have hch : (0 : ℝ) ≤ (p.choose j : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsum_le_one :
      ((∑ j ∈ Finset.range (d + 1), p.choose j : ℕ) : ℝ) * (α ^ d * (1 - α) ^ (p - d)) ≤ 1 := by
    calc ((∑ j ∈ Finset.range (d + 1), p.choose j : ℕ) : ℝ) * (α ^ d * (1 - α) ^ (p - d))
        = ∑ j ∈ Finset.range (d + 1), (p.choose j : ℝ) * (α ^ d * (1 - α) ^ (p - d)) := by
            rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.range (d + 1), (p.choose j : ℝ) * α ^ j * (1 - α) ^ (p - j) :=
            Finset.sum_le_sum hterm_ge
      _ ≤ ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * α ^ j * (1 - α) ^ (p - j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
      _ = 1 := hbinom.symm
  have hexp_eq :
      (2 : ℝ) ^ (binaryEntropy α * p) * (α ^ d * (1 - α) ^ (p - d)) = 1 := by
    have hαp : α * p = (d : ℝ) := div_mul_cancel₀ (d : ℝ) hp_pos.ne'
    have h1mαp : (1 - α) * p = ((p - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : d ≤ p)]
      linarith [hαp]
    have hlog2 : (2 : ℝ) ^ (Real.logb 2 α) = α := Real.rpow_logb (by norm_num) (by norm_num) hα0
    have hlog2' : (2 : ℝ) ^ (Real.logb 2 (1 - α)) = 1 - α :=
      Real.rpow_logb (by norm_num) (by norm_num) h1mα
    have ha_pow : α ^ d = (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 α) := by
      conv_lhs => rw [← hlog2]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    have hb_pow : (1 - α) ^ (p - d) = (2 : ℝ) ^ (((p - d : ℕ) : ℝ) * Real.logb 2 (1 - α)) := by
      conv_lhs => rw [← hlog2']
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    rw [ha_pow, hb_pow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    have hzero : binaryEntropy α * p +
        ((d : ℝ) * Real.logb 2 α + ((p - d : ℕ) : ℝ) * Real.logb 2 (1 - α)) = 0 := by
      unfold binaryEntropy
      rw [← hαp, ← h1mαp]
      ring
    rw [hzero, Real.rpow_zero]
  have hpos : 0 < α ^ d * (1 - α) ^ (p - d) := by positivity
  nlinarith

/-- Elementary upper bound `H₂(α) ≤ 6 √α` for `0 < α ≤ 1 / 2`. -/
theorem binaryEntropy_le_six_mul_sqrt {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    binaryEntropy α ≤ 6 * Real.sqrt α := by
  have h1mα : 0 < 1 - α := by linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hsqrt_le1 : Real.sqrt α ≤ 1 := by
    calc Real.sqrt α ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hterm1 : -(α * Real.log α) ≤ 2 * Real.sqrt α := by
    have hlog_inv : Real.log (1 / Real.sqrt α) ≤ 1 / Real.sqrt α - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_eq : Real.log (1 / Real.sqrt α) = -(Real.log α / 2) := by
      rw [one_div, Real.log_inv, Real.log_sqrt hα0.le]
    have h1 : -(α * Real.log α) = 2 * α * Real.log (1 / Real.sqrt α) := by
      rw [hlog_eq]; ring
    have h2 : 2 * α * (1 / Real.sqrt α) = 2 * Real.sqrt α := by
      have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα0.le
      field_simp [hsqrt_pos.ne']
      linarith [hsq]
    nlinarith
  have hterm2 : -((1 - α) * Real.log (1 - α)) ≤ Real.sqrt α := by
    have hlog_inv : Real.log (1 / (1 - α)) ≤ 1 / (1 - α) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_eq : Real.log (1 / (1 - α)) = -Real.log (1 - α) := by
      rw [one_div, Real.log_inv]
    have h1 : -((1 - α) * Real.log (1 - α)) = (1 - α) * Real.log (1 / (1 - α)) := by
      rw [hlog_eq]; ring
    have h2 : (1 - α) * (1 / (1 - α) - 1) = α := by field_simp [h1mα.ne']; ring
    have h3 : α ≤ Real.sqrt α := by
      have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα0.le
      nlinarith
    nlinarith
  have hnum : -(α * Real.log α + (1 - α) * Real.log (1 - α)) ≤ 3 * Real.sqrt α := by linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  unfold binaryEntropy
  rw [Real.logb, Real.logb]
  have hrew : -(α * (Real.log α / Real.log 2) + (1 - α) * (Real.log (1 - α) / Real.log 2)) =
      -(α * Real.log α + (1 - α) * Real.log (1 - α)) / Real.log 2 := by ring
  rw [hrew, div_le_iff₀ hlog2_pos]
  nlinarith

/-- **Lemma 12 (Linear-entropy corollary).** If `log₂ L^{dt}(f) ≥ c · p` with `0 < c ≤ 1` and
`p ≥ 1`, then `D_0^{dt}(f) ≥ (c / 6)^2 · p` (in particular, `log₂ L^{dt}(f) = Ω(p)` implies
`D_0^{dt}(f) = Ω(p)`). -/
theorem lemma_12_linear_eD0_of_linear_log_eLdt {p : ℕ} {C : Type*} (hp : 1 ≤ p)
    (f : BoolRel p C) {d L : ℕ} (hd : eD0 f = d) (hL : eLdt f = L) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hlog : c * (p : ℝ) ≤ Real.logb 2 (L : ℝ)) :
    (c / 6) ^ 2 * (p : ℝ) ≤ (d : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  by_cases hdp : 2 * d ≤ p
  · rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · obtain ⟨t, ht, htz⟩ := eD0_le_nat_iff.mp hd.le
      have hlc : t.leafCount = 1 := leafCount_eq_one_of_zeroDepth_eq_zero (Nat.le_zero.mp htz)
      have hL1 : L ≤ 1 := by
        have : (L : ℕ∞) ≤ 1 := by simpa [hL, hlc] using eLdt_le_leafCount ht
        exact_mod_cast this
      have hlog0 : Real.logb 2 (L : ℝ) ≤ 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL1 with rfl | rfl <;> simp
      have : 0 < c * (p : ℝ) := mul_pos hc0 hp_pos
      linarith
    · obtain ⟨t, ht, htz⟩ := eD0_le_nat_iff.mp hd.le
      let t' := t.prune PartialAssignment.empty
      have ht' : SolvesTree t' f := (solvesTree_iff _ _).mpr fun z hz => by
        simpa [t', DecisionTree.eval_prune_empty] using (solvesTree_iff t f).mp ht z hz
      have hleaf : L ≤ ∑ j ∈ Finset.range (d + 1), p.choose j := by
        have h1 : (L : ℕ∞) ≤ t'.leafCount := hL ▸ eLdt_le_leafCount ht'
        have h2 : t'.leafCount ≤ ∑ j ∈ Finset.range (d + 1), p.choose j :=
          leafCount_le_sum_choose_zeroDepth t' ((zeroDepth_prune_le t _).trans htz)
            (by simpa [t', Fintype.card_fin] using DecisionTree.depth_prune_empty_le_card t)
        exact (Nat.cast_le (α := ℕ∞).mp h1).trans h2
      have hLpos : 0 < L := by
        by_contra hL0
        have hLz : L = 0 := by omega
        subst hLz
        simp only [Nat.cast_zero, Real.logb_zero] at hlog
        have : 0 < c * (p : ℝ) := mul_pos hc0 hp_pos
        linarith
      have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy ((d : ℝ) / p) * p) :=
        (Nat.cast_le (α := ℝ).mpr hleaf).trans (sum_choose_le_two_pow_binaryEntropy hdpos hdp)
      have hlog_le : Real.logb 2 (L : ℝ) ≤ binaryEntropy ((d : ℝ) / p) * p := by
        calc Real.logb 2 (L : ℝ)
            ≤ Real.logb 2 ((2 : ℝ) ^ (binaryEntropy ((d : ℝ) / p) * p)) :=
              Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hLpos) hL_le
          _ = binaryEntropy ((d : ℝ) / p) * p :=
              Real.logb_rpow (by norm_num) (by norm_num)
      have hα0 : 0 < (d : ℝ) / p := div_pos (by exact_mod_cast hdpos) hp_pos
      have hα1 : (d : ℝ) / p ≤ 1 / 2 := by
        rw [div_le_iff₀ hp_pos]
        have : (2 * d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdp
        linarith
      have hH := binaryEntropy_le_six_mul_sqrt hα0 hα1
      have hc_le : c ≤ 6 * Real.sqrt ((d : ℝ) / p) := by
        have : c * (p : ℝ) ≤ 6 * Real.sqrt ((d : ℝ) / p) * (p : ℝ) := by
          calc c * (p : ℝ) ≤ binaryEntropy ((d : ℝ) / p) * (p : ℝ) := hlog.trans hlog_le
            _ ≤ 6 * Real.sqrt ((d : ℝ) / p) * (p : ℝ) := by gcongr
        exact le_of_mul_le_mul_right this hp_pos
      have hsq : (c / 6) ^ 2 ≤ (d : ℝ) / p := by
        have hdiv : c / 6 ≤ Real.sqrt ((d : ℝ) / p) := by linarith
        calc (c / 6) ^ 2 ≤ (Real.sqrt ((d : ℝ) / p)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdiv 2
          _ = (d : ℝ) / p := Real.sq_sqrt hα0.le
      exact (le_div_iff₀ hp_pos).mp hsq
  · have hge : (p : ℝ) / 2 ≤ (d : ℝ) := by
      have : (p : ℝ) < 2 * (d : ℝ) := by exact_mod_cast (show p < 2 * d by omega)
      linarith
    have hc_sq : (c / 6) ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith

/-! ### Counterexample to Conjecture 4 (Section 1.2) and Remark 14 -/

/-- The all-`true` string of length `p`. -/
private def allTrue (p : ℕ) : Fin p → Bool := Function.const (Fin p) true

/-- The all-`false` string of length `p`. -/
private def allFalse (p : ℕ) : Fin p → Bool := Function.const (Fin p) false

private theorem weight_allTrue (p : ℕ) : weight (allTrue p) = p := by
  simp [weight, allTrue]

private theorem weight_allFalse (p : ℕ) : weight (allFalse p) = 0 := by
  simp [weight, allFalse]

private theorem weight_update_false_allTrue {p : ℕ} (j : Fin p) :
    weight (Function.update (allTrue p) j false) = p - 1 := by
  have h : ({i : Fin p | Function.update (allTrue p) j false i = true} : Finset (Fin p)) =
      Finset.univ.erase j := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · rw [Finset.mem_filter, Finset.mem_erase]
      simp [hij, allTrue]
  rw [weight, h, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

private theorem weight_update_true_allFalse {p : ℕ} (j : Fin p) :
    weight (Function.update (allFalse p) j true) = 1 := by
  have h : ({i : Fin p | Function.update (allFalse p) j true i = true} : Finset (Fin p)) = {j} := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · rw [Finset.mem_filter, Finset.mem_singleton]
      simp [hij, allFalse]
  rw [weight, h, Finset.card_singleton]

private theorem solvesTree_queryAndList_counterexample (p : ℕ) :
    SolvesTree
      (queryAndList (List.finRange p) (DecisionTree.leaf false) (DecisionTree.leaf true))
      (counterexampleRel p) := by
  rw [solvesTree_iff]
  intro z _
  rw [eval_queryAndList, counterexampleRel_iff]
  by_cases hall : ∀ i ∈ List.finRange p, z i = true
  · have hwt : weight z = p := by
      have : ({i : Fin p | z i = true} : Finset (Fin p)) = Finset.univ :=
        Finset.eq_univ_of_forall fun i =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i (List.mem_finRange i)⟩
      rw [weight, this, Finset.card_univ, Fintype.card_fin]
    exact Or.inl ⟨by simp [hall], Or.inl hwt⟩
  · push Not at hall
    obtain ⟨i, _, hi⟩ := hall
    have hlt : weight z < p := by
      have hsub : ({k : Fin p | z k = true} : Finset (Fin p)) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun h => ?_⟩
        have : i ∈ ({k : Fin p | z k = true} : Finset (Fin p)) := by
          rw [h]; exact Finset.mem_univ i
        exact hi (Finset.mem_filter.mp this).2
      simpa [weight] using Finset.card_lt_card hsub
    exact Or.inr ⟨by simpa using ⟨i, Bool.eq_false_iff.mpr hi⟩, by omega⟩

/-- For the counterexample relation `f` of Section 1.2, `D^{dt}(f) ≥ p` for all `p ≥ 1`. -/
theorem counterexample_eDdt_ge {p : ℕ} (hp : 1 ≤ p) :
    (p : ℕ∞) ≤ eDdt (counterexampleRel p) := by
  rw [le_eDdt_iff]
  intro t ht
  rw [solvesTree_iff] at ht
  by_contra hlt
  have hdep : t.depth < p := by exact_mod_cast not_le.mp hlt
  have hcard : (t.queries (allTrue p)).card < p :=
    (DecisionTree.card_queries_le_depth t (allTrue p)).trans_lt hdep
  have hex : ∃ j : Fin p, j ∉ t.queries (allTrue p) := by
    by_contra hall
    push Not at hall
    have : t.queries (allTrue p) = Finset.univ := Finset.eq_univ_of_forall hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨j, hj⟩ := hex
  let z' := Function.update (allTrue p) j false
  have heval : t.eval z' = t.eval (allTrue p) := by
    apply DecisionTree.eval_eq_of_forall_mem_queries
    intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [z', hij]
  have h1 : counterexampleRel p (allTrue p) (t.eval (allTrue p)) :=
    ht (allTrue p) ⟨true, (counterexampleRel_iff ..).mpr (Or.inl ⟨rfl, Or.inl (weight_allTrue p)⟩)⟩
  rw [counterexampleRel_iff] at h1
  have ht_true : t.eval (allTrue p) = true := by
    rcases h1 with ⟨hb, _⟩ | ⟨_, hwt⟩
    · exact hb
    · rw [weight_allTrue] at hwt; omega
  have h2 : counterexampleRel p z' (t.eval z') :=
    ht z' ⟨false, (counterexampleRel_iff ..).mpr
      (Or.inr ⟨rfl, Or.inl (weight_update_false_allTrue j)⟩)⟩
  rw [heval, ht_true, counterexampleRel_iff] at h2
  rcases h2 with ⟨_, hwt⟩ | ⟨hb, _⟩
  · rw [weight_update_false_allTrue] at hwt; omega
  · exact Bool.noConfusion hb

/-- Any total completion `f'` of `counterexampleRel p` has deterministic query complexity
`D^{dt}(f') ≥ p` (Section 1.2). -/
theorem counterexample_completion_eDdt_ge {p : ℕ} (hp : 1 ≤ p) (f' : BooleanFunction p)
    (hcomp : ∀ z, counterexampleRel p z (f' z)) :
    p ≤ DecisionTree.complexity f' := by
  have hle : eDdt (counterexampleRel p) ≤ DecisionTree.complexity f' := by
    obtain ⟨t, ht_eval, ht_dep⟩ := DecisionTree.exists_computes_depth_eq_complexity f'
    have hsol : SolvesTree t (counterexampleRel p) := (solvesTree_iff t _).mpr fun z _ => by
      rw [ht_eval z]; exact hcomp z
    exact (eDdt_le_depth hsol).trans (by exact_mod_cast ht_dep.le)
  exact_mod_cast (counterexample_eDdt_ge hp).trans hle

/-- **Remark 14.** For the counterexample relation `f` of Section 1.2 (`p ≥ 1`),
`D_0^{dt}(f) = 1`. -/
theorem remark_14_counterexample_eD0_eq_one {p : ℕ} (hp : 1 ≤ p) :
    eD0 (counterexampleRel p) = 1 := by
  apply le_antisymm
  · exact (eD0_le_zeroDepth (solvesTree_queryAndList_counterexample p)).trans (by
      have := zeroDepth_queryAndList_le (List.finRange p)
        (DecisionTree.leaf false) (DecisionTree.leaf true)
      simp only [zeroDepth_leaf, zero_add, max_eq_left (Nat.zero_le 1)] at this
      exact_mod_cast this)
  · rw [le_eD0_iff]
    intro t ht
    rw [solvesTree_iff] at ht
    by_contra hlt
    have h0 : zeroDepth t = 0 := by
      have : zeroDepth t < 1 := by exact_mod_cast not_le.mp hlt
      omega
    cases t with
    | leaf c =>
      have h1 := ht (allTrue p)
        ⟨true, (counterexampleRel_iff ..).mpr (Or.inl ⟨rfl, Or.inl (weight_allTrue p)⟩)⟩
      have h2 := ht (Function.update (allTrue p) ⟨0, hp⟩ false)
        ⟨false, (counterexampleRel_iff ..).mpr
          (Or.inr ⟨rfl, Or.inl (weight_update_false_allTrue ⟨0, hp⟩)⟩)⟩
      simp only [DecisionTree.eval_leaf, counterexampleRel_iff] at h1 h2
      cases c
      · rcases h1 with ⟨hb, _⟩ | ⟨_, hwt⟩
        · exact Bool.noConfusion hb
        · rw [weight_allTrue] at hwt; omega
      · rcases h2 with ⟨_, hwt⟩ | ⟨hb, _⟩
        · rw [weight_update_false_allTrue] at hwt; omega
        · exact Bool.noConfusion hb
    | node i l r =>
      simp only [zeroDepth_node] at h0
      omega

/-- Column-wise XOR of a `p × n` Boolean matrix. -/
private def colXor {p n : ℕ} (x : Fin p → BitString n) : BitString n :=
  fun j => parityOn Finset.univ fun i : Fin p => x i j

private theorem parityOn_congr {ι : Type*} {S : Finset ι}
    {f g : ι → Bool} (h : ∀ i ∈ S, f i = g i) : parityOn S f = parityOn S g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [parityOn]
  | insert a s ha ih =>
    rw [parityOn_insert ha, parityOn_insert ha, h a (Finset.mem_insert_self a s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private theorem colXor_eq_of_all_eq {p n : ℕ} {x y : Fin p → BitString n}
    (h : ∀ i, x i = y i) : colXor x = colXor y := by
  funext j
  simp [colXor, h]

private theorem colXor_ne_of_unique_ne {p n : ℕ} {x y : Fin p → BitString n} {i₀ : Fin p}
    (hne : x i₀ ≠ y i₀) (heq : ∀ i, i ≠ i₀ → x i = y i) : colXor x ≠ colXor y := by
  have hex : ∃ j : Fin n, x i₀ j ≠ y i₀ j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  intro hcol
  have hcolj := congrFun hcol j
  simp only [colXor] at hcolj
  have hsplit : ∀ (f : Fin p → Bool),
      parityOn Finset.univ f = (f i₀ ^^ parityOn (Finset.univ.erase i₀) f) := fun f => by
    have h1 : Finset.univ = insert i₀ (Finset.univ.erase i₀) :=
      (Finset.insert_erase (Finset.mem_univ i₀)).symm
    conv_lhs => rw [h1, parityOn_insert (Finset.notMem_erase i₀ _)]
  rw [hsplit, hsplit] at hcolj
  have herase :
      parityOn (Finset.univ.erase i₀) (fun i => x i j) =
        parityOn (Finset.univ.erase i₀) (fun i => y i j) :=
    parityOn_congr fun i hi => by rw [heq i (Finset.mem_erase.mp hi).1]
  rw [herase] at hcolj
  have : x i₀ j = y i₀ j := by
    cases hx : x i₀ j <;> cases hy : y i₀ j <;>
      cases hr : parityOn (Finset.univ.erase i₀) (fun i => y i j) <;>
      simp_all
  exact hj this

/-- Upper bound for the counterexample of Section 1.2: `D^{cc}(f ∘ Eq_n) ≤ n + 1`. -/
theorem counterexample_eDcc_eq_le (p n : ℕ) :
    eDcc (composeGadget (counterexampleRel p) (eqGadget n)) ≤ (n + 1 : ℕ) := by
  let π : Protocol (Fin p → BitString n) (Fin p → BitString n) Bool :=
    Protocol.aliceSend n colXor fun a =>
      Protocol.bob (fun y => decide (a = colXor y)) (Protocol.output false) (Protocol.output true)
  have hdep : π.depth ≤ n + 1 :=
    Protocol.depth_aliceSend_le fun _ => by simp
  refine (eDcc_le_depth (π := π) fun x y _ => ?_).trans (by exact_mod_cast hdep)
  have hrun : π.run x y = decide (colXor x = colXor y) := by
    simp only [π, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output]
    cases decide (colXor x = colXor y) <;> rfl
  rw [composeGadget_iff, hrun, counterexampleRel_iff]
  set z : Fin p → Bool := fun i => eqGadget n (x i) (y i)
  by_cases hwp : weight z = p
  · have hall : ∀ i, x i = y i := by
      intro i
      have hmem : i ∈ ({k : Fin p | z k = true} : Finset (Fin p)) := by
        have hEq : ({k : Fin p | z k = true} : Finset (Fin p)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [weight] using hwp)
        rw [hEq]; exact Finset.mem_univ i
      exact (eqGadget_eq_true_iff _ _).mp (Finset.mem_filter.mp hmem).2
    have hcol : colXor x = colXor y := colXor_eq_of_all_eq hall
    rw [decide_eq_true hcol]
    exact Or.inl ⟨rfl, Or.inl hwp⟩
  · by_cases hwp1 : weight z = p - 1
    · have hfalse_card : ({i : Fin p | z i = false} : Finset (Fin p)).card = 1 := by
        have := card_filter_eq_false_eq_card_sub_weight z
        rw [Fintype.card_fin, hwp1] at this
        have hp1 : 1 ≤ p := by
          by_contra hp0
          have : p = 0 := by omega
          subst this
          exact hwp (by simp [weight])
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hfalse_card
      have hne : x i₀ ≠ y i₀ := by
        have : i₀ ∈ ({i : Fin p | z i = false} : Finset (Fin p)) := by rw [hi₀]; simp
        exact (eqGadget_eq_false_iff _ _).mp (Finset.mem_filter.mp this).2
      have heq : ∀ i, i ≠ i₀ → x i = y i := by
        intro i hii₀
        have : i ∉ ({k : Fin p | z k = false} : Finset (Fin p)) := by rw [hi₀]; simp [hii₀]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at this
        exact (eqGadget_eq_true_iff _ _).mp this
      have hcol : colXor x ≠ colXor y := colXor_ne_of_unique_ne hne heq
      rw [decide_eq_false hcol]
      exact Or.inr ⟨rfl, Or.inl hwp1⟩
    · have hlt : weight z < p - 1 := by
        have := weight_le_length z
        omega
      cases decide (colXor x = colXor y)
      · exact Or.inr ⟨rfl, Or.inr hlt⟩
      · exact Or.inl ⟨rfl, Or.inr hlt⟩

/-- **Refutation of Conjecture 4 (Section 1.2).** There is no constant `c > 0` such that
`c · n · D^{dt}(f) ≤ D^{cc}(f ∘ Eq_n)` holds for all Boolean relations `f` and `n, p ≥ 1`. -/
theorem not_conjecture_4 :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (p n : ℕ), 1 ≤ p → 1 ≤ n →
      ∀ (f : BoolRel p Bool) (d D : ℕ),
        eDdt f = d → eDcc (composeGadget f (eqGadget n)) = D →
          c * (n : ℝ) * (d : ℝ) ≤ (D : ℝ) := by
  rintro ⟨c, hc, hconj⟩
  obtain ⟨p, hp_gt⟩ := exists_nat_gt (2 / c)
  have hp1 : 1 ≤ p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    subst hp0
    have : (0 : ℝ) < 2 / c := by positivity
    linarith
  have hDdt_ne_top : eDdt (counterexampleRel p) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (eDdt_le_depth (solvesTree_queryAndList_counterexample p))
  have hDcc_ne_top : eDcc (composeGadget (counterexampleRel p) (eqGadget 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (counterexample_eDcc_eq_le p 1)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hDdt_ne_top
  obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.mp hDcc_ne_top
  have hbound := hconj p 1 hp1 le_rfl (counterexampleRel p) d D hd.symm hD.symm
  have hd_ge : p ≤ d := by
    have := counterexample_eDdt_ge hp1
    rw [← hd] at this
    exact_mod_cast this
  have hD_le : D ≤ 2 := by
    have := counterexample_eDcc_eq_le p 1
    rw [← hD] at this
    exact_mod_cast this
  have h1 : (2 : ℝ) < c * (p : ℝ) := by
    have := (div_lt_iff₀ hc).mp hp_gt
    linarith
  have h2 : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
  have h3 : (D : ℝ) ≤ 2 := by exact_mod_cast hD_le
  simp only [Nat.cast_one, mul_one] at hbound
  nlinarith

/-! ### Tea-break puzzle `0`-query complexity lower bound (for Corollary 18) -/

/-- For Bob's tea-break puzzle partial function `F` (`teaBreakRel p`), `D_0^{dt}(F) ≥ p`. -/
theorem teaBreak_eD0_ge (p : ℕ) : (p : ℕ∞) ≤ eD0 (teaBreakRel p) := by
  rw [le_eD0_iff]
  intro t ht
  rw [solvesTree_iff] at ht
  have hzero_count : ∀ (u : DecisionTree (Fin p) Bool),
      (u.queries (allFalse p)).card ≤ zeroDepth u := by
    intro u
    induction u with
    | leaf => simp
    | node i l r ihl _ =>
      have h0 : allFalse p i = false := rfl
      simp only [DecisionTree.queries_node, h0, Bool.cond_false, zeroDepth_node]
      exact (Finset.card_insert_le _ _).trans (by omega)
  by_contra hlt
  have hzlt : zeroDepth t < p := by exact_mod_cast not_le.mp hlt
  have hcard : (t.queries (allFalse p)).card < p := (hzero_count t).trans_lt hzlt
  have hex : ∃ j : Fin p, j ∉ t.queries (allFalse p) := by
    by_contra hall
    push Not at hall
    have : t.queries (allFalse p) = Finset.univ := Finset.eq_univ_of_forall hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨j, hj⟩ := hex
  let z' := Function.update (allFalse p) j true
  have heval : t.eval z' = t.eval (allFalse p) := by
    apply DecisionTree.eval_eq_of_forall_mem_queries
    intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [z', hij]
  have h1 : teaBreakRel p (allFalse p) (t.eval (allFalse p)) :=
    ht (allFalse p) ⟨true, (teaBreakRel_iff ..).mpr (Or.inl ⟨weight_allFalse p, rfl⟩)⟩
  have h2 : teaBreakRel p z' (t.eval z') :=
    ht z' ⟨false, (teaBreakRel_iff ..).mpr (Or.inr ⟨weight_update_true_allFalse j, rfl⟩)⟩
  rw [heval] at h2
  rw [teaBreakRel_iff] at h1 h2
  rcases h1 with ⟨_, ht1⟩ | ⟨hwt1, _⟩
  · rw [ht1] at h2
    rcases h2 with ⟨hwt2, _⟩ | ⟨_, hf⟩
    · rw [weight_update_true_allFalse] at hwt2; omega
    · exact Bool.noConfusion hf
  · rw [weight_allFalse] at hwt1; omega

end Papers.lipics_stacs_2019_50
