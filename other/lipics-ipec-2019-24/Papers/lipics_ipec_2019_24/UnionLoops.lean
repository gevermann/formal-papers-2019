module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_24.UnionPrune
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 9): Top-Down Matching and Bottom-Up Pruning/Hashing Loops

This module proves the two inductive loop lemmas used in **Lemma 6.15** of Rosenthal (IPEC 2019):

1. `exists_topDownMatchRand`: iterates `matchPairDetCircuit` + `RandAC0.hashGenChildren` along
   `A = V(H) ∩ V(H')` from depth `0` to `d ≤ A.length`, producing a `ValidPairedTree` with
   `exactFrom = d + 1` and intermediate branching widths `bsMin`.
2. `exists_bottomUpPruneRand`: iterates `pruneGenRootCircuit` + `RandAC0.hashGenChildren` along
   `A` from depth `d - 1` down to `0`, shrinking `bsMin` to `bsUA` (`treeShape` of `H ⊔ H'`) and
   reducing `exactFrom` from `d` to `0`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

variable {V : Type*} [Fintype V] [DecidableEq V]

section TopDownBottomUp

private lemma genTreeBits_add_le (w l₁ l₂ : ℕ) (bs : List ℕ) :
    genTreeBits w (l₁ + l₂) bs ≤ genTreeBits w l₁ bs + genTreeBits w l₂ bs := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [genTreeBits_cons]
    have hmul : b * genTreeBits w (l₁ + l₂) bs ≤ b * (genTreeBits w l₁ bs + genTreeBits w l₂ bs) :=
      Nat.mul_le_mul_left b ih
    linarith [Nat.mul_add b (genTreeBits w l₁ bs) (genTreeBits w l₂ bs)]

private lemma treeBits_mono (w : ℕ) {bs₁ bs₂ : List ℕ} (h : List.Forall₂ (· ≤ ·) bs₁ bs₂) :
    treeBits w bs₁ ≤ treeBits w bs₂ := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih =>
    simp only [treeBits_cons]
    exact Nat.add_le_add_left (Nat.mul_le_mul hab ih) (w + 1)

private lemma prod_le_of_forall₂ {bs₁ bs₂ : List ℕ} (h : List.Forall₂ (· ≤ ·) bs₁ bs₂) :
    bs₁.prod ≤ bs₂.prod := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih => simp only [List.prod_cons]; exact Nat.mul_le_mul hab ih

private lemma forall₂_append {α : Type*} {R : α → α → Prop} {l₁ l₂ r₁ r₂ : List α}
    (h1 : List.Forall₂ R l₁ l₂) (h2 : List.Forall₂ R r₁ r₂) :
    List.Forall₂ R (l₁ ++ r₁) (l₂ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private lemma forall₂_self (l : List ℕ) : List.Forall₂ (· ≤ ·) l l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons le_rfl ih

private lemma forall₂_of_getElem {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (h : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] ≤ l₂[i]) :
    List.Forall₂ (· ≤ ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      refine List.Forall₂.cons (h 0 (by simp) (by simp))
        (ih (by simpa using hlen) fun i h1 h2 => ?_)
      exact h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)

omit [DecidableEq V] in
private lemma branchCap_le_real_one {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) (i : Fin π.length) :
    (branchCap Δ n H π i : ℝ) ≤ 2 * goodBound G n * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 := branchCap_le_real Δ n hn hπ i
  have hrp : (n : ℝ) ^ (phiExp Δ H π i) ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (lemma_6_12 Δ hπ i).2).trans_eq (Real.rpow_one _)
  have hgb0 : (0 : ℝ) ≤ goodBound G n := by linarith [goodBound_ge_one G n]
  nlinarith

omit [DecidableEq V] in
private lemma branchWidth_le_real_one {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) (i : Fin π.length) :
    (branchWidth Δ n H π i : ℝ) ≤ (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) * (n : ℝ) := by
  rw [branchWidth_eq, hashBuckets_eq]
  push_cast
  have hbc := branchCap_le_real_one Δ n hn hπ i
  have hr2 : (0 : ℝ) ≤ 8 * (rLog n : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hbc hr2]

/-- Minimum branching capacity along the shared prefix `A = V(H) ∩ V(H')`. -/
@[expose] noncomputable def minCap {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H H' : G.Subgraph) (A B C : List V)
    (i : Fin A.length) : ℕ :=
  min (branchCap Δ n H (A ++ B) ⟨i.val, by simp; omega⟩)
      (branchCap Δ n H' (A ++ C) ⟨i.val, by simp; omega⟩)

/-- Intermediate hash-table branching widths along `A` after top-down matching. -/
@[expose] noncomputable def bsMin {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H H' : G.Subgraph) (A B C : List V) : List ℕ :=
  List.ofFn fun i : Fin A.length => minCap Δ n H H' A B C i * hashBuckets (rLog n)

omit [DecidableEq V] in
private lemma one_le_minCap {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H H' : G.Subgraph) (A B C : List V)
    (i : Fin A.length) : 1 ≤ minCap Δ n H H' A B C i :=
  le_min (one_le_branchCap _ _ _ _ _) (one_le_branchCap _ _ _ _ _)

omit [DecidableEq V] in
private lemma bsMin_take_prod_le_left {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H H' : G.Subgraph) (A B C : List V)
    (d : ℕ) (hd : d ≤ A.length) :
    ((bsMin Δ n H H' A B C).take d).prod ≤ ((treeShape Δ n H (A ++ B)).take d).prod := by
  refine prod_le_of_forall₂ (forall₂_of_getElem ?_ fun i h1 h2 => ?_)
  · simp [bsMin]; omega
  · simp only [List.getElem_take, bsMin, treeShape_getElem, List.getElem_ofFn, branchWidth_eq,
      minCap]
    exact Nat.mul_le_mul_right _ (min_le_left _ _)

omit [DecidableEq V] in
private lemma bsMin_take_prod_le_right {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H H' : G.Subgraph) (A B C : List V)
    (d : ℕ) (hd : d ≤ A.length) :
    ((bsMin Δ n H H' A B C).take d).prod ≤ ((treeShape Δ n H' (A ++ C)).take d).prod := by
  refine prod_le_of_forall₂ (forall₂_of_getElem ?_ fun i h1 h2 => ?_)
  · simp [bsMin]; omega
  · simp only [List.getElem_take, bsMin, treeShape_getElem, List.getElem_ofFn, branchWidth_eq,
      minCap]
    exact Nat.mul_le_mul_right _ (min_le_right _ _)

private lemma prod_take_succ_eq {l : List ℕ} {d : ℕ} (hd : d < l.length) :
    (l.take (d + 1)).prod = (l.take d).prod * l[d] := by
  rw [List.take_succ_eq_append_getElem hd, List.prod_append, List.prod_singleton]

private lemma drop_eq_cons {α : Type*} {l : List α} {d : ℕ} (hd : d < l.length) :
    l.drop d = l[d] :: l.drop (d + 1) := by
  rw [List.cons_getElem_drop_succ]

private lemma fin_append_pair {l₁ l₂ : ℕ} (u : Fin (l₁ + l₂) → Bool) :
    Fin.append (pairFst u) (pairSnd u) = u := by
  funext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

private lemma comp_wireCount_real_le {n m k : ℕ} (R₂ : RandAC0 m k) (R₁ : RandAC0 n m)
    {W₁ W₂ : ℝ} (h1 : ∀ ω, (wireCount (R₁.circ ω) : ℝ) ≤ W₁)
    (h2 : ∀ ω, (wireCount (R₂.circ ω) : ℝ) ≤ W₂) (ω : (R₂.comp R₁).Ω) :
    (wireCount ((R₂.comp R₁).circ ω) : ℝ) ≤ W₁ + W₂ := by
  have hcw : wireCount ((R₂.comp R₁).circ ω) =
      wireCount (R₁.circ ω.1) + wireCount (R₂.circ ω.2) := wireCount_comp _ _
  rw [hcw, Nat.cast_add]; linarith [h1 ω.1, h2 ω.2]

/-- Single top-down matching + hashing step at depth `d < A.length`. -/
private lemma exists_topDownStepRand {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H H' : G.Subgraph}
    {A B C : List V} (hAB : IsVertOrdering H (A ++ B)) (hAC : IsVertOrdering H' (A ++ C))
    (d : ℕ) (hd_lt : d < A.length) :
    let w := vertWordBits n
    let bs₁ := treeShape Δ n H (A ++ B)
    let bs₂ := treeShape Δ n H' (A ++ C)
    let bsM := bsMin Δ n H H' A B C
    let K := (A ++ B ++ C).length
    let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
    let M := max (max (Δ.delta H) (Δ.delta H')) (Δ.delta (H ⊔ H'))
    ∃ S : RandAC0 (genTreeBits w (treeBits w (bs₁.drop d) + treeBits w (bs₂.drop d)) (bsM.take d))
        (genTreeBits w (treeBits w (bs₁.drop (d + 1)) + treeBits w (bs₂.drop (d + 1)))
          (bsM.take (d + 1))),
      (∀ ω, (S.circ ω).depth ≤ 12) ∧
      (∀ ω, (wireCount (S.circ ω) : ℝ) ≤
        2500 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
          ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1)) ∧
      (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
        ∀ y, ValidPairedTree X H H' w ((A ++ B).drop d) ((A ++ C).drop d)
          (bs₁.drop d) (bs₂.drop d) (fun _ => none) (d + 1) (A.take d) (bsM.take d) y →
        S.failProb y (ValidPairedTree X H H' w ((A ++ B).drop (d + 1)) ((A ++ C).drop (d + 1))
          (bs₁.drop (d + 1)) (bs₂.drop (d + 1)) (fun _ => none) (d + 2)
          (A.take (d + 1)) (bsM.take (d + 1))) ≤
        3 * P ^ K * (n : ℝ) ^ M * (1 / 2 : ℝ) ^ (rLog n)) := by
  intro w bs₁ bs₂ bsM K P M
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hr : 1 ≤ rLog n := one_le_rLog n
  have hr1 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast hr
  have hP1 : (1 : ℝ) ≤ P := by dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
  have hAB_le_K : (A ++ B).length ≤ K := by simp [K]
  have hAC_le_K : (A ++ C).length ≤ K := by simp [K]
  have hHM : Δ.delta H ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hH'M : Δ.delta H' ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  let b₁ := bs₁[d]'(by simp [bs₁]; omega)
  let b₂ := bs₂[d]'(by simp [bs₂]; omega)
  let tail₁ := bs₁.drop (d + 1)
  let tail₂ := bs₂.drop (d + 1)
  let m := minCap Δ n H H' A B C ⟨d, hd_lt⟩
  have hm : 0 < m := one_le_minCap Δ n H H' A B C ⟨d, hd_lt⟩
  have hbs₁_drop : bs₁.drop d = b₁ :: tail₁ := drop_eq_cons (by simp [bs₁]; omega)
  have hbs₂_drop : bs₂.drop d = b₂ :: tail₂ := drop_eq_cons (by simp [bs₂]; omega)
  have hdrop_d : (bsM.take d).drop d = [] := List.drop_eq_nil_of_le (List.length_take_le d bsM)
  have hInEq : treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂) =
      genTreeBits w (treeBits w (bs₁.drop d) + treeBits w (bs₂.drop d)) ((bsM.take d).drop d) := by
    rw [hdrop_d, hbs₁_drop, hbs₂_drop]; rfl
  let detC := (RandAC0.det (matchPairDetCircuit w b₁ b₂ tail₁ tail₂)).cast hInEq rfl
  let hashC := RandAC0.hashGenChildren w (treeBits w tail₁ + treeBits w tail₂) b₁ m (rLog n) []
    (Nat.add_pos_left (treeBits_pos w tail₁) _) hm hr
  let stepCore : RandAC0 (genTreeBits w (treeBits w (bs₁.drop d) + treeBits w (bs₂.drop d))
      ((bsM.take d).drop d))
      (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) [m * hashBuckets (rLog n)]) :=
    hashC.comp detC
  have htake_eq : (bsM.take d).take d ++ [m * hashBuckets (rLog n)] = bsM.take (d + 1) := by
    rw [List.take_take, Nat.min_self,
      List.take_succ_eq_append_getElem (by simp [bsM, bsMin]; omega)]
    simp [bsM, bsMin, m]
  let S := (stepCore.mapGenAtDepth w (treeBits w (bs₁.drop d) + treeBits w (bs₂.drop d))
    (treeBits w tail₁ + treeBits w tail₂) d (bsM.take d) [m * hashBuckets (rLog n)]).cast
    rfl (by rw [htake_eq])
  refine ⟨S, fun ω => ?_, fun ω => ?_, fun X hGood y hy => ?_⟩
  · have hds : ∀ ωs, (stepCore.circ ωs).depth ≤ 12 := fun ωs =>
      RandAC0.comp_depth_le hashC detC (D₁ := 6) (D₂ := 6)
        (fun _ => by
          dsimp only [detC]; rw [RandAC0.cast_det_circ, depth_castCircuit]
          exact depth_matchPairDetCircuit_le _ _ _ _ _)
        (RandAC0.hashGenChildren_depth_le _ _ _ _ _ _ _ hm hr) ωs
    dsimp only [S]; rw [RandAC0.cast_circ, depth_castCircuit]
    exact RandAC0.mapGenAtDepth_depth_le _ _ _ _ _ _ _ hds ω
  · have hws : ∀ ωs, wireCount (stepCore.circ ωs) ≤
        15 * b₁ * (b₂ + 1) * (treeBits w tail₁ + treeBits w tail₂) +
        200 * (rLog n ^ 3) * (b₁ + m) * (b₁ + (treeBits w tail₁ + treeBits w tail₂) + 1) :=
      fun ωs => by
        have h1 : ∀ ωd, wireCount (detC.circ ωd) ≤
            15 * b₁ * (b₂ + 1) * (treeBits w tail₁ + treeBits w tail₂) := fun _ => by
          dsimp only [detC]
          rw [RandAC0.cast_det_circ, wireCount_castCircuit]
          exact wireCount_matchPairDetCircuit_le w b₁ b₂ tail₁ tail₂
        have hc := RandAC0.comp_wireCount_le hashC detC h1
          (RandAC0.hashGenChildren_wireCount_le w (treeBits w tail₁ + treeBits w tail₂)
            b₁ m (rLog n) [] (Nat.add_pos_left (treeBits_pos w tail₁) _) hm hr) ωs
        exact hc
    have hwl : wireCount (S.circ ω) ≤
        (bsM.take d).prod * (15 * b₁ * (b₂ + 1) * (treeBits w tail₁ + treeBits w tail₂) +
          200 * (rLog n ^ 3) * (b₁ + m) * (b₁ + (treeBits w tail₁ + treeBits w tail₂) + 1)) := by
      dsimp only [S]; rw [RandAC0.cast_circ, wireCount_castCircuit]
      have htake_d : ((bsM.take d).take d).prod = (bsM.take d).prod := by
        rw [List.take_take, Nat.min_self]
      rw [← htake_d]
      exact RandAC0.mapGenAtDepth_wireCount_le _ _ _ _ _ _ _ hws ω
    have hb₁_pos : 1 ≤ b₁ := by
      simp only [b₁, bs₁, treeShape_getElem]; exact one_le_branchWidth _ _ _ _ _
    have hb₂_pos : 1 ≤ b₂ := by
      simp only [b₂, bs₂, treeShape_getElem]; exact one_le_branchWidth _ _ _ _ _
    have hm_le_b₂ : m ≤ b₂ := by
      simp only [m, minCap, b₂, bs₂, treeShape_getElem, branchWidth_eq]
      exact (min_le_right _ _).trans (Nat.le_mul_of_pos_right _ (by rw [hashBuckets_eq]; nlinarith))
    have hnat1 : (bsM.take d).prod * b₁ * treeBits w tail₁ ≤
        (bs₁.take (d + 1)).prod * treeBits w (bs₁.drop (d + 1)) := by
      rw [prod_take_succ_eq (by simp [bs₁]; omega)]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (bsMin_take_prod_le_left Δ n H H' A B C d (by omega)))
    have hnat2 : (bsM.take d).prod * b₂ * treeBits w tail₂ ≤
        (bs₂.take (d + 1)).prod * treeBits w (bs₂.drop (d + 1)) := by
      rw [prod_take_succ_eq (by simp [bs₂]; omega)]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (bsMin_take_prod_le_right Δ n H H' A B C d (by omega)))
    have htb1 : (((bsM.take d).prod * b₁ * treeBits w tail₁ : ℕ) : ℝ) ≤
        ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M := by
      calc (((bsM.take d).prod * b₁ * treeBits w tail₁ : ℕ) : ℝ)
          ≤ (((bs₁.take (d + 1)).prod * treeBits w (bs₁.drop (d + 1)) : ℕ) : ℝ) := by
            exact_mod_cast hnat1
        _ ≤ ((w + 1 : ℕ) : ℝ) * (((A ++ B).length + 1 : ℕ) : ℝ) *
              P ^ (A ++ B).length * (n : ℝ) ^ (Δ.delta H) :=
            prod_take_mul_treeBits_drop_le Δ n hn hAB (d + 1)
        _ ≤ ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M := by gcongr
    have htb2 : (((bsM.take d).prod * b₂ * treeBits w tail₂ : ℕ) : ℝ) ≤
        ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M := by
      calc (((bsM.take d).prod * b₂ * treeBits w tail₂ : ℕ) : ℝ)
          ≤ (((bs₂.take (d + 1)).prod * treeBits w (bs₂.drop (d + 1)) : ℕ) : ℝ) := by
            exact_mod_cast hnat2
        _ ≤ ((w + 1 : ℕ) : ℝ) * (((A ++ C).length + 1 : ℕ) : ℝ) *
              P ^ (A ++ C).length * (n : ℝ) ^ (Δ.delta H') :=
            prod_take_mul_treeBits_drop_le Δ n hn hAC (d + 1)
        _ ≤ ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M := by gcongr
    have hb₁R : (b₁ : ℝ) ≤ P * (n : ℝ) := by
      simpa [b₁, bs₁] using branchWidth_le_real_one Δ n hn hAB ⟨d, by simp; omega⟩
    have hb₂R : (b₂ : ℝ) ≤ P * (n : ℝ) := by
      simpa [b₂, bs₂] using branchWidth_le_real_one Δ n hn hAC ⟨d, by simp; omega⟩
    have hnat_comb : wireCount (S.circ ω) ≤
        230 * (rLog n ^ 3) * (b₁ + b₂) *
          (3 * ((bsM.take d).prod * b₁ * treeBits w tail₁) +
            ((bsM.take d).prod * b₂ * treeBits w tail₂)) := by
      have hr3 : 1 ≤ rLog n ^ 3 := one_le_pow₀ hr
      have ht1_pos : 1 ≤ treeBits w tail₁ := treeBits_pos w tail₁
      have hmid : b₁ + (treeBits w tail₁ + treeBits w tail₂) + 1 ≤
          3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂ := by
        have h1 : b₁ ≤ b₁ * treeBits w tail₁ := Nat.le_mul_of_pos_right b₁ ht1_pos
        have h2 : treeBits w tail₁ ≤ b₁ * treeBits w tail₁ := Nat.le_mul_of_pos_left _ hb₁_pos
        have h3 : 1 ≤ b₁ * treeBits w tail₁ := Nat.mul_pos hb₁_pos ht1_pos
        have h4 : treeBits w tail₂ ≤ b₂ * treeBits w tail₂ := Nat.le_mul_of_pos_left _ hb₂_pos
        omega
      have hdet_le : 15 * b₁ * (b₂ + 1) * (treeBits w tail₁ + treeBits w tail₂) ≤
          30 * rLog n ^ 3 * (b₁ + b₂) * (3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂) := by
        have h1 : 15 * b₁ * (b₂ + 1) ≤ 30 * (b₁ * b₂) := by
          have : b₂ + 1 ≤ 2 * b₂ := by omega
          calc 15 * b₁ * (b₂ + 1) ≤ 15 * b₁ * (2 * b₂) := Nat.mul_le_mul_left _ this
            _ = 30 * (b₁ * b₂) := by ring
        have h2 : b₁ * b₂ * (treeBits w tail₁ + treeBits w tail₂) ≤
            (b₁ + b₂) * (3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂) := by
          have ha : b₁ * b₂ * treeBits w tail₁ ≤ b₂ * (3 * (b₁ * treeBits w tail₁)) := by
            have : b₁ * b₂ * treeBits w tail₁ = b₂ * (b₁ * treeBits w tail₁) := by ring
            rw [this]; exact Nat.mul_le_mul_left b₂ (by omega)
          have hb : b₁ * b₂ * treeBits w tail₂ ≤ b₁ * (b₂ * treeBits w tail₂) := by
            exact le_of_eq (by ring)
          calc b₁ * b₂ * (treeBits w tail₁ + treeBits w tail₂)
              = b₁ * b₂ * treeBits w tail₁ + b₁ * b₂ * treeBits w tail₂ := by ring
            _ ≤ b₂ * (3 * (b₁ * treeBits w tail₁)) + b₁ * (b₂ * treeBits w tail₂) :=
                Nat.add_le_add ha hb
            _ ≤ (b₁ + b₂) * (3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂) := by
                have := Nat.zero_le (b₁ * (3 * (b₁ * treeBits w tail₁)) +
                  b₂ * (b₂ * treeBits w tail₂))
                linarith
        calc 15 * b₁ * (b₂ + 1) * (treeBits w tail₁ + treeBits w tail₂)
            ≤ 30 * (b₁ * b₂) * (treeBits w tail₁ + treeBits w tail₂) :=
              Nat.mul_le_mul_right _ h1
          _ = 30 * (b₁ * b₂ * (treeBits w tail₁ + treeBits w tail₂)) := by ring
          _ ≤ 30 * ((b₁ + b₂) * (3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂)) :=
              Nat.mul_le_mul_left 30 h2
          _ ≤ 30 * ((b₁ + b₂) * (3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂)) *
                rLog n ^ 3 := Nat.le_mul_of_pos_right _ hr3
          _ = 30 * rLog n ^ 3 * (b₁ + b₂) *
                (3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂) := by ring
      have hhash_le : 200 * (rLog n ^ 3) * (b₁ + m) *
            (b₁ + (treeBits w tail₁ + treeBits w tail₂) + 1) ≤
          200 * rLog n ^ 3 * (b₁ + b₂) *
            (3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂) := by
        have hbm : b₁ + m ≤ b₁ + b₂ := by omega
        have hmul := Nat.mul_le_mul hbm hmid
        calc _ = 200 * rLog n ^ 3 * ((b₁ + m) * (b₁ + (treeBits w tail₁ + treeBits w tail₂) + 1)) :=
              by ring
          _ ≤ 200 * rLog n ^ 3 * ((b₁ + b₂) *
                (3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂)) :=
              Nat.mul_le_mul_left _ hmul
          _ = _ := by ring
      have hsum_le : 15 * b₁ * (b₂ + 1) * (treeBits w tail₁ + treeBits w tail₂) +
            200 * (rLog n ^ 3) * (b₁ + m) * (b₁ + (treeBits w tail₁ + treeBits w tail₂) + 1) ≤
          230 * rLog n ^ 3 * (b₁ + b₂) *
            (3 * (b₁ * treeBits w tail₁) + b₂ * treeBits w tail₂) :=
        (Nat.add_le_add hdet_le hhash_le).trans_eq (by ring)
      exact (hwl.trans (Nat.mul_le_mul_left _ hsum_le)).trans_eq (by ring)
    have hcombR : (wireCount (S.circ ω) : ℝ) ≤
        230 * ((rLog n : ℝ) ^ 3) * ((b₁ : ℝ) + (b₂ : ℝ)) *
          (3 * (((bsM.take d).prod * b₁ * treeBits w tail₁ : ℕ) : ℝ) +
            (((bsM.take d).prod * b₂ * treeBits w tail₂ : ℕ) : ℝ)) := by
      have hR : (wireCount (S.circ ω) : ℝ) ≤
          ((230 * (rLog n ^ 3) * (b₁ + b₂) *
            (3 * ((bsM.take d).prod * b₁ * treeBits w tail₁) +
              ((bsM.take d).prod * b₂ * treeBits w tail₂)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat_comb
      refine hR.trans_eq ?_
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    let B : ℝ := ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M
    have hpow : (n : ℝ) * (n : ℝ) ^ M = (n : ℝ) ^ (M + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
    have hPpow : P * P ^ K = P ^ (K + 1) := by rw [pow_succ']
    have hsumB : 3 * (((bsM.take d).prod * b₁ * treeBits w tail₁ : ℕ) : ℝ) +
        (((bsM.take d).prod * b₂ * treeBits w tail₂ : ℕ) : ℝ) ≤ 4 * B := by
      dsimp only [B]; linarith [htb1, htb2]
    have hprod_eq : (2 * (P * (n : ℝ))) * (4 * B) =
        8 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) * (n : ℝ) ^ (M + 1) := by
      dsimp only [B]
      calc _ = 8 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * (P * P ^ K) *
            ((n : ℝ) * (n : ℝ) ^ M) := by ring
        _ = _ := by rw [hPpow, hpow]
    have hmul1 : ((b₁ : ℝ) + (b₂ : ℝ)) *
        (3 * (((bsM.take d).prod * b₁ * treeBits w tail₁ : ℕ) : ℝ) +
          (((bsM.take d).prod * b₂ * treeBits w tail₂ : ℕ) : ℝ)) ≤
        8 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) * (n : ℝ) ^ (M + 1) := by
      rw [← hprod_eq]
      exact mul_le_mul (by linarith) hsumB (by positivity) (by positivity)
    have hnn : (0 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
        ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1) := by positivity
    have h1840 := mul_le_mul_of_nonneg_left hmul1 (show (0 : ℝ) ≤ 230 * (rLog n : ℝ) ^ 3 by
      positivity)
    have hcomb2 : (wireCount (S.circ ω) : ℝ) ≤
        230 * ((rLog n : ℝ) ^ 3) * (((b₁ : ℝ) + (b₂ : ℝ)) *
          (3 * (((bsM.take d).prod * b₁ * treeBits w tail₁ : ℕ) : ℝ) +
            (((bsM.take d).prod * b₂ * treeBits w tail₂ : ℕ) : ℝ))) :=
      hcombR.trans_eq (by ring)
    calc (wireCount (S.circ ω) : ℝ)
        ≤ 230 * ((rLog n : ℝ) ^ 3) *
            (8 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) * (n : ℝ) ^ (M + 1)) :=
          hcomb2.trans h1840
      _ = 1840 * (((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
            ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1)) := by ring
      _ ≤ 2500 * (((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
            ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1)) := by linarith
      _ = _ := by ring
  · have hnull : ∀ t0, (∀ k, t0 k = false) → ∀ ωs k, ac0Eval (stepCore.circ ωs) t0 k = false := by
      intro t0 ht0 ωs k
      have hev : ac0Eval (stepCore.circ ωs) t0 =
          ac0Eval (hashC.circ ωs.2) (ac0Eval (detC.circ ωs.1) t0) :=
        Circuit.eval_comp _ _ _
      rw [hev]
      refine RandAC0.hashGenChildren_allFalse _ _ _ _ _ _ _ hm hr _ (fun j => ?_) ωs.2 k
      dsimp only [detC]
      rw [RandAC0.cast_det_circ, eval_castCircuit]
      exact eval_matchPairDetCircuit_allFalse w b₁ b₂ tail₁ tail₂ _ (fun _ => ht0 _) _
    let v := A[d]'hd_lt
    have hAB_drop : (A ++ B).drop d = v :: (A ++ B).drop (d + 1) := by
      have hget : (A ++ B)[d]'(by simp; omega) = v := List.getElem_append_left hd_lt
      rw [← hget]; exact drop_eq_cons (by simp; omega)
    have hAC_drop : (A ++ C).drop d = v :: (A ++ C).drop (d + 1) := by
      have hget : (A ++ C)[d]'(by simp; omega) = v := List.getElem_append_left hd_lt
      rw [← hget]; exact drop_eq_cons (by simp; omega)
    have hmap := RandAC0.mapGenAtDepth_validPaired_failProb_le (X := X) (H := H) (H' := H')
      hn d 1 2 ((A ++ B).drop d) ((A ++ C).drop d)
      ((A ++ B).drop (d + 1)) ((A ++ C).drop (d + 1))
      (bs₁.drop d) (bs₂.drop d) tail₁ tail₂ (bsM.take d) [m * hashBuckets (rLog n)]
      (A.take d) [v] (by simp; omega) (by simp [bsM, bsMin]; omega) stepCore hnull
      (ε := 3 * (m : ℝ) * (1 / 2 : ℝ) ^ (rLog n)) (by positivity) hy
      (fun ρ' u hsupp hu => by
        classical
        have hv_notin : v ∉ A.take d := by
          intro hmem
          obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
          have hj' : j < d := by have := List.length_take_le d A; omega
          rw [List.getElem_take] at hje
          have hA_nd : A.Nodup := (List.nodup_append.mp hAB.1).1
          have := (List.Nodup.getElem_inj_iff hA_nd).mp hje; omega
        have hnone : ρ' v = none := by
          by_contra hne
          have h := (hsupp v).mp hne
          rw [List.take_take, Nat.min_self] at h
          simp [hv_notin] at h
        let u' : Fin (treeBits w (b₁ :: tail₁) + treeBits w (b₂ :: tail₂)) → Bool :=
          fun idx => u (Fin.cast hInEq idx)
        have hu_leaf : ValidPairedLeaf X H H' w ρ' (v :: (A ++ B).drop (d + 1))
            (v :: (A ++ C).drop (d + 1)) (b₁ :: tail₁) (b₂ :: tail₂) u' := by
          have htr : ∀ (r₁ r₂ : List V) (s₁ s₂ bs₀ : List ℕ)
              (hr₁ : r₁ = v :: (A ++ B).drop (d + 1)) (hr₂ : r₂ = v :: (A ++ C).drop (d + 1))
              (hs₁ : s₁ = b₁ :: tail₁) (hs₂ : s₂ = b₂ :: tail₂) (hb : bs₀ = [])
              (z : Fin (genTreeBits w (treeBits w s₁ + treeBits w s₂) bs₀) → Bool),
              ValidPairedTree X H H' w r₁ r₂ s₁ s₂ ρ' 1 [] bs₀ z →
              ValidPairedLeaf X H H' w ρ' (v :: (A ++ B).drop (d + 1))
                (v :: (A ++ C).drop (d + 1)) (b₁ :: tail₁) (b₂ :: tail₂)
                (fun idx => z (Fin.cast (by subst hs₁; subst hs₂; subst hb; rfl) idx)) := by
            rintro _ _ _ _ _ rfl rfl rfl rfl rfl z hz; exact hz.1
          have hAdrop : (A.take d).drop d = [] := List.drop_eq_nil_of_le (List.length_take_le d A)
          rw [hAdrop] at hu
          exact htr _ _ _ _ _ hAB_drop hAC_drop hbs₁_drop hbs₂_drop hdrop_d u hu
        have hdet := eval_matchPairDetCircuit_valid hn hnone hu_leaf
        have hcard : (Finset.univ.filter fun i : Fin b₁ =>
            genChild (ac0Eval (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) u') i
              ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) []⟩ =
                true).card ≤ m := by
          have hsuppAB : ∀ z, ρ' z ≠ none ↔ z ∈ (A ++ B).take d := fun z => by
            rw [List.take_append_of_le_length (by omega), hsupp z, List.take_take, Nat.min_self]
            simp
          have hsuppAC : ∀ z, ρ' z ≠ none ↔ z ∈ (A ++ C).take d := fun z => by
            rw [List.take_append_of_le_length (by omega), hsupp z, List.take_take, Nat.min_self]
            simp
          have hgetAB : (A ++ B)[d]'(by simp; omega) = v := List.getElem_append_left hd_lt
          have hgetAC : (A ++ C)[d]'(by simp; omega) = v := List.getElem_append_left hd_lt
          have htr_card : ∀ (H₀ : G.Subgraph) (u₁ u₂ : V) (hu : u₁ = u₂) (c : ℕ),
              (Finset.univ.filter fun x : Fin (partSize Δ n u₁) =>
                ExtendsTo X H₀ (Function.update ρ' u₁ (some x))).card ≤ c →
              (Finset.univ.filter fun x : Fin (partSize Δ n u₂) =>
                ExtendsTo X H₀ (Function.update ρ' u₂ (some x))).card ≤ c := by
            rintro _ _ _ rfl _ h; exact h
          refine le_min ?_ ?_
          · refine (validPairedTree_card_children_le_left hdet.2).trans ?_
            exact htr_card H _ v hgetAB _
              (card_extending_le_branchCap hGood hAB (d := d) (by simp; omega) hsuppAB)
          · refine (validPairedTree_card_children_le_right hdet.2).trans ?_
            exact htr_card H' _ v hgetAC _
              (card_extending_le_branchCap hGood hAC (d := d) (by simp; omega) hsuppAC)
        have hhash := RandAC0.hashGenChildren_failProb_le
          (Nat.add_pos_left (treeBits_pos w tail₁) _) hm hr
          (ac0Eval (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) u') hdet.2.1 hcard
        let Q₂ : (Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂)
            [m * hashBuckets (rLog n)]) → Bool) → Prop := fun out =>
          (out ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _)
            [m * hashBuckets (rLog n)]⟩ = true → pairedRootWord out = pairedRootWord u) ∧
          ValidPairedTree X H H' w ((A ++ B).drop (d + 1)) ((A ++ C).drop (d + 1))
            tail₁ tail₂ ρ' 2 [v] [m * hashBuckets (rLog n)] out
        have hcomp_det : stepCore.failProb u Q₂ ≤
            hashC.failProb (ac0Eval (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) u') Q₂ := by
          have h0d : detC.failProb u
              (fun z => z = ac0Eval (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) u') = 0 := by
            have heq : ac0Eval (castCircuit hInEq rfl (matchPairDetCircuit w b₁ b₂ tail₁ tail₂)) u =
                ac0Eval (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) u' := by
              funext idx; rw [eval_castCircuit]; rfl
            exact RandAC0.cast_det_failProb hInEq rfl _ u _ heq
          have hc := RandAC0.comp_failProb_le hashC detC u
            (fun z => z = ac0Eval (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) u')
            Q₂ (RandAC0.failProb_nonneg _ _ _) h0d.le (fun z hz => by rw [hz])
          linarith
        refine hcomp_det.trans ((RandAC0.failProb_mono _ _ fun out hout => ?_).trans hhash)
        rcases hout with ⟨hok', hroot, loc, _, hval, hsurj⟩
        have hr_eq : genRootWord (ac0Eval (matchPairDetCircuit w b₁ b₂ tail₁ tail₂) u') =
            pairedRootWord u := by
          have h2 : treeRootWord (pairFst u') = pairedRootWord u := by
            have htr : ∀ (s₁ s₂ bs₀ : List ℕ) (hs₁ : s₁ = b₁ :: tail₁) (hs₂ : s₂ = b₂ :: tail₂)
                (hb : bs₀ = [])
                (z : Fin (genTreeBits w (treeBits w s₁ + treeBits w s₂) bs₀) → Bool),
                treeRootWord (pairFst (fun idx : Fin (treeBits w (b₁ :: tail₁) +
                    treeBits w (b₂ :: tail₂)) =>
                  z (Fin.cast (by subst hs₁; subst hs₂; subst hb; rfl) idx))) =
                pairedRootWord z := by
              rintro _ _ _ rfl rfl rfl z; rfl
            exact htr _ _ _ hbs₁_drop hbs₂_drop hdrop_d u
          exact hdet.1.trans h2
        exact ⟨fun _ => hroot.trans hr_eq,
          validPairedTree_of_hashGenChildren hdet.2 hok' hroot loc hval hsurj⟩)
    have hcast_prob : S.failProb y (ValidPairedTree X H H' w ((A ++ B).drop (d + 1))
        ((A ++ C).drop (d + 1)) tail₁ tail₂ (fun _ => none) (d + 2)
        (A.take (d + 1)) (bsM.take (d + 1))) ≤
        (stepCore.mapGenAtDepth w (treeBits w (bs₁.drop d) + treeBits w (bs₂.drop d))
          (treeBits w tail₁ + treeBits w tail₂) d (bsM.take d)
          [m * hashBuckets (rLog n)]).failProb y
          (fun out => (out ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _)
              ((bsM.take d).take d ++ [m * hashBuckets (rLog n)])⟩ = true →
                pairedRootWord out = pairedRootWord y) ∧
            ValidPairedTree X H H' w ((A ++ B).drop (d + 1)) ((A ++ C).drop (d + 1))
              tail₁ tail₂ (fun _ => none) (d + 2) ((A.take d).take d ++ [v])
              ((bsM.take d).take d ++ [m * hashBuckets (rLog n)]) out) := by
      have hAtake : (A.take d).take d ++ [v] = A.take (d + 1) := by
        rw [List.take_take, Nat.min_self, List.take_succ_eq_append_getElem hd_lt]
      dsimp only [S]
      rw [RandAC0.cast_failProb, RandAC0.failProb_eq]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h1' h2' h2'
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
      · exfalso; apply h1'
        have htr : ∀ (rem₁ rem₂ : List V) (bsA bsB' : List ℕ)
            (hr : rem₁ = rem₂) (hb : bsA = bsB')
            (z : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) bsA) → Bool),
            ValidPairedTree X H H' w ((A ++ B).drop (d + 1)) ((A ++ C).drop (d + 1))
              tail₁ tail₂ (fun _ => none) (d + 2) rem₁ bsA z →
            ValidPairedTree X H H' w ((A ++ B).drop (d + 1)) ((A ++ C).drop (d + 1))
              tail₁ tail₂ (fun _ => none) (d + 2) rem₂ bsB'
              (fun idx => z (Fin.cast (by rw [hb]) idx)) := by
          rintro _ _ _ _ rfl rfl z hz; exact hz
        have hev : ac0Eval (castCircuit rfl (by rw [htake_eq])
            ((stepCore.mapGenAtDepth w (treeBits w (bs₁.drop d) + treeBits w (bs₂.drop d))
              (treeBits w tail₁ + treeBits w tail₂) d (bsM.take d)
              [m * hashBuckets (rLog n)]).circ ω)) y =
            fun idx => ac0Eval ((stepCore.mapGenAtDepth w
              (treeBits w (bs₁.drop d) + treeBits w (bs₂.drop d))
              (treeBits w tail₁ + treeBits w tail₂) d (bsM.take d)
              [m * hashBuckets (rLog n)]).circ ω) y (Fin.cast (by rw [htake_eq]) idx) := by
          funext idx; rw [eval_castCircuit]; rfl
        rw [hev]
        exact htr _ _ _ _ hAtake htake_eq _ h2'.2
      · exact le_rfl
    have hprod_le : ((((bsM.take d).take d).prod : ℕ) : ℝ) * (3 * (m : ℝ)) ≤
        3 * P ^ K * (n : ℝ) ^ M := by
      have hnat : ((bsM.take d).take d).prod * m ≤ (bs₁.take (d + 1)).prod := by
        rw [List.take_take, Nat.min_self, prod_take_succ_eq (by simp [bs₁]; omega)]
        refine Nat.mul_le_mul (bsMin_take_prod_le_left Δ n H H' A B C d (by omega)) ?_
        simp only [m, minCap, bs₁, treeShape_getElem, branchWidth_eq]
        exact (min_le_left _ _).trans
          (Nat.le_mul_of_pos_right _ (by rw [hashBuckets_eq]; nlinarith))
      have h1R : ((((bsM.take d).take d).prod : ℕ) : ℝ) * (m : ℝ) ≤
          (((bs₁.take (d + 1)).prod : ℕ) : ℝ) := by
        simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
      have h2R : (((bs₁.take (d + 1)).prod : ℕ) : ℝ) ≤ P ^ (d + 1) * (n : ℝ) ^ (Δ.delta H) :=
        prod_take_treeShape_le Δ n hn hAB (d + 1) (by simp; omega)
      have h3R : P ^ (d + 1) * (n : ℝ) ^ (Δ.delta H) ≤ P ^ K * (n : ℝ) ^ M := by
        gcongr; simp [K]; omega
      linarith
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (rLog n) := by positivity
    calc S.failProb y _
        ≤ ((((bsM.take d).take d).prod : ℕ) : ℝ) * (3 * (m : ℝ) * (1 / 2 : ℝ) ^ (rLog n)) :=
          hcast_prob.trans hmap
      _ = (((((bsM.take d).take d).prod : ℕ) : ℝ) * (3 * (m : ℝ))) * (1 / 2 : ℝ) ^ (rLog n) :=
          by ring
      _ ≤ (3 * P ^ K * (n : ℝ) ^ M) * (1 / 2 : ℝ) ^ (rLog n) :=
          mul_le_mul_of_nonneg_right hprod_le hpow_nn
      _ = _ := by ring

/-- **Top-down matching + hashing loop**: iterates `exists_topDownStepRand` for
`0 ≤ d ≤ A.length`. -/
lemma exists_topDownMatchRand {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H H' : G.Subgraph}
    {A B C : List V} (hAB : IsVertOrdering H (A ++ B)) (hAC : IsVertOrdering H' (A ++ C))
    (d : ℕ) (hd : d ≤ A.length) :
    let w := vertWordBits n
    let bs₁ := treeShape Δ n H (A ++ B)
    let bs₂ := treeShape Δ n H' (A ++ C)
    let bsM := bsMin Δ n H H' A B C
    let K := (A ++ B ++ C).length
    let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
    let M := max (max (Δ.delta H) (Δ.delta H')) (Δ.delta (H ⊔ H'))
    ∃ R : RandAC0 (treeBits w bs₁ + treeBits w bs₂)
        (genTreeBits w (treeBits w (bs₁.drop d) + treeBits w (bs₂.drop d)) (bsM.take d)),
      (∀ ω, (R.circ ω).depth ≤ 2 + 12 * d) ∧
      (∀ ω, (wireCount (R.circ ω) : ℝ) ≤
        ((2 * (treeBits w bs₁ + treeBits w bs₂) + 2 : ℕ) : ℝ) +
          (d : ℝ) * (2500 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
            ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1))) ∧
      (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
        ∀ u : Fin (treeBits w bs₁ + treeBits w bs₂) → Bool,
        ValidTree X H (A ++ B) (pairFst u) → ValidTree X H' (A ++ C) (pairSnd u) →
        R.failProb u (ValidPairedTree X H H' w ((A ++ B).drop d) ((A ++ C).drop d)
          (bs₁.drop d) (bs₂.drop d) (fun _ => none) (d + 1) (A.take d) (bsM.take d)) ≤
          (d : ℝ) * (3 * P ^ K * (n : ℝ) ^ M * (1 / 2 : ℝ) ^ (rLog n))) := by
  intro w bs₁ bs₂ bsM K P M
  induction d with
  | zero =>
    let C0 := maskPairInitCircuit (treeBits w bs₁) (treeBits w bs₂)
      (treeBits_pos w bs₁) (treeBits_pos w bs₂)
    have h0Eq : treeBits w bs₁ + treeBits w bs₂ =
        genTreeBits w (treeBits w (bs₁.drop 0) + treeBits w (bs₂.drop 0)) (bsM.take 0) := by
      simp
    refine ⟨(RandAC0.det C0).cast rfl h0Eq, fun _ => ?_, fun _ => ?_, fun X _ u h1 h2 => ?_⟩
    · rw [RandAC0.cast_det_circ, depth_castCircuit]
      exact (depth_maskPairInitCircuit_le _ _ _ _).trans (by omega)
    · rw [RandAC0.cast_det_circ, wireCount_castCircuit, wireCount_maskPairInitCircuit]
      simp
    · have hleaf : ValidPairedLeaf X H H' w (fun _ => none) (A ++ B) (A ++ C) bs₁ bs₂
          (ac0Eval C0 u) := by
        have h := eval_maskPairInitCircuit_valid (X := X) (H := H) (H' := H') h1 h2
        rwa [fin_append_pair u] at h
      have hvp : ValidPairedTree X H H' w ((A ++ B).drop 0) ((A ++ C).drop 0)
          (bs₁.drop 0) (bs₂.drop 0) (fun _ => none) 1 (A.take 0) (bsM.take 0)
          (ac0Eval (castCircuit rfl h0Eq C0) u) := by
        have hev : ac0Eval (castCircuit rfl h0Eq C0) u =
            fun idx => ac0Eval C0 u (Fin.cast h0Eq.symm idx) := by
          funext idx; exact eval_castCircuit rfl h0Eq C0 u idx
        rw [hev]
        have htr : ∀ (s₁ s₂ bs₀ : List ℕ) (hs₁ : s₁ = bs₁) (hs₂ : s₂ = bs₂) (hb : bs₀ = [])
            (z : Fin (treeBits w bs₁ + treeBits w bs₂) → Bool),
            ValidPairedLeaf X H H' w (fun _ => none) (A ++ B) (A ++ C) bs₁ bs₂ z →
            ValidPairedTree X H H' w (A ++ B) (A ++ C) s₁ s₂ (fun _ => none) 1 [] bs₀
              (fun idx => z (Fin.cast (by subst hs₁; subst hs₂; subst hb; rfl) idx)) := by
          rintro _ _ _ rfl rfl rfl z hz; exact ⟨hz, fun h => by omega⟩
        exact htr _ _ _ rfl rfl rfl (ac0Eval C0 u) hleaf
      have h0 : ((RandAC0.det C0).cast rfl h0Eq).failProb u
          (ValidPairedTree X H H' w ((A ++ B).drop 0) ((A ++ C).drop 0)
            (bs₁.drop 0) (bs₂.drop 0) (fun _ => none) 1 (A.take 0) (bsM.take 0)) = 0 :=
        RandAC0.cast_det_failProb rfl h0Eq C0 u _ hvp
      simpa using h0.le
  | succ d ih =>
    obtain ⟨Rprev, hDp, hWp, hEp⟩ := ih (by omega)
    obtain ⟨S, hDs, hWs, hEs⟩ := exists_topDownStepRand Δ n hn hAB hAC d (by omega)
    refine ⟨S.comp Rprev, fun ω => ?_, fun ω => ?_, fun X hGood u h1 h2 => ?_⟩
    · have hc := RandAC0.comp_depth_le S Rprev hDp hDs ω; omega
    · have hc := comp_wireCount_real_le S Rprev hWp hWs ω
      dsimp only [w, K, P, M] at hc ⊢
      rw [Nat.cast_add d 1, Nat.cast_one]
      linarith
    · have hP0 : (0 : ℝ) ≤ P := by
        have := goodBound_ge_one G n; positivity
      have hc := RandAC0.comp_failProb_le S Rprev u _ _ (by positivity)
        (hEp X hGood u h1 h2) (hEs X hGood)
      simp only [Nat.cast_add, Nat.cast_one]; linarith

/-- Single bottom-up pruning + hashing step at depth `d < A.length`. -/
private lemma exists_bottomUpStepRand {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H H' : G.Subgraph}
    {A B C : List V} (hAB : IsVertOrdering H (A ++ B)) (hAC : IsVertOrdering H' (A ++ C))
    (hABC : IsVertOrdering (H ⊔ H') (A ++ B ++ C))
    (hA_mem : ∀ v ∈ A, v ∈ H.verts ∧ v ∈ H'.verts)
    (d : ℕ) (hd_lt : d < A.length) :
    let w := vertWordBits n
    let bsB := (treeShape Δ n H (A ++ B)).drop A.length
    let bsC := (treeShape Δ n H' (A ++ C)).drop A.length
    let bsM := bsMin Δ n H H' A B C
    let bsUA := (treeShape Δ n (H ⊔ H') (A ++ B ++ C)).take A.length
    let K := (A ++ B ++ C).length
    let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
    let M := max (max (Δ.delta H) (Δ.delta H')) (Δ.delta (H ⊔ H'))
    ∃ S : RandAC0 (genTreeBits w (treeBits w bsB + treeBits w bsC)
          (bsM.take (d + 1) ++ bsUA.drop (d + 1)))
        (genTreeBits w (treeBits w bsB + treeBits w bsC) (bsM.take d ++ bsUA.drop d)),
      (∀ ω, (S.circ ω).depth ≤ 8) ∧
      (∀ ω, (wireCount (S.circ ω) : ℝ) ≤
        2500 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
          ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1)) ∧
      (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
        ∀ t, ValidPairedTree X H H' w B C bsB bsC (fun _ => none) (d + 1) A
          (bsM.take (d + 1) ++ bsUA.drop (d + 1)) t →
        S.failProb t (ValidPairedTree X H H' w B C bsB bsC (fun _ => none) d A
          (bsM.take d ++ bsUA.drop d)) ≤
        3 * P ^ K * (n : ℝ) ^ M * (1 / 2 : ℝ) ^ (rLog n)) := by
  intro w bsB bsC bsM bsUA K P M
  let bs₁ := treeShape Δ n H (A ++ B)
  let bs₂ := treeShape Δ n H' (A ++ C)
  let leafBits := treeBits w bsB + treeBits w bsC
  have hleaf : 0 < leafBits := Nat.add_pos_left (treeBits_pos w bsB) _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hr : 1 ≤ rLog n := one_le_rLog n
  have hr1 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast hr
  have hP1 : (1 : ℝ) ≤ P := by dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
  have hAB_le_K : (A ++ B).length ≤ K := by simp [K]
  have hAC_le_K : (A ++ C).length ≤ K := by simp [K]
  have hHM : Δ.delta H ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hH'M : Δ.delta H' ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbsM_len : bsM.length = A.length := by simp [bsM, bsMin]
  have hbsUA_len : bsUA.length = A.length := by simp [bsUA]
  let bsCur := bsM.take (d + 1) ++ bsUA.drop (d + 1)
  let bsNext := bsM.take d ++ bsUA.drop d
  let l := bsM[d]'(by omega)
  let bsAfter := bsUA.drop (d + 1)
  let mU := branchCap Δ n (H ⊔ H') (A ++ B ++ C) ⟨d, by simp; omega⟩
  have hmU : 0 < mU := one_le_branchCap _ _ _ _ _
  have hCur_take : bsCur.take d = bsM.take d := by
    dsimp only [bsCur]
    rw [List.take_append_of_le_length (by simp [hbsM_len]; omega), List.take_take]
    simp
  have hCur_drop : bsCur.drop d = l :: bsAfter := by
    dsimp only [bsCur, bsAfter]
    rw [List.drop_append_of_le_length (by simp [hbsM_len]; omega)]
    have h1 : (bsM.take (d + 1)).drop d = [l] := by
      rw [List.take_succ_eq_append_getElem (by omega),
        List.drop_append_of_le_length (by simp [hbsM_len]; omega),
        List.drop_eq_nil_of_le (by simp)]; rfl
    rw [h1]; rfl
  have hNext_eq : bsCur.take d ++ ((mU * hashBuckets (rLog n)) :: bsAfter) = bsNext := by
    rw [hCur_take]
    dsimp only [bsNext, bsAfter]
    congr 1
    have hget : bsUA[d]'(by omega) = mU * hashBuckets (rLog n) := by
      simp only [bsUA, List.getElem_take, treeShape_getElem, branchWidth_eq, mU]
    rw [← hget, List.cons_getElem_drop_succ]
  have hInEq : genTreeBits w leafBits (l :: bsAfter) = genTreeBits w leafBits (bsCur.drop d) := by
    rw [hCur_drop]
  let prC := (RandAC0.det (pruneGenRootCircuit w leafBits l bsAfter hleaf)).cast hInEq rfl
  let hashC := RandAC0.hashGenChildren w leafBits l mU (rLog n) bsAfter hleaf hmU hr
  let stepCore : RandAC0 (genTreeBits w leafBits (bsCur.drop d))
      (genTreeBits w leafBits ((mU * hashBuckets (rLog n)) :: bsAfter)) :=
    hashC.comp prC
  let S := (stepCore.mapGenAtDepth w leafBits leafBits d bsCur
    ((mU * hashBuckets (rLog n)) :: bsAfter)).cast rfl (by rw [hNext_eq])
  refine ⟨S, fun ω => ?_, fun ω => ?_, fun X hGood t ht => ?_⟩
  · have hds : ∀ ωs, (stepCore.circ ωs).depth ≤ 8 := fun ωs =>
      RandAC0.comp_depth_le hashC prC (D₁ := 2) (D₂ := 6)
        (fun _ => by
          dsimp only [prC]; rw [RandAC0.cast_det_circ, depth_castCircuit]
          exact depth_pruneGenRootCircuit_le _ _ _ _ _)
        (RandAC0.hashGenChildren_depth_le _ _ _ _ _ _ hleaf hmU hr) ωs
    dsimp only [S]; rw [RandAC0.cast_circ, depth_castCircuit]
    exact RandAC0.mapGenAtDepth_depth_le _ _ _ _ _ _ _ hds ω
  · have hws : ∀ ωs, wireCount (stepCore.circ ωs) ≤
        (l + 2 * (w + 1)) +
        200 * (rLog n ^ 3) * (l + mU) * (l + genTreeBits w leafBits bsAfter + 1) :=
      fun ωs => RandAC0.comp_wireCount_le hashC prC
        (fun _ => by
          dsimp only [prC]
          rw [RandAC0.cast_det_circ, wireCount_castCircuit, wireCount_pruneGenRootCircuit])
        (RandAC0.hashGenChildren_wireCount_le w leafBits l mU (rLog n) bsAfter hleaf hmU hr) ωs
    have hwl : wireCount (S.circ ω) ≤ (bsM.take d).prod *
        ((l + 2 * (w + 1)) +
          200 * (rLog n ^ 3) * (l + mU) * (l + genTreeBits w leafBits bsAfter + 1)) := by
      dsimp only [S]; rw [RandAC0.cast_circ, wireCount_castCircuit, ← hCur_take]
      exact RandAC0.mapGenAtDepth_wireCount_le _ _ _ _ _ _ _ hws ω
    have hsub_le : genTreeBits w leafBits bsAfter ≤
        treeBits w (bs₁.drop (d + 1)) + treeBits w (bs₂.drop (d + 1)) := by
      refine (genTreeBits_add_le w (treeBits w bsB) (treeBits w bsC) bsAfter).trans ?_
      rw [genTreeBits_treeBits, genTreeBits_treeBits]
      refine Nat.add_le_add (treeBits_mono w ?_) (treeBits_mono w ?_)
      · have h1eq : bs₁.drop (d + 1) = (bs₁.take A.length).drop (d + 1) ++ bsB := by
          rw [← List.drop_append_of_le_length (by simp [bs₁]; omega),
            List.take_append_drop]
        rw [h1eq]
        refine forall₂_append (forall₂_of_getElem (by simp [bsAfter, bsUA, bs₁])
          fun i h1 h2 => ?_) (forall₂_self bsB)
        simp only [bsAfter, bsUA, bs₁, List.getElem_drop, List.getElem_take, treeShape_getElem,
          branchWidth_eq]
        have hidx : d + 1 + i < A.length := by
          simp [bsAfter, bsUA] at h1; omega
        exact Nat.mul_le_mul_right _
          ((branchCap_sup_le_min Δ n hn hAB hAC ⟨d + 1 + i, hidx⟩).trans (min_le_left _ _))
      · have h2eq : bs₂.drop (d + 1) = (bs₂.take A.length).drop (d + 1) ++ bsC := by
          rw [← List.drop_append_of_le_length (by simp [bs₂]; omega),
            List.take_append_drop]
        rw [h2eq]
        refine forall₂_append (forall₂_of_getElem (by simp [bsAfter, bsUA, bs₂])
          fun i h1 h2 => ?_) (forall₂_self bsC)
        simp only [bsAfter, bsUA, bs₂, List.getElem_drop, List.getElem_take, treeShape_getElem,
          branchWidth_eq]
        have hidx : d + 1 + i < A.length := by
          simp [bsAfter, bsUA] at h1; omega
        exact Nat.mul_le_mul_right _
          ((branchCap_sup_le_min Δ n hn hAB hAC ⟨d + 1 + i, hidx⟩).trans (min_le_right _ _))
    have hprod1 : (bsM.take d).prod * l ≤ (bs₁.take (d + 1)).prod := by
      rw [← prod_take_succ_eq (by omega)]
      exact bsMin_take_prod_le_left Δ n H H' A B C (d + 1) (by omega)
    have hprod2 : (bsM.take d).prod * l ≤ (bs₂.take (d + 1)).prod := by
      rw [← prod_take_succ_eq (by omega)]
      exact bsMin_take_prod_le_right Δ n H H' A B C (d + 1) (by omega)
    have hl_pos : 1 ≤ l := by
      simp only [l, bsM, bsMin, List.getElem_ofFn]
      exact Nat.mul_pos (one_le_minCap Δ n H H' A B C _) (by rw [hashBuckets_eq]; nlinarith)
    let b₁ := bs₁[d]'(by simp [bs₁]; omega)
    have hl_le_b₁ : l ≤ b₁ := by
      simp only [l, bsM, bsMin, b₁, bs₁, treeShape_getElem, List.getElem_ofFn, minCap,
        branchWidth_eq]
      exact Nat.mul_le_mul_right _ (min_le_left _ _)
    have hmU_le_b₁ : mU ≤ b₁ := by
      have h1 := (branchCap_sup_le_min Δ n hn hAB hAC ⟨d, hd_lt⟩).trans (min_le_left _ _)
      simp only [b₁, bs₁, treeShape_getElem, branchWidth_eq]
      exact h1.trans (Nat.le_mul_of_pos_right _ (by rw [hashBuckets_eq]; nlinarith))
    have hb₁R : (b₁ : ℝ) ≤ P * (n : ℝ) := by
      simpa [b₁, bs₁] using branchWidth_le_real_one Δ n hn hAB ⟨d, by simp; omega⟩
    have hmUR : (mU : ℝ) ≤ P * (n : ℝ) := by
      have h1 := branchCap_le_real_one Δ n hn hABC ⟨d, by simp; omega⟩
      have hr2 : (1 : ℝ) ≤ (rLog n : ℝ) ^ 2 := one_le_pow₀ hr1
      dsimp only [mU, P]; nlinarith
    have htb1 : ((((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1)) : ℕ) : ℝ) ≤
        ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M := by
      calc ((((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1)) : ℕ) : ℝ)
          ≤ (((bs₁.take (d + 1)).prod * treeBits w (bs₁.drop (d + 1)) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right _ hprod1
        _ ≤ ((w + 1 : ℕ) : ℝ) * (((A ++ B).length + 1 : ℕ) : ℝ) *
              P ^ (A ++ B).length * (n : ℝ) ^ (Δ.delta H) :=
            prod_take_mul_treeBits_drop_le Δ n hn hAB (d + 1)
        _ ≤ ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M := by gcongr
    have htb2 : ((((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)) : ℕ) : ℝ) ≤
        ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M := by
      calc ((((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)) : ℕ) : ℝ)
          ≤ (((bs₂.take (d + 1)).prod * treeBits w (bs₂.drop (d + 1)) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right _ hprod2
        _ ≤ ((w + 1 : ℕ) : ℝ) * (((A ++ C).length + 1 : ℕ) : ℝ) *
              P ^ (A ++ C).length * (n : ℝ) ^ (Δ.delta H') :=
            prod_take_mul_treeBits_drop_le Δ n hn hAC (d + 1)
        _ ≤ ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M := by gcongr
    have hprune_nat : (bsM.take d).prod * (l + 2 * (w + 1)) ≤
        3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) := by
      have hw_le : w + 1 ≤ treeBits w (bs₁.drop (d + 1)) := by
        cases bs₁.drop (d + 1) <;> simp
      have h1 : (bsM.take d).prod * l ≤ ((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1)) :=
        Nat.le_mul_of_pos_right _ (treeBits_pos w _)
      have h2 : (bsM.take d).prod * (w + 1) ≤
          ((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1)) := by
        calc (bsM.take d).prod * (w + 1)
            ≤ (bsM.take d).prod * treeBits w (bs₁.drop (d + 1)) := Nat.mul_le_mul_left _ hw_le
          _ ≤ ((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1)) :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hl_pos)
      linarith
    have hnat_comb : wireCount (S.circ ω) ≤
        210 * (rLog n ^ 3) * (b₁ + mU) *
          (3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) +
            (((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)))) := by
      have hr3 : 1 ≤ rLog n ^ 3 := one_le_pow₀ hr
      have ht1_pos : 1 ≤ treeBits w (bs₁.drop (d + 1)) := treeBits_pos w _
      have hmid : l + genTreeBits w leafBits bsAfter + 1 ≤
          3 * (l * treeBits w (bs₁.drop (d + 1))) + l * treeBits w (bs₂.drop (d + 1)) := by
        have h1 : l ≤ l * treeBits w (bs₁.drop (d + 1)) := Nat.le_mul_of_pos_right l ht1_pos
        have h2 : treeBits w (bs₁.drop (d + 1)) ≤ l * treeBits w (bs₁.drop (d + 1)) :=
          Nat.le_mul_of_pos_left _ hl_pos
        have h3 : treeBits w (bs₂.drop (d + 1)) ≤ l * treeBits w (bs₂.drop (d + 1)) :=
          Nat.le_mul_of_pos_left _ hl_pos
        have h4 : 1 ≤ l * treeBits w (bs₁.drop (d + 1)) := Nat.mul_pos hl_pos ht1_pos
        omega
      have h3' : (bsM.take d).prod * (l + 2 * (w + 1)) ≤
          10 * (rLog n ^ 3) * (b₁ + mU) *
            (3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) +
              (((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)))) := by
        have h1 : 1 ≤ 10 * rLog n ^ 3 * (b₁ + mU) :=
          Nat.mul_pos (Nat.mul_pos (by omega) hr3) (by omega)
        have h2 : 3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) ≤
            3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) +
              (((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1))) := Nat.le_add_right _ _
        calc (bsM.take d).prod * (l + 2 * (w + 1))
            ≤ 3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) := hprune_nat
          _ ≤ 3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) +
                (((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1))) := h2
          _ ≤ (3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) +
                (((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)))) *
                (10 * rLog n ^ 3 * (b₁ + mU)) := Nat.le_mul_of_pos_right _ h1
          _ = _ := by ring
      have h200' : (bsM.take d).prod *
            (200 * (rLog n ^ 3) * (l + mU) * (l + genTreeBits w leafBits bsAfter + 1)) ≤
          200 * (rLog n ^ 3) * (b₁ + mU) *
            (3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) +
             (((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)))) := by
        have hmul := Nat.mul_le_mul (show l + mU ≤ b₁ + mU by omega) hmid
        calc (bsM.take d).prod *
              (200 * rLog n ^ 3 * (l + mU) * (l + genTreeBits w leafBits bsAfter + 1))
            = 200 * rLog n ^ 3 * (bsM.take d).prod *
                ((l + mU) * (l + genTreeBits w leafBits bsAfter + 1)) := by ring
          _ ≤ 200 * rLog n ^ 3 * (bsM.take d).prod *
                ((b₁ + mU) *
                  (3 * (l * treeBits w (bs₁.drop (d + 1))) + l * treeBits w (bs₂.drop (d + 1)))) :=
              Nat.mul_le_mul_left _ hmul
          _ = _ := by ring
      have hdist : wireCount (S.circ ω) ≤
          (bsM.take d).prod * (l + 2 * (w + 1)) +
            (bsM.take d).prod *
              (200 * rLog n ^ 3 * (l + mU) * (l + genTreeBits w leafBits bsAfter + 1)) :=
        hwl.trans_eq (Nat.mul_add _ _ _)
      exact (hdist.trans (Nat.add_le_add h3' h200')).trans_eq (by ring)
    have hcombR : (wireCount (S.circ ω) : ℝ) ≤
        210 * ((rLog n : ℝ) ^ 3) * ((b₁ : ℝ) + (mU : ℝ)) *
          (3 * ((((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1)) : ℕ) : ℝ) +
            ((((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)) : ℕ) : ℝ)) := by
      have hR : (wireCount (S.circ ω) : ℝ) ≤
          ((210 * (rLog n ^ 3) * (b₁ + mU) *
            (3 * (((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1))) +
              (((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)))) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat_comb
      refine hR.trans_eq ?_
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    let B : ℝ := ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ K * (n : ℝ) ^ M
    have hpow : (n : ℝ) * (n : ℝ) ^ M = (n : ℝ) ^ (M + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
    have hPpow : P * P ^ K = P ^ (K + 1) := by rw [pow_succ']
    have hsumB : 3 * ((((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1)) : ℕ) : ℝ) +
        ((((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)) : ℕ) : ℝ) ≤ 4 * B := by
      dsimp only [B]; linarith [htb1, htb2]
    have hprod_eq : (2 * (P * (n : ℝ))) * (4 * B) =
        8 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) * (n : ℝ) ^ (M + 1) := by
      dsimp only [B]
      calc _ = 8 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * (P * P ^ K) *
            ((n : ℝ) * (n : ℝ) ^ M) := by ring
        _ = _ := by rw [hPpow, hpow]
    have hmul_sum : ((b₁ : ℝ) + (mU : ℝ)) *
        (3 * ((((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1)) : ℕ) : ℝ) +
          ((((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)) : ℕ) : ℝ)) ≤
        8 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) * (n : ℝ) ^ (M + 1) := by
      rw [← hprod_eq]
      exact mul_le_mul (by linarith) hsumB (by positivity) (by positivity)
    have hnn : (0 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
        ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1) := by positivity
    have h1680 := mul_le_mul_of_nonneg_left hmul_sum (show (0 : ℝ) ≤ 210 * (rLog n : ℝ) ^ 3 by
      positivity)
    have hcomb2 : (wireCount (S.circ ω) : ℝ) ≤
        210 * ((rLog n : ℝ) ^ 3) * (((b₁ : ℝ) + (mU : ℝ)) *
          (3 * ((((bsM.take d).prod * l) * treeBits w (bs₁.drop (d + 1)) : ℕ) : ℝ) +
            ((((bsM.take d).prod * l) * treeBits w (bs₂.drop (d + 1)) : ℕ) : ℝ))) :=
      hcombR.trans_eq (by ring)
    calc (wireCount (S.circ ω) : ℝ)
        ≤ 210 * ((rLog n : ℝ) ^ 3) *
            (8 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) * (n : ℝ) ^ (M + 1)) :=
          hcomb2.trans h1680
      _ = 1680 * (((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
            ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1)) := by ring
      _ ≤ 2500 * (((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
            ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1)) := by linarith
      _ = _ := by ring
  · have hnull : ∀ u, (∀ k, u k = false) → ∀ ωs k, ac0Eval (stepCore.circ ωs) u k = false := by
      intro u hu ωs k
      have hev : ac0Eval (stepCore.circ ωs) u =
          ac0Eval (hashC.circ ωs.2) (ac0Eval (prC.circ ωs.1) u) :=
        Circuit.eval_comp _ _ _
      rw [hev]
      refine RandAC0.hashGenChildren_allFalse _ _ _ _ _ _ hleaf hmU hr _ (fun j => ?_) ωs.2 k
      dsimp only [prC]
      rw [RandAC0.cast_det_circ, eval_castCircuit]
      exact eval_pruneGenRootCircuit_allFalse w leafBits l bsAfter hleaf _ (fun _ => hu _) _
    let v := A[d]'hd_lt
    have hA_drop : A.drop d = v :: A.drop (d + 1) := drop_eq_cons hd_lt
    have hmap := RandAC0.mapGenAtDepth_validPaired_failProb_le (X := X) (H := H) (H' := H')
      hn d 1 0 B C B C bsB bsC bsB bsC bsCur ((mU * hashBuckets (rLog n)) :: bsAfter)
      A (A.drop d) (by omega) (by simp [bsCur, hbsM_len, hbsUA_len]; omega) stepCore hnull
      (ε := 3 * (mU : ℝ) * (1 / 2 : ℝ) ^ (rLog n)) (by positivity) ht
      (fun ρ' u hsupp hu => by
        classical
        have hv_notin : v ∉ A.take d := by
          intro hmem
          obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
          have hj' : j < d := by have := List.length_take_le d A; omega
          rw [List.getElem_take] at hje
          have hA_nd : A.Nodup := (List.nodup_append.mp hAB.1).1
          have := (List.Nodup.getElem_inj_iff hA_nd).mp hje; omega
        have hnone : ρ' v = none := by
          by_contra hne; have := (hsupp v).mp hne; simp [hv_notin] at this
        have hv_mem : v ∈ (H ⊔ H').verts := Or.inl (hA_mem v (List.getElem_mem hd_lt)).1
        let u' : Fin (genTreeBits w leafBits (l :: bsAfter)) → Bool :=
          fun idx => u (Fin.cast hInEq idx)
        have hu' : ValidPairedTree X H H' w B C bsB bsC ρ' 1 (v :: A.drop (d + 1))
            (l :: bsAfter) u' := by
          have htr : ∀ (r₁ : List V) (s₁ : List ℕ) (hr₁ : r₁ = v :: A.drop (d + 1))
              (hs₁ : s₁ = l :: bsAfter) (z : Fin (genTreeBits w leafBits s₁) → Bool),
              ValidPairedTree X H H' w B C bsB bsC ρ' 1 r₁ s₁ z →
              ValidPairedTree X H H' w B C bsB bsC ρ' 1 (v :: A.drop (d + 1)) (l :: bsAfter)
                (fun idx => z (Fin.cast (by subst hs₁; rfl) idx)) := by
            rintro _ _ rfl rfl z hz; exact hz
          exact htr _ _ hA_drop hCur_drop u hu
        have hpr := eval_pruneGenRootCircuit_valid hv_mem hnone hu'
        have hcard : (Finset.univ.filter fun i : Fin l =>
            genChild (ac0Eval (pruneGenRootCircuit w leafBits l bsAfter hleaf) u') i
              ⟨0, genTreeBits_pos w leafBits hleaf bsAfter⟩ = true).card ≤ mU := by
          have hsuppABC : ∀ z, ρ' z ≠ none ↔ z ∈ (A ++ B ++ C).take d := fun z => by
            rw [List.append_assoc, List.take_append_of_le_length (by omega), hsupp z]; simp
          have hgetABC : (A ++ B ++ C)[d]'(by simp; omega) = v := by
            simp only [List.append_assoc]; exact List.getElem_append_left hd_lt
          have htr_card : ∀ (u₁ u₂ : V) (hu : u₁ = u₂) (c : ℕ),
              (Finset.univ.filter fun x : Fin (partSize Δ n u₁) =>
                ExtendsTo X (H ⊔ H') (Function.update ρ' u₁ (some x))).card ≤ c →
              (Finset.univ.filter fun x : Fin (partSize Δ n u₂) =>
                ExtendsTo X (H ⊔ H') (Function.update ρ' u₂ (some x))).card ≤ c := by
            rintro _ _ rfl _ h; exact h
          refine (validPairedTree_card_children_le_sup hpr.2).trans ?_
          exact htr_card _ v hgetABC _
            (card_extending_le_branchCap hGood hABC (d := d) (by simp; omega) hsuppABC)
        have hhash := RandAC0.hashGenChildren_failProb_le hleaf hmU hr
          (ac0Eval (pruneGenRootCircuit w leafBits l bsAfter hleaf) u') hpr.2.1 hcard
        let Q₂ : (Fin (genTreeBits w leafBits
            ((mU * hashBuckets (rLog n)) :: bsAfter)) → Bool) → Prop := fun out =>
          (out ⟨0, genTreeBits_pos w leafBits hleaf ((mU * hashBuckets (rLog n)) :: bsAfter)⟩ =
            true → pairedRootWord out = pairedRootWord u) ∧
          ValidPairedTree X H H' w B C bsB bsC ρ' 0 (A.drop d)
            ((mU * hashBuckets (rLog n)) :: bsAfter) out
        have hcomp_det : stepCore.failProb u Q₂ ≤
            hashC.failProb (ac0Eval (pruneGenRootCircuit w leafBits l bsAfter hleaf) u') Q₂ := by
          have h0d : prC.failProb u
              (fun z => z = ac0Eval (pruneGenRootCircuit w leafBits l bsAfter hleaf) u') = 0 := by
            have heq : ac0Eval (castCircuit hInEq rfl
                (pruneGenRootCircuit w leafBits l bsAfter hleaf)) u =
                ac0Eval (pruneGenRootCircuit w leafBits l bsAfter hleaf) u' := by
              funext idx; rw [eval_castCircuit]; rfl
            exact RandAC0.cast_det_failProb hInEq rfl _ u _ heq
          have hc := RandAC0.comp_failProb_le hashC prC u
            (fun z => z = ac0Eval (pruneGenRootCircuit w leafBits l bsAfter hleaf) u')
            Q₂ (RandAC0.failProb_nonneg _ _ _) h0d.le (fun z hz => by rw [hz])
          linarith
        refine hcomp_det.trans ((RandAC0.failProb_mono _ _ fun out hout => ?_).trans hhash)
        rcases hout with ⟨hok', hroot, loc, _, hval, hsurj⟩
        have hru_eq : pairedRootWord u' = pairedRootWord u := by
          have htr : ∀ (s₁ : List ℕ) (hs₁ : s₁ = l :: bsAfter)
              (z : Fin (genTreeBits w leafBits s₁) → Bool),
              pairedRootWord (bsTop := l :: bsAfter) (tail₁ := bsB) (tail₂ := bsC)
                (fun idx => z (Fin.cast (by subst hs₁; rfl) idx)) = pairedRootWord z := by
            rintro _ rfl z; rfl
          exact htr _ hCur_drop u
        refine ⟨fun h0 => ?_, ?_⟩
        · have h0' : (ac0Eval (pruneGenRootCircuit w leafBits l bsAfter hleaf) u')
              ⟨0, genTreeBits_pos w leafBits hleaf (l :: bsAfter)⟩ = true := by
            change genRootWord (ac0Eval (pruneGenRootCircuit w leafBits l bsAfter hleaf) u') 0 =
              true
            rw [← hroot]; exact h0
          exact hroot.trans ((hpr.1 h0').trans hru_eq)
        · rw [hA_drop]
          exact validPairedTree_of_hashGenChildren hpr.2 hok' hroot loc hval hsurj)
    have hcast_prob : S.failProb t
        (ValidPairedTree X H H' w B C bsB bsC (fun _ => none) d A bsNext) ≤
        (stepCore.mapGenAtDepth w leafBits leafBits d bsCur
          ((mU * hashBuckets (rLog n)) :: bsAfter)).failProb t
          (fun out => (out ⟨0, genTreeBits_pos w leafBits hleaf
              (bsCur.take d ++ ((mU * hashBuckets (rLog n)) :: bsAfter))⟩ = true →
                pairedRootWord out = pairedRootWord t) ∧
            ValidPairedTree X H H' w B C bsB bsC (fun _ => none) (d + 0)
              (A.take d ++ A.drop d) (bsCur.take d ++ ((mU * hashBuckets (rLog n)) :: bsAfter))
              out) := by
      dsimp only [S]
      rw [RandAC0.cast_failProb, RandAC0.failProb_eq]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h1' h2' h2'
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
      · exfalso; apply h1'
        have htr : ∀ (bsA bsB' : List ℕ) (hb : bsA = bsB')
            (z : Fin (genTreeBits w leafBits bsA) → Bool),
            ValidPairedTree X H H' w B C bsB bsC (fun _ => none) d A bsA z →
            ValidPairedTree X H H' w B C bsB bsC (fun _ => none) d A bsB'
              (fun idx => z (Fin.cast (by rw [hb]) idx)) := by
          rintro _ _ rfl z hz; exact hz
        have hev : ac0Eval (castCircuit rfl (by rw [hNext_eq])
            ((stepCore.mapGenAtDepth w leafBits leafBits d bsCur
              ((mU * hashBuckets (rLog n)) :: bsAfter)).circ ω)) t =
            fun idx => ac0Eval ((stepCore.mapGenAtDepth w leafBits leafBits d bsCur
              ((mU * hashBuckets (rLog n)) :: bsAfter)).circ ω) t
              (Fin.cast (by rw [hNext_eq]) idx) := by
          funext idx; rw [eval_castCircuit]; rfl
        rw [hev]
        have h2'' : ValidPairedTree X H H' w B C bsB bsC (fun _ => none) d A
            (bsCur.take d ++ ((mU * hashBuckets (rLog n)) :: bsAfter))
            (ac0Eval ((stepCore.mapGenAtDepth w leafBits leafBits d bsCur
              ((mU * hashBuckets (rLog n)) :: bsAfter)).circ ω) t) := by
          simpa only [Nat.add_zero, List.take_append_drop] using h2'.2
        exact htr _ _ hNext_eq _ h2''
      · exact le_rfl
    have hprod_le : (((bsCur.take d).prod : ℕ) : ℝ) * (3 * (mU : ℝ)) ≤
        3 * P ^ K * (n : ℝ) ^ M := by
      have hnat : (bsCur.take d).prod * mU ≤ (bs₁.take (d + 1)).prod := by
        rw [hCur_take, prod_take_succ_eq (by simp [bs₁]; omega)]
        refine Nat.mul_le_mul (bsMin_take_prod_le_left Δ n H H' A B C d (by omega)) ?_
        have hle := (branchCap_sup_le_min Δ n hn hAB hAC ⟨d, hd_lt⟩).trans (min_le_left _ _)
        simp only [bs₁, treeShape_getElem, branchWidth_eq]
        exact hle.trans (Nat.le_mul_of_pos_right _ (by rw [hashBuckets_eq]; nlinarith))
      have h1R : (((bsCur.take d).prod : ℕ) : ℝ) * (mU : ℝ) ≤
          (((bs₁.take (d + 1)).prod : ℕ) : ℝ) := by
        simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
      have h2R : (((bs₁.take (d + 1)).prod : ℕ) : ℝ) ≤ P ^ (d + 1) * (n : ℝ) ^ (Δ.delta H) :=
        prod_take_treeShape_le Δ n hn hAB (d + 1) (by simp; omega)
      have h3R : P ^ (d + 1) * (n : ℝ) ^ (Δ.delta H) ≤ P ^ K * (n : ℝ) ^ M := by
        gcongr; simp [K]; omega
      linarith
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (rLog n) := by positivity
    calc S.failProb t _
        ≤ (((bsCur.take d).prod : ℕ) : ℝ) * (3 * (mU : ℝ) * (1 / 2 : ℝ) ^ (rLog n)) :=
          hcast_prob.trans hmap
      _ = ((((bsCur.take d).prod : ℕ) : ℝ) * (3 * (mU : ℝ))) * (1 / 2 : ℝ) ^ (rLog n) := by ring
      _ ≤ (3 * P ^ K * (n : ℝ) ^ M) * (1 / 2 : ℝ) ^ (rLog n) :=
          mul_le_mul_of_nonneg_right hprod_le hpow_nn
      _ = _ := by ring

/-- **Bottom-up pruning + hashing loop**: iterates `exists_bottomUpStepRand` for
`0 ≤ d ≤ A.length`. -/
lemma exists_bottomUpPruneRand {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H H' : G.Subgraph}
    {A B C : List V} (hAB : IsVertOrdering H (A ++ B)) (hAC : IsVertOrdering H' (A ++ C))
    (hABC : IsVertOrdering (H ⊔ H') (A ++ B ++ C))
    (hA_mem : ∀ v ∈ A, v ∈ H.verts ∧ v ∈ H'.verts)
    (d : ℕ) (hd : d ≤ A.length) :
    let w := vertWordBits n
    let bsB := (treeShape Δ n H (A ++ B)).drop A.length
    let bsC := (treeShape Δ n H' (A ++ C)).drop A.length
    let bsM := bsMin Δ n H H' A B C
    let bsUA := (treeShape Δ n (H ⊔ H') (A ++ B ++ C)).take A.length
    let K := (A ++ B ++ C).length
    let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
    let M := max (max (Δ.delta H) (Δ.delta H')) (Δ.delta (H ⊔ H'))
    ∃ R : RandAC0 (genTreeBits w (treeBits w bsB + treeBits w bsC) (bsM.take d ++ bsUA.drop d))
        (genTreeBits w (treeBits w bsB + treeBits w bsC) bsUA),
      (∀ ω, (R.circ ω).depth ≤ 8 * d) ∧
      (∀ ω, (wireCount (R.circ ω) : ℝ) ≤
        (d : ℝ) * (2500 * ((w + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * P ^ (K + 1) *
          ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (M + 1))) ∧
      (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
        ∀ t, ValidPairedTree X H H' w B C bsB bsC (fun _ => none) d A
          (bsM.take d ++ bsUA.drop d) t →
        R.failProb t (ValidPairedTree X H H' w B C bsB bsC (fun _ => none) 0 A bsUA) ≤
          (d : ℝ) * (3 * P ^ K * (n : ℝ) ^ M * (1 / 2 : ℝ) ^ (rLog n))) := by
  intro w bsB bsC bsM bsUA K P M
  let leafBits := treeBits w bsB + treeBits w bsC
  induction d with
  | zero =>
    have h0Eq : genTreeBits w leafBits (bsM.take 0 ++ bsUA.drop 0) =
        genTreeBits w leafBits bsUA := rfl
    let C0 := Circuit.wiring Unbounded.signature (Fin.cast h0Eq.symm)
    let R0 : RandAC0 (genTreeBits w leafBits (bsM.take 0 ++ bsUA.drop 0))
        (genTreeBits w leafBits bsUA) := RandAC0.det C0
    refine ⟨R0, fun _ => by dsimp only [R0]; rw [RandAC0.det_circ]; simp only [C0,
        depth_wiring_eq_zero]; omega,
      fun _ => by dsimp only [R0]; rw [RandAC0.det_circ]; simp only [C0, wireCount_wiring,
        Nat.cast_zero, zero_mul, le_rfl],
      fun X _ t ht => ?_⟩
    have hev : ac0Eval C0 t = fun idx => t (Fin.cast h0Eq.symm idx) := by
      funext idx; change (Circuit.wiring Unbounded.signature (Fin.cast h0Eq.symm)).eval _ t idx = _
      rw [Circuit.eval_wiring]; rfl
    have hvp : ValidPairedTree X H H' w B C bsB bsC (fun _ => none) 0 A bsUA (ac0Eval C0 t) := by
      rw [hev]
      have htr : ∀ (bsA bsB' : List ℕ) (hb : bsA = bsB')
          (z : Fin (genTreeBits w leafBits bsA) → Bool),
          ValidPairedTree X H H' w B C bsB bsC (fun _ => none) 0 A bsA z →
          ValidPairedTree X H H' w B C bsB bsC (fun _ => none) 0 A bsB'
            (fun idx => z (Fin.cast (by rw [hb]) idx)) := by
        rintro _ _ rfl z hz; exact hz
      exact htr _ _ rfl t ht
    have h0 : R0.failProb t (ValidPairedTree X H H' w B C bsB bsC (fun _ => none) 0 A bsUA) = 0 :=
      RandAC0.det_failProb C0 t _ hvp
    simpa using h0.le
  | succ d ih =>
    obtain ⟨Rnext, hDn, hWn, hEn⟩ := ih (by omega)
    obtain ⟨S, hDs, hWs, hEs⟩ := exists_bottomUpStepRand Δ n hn hAB hAC hABC hA_mem d (by omega)
    refine ⟨Rnext.comp S, fun ω => ?_, fun ω => ?_, fun X hGood t ht => ?_⟩
    · have hc := RandAC0.comp_depth_le Rnext S hDs hDn ω; omega
    · have hc := comp_wireCount_real_le Rnext S hWs hWn ω
      dsimp only [w, K, P, M] at hc ⊢
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    · have hP0 : (0 : ℝ) ≤ P := by
        have := goodBound_ge_one G n; positivity
      have hc := RandAC0.comp_failProb_le Rnext S t _ _ (by positivity)
        (hEs X hGood t ht) (hEn X hGood)
      simp only [Nat.cast_add, Nat.cast_one]; linarith

end TopDownBottomUp

end

end Papers.lipics_ipec_2019_24
