module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "A ZPP ${ }^{\text {NP
   }[1]}$ Lifting Theorem", lipics-stacs-2019-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.59. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_59.Models
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exp

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Combinatorics.Lautemann
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplification, sparsification, and shift-covering for `CautiousBPP^{NP[1]}`

This module proves:
* Easy direction: `CautiousBPP^{NP[1]} ≤ ZPP^{NP[1]}` in DT and CC,
* Amplification for `CautiousBPP^{NP[1]}` decision trees and communication protocols (Section 2.2),
* Newman-style randomness sparsification for `CautiousBPP^{NP[1]}` DT and CC (Section 3),
* Abstract Lautemann shift-cover probability bound `shift_cover_prob_ge_three_fourths`.
-/

public section

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Probability Finset

/-! ### Easy direction: `CautiousBPP^{NP[1]} ≤ ZPP^{NP[1]}` (DT and CC) -/

/-- Convert a `ZPP^{NP[1]}` decision-tree leaf `(D, out)` to a `CautiousBPP^{NP[1]}` leaf
(Section 3, lines 129–134). -/
private def zppToCautiousLeafDT {n : ℕ} (lf : ZPPNP1DTLeaf n) : CautiousLeafDT n :=
  match lf.out false, lf.out true with
  | some false, some true => .query lf.dnf false
  | some true, some false => .query lf.dnf true
  | some b, _ => .direct b
  | none, some b => .direct b
  | none, none => .direct false

private theorem zppToCautiousLeafDT_width_le {n : ℕ} (lf : ZPPNP1DTLeaf n) :
    (zppToCautiousLeafDT lf).width ≤ DNF.width lf.dnf := by
  unfold zppToCautiousLeafDT
  cases h0 : lf.out false with
  | none => cases h1 : lf.out true <;> simp [CautiousLeafDT.width_direct]
  | some b0 =>
    cases b0 <;> cases h1 : lf.out true with
    | none => simp [CautiousLeafDT.width_direct]
    | some b1 => cases b1 <;> simp [CautiousLeafDT.width_direct, CautiousLeafDT.width_query]

/-- `CautiousBPP^{NP[1]dt}(f) ≤ ZPP^{NP[1]dt}(f)` (Section 3, Theorem 1(ii), easy direction). -/
theorem cautiousBPPNP1DT_le_zppNP1DT {n : ℕ} (f : PartialBoolFun (Fin n → Bool)) :
    cautiousBPPNP1DT f ≤ zppNP1DT f := by
  refine le_iInf fun ⟨T, hT⟩ => ?_
  let T' : CautiousBPPNP1DT n :=
    ⟨T.r, fun s => (T.trees s).map zppToCautiousLeafDT⟩
  have hsol : T'.Solves (3 / 4) f := by
    intro z b hfz
    obtain ⟨hzero, hprob⟩ := hT z b hfz
    have hmap_eval : ∀ s, (T'.trees s).eval z = zppToCautiousLeafDT ((T.trees s).eval z) :=
      fun s => DecisionTree.eval_map zppToCautiousLeafDT (T.trees s) z
    refine ⟨fun s hq => ?_, ?_⟩
    · have hzs := hzero s
      simp only [CautiousBPPNP1DT.evalBranch_eq, hmap_eval] at hq ⊢
      simp only [ZPPNP1DT.evalBranch_eq] at hzs
      set lf := (T.trees s).eval z
      unfold zppToCautiousLeafDT at hq ⊢
      cases h0 : lf.out false with
      | none => cases h1 : lf.out true <;> simp [h0, h1, CautiousLeafDT.isQuery_direct] at hq
      | some b0 =>
        cases b0 <;> cases h1 : lf.out true with
        | none => simp [h0, h1, CautiousLeafDT.isQuery_direct] at hq
        | some b1 =>
          cases b1 <;> simp [h0, h1, CautiousLeafDT.isQuery_direct,
            CautiousLeafDT.isQuery_query] at hq
          cases hd : DNF.eval lf.dnf z <;> simp_all [CautiousLeafDT.eval_query]
    · refine hprob.trans ?_
      exact_mod_cast card_le_card fun s hs => by
        have hok : T.evalBranch s z = some b := (mem_filter.mp hs).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [CautiousBPPNP1DT.evalBranch_eq, hmap_eval]
        simp only [ZPPNP1DT.evalBranch_eq] at hok
        set lf := (T.trees s).eval z
        unfold zppToCautiousLeafDT
        cases hd : DNF.eval lf.dnf z <;> rw [hd] at hok
        · cases h0 : lf.out false with
          | none => simp [h0] at hok
          | some b0 =>
            rw [h0] at hok; injection hok with hb; subst hb
            cases b0 <;> cases h1 : lf.out true with
            | none => simp [CautiousLeafDT.eval_direct]
            | some b1 => cases b1 <;> simp [CautiousLeafDT.eval_direct, CautiousLeafDT.eval_query,
              hd]
        · cases h1 : lf.out true with
          | none => simp [h1] at hok
          | some b1 =>
            rw [h1] at hok; injection hok with hb; subst hb
            cases h0 : lf.out false with
            | none => simp [CautiousLeafDT.eval_direct]
            | some b0 => cases b0 <;> cases b1 <;> simp [CautiousLeafDT.eval_direct,
              CautiousLeafDT.eval_query, hd]
  refine (cautiousBPPNP1DT_le_cost hsol).trans ?_
  have hdepth : T'.maxDepth ≤ T.maxDepth := by
    refine Finset.sup_le fun s _ => ?_
    simpa [T', ZPPNP1DT.maxDepth_eq] using le_sup (f := fun s => (T.trees s).depth) (mem_univ s)
  have hwidth : T'.maxWidth ≤ T.maxWidth := by
    refine Finset.sup_le fun s _ => ?_
    have htree : ∀ t : DecisionTree (Fin n) (ZPPNP1DTLeaf n),
        treeLeafMax CautiousLeafDT.width (t.map zppToCautiousLeafDT) ≤
          treeLeafMax (fun lf => DNF.width lf.dnf) t := by
      intro t
      induction t with
      | leaf lf => exact zppToCautiousLeafDT_width_le lf
      | node _ _ _ ih0 ih1 => exact max_le_max ih0 ih1
    exact (htree (T.trees s)).trans
      (le_sup (f := fun s => treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s)) (mem_univ s))
  exact_mod_cast Nat.add_le_add hdepth hwidth

/-- Convert a `ZPP^{NP[1]}` communication leaf `(U, out)` to a `CautiousBPP^{NP[1]}` leaf. -/
private def zppToCautiousLeafCC {X Y : Type*} (lf : ZPPNP1CCLeaf X Y) : CautiousLeafCC X Y :=
  match lf.out false, lf.out true with
  | some false, some true => .query lf.union false
  | some true, some false => .query lf.union true
  | some b, _ => .direct b
  | none, some b => .direct b
  | none, none => .direct false

private theorem zppToCautiousLeafCC_k_le {X Y : Type*} (lf : ZPPNP1CCLeaf X Y) :
    (zppToCautiousLeafCC lf).paramK ≤ lf.union.k := by
  unfold zppToCautiousLeafCC
  cases h0 : lf.out false with
  | none => cases h1 : lf.out true <;> simp [CautiousLeafCC.paramK_direct]
  | some b0 =>
    cases b0 <;> cases h1 : lf.out true with
    | none => simp [CautiousLeafCC.paramK_direct]
    | some b1 => cases b1 <;> simp [CautiousLeafCC.paramK_direct, CautiousLeafCC.paramK_query]

/-- `CautiousBPP^{NP[1]cc}(F) ≤ ZPP^{NP[1]cc}(F)` (Section 3, Theorem 1(iii), easy direction). -/
theorem cautiousBPPNP1CC_le_zppNP1CC {X Y : Type*} (F : PartialTwoPartyFun X Y) :
    cautiousBPPNP1CC F ≤ zppNP1CC F := by
  refine le_iInf fun ⟨P, hP⟩ => ?_
  let P' : CautiousBPPNP1CC X Y :=
    ⟨P.r, fun s => (P.protos s).map zppToCautiousLeafCC⟩
  have hsol : P'.Solves (3 / 4) F := by
    intro x y b hF
    obtain ⟨hzero, hprob⟩ := hP x y b hF
    have hmap_run : ∀ s, (P'.protos s).run x y = zppToCautiousLeafCC ((P.protos s).run x y) :=
      fun s => Protocol.run_map zppToCautiousLeafCC (P.protos s) x y
    refine ⟨fun s hq => ?_, ?_⟩
    · have hzs := hzero s
      simp only [CautiousBPPNP1CC.evalBranch_eq, hmap_run] at hq ⊢
      simp only [ZPPNP1CC.evalBranch_eq] at hzs
      set lf := (P.protos s).run x y
      unfold zppToCautiousLeafCC at hq ⊢
      cases h0 : lf.out false with
      | none => cases h1 : lf.out true <;> simp [h0, h1, CautiousLeafCC.isQuery_direct] at hq
      | some b0 =>
        cases b0 <;> cases h1 : lf.out true with
        | none => simp [h0, h1, CautiousLeafCC.isQuery_direct] at hq
        | some b1 =>
          cases b1 <;> simp [h0, h1, CautiousLeafCC.isQuery_direct,
            CautiousLeafCC.isQuery_query] at hq
          cases hu : lf.union.eval x y <;> simp_all [CautiousLeafCC.eval_query]
    · refine hprob.trans ?_
      exact_mod_cast card_le_card fun s hs => by
        have hok : P.evalBranch s x y = some b := (mem_filter.mp hs).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [CautiousBPPNP1CC.evalBranch_eq, hmap_run]
        simp only [ZPPNP1CC.evalBranch_eq] at hok
        set lf := (P.protos s).run x y
        unfold zppToCautiousLeafCC
        cases hu : lf.union.eval x y <;> rw [hu] at hok
        · cases h0 : lf.out false with
          | none => simp [h0] at hok
          | some b0 =>
            rw [h0] at hok; injection hok with hb; subst hb
            cases b0 <;> cases h1 : lf.out true with
            | none => simp [CautiousLeafCC.eval_direct]
            | some b1 => cases b1 <;> simp [CautiousLeafCC.eval_direct, CautiousLeafCC.eval_query,
              hu]
        · cases h1 : lf.out true with
          | none => simp [h1] at hok
          | some b1 =>
            rw [h1] at hok; injection hok with hb; subst hb
            cases h0 : lf.out false with
            | none => simp [CautiousLeafCC.eval_direct]
            | some b0 => cases b0 <;> cases b1 <;> simp [CautiousLeafCC.eval_direct,
              CautiousLeafCC.eval_query, hu]
  refine (cautiousBPPNP1CC_le_cost hsol).trans ?_
  have hdepth : P'.maxDepth ≤ P.maxDepth := by
    refine Finset.sup_le fun s _ => ?_
    simpa [P', Protocol.depth_map, ZPPNP1CC.maxDepth_eq] using
      le_sup (f := fun s => (P.protos s).depth) (mem_univ s)
  have hk : P'.maxK ≤ P.maxK := by
    refine Finset.sup_le fun s _ => ?_
    have hproto : ∀ p : Protocol X Y (ZPPNP1CCLeaf X Y),
        protoLeafMax CautiousLeafCC.paramK (p.map zppToCautiousLeafCC) ≤
          protoLeafMax (fun lf => lf.union.k) p := by
      intro p
      induction p with
      | output lf => exact zppToCautiousLeafCC_k_le lf
      | alice _ _ _ ih0 ih1 | bob _ _ _ ih0 ih1 => exact max_le_max ih0 ih1
    exact (hproto (P.protos s)).trans
      (le_sup (f := fun s => protoLeafMax (fun lf => lf.union.k) (P.protos s)) (mem_univ s))
  exact_mod_cast Nat.add_le_add hdepth hk

/-! ### Amplification for `CautiousBPP^{NP[1]}` (Section 2.2) -/

/-- Bind a decision tree to a continuation at its leaves. -/
private def dtBind {ι β γ : Type*} :
    DecisionTree ι β → (β → DecisionTree ι γ) → DecisionTree ι γ
  | .leaf b, k => k b
  | .node i t₀ t₁, k => .node i (dtBind t₀ k) (dtBind t₁ k)

private theorem dtBind_eval {ι β γ : Type*} (t : DecisionTree ι β) (k : β → DecisionTree ι γ)
    (z : ι → Bool) : (dtBind t k).eval z = (k (t.eval z)).eval z := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, DecisionTree.eval_node]
    cases z i <;> simp [ih₀, ih₁]

private theorem dtBind_depth_le {ι β γ : Type*} (t : DecisionTree ι β) (k : β → DecisionTree ι γ)
    {d : ℕ} (hk : ∀ b, (k b).depth ≤ d) : (dtBind t k).depth ≤ t.depth + d := by
  induction t with
  | leaf b => simpa [dtBind] using hk b
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, DecisionTree.depth_node]
    omega

private theorem dtBind_leafMax_le {ι β γ : Type*} (g : γ → ℕ) (t : DecisionTree ι β)
    (k : β → DecisionTree ι γ) {w : ℕ} (hk : ∀ b, treeLeafMax g (k b) ≤ w) :
    treeLeafMax g (dtBind t k) ≤ w := by
  induction t with
  | leaf b => exact hk b
  | node _ _ _ ih₀ ih₁ => exact max_le ih₀ ih₁

/-- Majority vote on a list of booleans (strict majority of `true`s). -/
private def listMajority (bs : List Bool) : Bool :=
  decide (bs.length < 2 * bs.countP (· == true))

/-- Sequentially compose a list of `CautiousBPP^{NP[1]}` decision trees: stop at the first DNF
query leaf, otherwise output the majority vote of all direct output bits. -/
private def seqCautiousDT {n : ℕ} :
    List (DecisionTree (Fin n) (CautiousLeafDT n)) → List Bool →
      DecisionTree (Fin n) (CautiousLeafDT n)
  | [], acc => .leaf (.direct (listMajority acc))
  | t :: rest, acc => dtBind t fun
      | .query D flip => .leaf (.query D flip)
      | .direct b => seqCautiousDT rest (b :: acc)

private theorem seqCautiousDT_depth_le {n : ℕ} (ts : List (DecisionTree (Fin n) (CautiousLeafDT n)))
    (acc : List Bool) {d : ℕ} (hts : ∀ t ∈ ts, t.depth ≤ d) :
    (seqCautiousDT ts acc).depth ≤ ts.length * d := by
  induction ts generalizing acc with
  | nil => simp [seqCautiousDT]
  | cons t rest ih =>
    simp only [seqCautiousDT, List.length_cons]
    have ht : t.depth ≤ d := hts t List.mem_cons_self
    have hrest : ∀ t' ∈ rest, t'.depth ≤ d := fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
    refine (dtBind_depth_le t _ (d := rest.length * d) fun lf => ?_).trans ?_
    · cases lf with
      | query _ _ => simp
      | direct b => exact ih (b :: acc) hrest
    · rw [Nat.succ_mul]; omega

private theorem seqCautiousDT_width_le {n : ℕ} (ts : List (DecisionTree (Fin n) (CautiousLeafDT n)))
    (acc : List Bool) {w : ℕ}
    (hts : ∀ t ∈ ts, treeLeafMax CautiousLeafDT.width t ≤ w) :
    treeLeafMax CautiousLeafDT.width (seqCautiousDT ts acc) ≤ w := by
  induction ts generalizing acc with
  | nil => simp [seqCautiousDT, treeLeafMax_leaf, CautiousLeafDT.width_direct]
  | cons t rest ih =>
    simp only [seqCautiousDT]
    have ht := hts t List.mem_cons_self
    have hrest : ∀ t' ∈ rest, treeLeafMax CautiousLeafDT.width t' ≤ w :=
      fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
    have hbind : ∀ (t0 : DecisionTree (Fin n) (CautiousLeafDT n)),
        treeLeafMax CautiousLeafDT.width t0 ≤ w →
        treeLeafMax CautiousLeafDT.width (dtBind t0 fun
          | .query D flip => .leaf (.query D flip)
          | .direct b => seqCautiousDT rest (b :: acc)) ≤ w := by
      intro t0 ht0
      induction t0 with
      | leaf lf =>
        cases lf with
        | query D flip => simpa [dtBind, treeLeafMax_leaf, treeLeafMax_node] using ht0
        | direct b => exact ih (b :: acc) hrest
      | node _ _ _ ih0 ih1 =>
        simp only [treeLeafMax_node, max_le_iff] at ht0
        exact max_le (ih0 ht0.1) (ih1 ht0.2)
    exact hbind t ht

/-- Characterization of `(seqCautiousDT ts acc).eval z`: either it returns some query leaf
from `ts`, or all trees in `ts` output direct bits and it returns the majority vote. -/
private theorem seqCautiousDT_eval {n : ℕ} (ts : List (DecisionTree (Fin n) (CautiousLeafDT n)))
    (acc : List Bool) (z : Fin n → Bool) :
    (∃ t ∈ ts, (seqCautiousDT ts acc).eval z = t.eval z ∧ (t.eval z).isQuery = true) ∨
    ((∀ t ∈ ts, (t.eval z).isQuery = false) ∧
      (seqCautiousDT ts acc).eval z =
        .direct (listMajority ((ts.map fun t => (t.eval z).eval z).reverse ++ acc))) := by
  induction ts generalizing acc with
  | nil =>
    right; exact ⟨by simp, by simp [seqCautiousDT]⟩
  | cons t rest ih =>
    simp only [seqCautiousDT, dtBind_eval]
    cases hte : t.eval z with
    | query D flip =>
      left; exact ⟨t, List.mem_cons_self, by simp [hte], by simp [hte,
        CautiousLeafDT.isQuery_query]⟩
    | direct b =>
      rcases ih (b :: acc) with ⟨t', ht', heq, hq⟩ | ⟨hnoq, heq⟩
      · left; exact ⟨t', List.mem_cons_of_mem _ ht', heq, hq⟩
      · right
        refine ⟨fun t' ht' => ?_, ?_⟩
        · rcases List.mem_cons.mp ht' with rfl | ht'
          · simp [hte, CautiousLeafDT.isQuery_direct]
          · exact hnoq t' ht'
        · simp [heq, hte, CautiousLeafDT.eval_direct, List.append_assoc]

/-- Helper: majority vote bound from `Cslib.card_filter_card_filter_le_le_pow` for arbitrary
advantage `1/2 + ε`. -/
private theorem majority_bad_card_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Finset Ω} {ε : ℝ} (hε : 0 ≤ ε) (_hε1 : ε ≤ 1 / 2)
    (hG : (1 / 2 + ε) * (Fintype.card Ω : ℝ) ≤ (G.card : ℝ)) (t : ℕ) :
    ((univ.filter fun ω : Fin (2 * t) → Ω =>
      (univ.filter fun i => ω i ∈ G).card ≤ t).card : ℝ) ≤
      (1 - 4 * ε ^ 2) ^ t * ((Fintype.card Ω : ℝ) ^ (2 * t)) := by
  have hG2 : Fintype.card Ω ≤ 2 * G.card := by
    have : (Fintype.card Ω : ℝ) ≤ 2 * (G.card : ℝ) := by nlinarith
    exact_mod_cast this
  have hpow := Cslib.card_filter_card_filter_le_le_pow G hG2 t
  have hcast : ((univ.filter fun ω : Fin (2 * t) → Ω =>
      (univ.filter fun i => ω i ∈ G).card ≤ t).card : ℝ) ≤
      ((4 * G.card * (Fintype.card Ω - G.card) : ℕ) : ℝ) ^ t := by
    exact_mod_cast hpow
  refine hcast.trans ?_
  have hcard_le : G.card ≤ Fintype.card Ω := card_le_univ G
  have hquad : 4 * (G.card : ℝ) * ((Fintype.card Ω : ℝ) - G.card) ≤
      (1 - 4 * ε ^ 2) * (Fintype.card Ω : ℝ) ^ 2 := by
    have hdiff : ε * (Fintype.card Ω : ℝ) ≤ (G.card : ℝ) - (Fintype.card Ω : ℝ) / 2 := by linarith
    have hsq : (ε * (Fintype.card Ω : ℝ)) ^ 2 ≤ ((G.card : ℝ) - (Fintype.card Ω : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    nlinarith
  have hnat_sub : ((Fintype.card Ω - G.card : ℕ) : ℝ) = (Fintype.card Ω : ℝ) - G.card :=
    Nat.cast_sub hcard_le
  calc ((4 * G.card * (Fintype.card Ω - G.card) : ℕ) : ℝ) ^ t
      = (4 * (G.card : ℝ) * ((Fintype.card Ω : ℝ) - G.card)) ^ t := by
        push_cast; rw [hnat_sub]
    _ ≤ ((1 - 4 * ε ^ 2) * (Fintype.card Ω : ℝ) ^ 2) ^ t :=
        pow_le_pow_left₀ (by have : (G.card : ℝ) ≤ Fintype.card Ω := by exact_mod_cast hcard_le
                             nlinarith) hquad t
    _ = (1 - 4 * ε ^ 2) ^ t * ((Fintype.card Ω : ℝ) ^ (2 * t)) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 t]

/-- Equivalence between `Fin (a * b) → Bool` and `Fin a → Fin b → Bool`. -/
def bitBlocksEquiv (a b : ℕ) : (Fin (a * b) → Bool) ≃ (Fin a → Fin b → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry (Fin a) (Fin b) Bool)

/-- **Amplification for `CautiousBPP^{NP[1]}` decision trees** (Section 2.2): repeating `2 t`
times boosts success probability `1/2 + ε` to `1 - (1 - 4 ε²)^t`, multiplying depth by `2 t`
while keeping DNF width unchanged. -/
theorem cautiousBPPNP1DT_amplify {n : ℕ} {f : PartialBoolFun (Fin n → Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (T : CautiousBPPNP1DT n) (hT : T.Solves (1 / 2 + ε) f) (t : ℕ) (_ht : 1 ≤ t) :
    ∃ T' : CautiousBPPNP1DT n,
      T'.r = 2 * t * T.r ∧
      T'.maxDepth ≤ 2 * t * T.maxDepth ∧
      T'.maxWidth ≤ T.maxWidth ∧
      T'.Solves (1 - (1 - 4 * ε ^ 2) ^ t) f := by
  classical
  let e := bitBlocksEquiv (2 * t) T.r
  let T' : CautiousBPPNP1DT n :=
    ⟨2 * t * T.r, fun s =>
      seqCautiousDT ((List.finRange (2 * t)).map fun i => T.trees (e s i)) []⟩
  refine ⟨T', rfl, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun s _ => ?_
    have h := seqCautiousDT_depth_le
      ((List.finRange (2 * t)).map fun i => T.trees (e s i)) [] (d := T.maxDepth) fun tr htr => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp htr
        exact le_sup (f := fun s0 => (T.trees s0).depth) (mem_univ (e s i))
    simpa [T'] using h
  · refine Finset.sup_le fun s _ => ?_
    exact seqCautiousDT_width_le _ [] (w := T.maxWidth) fun tr htr => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp htr
      exact le_sup (f := fun s0 => treeLeafMax CautiousLeafDT.width (T.trees s0)) (mem_univ (e s i))
  · intro z b hfz
    obtain ⟨hcaut, hprob⟩ := hT z b hfz
    refine ⟨fun s hq => ?_, ?_⟩
    · rcases seqCautiousDT_eval ((List.finRange (2 * t)).map fun i => T.trees (e s i)) [] z with
        ⟨tr, htr, heq, htrq⟩ | ⟨_, heq⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htr
        simp only [CautiousBPPNP1DT.evalBranch_eq, T', heq]
        exact hcaut (e s i) htrq
      · simp [T', heq, CautiousLeafDT.isQuery_direct] at hq
    · -- Any `s` where `T'.evalBranch s z ≠ b` must have at most `t` trials agreeing with `b`.
      let G : Finset (Fin T.r → Bool) := univ.filter fun s0 => T.evalBranch s0 z = b
      have hG : (1 / 2 + ε) * (Fintype.card (Fin T.r → Bool) : ℝ) ≤ (G.card : ℝ) := by
        simpa [G] using hprob
      have hbad_sub :
          (univ.filter fun s : Fin (2 * t * T.r) → Bool => T'.evalBranch s z ≠ b) ⊆
            (univ.filter fun ω : Fin (2 * t) → (Fin T.r → Bool) =>
              (univ.filter fun i => ω i ∈ G).card ≤ t).map e.symm.toEmbedding := by
        intro s hs
        have hne : T'.evalBranch s z ≠ b := (mem_filter.mp hs).2
        refine mem_map.mpr ⟨e s, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.symm_apply_apply s⟩
        rcases seqCautiousDT_eval ((List.finRange (2 * t)).map fun i => T.trees (e s i)) [] z with
          ⟨tr, htr, heq, htrq⟩ | ⟨hnoq, heq⟩
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htr
          have hok : T'.evalBranch s z = b := by
            simp only [CautiousBPPNP1DT.evalBranch_eq, T', heq]
            exact hcaut (e s i) htrq
          exact absurd hok hne
        · -- All trials were direct; majority vote differed from `b`.
          let vals : List Bool := (List.finRange (2 * t)).map fun i => T.evalBranch (e s i) z
          have hmaj : listMajority vals.reverse ≠ b := by
            have h1 : (T'.trees s).eval z = .direct (listMajority vals.reverse) := by
              simpa [T', vals, List.map_map, Function.comp_def,
                CautiousBPPNP1DT.evalBranch_eq] using heq
            simpa [CautiousBPPNP1DT.evalBranch_eq, h1, CautiousLeafDT.eval_direct,
              CautiousLeafDT.eval_query] using hne
          have hlen : vals.reverse.length = 2 * t := by simp [vals]
          have hcnt_true : vals.reverse.countP (· == true) =
              (univ.filter fun i : Fin (2 * t) => T.evalBranch (e s i) z = true).card := by
            rw [List.countP_reverse]
            simp only [vals, List.countP_map, Function.comp_def]
            have hnodup : (List.finRange (2 * t)).Nodup := List.nodup_finRange _
            rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
            congr 1; ext i; simp
          have hsum_card :
              (univ.filter fun i : Fin (2 * t) => T.evalBranch (e s i) z = true).card +
              (univ.filter fun i : Fin (2 * t) => T.evalBranch (e s i) z = false).card = 2 * t := by
            have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * t))))
              (fun i => T.evalBranch (e s i) z = true)
            have hnot : (univ.filter fun i : Fin (2 * t) => ¬ T.evalBranch (e s i) z = true) =
                univ.filter fun i : Fin (2 * t) => T.evalBranch (e s i) z = false := by
              ext i; simp only [mem_filter, mem_univ, true_and]
              cases T.evalBranch (e s i) z <;> simp
            rw [hnot] at h; simpa using h
          cases b
          · -- `b = false`, so majority is `true` (`> t` trues, `< t` falses).
            have hmtrue : listMajority vals.reverse = true := by
              cases h : listMajority vals.reverse <;> simp_all
            simp only [listMajority, decide_eq_true_eq, hlen, hcnt_true] at hmtrue
            have hGeq : (univ.filter fun i : Fin (2 * t) => e s i ∈ G) =
                univ.filter fun i : Fin (2 * t) => T.evalBranch (e s i) z = false := by
              ext i; simp [G]
            rw [hGeq]; omega
          · -- `b = true`, so `listMajority vals.reverse = false`, meaning `2 * cntTrue ≤ 2 * t`.
            have hmfalse : listMajority vals.reverse = false := by
              cases h : listMajority vals.reverse <;> simp_all
            simp only [listMajority, decide_eq_false_iff_not, not_lt, hlen, hcnt_true] at hmfalse
            have hGeq : (univ.filter fun i : Fin (2 * t) => e s i ∈ G) =
                univ.filter fun i : Fin (2 * t) => T.evalBranch (e s i) z = true := by
              ext i; simp [G]
            rw [hGeq]; omega
      have hbad_le :
          ((univ.filter fun s : Fin (2 * t * T.r) → Bool => T'.evalBranch s z ≠ b).card : ℝ) ≤
            (1 - 4 * ε ^ 2) ^ t * (2 : ℝ) ^ (2 * t * T.r) := by
        have h1 : (univ.filter fun s : Fin (2 * t * T.r) → Bool => T'.evalBranch s z ≠ b).card ≤
            (univ.filter fun ω : Fin (2 * t) → (Fin T.r → Bool) =>
              (univ.filter fun i => ω i ∈ G).card ≤ t).card := by
          simpa using card_le_card hbad_sub
        have h2 := majority_bad_card_le hε hε1 hG t
        have hcard : (Fintype.card (Fin T.r → Bool) : ℝ) ^ (2 * t) = (2 : ℝ) ^ (2 * t * T.r) := by
          simp [pow_mul, mul_comm (2 * t) T.r]
        rw [hcard] at h2
        exact (Nat.cast_le.mpr h1).trans h2
      have htot :
          ((univ.filter fun s : Fin (2 * t * T.r) → Bool => T'.evalBranch s z = b).card : ℝ) +
          ((univ.filter fun s : Fin (2 * t * T.r) → Bool => T'.evalBranch s z ≠ b).card : ℝ) =
            (2 : ℝ) ^ (2 * t * T.r) := by
        exact_mod_cast (card_filter_add_card_filter_not (s := univ)
          (fun s : Fin (2 * t * T.r) → Bool => T'.evalBranch s z = b)).trans (by simp)
      change (1 - (1 - 4 * ε ^ 2) ^ t) * (2 : ℝ) ^ (2 * t * T.r) ≤ _
      linarith

/-- Sequentially compose a list of `CautiousBPP^{NP[1]}` communication protocols. -/
private def seqCautiousCC {X Y : Type*} :
    List (Protocol X Y (CautiousLeafCC X Y)) → List Bool → Protocol X Y (CautiousLeafCC X Y)
  | [], acc => .output (.direct (listMajority acc))
  | p :: rest, acc => p.bind fun
      | .query U flip => .output (.query U flip)
      | .direct b => seqCautiousCC rest (b :: acc)

private theorem seqCautiousCC_depth_le {X Y : Type*}
    (ps : List (Protocol X Y (CautiousLeafCC X Y))) (acc : List Bool) {d : ℕ}
    (hps : ∀ p ∈ ps, p.depth ≤ d) :
    (seqCautiousCC ps acc).depth ≤ ps.length * d := by
  induction ps generalizing acc with
  | nil => simp [seqCautiousCC]
  | cons p rest ih =>
    simp only [seqCautiousCC, List.length_cons]
    have hp := hps p List.mem_cons_self
    have hrest : ∀ p' ∈ rest, p'.depth ≤ d := fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')
    refine (Protocol.depth_bind_le (p := p) (d := rest.length * d) fun lf => ?_).trans ?_
    · cases lf with
      | query _ _ => simp
      | direct b => exact ih (b :: acc) hrest
    · rw [Nat.succ_mul]; omega

private theorem seqCautiousCC_k_le {X Y : Type*}
    (ps : List (Protocol X Y (CautiousLeafCC X Y))) (acc : List Bool) {k : ℕ}
    (hps : ∀ p ∈ ps, protoLeafMax CautiousLeafCC.paramK p ≤ k) :
    protoLeafMax CautiousLeafCC.paramK (seqCautiousCC ps acc) ≤ k := by
  induction ps generalizing acc with
  | nil => simp [seqCautiousCC, protoLeafMax_output, CautiousLeafCC.paramK_direct]
  | cons p rest ih =>
    simp only [seqCautiousCC]
    have hp := hps p List.mem_cons_self
    have hrest : ∀ p' ∈ rest, protoLeafMax CautiousLeafCC.paramK p' ≤ k :=
      fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')
    have hbind : ∀ p0 : Protocol X Y (CautiousLeafCC X Y),
        protoLeafMax CautiousLeafCC.paramK p0 ≤ k →
        protoLeafMax CautiousLeafCC.paramK (p0.bind fun
          | .query U flip => .output (.query U flip)
          | .direct b => seqCautiousCC rest (b :: acc)) ≤ k := by
      intro p0 hp0
      induction p0 with
      | output lf =>
        cases lf with
        | query U flip => simpa [Protocol.bind, protoLeafMax_output, protoLeafMax_alice,
          protoLeafMax_bob] using hp0
        | direct b => exact ih (b :: acc) hrest
      | alice _ _ _ ih0 ih1 | bob _ _ _ ih0 ih1 =>
        simp only [protoLeafMax_alice, protoLeafMax_bob, max_le_iff] at hp0
        exact max_le (ih0 hp0.1) (ih1 hp0.2)
    exact hbind p hp

private theorem seqCautiousCC_run {X Y : Type*}
    (ps : List (Protocol X Y (CautiousLeafCC X Y))) (acc : List Bool) (x : X) (y : Y) :
    (∃ p ∈ ps, (seqCautiousCC ps acc).run x y = p.run x y ∧ (p.run x y).isQuery = true) ∨
    ((∀ p ∈ ps, (p.run x y).isQuery = false) ∧
      (seqCautiousCC ps acc).run x y =
        .direct (listMajority ((ps.map fun p => (p.run x y).eval x y).reverse ++ acc))) := by
  induction ps generalizing acc with
  | nil => right; exact ⟨by simp, by simp [seqCautiousCC]⟩
  | cons p rest ih =>
    simp only [seqCautiousCC, Protocol.run_bind]
    cases hpe : p.run x y with
    | query U flip =>
      left; exact ⟨p, List.mem_cons_self, by simp [hpe], by simp [hpe,
        CautiousLeafCC.isQuery_query]⟩
    | direct b =>
      rcases ih (b :: acc) with ⟨p', hp', heq, hq⟩ | ⟨hnoq, heq⟩
      · left; exact ⟨p', List.mem_cons_of_mem _ hp', heq, hq⟩
      · right
        refine ⟨fun p' hp' => ?_, ?_⟩
        · rcases List.mem_cons.mp hp' with rfl | hp'
          · simp [hpe, CautiousLeafCC.isQuery_direct]
          · exact hnoq p' hp'
        · simp [heq, hpe, CautiousLeafCC.eval_direct, List.append_assoc]

/-- **Amplification for `CautiousBPP^{NP[1]}` communication protocols** (Section 2.2). -/
theorem cautiousBPPNP1CC_amplify {X Y : Type*} {F : PartialTwoPartyFun X Y}
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (P : CautiousBPPNP1CC X Y) (hP : P.Solves (1 / 2 + ε) F) (t : ℕ) (_ht : 1 ≤ t) :
    ∃ P' : CautiousBPPNP1CC X Y,
      P'.r = 2 * t * P.r ∧
      P'.maxDepth ≤ 2 * t * P.maxDepth ∧
      P'.maxK ≤ P.maxK ∧
      P'.Solves (1 - (1 - 4 * ε ^ 2) ^ t) F := by
  classical
  let e := bitBlocksEquiv (2 * t) P.r
  let P' : CautiousBPPNP1CC X Y :=
    ⟨2 * t * P.r, fun s =>
      seqCautiousCC ((List.finRange (2 * t)).map fun i => P.protos (e s i)) []⟩
  refine ⟨P', rfl, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun s _ => ?_
    have h := seqCautiousCC_depth_le
      ((List.finRange (2 * t)).map fun i => P.protos (e s i)) [] (d := P.maxDepth) fun pr hpr => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpr
        exact le_sup (f := fun s0 => (P.protos s0).depth) (mem_univ (e s i))
    simpa [P'] using h
  · refine Finset.sup_le fun s _ => ?_
    exact seqCautiousCC_k_le _ [] (k := P.maxK) fun pr hpr => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpr
      exact le_sup (f := fun s0 => protoLeafMax CautiousLeafCC.paramK (P.protos s0))
        (mem_univ (e s i))
  · intro x y b hF
    obtain ⟨hcaut, hprob⟩ := hP x y b hF
    refine ⟨fun s hq => ?_, ?_⟩
    · rcases seqCautiousCC_run ((List.finRange (2 * t)).map fun i => P.protos (e s i)) [] x y with
        ⟨pr, hpr, heq, hprq⟩ | ⟨_, heq⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpr
        simp only [CautiousBPPNP1CC.evalBranch_eq, P', heq]
        exact hcaut (e s i) hprq
      · simp [P', heq, CautiousLeafCC.isQuery_direct] at hq
    · let G : Finset (Fin P.r → Bool) := univ.filter fun s0 => P.evalBranch s0 x y = b
      have hG : (1 / 2 + ε) * (Fintype.card (Fin P.r → Bool) : ℝ) ≤ (G.card : ℝ) := by
        simpa [G] using hprob
      have hbad_sub :
          (univ.filter fun s : Fin (2 * t * P.r) → Bool => P'.evalBranch s x y ≠ b) ⊆
            (univ.filter fun ω : Fin (2 * t) → (Fin P.r → Bool) =>
              (univ.filter fun i => ω i ∈ G).card ≤ t).map e.symm.toEmbedding := by
        intro s hs
        have hne : P'.evalBranch s x y ≠ b := (mem_filter.mp hs).2
        refine mem_map.mpr ⟨e s, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.symm_apply_apply s⟩
        rcases seqCautiousCC_run ((List.finRange (2 * t)).map fun i => P.protos (e s i)) [] x y with
          ⟨pr, hpr, heq, hprq⟩ | ⟨_, heq⟩
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hpr
          have hok : P'.evalBranch s x y = b := by
            simp only [CautiousBPPNP1CC.evalBranch_eq, P', heq]
            exact hcaut (e s i) hprq
          exact absurd hok hne
        · let vals : List Bool := (List.finRange (2 * t)).map fun i => P.evalBranch (e s i) x y
          have hmaj : listMajority vals.reverse ≠ b := by
            have h1 : (P'.protos s).run x y = .direct (listMajority vals.reverse) := by
              simpa [P', vals, List.map_map, Function.comp_def,
                CautiousBPPNP1CC.evalBranch_eq] using heq
            simpa [CautiousBPPNP1CC.evalBranch_eq, h1, CautiousLeafCC.eval_direct,
              CautiousLeafCC.eval_query] using hne
          have hlen : vals.reverse.length = 2 * t := by simp [vals]
          have hcnt_true : vals.reverse.countP (· == true) =
              (univ.filter fun i : Fin (2 * t) => P.evalBranch (e s i) x y = true).card := by
            rw [List.countP_reverse]
            simp only [vals, List.countP_map, Function.comp_def]
            have hnodup : (List.finRange (2 * t)).Nodup := List.nodup_finRange _
            rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
            congr 1; ext i; simp
          have hsum_card :
              (univ.filter fun i : Fin (2 * t) => P.evalBranch (e s i) x y = true).card +
              (univ.filter fun i : Fin (2 * t) => P.evalBranch (e s i) x y = false).card =
                2 * t := by
            have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * t))))
              (fun i => P.evalBranch (e s i) x y = true)
            have hnot : (univ.filter fun i : Fin (2 * t) => ¬ P.evalBranch (e s i) x y = true) =
                univ.filter fun i : Fin (2 * t) => P.evalBranch (e s i) x y = false := by
              ext i; simp only [mem_filter, mem_univ, true_and]
              cases P.evalBranch (e s i) x y <;> simp
            rw [hnot] at h; simpa using h
          cases b
          · have hmtrue : listMajority vals.reverse = true := by
              cases h : listMajority vals.reverse <;> simp_all
            simp only [listMajority, decide_eq_true_eq, hlen, hcnt_true] at hmtrue
            have hGeq : (univ.filter fun i : Fin (2 * t) => e s i ∈ G) =
                univ.filter fun i : Fin (2 * t) => P.evalBranch (e s i) x y = false := by
              ext i; simp [G]
            rw [hGeq]; omega
          · have hmfalse : listMajority vals.reverse = false := by
              cases h : listMajority vals.reverse <;> simp_all
            simp only [listMajority, decide_eq_false_iff_not, not_lt, hlen, hcnt_true] at hmfalse
            have hGeq : (univ.filter fun i : Fin (2 * t) => e s i ∈ G) =
                univ.filter fun i : Fin (2 * t) => P.evalBranch (e s i) x y = true := by
              ext i; simp [G]
            rw [hGeq]; omega
      have hbad_le :
          ((univ.filter fun s : Fin (2 * t * P.r) → Bool => P'.evalBranch s x y ≠ b).card : ℝ) ≤
            (1 - 4 * ε ^ 2) ^ t * (2 : ℝ) ^ (2 * t * P.r) := by
        have h1 : (univ.filter fun s : Fin (2 * t * P.r) → Bool => P'.evalBranch s x y ≠ b).card ≤
            (univ.filter fun ω : Fin (2 * t) → (Fin P.r → Bool) =>
              (univ.filter fun i => ω i ∈ G).card ≤ t).card := by
          simpa using card_le_card hbad_sub
        have h2 := majority_bad_card_le hε hε1 hG t
        have hcard : (Fintype.card (Fin P.r → Bool) : ℝ) ^ (2 * t) = (2 : ℝ) ^ (2 * t * P.r) := by
          simp [pow_mul, mul_comm (2 * t) P.r]
        rw [hcard] at h2
        exact (Nat.cast_le.mpr h1).trans h2
      have htot :
          ((univ.filter fun s : Fin (2 * t * P.r) → Bool => P'.evalBranch s x y = b).card : ℝ) +
          ((univ.filter fun s : Fin (2 * t * P.r) → Bool => P'.evalBranch s x y ≠ b).card : ℝ) =
            (2 : ℝ) ^ (2 * t * P.r) := by
        exact_mod_cast (card_filter_add_card_filter_not (s := univ)
          (fun s : Fin (2 * t * P.r) → Bool => P'.evalBranch s x y = b)).trans (by simp)
      change (1 - (1 - 4 * ε ^ 2) ^ t) * (2 : ℝ) ^ (2 * t * P.r) ≤ _
      linarith

/-! ### Newman-style randomness sparsification (Section 3) -/

/-- Generic Hoeffding subsample existence lemma: given a finite domain `I`, a finite coin space
`Ω`, and a predicate `bad : I → Ω → Bool` whose fraction of bad coins is at most `ε` for every
`i ∈ I`, if `|I| * exp(-2 δ² 2^k) < 1`, then there is a tuple of `2^k` coins `sub : BitString k → Ω`
with at most `(ε + δ) * 2^k` bad indices on every `i ∈ I`. -/
private theorem exists_subsample_bad_le {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω]
    (bad : I → Ω → Bool) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ i : I, ((univ.filter fun ω : Ω => bad i ω = true).card : ℝ) ≤
      ε * (Fintype.card Ω : ℝ))
    (k : ℕ) (hk : (Fintype.card I : ℝ) * Real.exp (-2 * δ ^ 2 * (2 : ℝ) ^ k) < 1) :
    ∃ sub : (Fin k → Bool) → Ω,
      ∀ i : I, ((univ.filter fun s : Fin k → Bool => bad i (sub s) = true).card : ℝ) ≤
        (ε + δ) * (2 : ℝ) ^ k := by
  classical
  let ν : PMF Ω := PMF.uniformOfFintype Ω
  let S : PMF ((Fin k → Bool) → Ω) := PMF.pi fun _ => ν
  let B (i : I) : Set ((Fin k → Bool) → Ω) :=
    {sub | (2 : ℝ) ^ k * (ε + δ) ≤ ∑ s : Fin k → Bool, if bad i (sub s) then (1 : ℝ) else 0}
  have hcardK : (Fintype.card (Fin k → Bool) : ℝ) = (2 : ℝ) ^ k := by simp
  have hB : ∀ i : I, (S.toOuterMeasure (B i)).toReal ≤ Real.exp (-2 * δ ^ 2 * (2 : ℝ) ^ k) := by
    intro i
    have hmean : ∑ ω : Ω, (ν ω).toReal * (if bad i ω then (1 : ℝ) else 0) ≤ ε := by
      have hΩpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
      have h1 : ∑ ω : Ω, (ν ω).toReal * (if bad i ω then (1 : ℝ) else 0) =
          ((univ.filter fun ω : Ω => bad i ω = true).card : ℝ) / (Fintype.card Ω : ℝ) := by
        simp only [ν, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        rw [← mul_sum, sum_boole, inv_mul_eq_div]
      rw [h1, div_le_iff₀ hΩpos]
      exact hbad i
    have hhoeff := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin k → Bool => ν)
      (fun _ ω => if bad i ω then (1 : ℝ) else 0)
      (fun _ _ _ => by split_ifs <;> simp) hδ
    rw [hcardK] at hhoeff
    refine (PMF.toOuterMeasure_toReal_mono S fun sub hsub => ?_).trans
      (hhoeff.trans_eq (congrArg Real.exp (by ring)))
    simp only [Set.mem_ofPred_eq, B] at hsub ⊢
    have hsum : ∑ _s : Fin k → Bool, ∑ ω : Ω, (ν ω).toReal * (if bad i ω then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ k * ε := by
      simpa [sum_const, hcardK] using
        mul_le_mul_of_nonneg_left hmean (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    linarith
  have hunion : (S.toOuterMeasure (⋃ i ∈ (univ : Finset I), B i)).toReal < 1 :=
    calc (S.toOuterMeasure (⋃ i ∈ (univ : Finset I), B i)).toReal
        ≤ ∑ i ∈ (univ : Finset I), (S.toOuterMeasure (B i)).toReal :=
          PMF.toOuterMeasure_toReal_biUnion_finset_le S univ B
      _ ≤ ∑ _i ∈ (univ : Finset I), Real.exp (-2 * δ ^ 2 * (2 : ℝ) ^ k) :=
          sum_le_sum fun i _ => hB i
      _ = (Fintype.card I : ℝ) * Real.exp (-2 * δ ^ 2 * (2 : ℝ) ^ k) := by
          simp
      _ < 1 := hk
  obtain ⟨sub, -, hgood⟩ : ∃ sub ∈ S.support, sub ∉ ⋃ i ∈ (univ : Finset I), B i := by
    by_contra! h
    rw [(PMF.toOuterMeasure_apply_eq_one_iff S _).mpr h, ENNReal.toReal_one] at hunion
    exact lt_irrefl _ hunion
  refine ⟨sub, fun i => ?_⟩
  have hnot :
      ¬ ((2 : ℝ) ^ k * (ε + δ) ≤ ∑ s : Fin k → Bool, if bad i (sub s) then (1 : ℝ) else 0) :=
    fun h => hgood (Set.mem_biUnion (mem_univ i) h)
  have hsum : (∑ s : Fin k → Bool, if bad i (sub s) then (1 : ℝ) else 0) =
      ((univ.filter fun s : Fin k → Bool => bad i (sub s) = true).card : ℝ) := by
    rw [sum_boole]
  linarith

/-- Numeric helper: if `2^k ≥ 72 * (N + 1)` and `M ≤ 2^N`, then
`M * exp(-2 * (1/12)^2 * 2^k) < 1`. -/
private theorem card_mul_exp_lt_one {M N k : ℕ} (hM : (M : ℝ) ≤ (2 : ℝ) ^ N)
    (hk : 72 * (N + 1) ≤ 2 ^ k) :
    (M : ℝ) * Real.exp (-2 * (1 / 12 : ℝ) ^ 2 * (2 : ℝ) ^ k) < 1 := by
  have hk' : ((N + 1 : ℕ) : ℝ) ≤ 2 * (1 / 12 : ℝ) ^ 2 * (2 : ℝ) ^ k := by
    have : (72 * ((N + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ k := by exact_mod_cast hk
    linarith
  have hexp_le : Real.exp (-2 * (1 / 12 : ℝ) ^ 2 * (2 : ℝ) ^ k) ≤ Real.exp (-((N + 1 : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ N * Real.exp (-((N + 1 : ℕ) : ℝ)) < 1 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
    rw [one_mul, Nat.cast_add, Nat.cast_one, Real.exp_add]
    have hexpN : Real.exp (N : ℝ) = (Real.exp 1) ^ N := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexpN]
    have h1 : (2 : ℝ) ^ N ≤ (Real.exp 1) ^ N := pow_le_pow_left₀ (by norm_num) h2_lt_e.le N
    have h2 : (1 : ℝ) < Real.exp 1 := by linarith
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
  calc (M : ℝ) * Real.exp (-2 * (1 / 12 : ℝ) ^ 2 * (2 : ℝ) ^ k)
      ≤ (2 : ℝ) ^ N * Real.exp (-((N + 1 : ℕ) : ℝ)) :=
        mul_le_mul hM hexp_le (Real.exp_pos _).le (by positivity)
    _ < 1 := hpow

/-- Randomness sparsification for `CautiousBPP^{NP[1]}` decision trees: reduces coins to
`r₀ = Nat.clog 2 (72 * (n + 1))` with success probability `2/3` and no increase in cost. -/
theorem cautiousBPPNP1DT_sparsify {n : ℕ} {f : PartialBoolFun (Fin n → Bool)}
    (T : CautiousBPPNP1DT n) (hT : T.Solves (3 / 4) f) :
    let r₀ := Nat.clog 2 (72 * (n + 1))
    ∃ T' : CautiousBPPNP1DT n,
      T'.r = r₀ ∧ T'.maxDepth ≤ T.maxDepth ∧ T'.maxWidth ≤ T.maxWidth ∧
      T'.Solves (2 / 3) f := by
  classical
  intro r₀
  let bad : (Fin n → Bool) → (Fin T.r → Bool) → Bool := fun z s =>
    match f z with
    | none => false
    | some b => decide (T.evalBranch s z ≠ b)
  have hbad : ∀ z, ((univ.filter fun s => bad z s = true).card : ℝ) ≤
      (1 / 4 : ℝ) * (Fintype.card (Fin T.r → Bool) : ℝ) := by
    intro z
    cases hfz : f z with
    | none => simp [bad, hfz]
    | some b =>
      obtain ⟨_, hprob⟩ := hT z b hfz
      have htot :
          ((univ.filter fun s : Fin T.r → Bool => T.evalBranch s z = b).card : ℝ) +
          ((univ.filter fun s : Fin T.r → Bool => T.evalBranch s z ≠ b).card : ℝ) =
            (2 : ℝ) ^ T.r := by
        exact_mod_cast (card_filter_add_card_filter_not (s := univ)
          (fun s : Fin T.r → Bool => T.evalBranch s z = b)).trans (by simp)
      have heq : (univ.filter fun s => bad z s = true) =
          univ.filter fun s : Fin T.r → Bool => T.evalBranch s z ≠ b := by
        ext s; simp [bad, hfz]
      rw [heq]; simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      linarith
  have hk :
      (Fintype.card (Fin n → Bool) : ℝ) * Real.exp (-2 * (1 / 12 : ℝ) ^ 2 * (2 : ℝ) ^ r₀) < 1 :=
    card_mul_exp_lt_one (N := n) (by simp) (Nat.le_pow_clog (by norm_num) _)
  obtain ⟨sub, hsub⟩ := exists_subsample_bad_le bad (by norm_num : (0 : ℝ) ≤ 1 / 12) hbad r₀ hk
  let T' : CautiousBPPNP1DT n := ⟨r₀, fun s => T.trees (sub s)⟩
  refine ⟨T', rfl, Finset.sup_le fun s _ => le_sup (f := fun s0 => (T.trees s0).depth) (mem_univ _),
    Finset.sup_le fun s _ =>
      le_sup (f := fun s0 => treeLeafMax CautiousLeafDT.width (T.trees s0)) (mem_univ _), ?_⟩
  intro z b hfz
  refine ⟨fun s hq => (hT z b hfz).1 (sub s) hq, ?_⟩
  have h1 := hsub z
  have heq : (univ.filter fun s : Fin r₀ → Bool => bad z (sub s) = true) =
      univ.filter fun s : Fin r₀ → Bool => T'.evalBranch s z ≠ b :=
    Finset.filter_congr fun s _ => by
      simp only [bad, hfz, T', CautiousBPPNP1DT.evalBranch_eq]; exact decide_eq_true_iff
  rw [heq] at h1
  have htot :
      ((univ.filter fun s : Fin r₀ → Bool => T'.evalBranch s z = b).card : ℝ) +
      ((univ.filter fun s : Fin r₀ → Bool => T'.evalBranch s z ≠ b).card : ℝ) =
        (2 : ℝ) ^ r₀ := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ)
      (fun s : Fin r₀ → Bool => T'.evalBranch s z = b)).trans (by simp)
  change (2 / 3 : ℝ) * (2 : ℝ) ^ r₀ ≤ _
  linarith

/-- Randomness sparsification for `CautiousBPP^{NP[1]}` communication protocols on finite
domains `X × Y` with `|X| * |Y| ≤ 2^N`. -/
theorem cautiousBPPNP1CC_sparsify {X Y : Type*} [Fintype X] [Fintype Y]
    {F : PartialTwoPartyFun X Y} (P : CautiousBPPNP1CC X Y) (hP : P.Solves (3 / 4) F)
    {N : ℕ} (hN : (Fintype.card X : ℝ) * Fintype.card Y ≤ (2 : ℝ) ^ N) :
    let r₀ := Nat.clog 2 (72 * (N + 1))
    ∃ P' : CautiousBPPNP1CC X Y,
      P'.r = r₀ ∧ P'.maxDepth ≤ P.maxDepth ∧ P'.maxK ≤ P.maxK ∧
      P'.Solves (2 / 3) F := by
  classical
  intro r₀
  let bad : X × Y → (Fin P.r → Bool) → Bool := fun p s =>
    match F p.1 p.2 with
    | none => false
    | some b => decide (P.evalBranch s p.1 p.2 ≠ b)
  have hbad : ∀ p : X × Y, ((univ.filter fun s => bad p s = true).card : ℝ) ≤
      (1 / 4 : ℝ) * (Fintype.card (Fin P.r → Bool) : ℝ) := by
    intro ⟨x, y⟩
    cases hF : F x y with
    | none => simp [bad, hF]
    | some b =>
      obtain ⟨_, hprob⟩ := hP x y b hF
      have htot :
          ((univ.filter fun s : Fin P.r → Bool => P.evalBranch s x y = b).card : ℝ) +
          ((univ.filter fun s : Fin P.r → Bool => P.evalBranch s x y ≠ b).card : ℝ) =
            (2 : ℝ) ^ P.r := by
        exact_mod_cast (card_filter_add_card_filter_not (s := univ)
          (fun s : Fin P.r → Bool => P.evalBranch s x y = b)).trans (by simp)
      have heq : (univ.filter fun s => bad (x, y) s = true) =
          univ.filter fun s : Fin P.r → Bool => P.evalBranch s x y ≠ b := by
        ext s; simp [bad, hF]
      rw [heq]; simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      linarith
  have hk : (Fintype.card (X × Y) : ℝ) * Real.exp (-2 * (1 / 12 : ℝ) ^ 2 * (2 : ℝ) ^ r₀) < 1 :=
    card_mul_exp_lt_one (N := N) (by simpa [Fintype.card_prod] using hN)
      (Nat.le_pow_clog (by norm_num) _)
  obtain ⟨sub, hsub⟩ := exists_subsample_bad_le bad (by norm_num : (0 : ℝ) ≤ 1 / 12) hbad r₀ hk
  let P' : CautiousBPPNP1CC X Y := ⟨r₀, fun s => P.protos (sub s)⟩
  refine ⟨P', rfl,
    Finset.sup_le fun s _ => le_sup (f := fun s0 => (P.protos s0).depth) (mem_univ _),
    Finset.sup_le fun s _ =>
      le_sup (f := fun s0 => protoLeafMax CautiousLeafCC.paramK (P.protos s0)) (mem_univ _), ?_⟩
  intro x y b hF
  refine ⟨fun s hq => (hP x y b hF).1 (sub s) hq, ?_⟩
  have h1 := hsub (x, y)
  have heq : (univ.filter fun s : Fin r₀ → Bool => bad (x, y) (sub s) = true) =
      univ.filter fun s : Fin r₀ → Bool => P'.evalBranch s x y ≠ b :=
    Finset.filter_congr fun s _ => by
      simp only [bad, hF, P', CautiousBPPNP1CC.evalBranch_eq]; exact decide_eq_true_iff
  rw [heq] at h1
  have htot :
      ((univ.filter fun s : Fin r₀ → Bool => P'.evalBranch s x y = b).card : ℝ) +
      ((univ.filter fun s : Fin r₀ → Bool => P'.evalBranch s x y ≠ b).card : ℝ) =
        (2 : ℝ) ^ r₀ := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ)
      (fun s : Fin r₀ → Bool => P'.evalBranch s x y = b)).trans (by simp)
  change (2 / 3 : ℝ) * (2 : ℝ) ^ r₀ ≤ _
  linarith

/-! ### Abstract Lautemann shift-cover probability bound (Section 3, lines 147–157) -/

/-- Core combinatorial lemma of Section 3:
Given `r ≥ 12`, a partition of `{0,1}^r` into direct-good set `Sgood`, direct-bad set `Sbad`,
and query set (complement of `Sgood ∪ Sbad`), suppose `|Sbad| * (4 * r) < 2^r`.
Consider sampling `(s, shifts) ∈ ({0,1}^r) × ({0,1}^r)^{4r}` uniformly:
* If `s ∈ Sbad`, then for EVERY `shifts`, there exists `s'` with `∀ i, s' + shifts i ∉ Sbad`.
* At least `3/4` of all `(s, shifts)` satisfy either `s ∉ Sgood ∪ Sbad`, or
  `s ∈ Sgood ∧ ∀ s', ∃ i, s' + shifts i ∈ Sgood`. -/
theorem shift_cover_prob_ge_three_fourths {r : ℕ} (hr : 12 ≤ r)
    (Sgood Sbad : Finset (BitString r)) (hdisj : Disjoint Sgood Sbad)
    (hbad : 4 * r * Sbad.card < 2 ^ r) :
    (∀ shifts : Fin (4 * r) → BitString r,
      ∃ s' : BitString r, ∀ i : Fin (4 * r), s' + shifts i ∉ Sbad) ∧
    3 * (2 ^ r * (2 ^ r) ^ (4 * r)) ≤
      4 * (univ.filter fun p : BitString r × (Fin (4 * r) → BitString r) =>
        (p.1 ∉ Sgood ∧ p.1 ∉ Sbad) ∨
        (p.1 ∈ Sgood ∧ ∀ s' : BitString r, ∃ i : Fin (4 * r), s' + p.2 i ∈ Sgood)).card := by
  classical
  have hcardG : Fintype.card (BitString r) = 2 ^ r := by simp
  constructor
  · intro shifts
    exact Cslib.exists_forall_add_notMem_of_mul_card_lt Sbad (by rwa [hcardG]) shifts
  · set N := 2 ^ r
    set M := N ^ (4 * r)
    set goodPairs := univ.filter fun p : BitString r × (Fin (4 * r) → BitString r) =>
      (p.1 ∉ Sgood ∧ p.1 ∉ Sbad) ∨
      (p.1 ∈ Sgood ∧ ∀ s' : BitString r, ∃ i : Fin (4 * r), s' + p.2 i ∈ Sgood)
    by_cases hsmall : 4 * (Sgood.card + Sbad.card) ≤ N
    · -- Case 1: `|Sgood ∪ Sbad| ≤ 2^r / 4`, so `s ∉ Sgood ∪ Sbad` holds ≥ 3/4 of the time.
      have hsub : ((Sgood ∪ Sbad)ᶜ ×ˢ (univ : Finset (Fin (4 * r) → BitString r))) ⊆ goodPairs := by
        intro ⟨s, shifts⟩ hp
        have hs : s ∉ Sgood ∧ s ∉ Sbad := by simpa using (mem_product.mp hp).1
        exact mem_filter.mpr ⟨mem_univ _, Or.inl hs⟩
      have hcard_c : (Sgood ∪ Sbad)ᶜ.card = N - (Sgood.card + Sbad.card) := by
        rw [card_compl, card_union_of_disjoint hdisj, hcardG]
      have h1 : (N - (Sgood.card + Sbad.card)) * M ≤ goodPairs.card := by
        have hle := card_le_card hsub
        rw [card_product, hcard_c, card_univ, Fintype.card_fun, hcardG, Fintype.card_fin] at hle
        exact hle
      have hle_N : Sgood.card + Sbad.card ≤ N := by omega
      have h2 : 3 * N ≤ 4 * (N - (Sgood.card + Sbad.card)) := by omega
      calc 3 * (N * M) = (3 * N) * M := by ring
        _ ≤ (4 * (N - (Sgood.card + Sbad.card))) * M := Nat.mul_le_mul_right M h2
        _ = 4 * ((N - (Sgood.card + Sbad.card)) * M) := by ring
        _ ≤ 4 * goodPairs.card := Nat.mul_le_mul_left 4 h1
    · -- Case 2: `|Sgood| > 2^r / 4 - 2^r / (4 r) ≥ 2^r / 5`, so random `4 r` shifts cover `Sgood`
      -- with probability `≥ 4/5`.
      push Not at hsmall
      have hSgood_lo : N ≤ 5 * Sgood.card := by
        have h48 : 48 * Sbad.card ≤ 4 * r * Sbad.card := Nat.mul_le_mul_right _ (by omega)
        omega
      have hcompl_hi : 5 * Sgoodᶜ.card ≤ 4 * N := by
        have hc : Sgoodᶜ.card = N - Sgood.card := by rw [card_compl, hcardG]
        have hle : Sgood.card ≤ N := by rw [← hcardG]; exact card_le_univ Sgood
        omega
      set badShifts := univ.filter fun shifts : Fin (4 * r) → BitString r =>
        ∃ s' : BitString r, ∀ i : Fin (4 * r), s' + shifts i ∈ Sgoodᶜ
      have hbadShifts : badShifts.card ≤ N * Sgoodᶜ.card ^ (4 * r) := by
        simpa [badShifts, hcardG] using Cslib.card_filter_exists_forall_add_mem_le Sgoodᶜ (4 * r)
      have hnum : 5 * N * 4 ^ (4 * r) ≤ 5 ^ (4 * r) := by
        have hbase : ∀ k, 12 ≤ k → 5 * 512 ^ k ≤ 625 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => decide
          | succ m _ ih =>
            calc 5 * 512 ^ (m + 1) = (5 * 512 ^ m) * 512 := by ring
              _ ≤ 625 ^ m * 512 := Nat.mul_le_mul_right 512 ih
              _ ≤ 625 ^ m * 625 := Nat.mul_le_mul_left _ (by norm_num)
              _ = 625 ^ (m + 1) := by ring
        have h512 : N * 4 ^ (4 * r) = 512 ^ r := by
          simp only [N]
          rw [pow_mul, ← mul_pow]; norm_num
        have h625 : 5 ^ (4 * r) = 625 ^ r := by rw [pow_mul]; norm_num
        rw [mul_assoc, h512, h625]
        exact hbase r hr
      have h5badShifts : 5 * badShifts.card ≤ M := by
        have h1 : 5 ^ (4 * r) * (5 * badShifts.card) ≤ 5 ^ (4 * r) * M := by
          calc 5 ^ (4 * r) * (5 * badShifts.card)
              ≤ 5 ^ (4 * r) * (5 * (N * Sgoodᶜ.card ^ (4 * r))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 5 hbadShifts)
            _ = (5 * N) * (5 * Sgoodᶜ.card) ^ (4 * r) := by ring
            _ ≤ (5 * N) * (4 * N) ^ (4 * r) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcompl_hi _)
            _ = (5 * N * 4 ^ (4 * r)) * M := by simp only [M]; ring
            _ ≤ 5 ^ (4 * r) * M := Nat.mul_le_mul_right M hnum
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      have hbadPairs_sub : goodPairsᶜ ⊆
          (Sbad ×ˢ (univ : Finset (Fin (4 * r) → BitString r))) ∪ (Sgood ×ˢ badShifts) := by
        intro ⟨s, shifts⟩ hp
        simp only [goodPairs, mem_compl, mem_filter, mem_univ, true_and, not_or, not_and,
          not_forall, not_exists] at hp
        simp only [mem_union, mem_product, mem_univ, and_true, badShifts, mem_filter, mem_compl]
        by_cases hs : s ∈ Sbad
        · exact Or.inl hs
        · right
          have hsg : s ∈ Sgood := by by_contra h; exact hp.1 h hs
          exact ⟨hsg, trivial, hp.2 hsg⟩
      have hbadPairs_card : goodPairsᶜ.card ≤ Sbad.card * M + Sgood.card * badShifts.card := by
        refine (card_le_card hbadPairs_sub).trans (card_union_le _ _ |>.trans ?_)
        simp only [card_product, card_univ, Fintype.card_fun, hcardG, Fintype.card_fin]
        rfl
      have hcompl_eq : goodPairs.card + goodPairsᶜ.card = N * M := by
        rw [card_add_card_compl]
        simp [Fintype.card_prod, hcardG, Fintype.card_fin, N, M]
      -- Combine `4 * 12 * |Sbad| < N` and `5 * |badShifts| ≤ M`.
      have h4bad : 4 * (Sbad.card * M + Sgood.card * badShifts.card) ≤ N * M := by
        have h1 : 20 * Sbad.card * M ≤ N * M := by
          have : 20 * Sbad.card ≤ N := by
            have : 48 * Sbad.card ≤ 4 * r * Sbad.card := Nat.mul_le_mul_right _ (by omega)
            omega
          exact Nat.mul_le_mul_right M this
        have h2 : 5 * (Sgood.card * badShifts.card) ≤ N * M := by
          have hsgN : Sgood.card ≤ N := by rw [← hcardG]; exact card_le_univ Sgood
          calc 5 * (Sgood.card * badShifts.card)
              = Sgood.card * (5 * badShifts.card) := by ring
            _ ≤ N * M := Nat.mul_le_mul hsgN h5badShifts
        have h20 : 20 * (Sbad.card * M + Sgood.card * badShifts.card) ≤ 5 * (N * M) := by
          have : 20 * (Sbad.card * M + Sgood.card * badShifts.card) =
              20 * Sbad.card * M + 4 * (5 * (Sgood.card * badShifts.card)) := by ring
          omega
        omega
      omega


end Papers.lipics_stacs_2019_59
