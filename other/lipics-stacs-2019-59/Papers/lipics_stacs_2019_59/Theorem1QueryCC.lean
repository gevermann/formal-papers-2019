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
public import Papers.lipics_stacs_2019_59.Amplification

import CslibFrontier.Computability.Communication.Operations
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1(ii)–(iii): Equivalence of `ZPP^{NP[1]}` and `CautiousBPP^{NP[1]}` in query and
communication complexity

This module proves:
* `cautiousToZPP_DT` and `cautiousToZPP_CC` (Section 3),
* `theorem1_dt` (Theorem 1(ii)) and `theorem1_cc` (Theorem 1(iii)).
-/

public section

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Finset

/-! ### DNF and Rectangle constructions for `CautiousBPP^{NP[1]} → ZPP^{NP[1]}` -/

/-- DNF computing `(t.eval z) ≠ .direct b` with width `≤ t.depth`. -/
private def nonDirectDNF {n : ℕ} (b : Bool) : DecisionTree (Fin n) (CautiousLeafDT n) → DNF n
  | .leaf (.direct b') => if b' == b then [] else [[]]
  | .leaf (.query _ _) => [[]]
  | .node i t₀ t₁ =>
      ((nonDirectDNF b t₀).map ((i, false) :: ·)) ++ ((nonDirectDNF b t₁).map ((i, true) :: ·))

private theorem nonDirectDNF_eval {n : ℕ} (b : Bool)
    (t : DecisionTree (Fin n) (CautiousLeafDT n)) (z : Fin n → Bool) :
    DNF.eval (nonDirectDNF b t) z = true ↔ t.eval z ≠ .direct b := by
  induction t with
  | leaf lf =>
    cases lf with
    | direct b' =>
      by_cases h : b' = b
      · subst h; simp [nonDirectDNF, DNF.eval_eq]
      · simp [nonDirectDNF, h, DNF.eval_eq, Term.eval_eq]
    | query D flip => simp [nonDirectDNF, DNF.eval_eq, Term.eval_eq]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [nonDirectDNF, DNF.eval_eq_true_iff, List.mem_append, List.mem_map,
      DecisionTree.eval_node]
    cases hzi : z i
    · simp only [Bool.cond_false, ← ih₀, DNF.eval_eq_true_iff]
      constructor
      · rintro ⟨_, (⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩), he⟩
        · exact ⟨t', ht', by simpa [Term.eval_eq_true_iff, hzi] using he⟩
        · simp [Term.eval_eq_true_iff, hzi] at he
      · rintro ⟨t', ht', he⟩
        exact ⟨(i, false) :: t', Or.inl ⟨t', ht', rfl⟩,
          by simpa [Term.eval_eq_true_iff, hzi] using he⟩
    · simp only [Bool.cond_true, ← ih₁, DNF.eval_eq_true_iff]
      constructor
      · rintro ⟨_, (⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩), he⟩
        · simp [Term.eval_eq_true_iff, hzi] at he
        · exact ⟨t', ht', by simpa [Term.eval_eq_true_iff, hzi] using he⟩
      · rintro ⟨t', ht', he⟩
        exact ⟨(i, true) :: t', Or.inr ⟨t', ht', rfl⟩,
          by simpa [Term.eval_eq_true_iff, hzi] using he⟩

private theorem nonDirectDNF_width_le {n : ℕ} (b : Bool)
    (t : DecisionTree (Fin n) (CautiousLeafDT n)) :
    DNF.width (nonDirectDNF b t) ≤ t.depth := by
  induction t with
  | leaf lf =>
    cases lf with
    | direct b' => by_cases h : b' = b <;> simp [nonDirectDNF, h]
    | query _ _ => simp [nonDirectDNF]
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [nonDirectDNF, DNF.width_le_iff]
    intro term ht
    simp only [List.mem_append, List.mem_map] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · have := (DNF.length_le_width ht').trans ih₀
      simp only [List.length_cons, DecisionTree.depth_node]; omega
    · have := (DNF.length_le_width ht').trans ih₁
      simp only [List.length_cons, DecisionTree.depth_node]; omega

/-- Conjunction of a list of DNFs by distributivity. -/
private def dnfAnd {n : ℕ} : List (DNF n) → DNF n
  | [] => [[]]
  | D :: rest => D.flatMap fun t₁ => (dnfAnd rest).map fun t₂ => t₁ ++ t₂

private theorem dnfAnd_eval {n : ℕ} (Ds : List (DNF n)) (z : Fin n → Bool) :
    DNF.eval (dnfAnd Ds) z = true ↔ ∀ D ∈ Ds, DNF.eval D z = true := by
  induction Ds with
  | nil => simp [dnfAnd, DNF.eval_eq, Term.eval_eq]
  | cons D rest ih =>
    simp only [dnfAnd, List.mem_cons, forall_eq_or_imp, ← ih]
    rw [DNF.eval_eq_true_iff]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, he⟩
      rw [Term.eval_eq_true_iff] at he
      refine ⟨(DNF.eval_eq_true_iff D z).mpr ⟨t₁, ht₁, (Term.eval_eq_true_iff t₁ z).mpr fun p hp =>
        he p (List.mem_append_left _ hp)⟩,
        (DNF.eval_eq_true_iff (dnfAnd rest) z).mpr ⟨t₂, ht₂, (Term.eval_eq_true_iff t₂ z).mpr
          fun p hp => he p (List.mem_append_right _ hp)⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨t₁, ht₁, he1⟩ := (DNF.eval_eq_true_iff D z).mp h1
      obtain ⟨t₂, ht₂, he2⟩ := (DNF.eval_eq_true_iff (dnfAnd rest) z).mp h2
      refine ⟨t₁ ++ t₂, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, ?_⟩
      rw [Term.eval_eq_true_iff] at he1 he2 ⊢
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact he1 p hp
      · exact he2 p hp

private theorem dnfAnd_width_le {n : ℕ} (Ds : List (DNF n)) {d : ℕ}
    (hDs : ∀ D ∈ Ds, DNF.width D ≤ d) :
    DNF.width (dnfAnd Ds) ≤ Ds.length * d := by
  induction Ds with
  | nil => simp [dnfAnd]
  | cons D rest ih =>
    rw [dnfAnd, DNF.width_le_iff]
    intro t ht
    simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    have h1 := (DNF.length_le_width ht₁).trans (hDs D List.mem_cons_self)
    have h2 := (DNF.length_le_width ht₂).trans
      (ih fun D' hD' => hDs D' (List.mem_cons_of_mem _ hD'))
    simp only [List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- Given an amplified `CautiousBPP^{NP[1]}` decision tree `T` with `r ≥ 12` and
error `< 1 / (4 r)`, construct a `ZPP^{NP[1]}` decision tree of cost
`≤ T.maxDepth + max T.maxWidth (4 * r * T.maxDepth)`. -/
theorem cautiousToZPP_DT {n : ℕ} {f : PartialBoolFun (Fin n → Bool)}
    (T : CautiousBPPNP1DT n) (hr : 12 ≤ T.r)
    (hT : ∀ z b, f z = some b →
      (∀ s, ((T.trees s).eval z).isQuery = true → T.evalBranch s z = b) ∧
      4 * T.r * (univ.filter fun s => T.evalBranch s z ≠ b).card < 2 ^ T.r) :
    ∃ T' : ZPPNP1DT n,
      T'.maxDepth ≤ T.maxDepth ∧
      T'.maxWidth ≤ max T.maxWidth (4 * T.r * T.maxDepth) ∧
      T'.Solves (3 / 4) f := by
  classical
  let r := T.r
  let e1 : (Fin (r + 4 * r * r) → Bool) ≃ BitString r × (Fin (4 * r) → BitString r) :=
    (Equiv.arrowCongr (finSumFinEquiv.symm) (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (bitBlocksEquiv (4 * r) r)))
  let shiftDNF (b : Bool) (shifts : Fin (4 * r) → BitString r) : DNF n :=
    (univ : Finset (BitString r)).toList.flatMap fun s' =>
      dnfAnd ((List.finRange (4 * r)).map fun i => nonDirectDNF b (T.trees (s' + shifts i)))
  have hshiftDNF_eval : ∀ b shifts z,
      DNF.eval (shiftDNF b shifts) z = true ↔
        ∃ s' : BitString r, ∀ i : Fin (4 * r), (T.trees (s' + shifts i)).eval z ≠ .direct b := by
    intro b shifts z
    simp only [shiftDNF, DNF.eval_eq_true_iff, List.mem_flatMap, mem_toList, mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨s', ht⟩, he⟩
      refine ⟨s', fun i => ?_⟩
      have h := (dnfAnd_eval _ z).mp ((DNF.eval_eq_true_iff _ z).mpr ⟨t, ht, he⟩)
        (nonDirectDNF b (T.trees (s' + shifts i)))
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      exact (nonDirectDNF_eval b _ z).mp h
    · rintro ⟨s', hs'⟩
      have hall : ∀ D ∈ (List.finRange (4 * r)).map
          (fun i => nonDirectDNF b (T.trees (s' + shifts i))), DNF.eval D z = true := by
        intro D hD
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hD
        exact (nonDirectDNF_eval b _ z).mpr (hs' i)
      obtain ⟨t, ht, he⟩ := (DNF.eval_eq_true_iff _ z).mp ((dnfAnd_eval _ z).mpr hall)
      exact ⟨t, ⟨s', ht⟩, he⟩
  have hshiftDNF_width : ∀ b shifts, DNF.width (shiftDNF b shifts) ≤ 4 * r * T.maxDepth := by
    intro b shifts
    rw [DNF.width_le_iff]
    intro t ht
    simp only [shiftDNF, List.mem_flatMap] at ht
    obtain ⟨s', _, ht'⟩ := ht
    have h1 := DNF.length_le_width ht'
    have h2 := dnfAnd_width_le ((List.finRange (4 * r)).map
      fun i => nonDirectDNF b (T.trees (s' + shifts i))) (d := T.maxDepth) fun D hD => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hD
        exact (nonDirectDNF_width_le b _).trans
          (le_sup (f := fun s0 => (T.trees s0).depth) (mem_univ _))
    simpa using h1.trans h2
  let mapLeaf (shifts : Fin (4 * r) → BitString r) : CautiousLeafDT n → ZPPNP1DTLeaf n
    | .query D flip => ⟨D, fun a => some (xor a flip)⟩
    | .direct b => ⟨shiftDNF b shifts, fun a => if a then none else some b⟩
  let T' : ZPPNP1DT n :=
    ⟨r + 4 * r * r, fun coin =>
      let p := e1 coin
      (T.trees p.1).map (mapLeaf p.2)⟩
  refine ⟨T', ?_, ?_, ?_⟩
  · refine Finset.sup_le fun coin _ => ?_
    simpa [T', CautiousBPPNP1DT.maxDepth_eq] using
      le_sup (f := fun s0 => (T.trees s0).depth) (mem_univ (e1 coin).1)
  · refine Finset.sup_le fun coin _ => ?_
    have htree : ∀ t : DecisionTree (Fin n) (CautiousLeafDT n),
        treeLeafMax (fun lf => DNF.width lf.dnf) (t.map (mapLeaf (e1 coin).2)) ≤
          max (treeLeafMax CautiousLeafDT.width t) (4 * r * T.maxDepth) := by
      intro t
      induction t with
      | leaf lf =>
        cases lf with
        | query D flip => exact le_max_left _ _
        | direct b => exact (hshiftDNF_width b _).trans (le_max_right _ _)
      | node _ _ _ ih0 ih1 =>
        simp only [DecisionTree.map, treeLeafMax_node]
        exact max_le (ih0.trans (max_le_max_right _ (le_max_left _ _)))
          (ih1.trans (max_le_max_right _ (le_max_right _ _)))
    exact (htree (T.trees (e1 coin).1)).trans
      (max_le_max_right _ (le_sup (f := fun s0 => treeLeafMax CautiousLeafDT.width (T.trees s0))
        (mem_univ _)))
  · intro z b hfz
    obtain ⟨hcaut, hbad⟩ := hT z b hfz
    let Sgood : Finset (BitString r) := univ.filter fun s => (T.trees s).eval z = .direct b
    let Sbad : Finset (BitString r) := univ.filter fun s => (T.trees s).eval z = .direct (!b)
    have hdisj : Disjoint Sgood Sbad := by
      rw [disjoint_left]; intro s h1 h2
      have e1' := (mem_filter.mp h1).2
      have e2' := (mem_filter.mp h2).2
      rw [e1'] at e2'; cases b <;> simp at e2'
    have hSbad_le : 4 * r * Sbad.card < 2 ^ r := by
      have hsub : Sbad ⊆ univ.filter fun s => T.evalBranch s z ≠ b := fun s hs => by
        have h := (mem_filter.mp hs).2
        exact mem_filter.mpr ⟨mem_univ _, by
          simp [CautiousBPPNP1DT.evalBranch_eq, h, CautiousLeafDT.eval_direct]⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card hsub)) hbad
    obtain ⟨hbad_cover, hgood_count⟩ :=
      shift_cover_prob_ge_three_fourths hr Sgood Sbad hdisj hSbad_le
    refine ⟨fun coin => ?_, ?_⟩
    · simp only [ZPPNP1DT.evalBranch_eq, T', DecisionTree.eval_map]
      cases hlf : (T.trees (e1 coin).1).eval z with
      | query D flip =>
        left
        have hok := hcaut (e1 coin).1 (by simp [hlf, CautiousLeafDT.isQuery_query])
        simpa [mapLeaf, CautiousBPPNP1DT.evalBranch_eq, hlf, CautiousLeafDT.eval_direct,
          CautiousLeafDT.eval_query] using hok
      | direct b' =>
        by_cases hbb : b' = b
        · subst hbb
          simp only [mapLeaf]
          cases DNF.eval (shiftDNF b' (e1 coin).2) z <;> simp
        · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
          subst hb'
          have htrue : DNF.eval (shiftDNF (!b) (e1 coin).2) z = true := by
            rw [hshiftDNF_eval]
            obtain ⟨s', hs'⟩ := hbad_cover (e1 coin).2
            exact ⟨s', fun i hi => hs' i (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩
          right; simp [mapLeaf, htrue]
    · -- Map good pairs via `e1.symm` into succeeding coins.
      have hsub : (univ.filter fun p : BitString r × (Fin (4 * r) → BitString r) =>
          (p.1 ∉ Sgood ∧ p.1 ∉ Sbad) ∨
          (p.1 ∈ Sgood ∧ ∀ s' : BitString r, ∃ i : Fin (4 * r), s' + p.2 i ∈ Sgood)) ⊆
          (univ.filter fun coin : Fin (r + 4 * r * r) → Bool =>
            T'.evalBranch coin z = some b).map e1.toEmbedding := by
        intro p hp
        refine mem_map.mpr ⟨e1.symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩, e1.apply_symm_apply p⟩
        simp only [ZPPNP1DT.evalBranch_eq, T', DecisionTree.eval_map, e1.apply_symm_apply]
        rcases (mem_filter.mp hp).2 with ⟨hng, hnb⟩ | ⟨hg, hcov⟩
        · cases hlf : (T.trees p.1).eval z with
          | query D flip =>
            have hok := hcaut p.1 (by simp [hlf, CautiousLeafDT.isQuery_query])
            simpa [mapLeaf, CautiousBPPNP1DT.evalBranch_eq, hlf, CautiousLeafDT.eval_direct,
              CautiousLeafDT.eval_query] using hok
          | direct b' =>
            cases b <;> cases b'
            · exact absurd (mem_filter.mpr ⟨mem_univ p.1, hlf⟩) hng
            · exact absurd (mem_filter.mpr ⟨mem_univ p.1, hlf⟩) hnb
            · exact absurd (mem_filter.mpr ⟨mem_univ p.1, hlf⟩) hnb
            · exact absurd (mem_filter.mpr ⟨mem_univ p.1, hlf⟩) hng
        · have hlf : (T.trees p.1).eval z = .direct b := (mem_filter.mp hg).2
          rw [hlf]
          have hfalse : DNF.eval (shiftDNF b p.2) z = false := by
            cases hval : DNF.eval (shiftDNF b p.2) z with
            | false => rfl
            | true =>
              obtain ⟨s', hs'⟩ := (hshiftDNF_eval b p.2 z).mp hval
              obtain ⟨i, hi⟩ := hcov s'
              exact absurd (mem_filter.mp hi).2 (hs' i)
          simp [mapLeaf, hfalse]
      have hcard_le := card_le_card hsub
      rw [card_map] at hcard_le
      have hnat : 3 * 2 ^ (r + 4 * r * r) ≤
          4 * (univ.filter fun coin : Fin (r + 4 * r * r) → Bool =>
            T'.evalBranch coin z = some b).card := by
        have hpow : 2 ^ r * (2 ^ r) ^ (4 * r) = 2 ^ (r + 4 * r * r) := by
          rw [← pow_mul, ← pow_add]; ring_nf
        rw [← hpow]
        exact hgood_count.trans (Nat.mul_le_mul_left 4 hcard_le)
      have hreal : (3 : ℝ) * (2 : ℝ) ^ (r + 4 * r * r) ≤
          4 * ((univ.filter fun coin : Fin (r + 4 * r * r) → Bool =>
            T'.evalBranch coin z = some b).card : ℝ) := by
        exact_mod_cast hnat
      change (3 / 4 : ℝ) * (2 : ℝ) ^ (r + 4 * r * r) ≤ _
      linarith

/-- Path-indexed rectangle decomposition of a deterministic protocol of depth `≤ d`. -/
private def protoPathAlice {X Y Z : Type*} :
    Protocol X Y Z → List Bool → Set X
  | .output _, _ => Set.univ
  | .alice send p₀ _, [] => {x | send x = false} ∩ protoPathAlice p₀ []
  | .alice send p₀ _, false :: rest => {x | send x = false} ∩ protoPathAlice p₀ rest
  | .alice send _ p₁, true :: rest => {x | send x = true} ∩ protoPathAlice p₁ rest
  | .bob _ p₀ _, [] => protoPathAlice p₀ []
  | .bob _ p₀ _, false :: rest => protoPathAlice p₀ rest
  | .bob _ _ p₁, true :: rest => protoPathAlice p₁ rest

private def protoPathBob {X Y Z : Type*} :
    Protocol X Y Z → List Bool → Set Y
  | .output _, _ => Set.univ
  | .alice _ p₀ _, [] => protoPathBob p₀ []
  | .alice _ p₀ _, false :: rest => protoPathBob p₀ rest
  | .alice _ _ p₁, true :: rest => protoPathBob p₁ rest
  | .bob send p₀ _, [] => {y | send y = false} ∩ protoPathBob p₀ []
  | .bob send p₀ _, false :: rest => {y | send y = false} ∩ protoPathBob p₀ rest
  | .bob send _ p₁, true :: rest => {y | send y = true} ∩ protoPathBob p₁ rest

private def protoPathOut {X Y Z : Type*} : Protocol X Y Z → List Bool → Z
  | .output z, _ => z
  | .alice _ p₀ _, [] => protoPathOut p₀ []
  | .alice _ p₀ _, false :: rest => protoPathOut p₀ rest
  | .alice _ _ p₁, true :: rest => protoPathOut p₁ rest
  | .bob _ p₀ _, [] => protoPathOut p₀ []
  | .bob _ p₀ _, false :: rest => protoPathOut p₀ rest
  | .bob _ _ p₁, true :: rest => protoPathOut p₁ rest

private theorem protoPath_sound {X Y Z : Type*} (p : Protocol X Y Z) (path : List Bool)
    (x : X) (y : Y) (hx : x ∈ protoPathAlice p path) (hy : y ∈ protoPathBob p path) :
    p.run x y = protoPathOut p path := by
  induction p generalizing path with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases path with
    | nil =>
      obtain ⟨h1, h2⟩ := hx
      have h1' : send x = false := h1
      simpa [Protocol.run_alice, protoPathOut, h1'] using ih₀ [] h2 hy
    | cons b rest =>
      cases b
      · obtain ⟨h1, h2⟩ := hx
        have h1' : send x = false := h1
        simpa [Protocol.run_alice, protoPathOut, h1'] using ih₀ rest h2 hy
      · obtain ⟨h1, h2⟩ := hx
        have h1' : send x = true := h1
        simpa [Protocol.run_alice, protoPathOut, h1'] using ih₁ rest h2 hy
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases path with
    | nil =>
      obtain ⟨h1, h2⟩ := hy
      have h1' : send y = false := h1
      simpa [Protocol.run_bob, protoPathOut, h1'] using ih₀ [] hx h2
    | cons b rest =>
      cases b
      · obtain ⟨h1, h2⟩ := hy
        have h1' : send y = false := h1
        simpa [Protocol.run_bob, protoPathOut, h1'] using ih₀ rest hx h2
      · obtain ⟨h1, h2⟩ := hy
        have h1' : send y = true := h1
        simpa [Protocol.run_bob, protoPathOut, h1'] using ih₁ rest hx h2

private theorem protoPath_exists {X Y Z : Type*} (p : Protocol X Y Z) {d : ℕ}
    (hd : p.depth ≤ d) (x : X) (y : Y) :
    ∃ path : Fin d → Bool,
      x ∈ protoPathAlice p (List.ofFn path) ∧ y ∈ protoPathBob p (List.ofFn path) := by
  induction p generalizing d with
  | output z => exact ⟨fun _ => false, trivial, trivial⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases d with
    | zero => simp at hd
    | succ d' =>
      simp only [Protocol.depth_alice] at hd
      cases hs : send x
      · obtain ⟨path, hx, hy⟩ := ih₀ (d := d') (by omega)
        refine ⟨Fin.cons false path, ?_, ?_⟩
        · simpa [protoPathAlice, List.ofFn_succ, hs] using hx
        · simpa [protoPathBob, List.ofFn_succ] using hy
      · obtain ⟨path, hx, hy⟩ := ih₁ (d := d') (by omega)
        refine ⟨Fin.cons true path, ?_, ?_⟩
        · simpa [protoPathAlice, List.ofFn_succ, hs] using hx
        · simpa [protoPathBob, List.ofFn_succ] using hy
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases d with
    | zero => simp at hd
    | succ d' =>
      simp only [Protocol.depth_bob] at hd
      cases hs : send y
      · obtain ⟨path, hx, hy⟩ := ih₀ (d := d') (by omega)
        refine ⟨Fin.cons false path, ?_, ?_⟩
        · simpa [protoPathAlice, List.ofFn_succ] using hx
        · simpa [protoPathBob, List.ofFn_succ, hs] using hy
      · obtain ⟨path, hx, hy⟩ := ih₁ (d := d') (by omega)
        refine ⟨Fin.cons true path, ?_, ?_⟩
        · simpa [protoPathAlice, List.ofFn_succ] using hx
        · simpa [protoPathBob, List.ofFn_succ, hs] using hy

/-- Given an amplified `CautiousBPP^{NP[1]}` communication protocol `P` with `r ≥ 12` and
error `< 1 / (4 r)`, construct a `ZPP^{NP[1]}` protocol with
`k ≤ max P.maxK (r + 4 * r * P.maxDepth)`. -/
theorem cautiousToZPP_CC {X Y : Type*} {F : PartialTwoPartyFun X Y}
    (P : CautiousBPPNP1CC X Y) (hr : 12 ≤ P.r)
    (hP : ∀ x y b, F x y = some b →
      (∀ s, ((P.protos s).run x y).isQuery = true → P.evalBranch s x y = b) ∧
      4 * P.r * (univ.filter fun s => P.evalBranch s x y ≠ b).card < 2 ^ P.r) :
    ∃ P' : ZPPNP1CC X Y,
      P'.maxDepth ≤ P.maxDepth ∧
      P'.maxK ≤ max P.maxK (P.r + 4 * P.r * P.maxDepth) ∧
      P'.Solves (3 / 4) F := by
  classical
  let r := P.r
  let d := P.maxDepth
  let e1 : (Fin (r + 4 * r * r) → Bool) ≃ BitString r × (Fin (4 * r) → BitString r) :=
    (Equiv.arrowCongr (finSumFinEquiv.symm) (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (bitBlocksEquiv (4 * r) r)))
  let ew : (Fin (r + 4 * r * d) → Bool) ≃ BitString r × (Fin (4 * r) → Fin d → Bool) :=
    (Equiv.arrowCongr (finSumFinEquiv.symm) (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (bitBlocksEquiv (4 * r) d)))
  let shiftUnion (b : Bool) (shifts : Fin (4 * r) → BitString r) : RectUnion X Y :=
    { k := r + 4 * r * d
      alice := fun w =>
        let sw := ew w
        if ∀ i : Fin (4 * r),
            protoPathOut (P.protos (sw.1 + shifts i)) (List.ofFn (sw.2 i)) ≠ .direct b
        then ⋂ i : Fin (4 * r), protoPathAlice (P.protos (sw.1 + shifts i)) (List.ofFn (sw.2 i))
        else ∅
      bob := fun w =>
        let sw := ew w
        ⋂ i : Fin (4 * r), protoPathBob (P.protos (sw.1 + shifts i)) (List.ofFn (sw.2 i)) }
  have hshiftUnion_eval : ∀ b shifts x y,
      (shiftUnion b shifts).eval x y = true ↔
        ∃ s' : BitString r, ∀ i : Fin (4 * r), (P.protos (s' + shifts i)).run x y ≠ .direct b := by
    intro b shifts x y
    simp only [RectUnion.eval_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hx, hy⟩
      refine ⟨(ew w).1, fun i => ?_⟩
      simp only [shiftUnion] at hx hy
      split_ifs at hx with hall
      · rw [Set.mem_iInter] at hx hy
        rw [protoPath_sound _ _ x y (hx i) (hy i)]
        exact hall i
      · exact False.elim hx
    · rintro ⟨s', hs'⟩
      choose paths hpathA hpathB using fun i : Fin (4 * r) =>
        protoPath_exists (P.protos (s' + shifts i))
          (le_sup (f := fun s0 => (P.protos s0).depth) (mem_univ _)) x y
      refine ⟨ew.symm (s', paths), ?_, ?_⟩
      · have hall : ∀ i : Fin (4 * r),
            protoPathOut (P.protos (s' + shifts i)) (List.ofFn (paths i)) ≠ .direct b := fun i => by
          rw [← protoPath_sound _ _ x y (hpathA i) (hpathB i)]
          exact hs' i
        simp only [shiftUnion, ew.apply_symm_apply]
        split_ifs with hcond
        · exact Set.mem_iInter.mpr hpathA
        · exact absurd hall hcond
      · simp only [shiftUnion, ew.apply_symm_apply, Set.mem_iInter]
        exact hpathB
  let mapLeaf (shifts : Fin (4 * r) → BitString r) : CautiousLeafCC X Y → ZPPNP1CCLeaf X Y
    | .query U flip => ⟨U, fun a => some (xor a flip)⟩
    | .direct b => ⟨shiftUnion b shifts, fun a => if a then none else some b⟩
  let P' : ZPPNP1CC X Y :=
    ⟨r + 4 * r * r, fun coin =>
      let p := e1 coin
      (P.protos p.1).map (mapLeaf p.2)⟩
  refine ⟨P', ?_, ?_, ?_⟩
  · refine Finset.sup_le fun coin _ => ?_
    simpa [P', Protocol.depth_map, CautiousBPPNP1CC.maxDepth_eq] using
      le_sup (f := fun s0 => (P.protos s0).depth) (mem_univ (e1 coin).1)
  · refine Finset.sup_le fun coin _ => ?_
    have hproto : ∀ p : Protocol X Y (CautiousLeafCC X Y),
        protoLeafMax (fun lf => lf.union.k) (p.map (mapLeaf (e1 coin).2)) ≤
          max (protoLeafMax CautiousLeafCC.paramK p) (r + 4 * r * d) := by
      intro p
      induction p with
      | output lf =>
        cases lf with
        | query U flip => exact le_max_left _ _
        | direct b => exact le_max_right _ _
      | alice _ _ _ ih0 ih1 | bob _ _ _ ih0 ih1 =>
        simp only [Protocol.map, protoLeafMax_alice, protoLeafMax_bob]
        exact max_le (ih0.trans (max_le_max_right _ (le_max_left _ _)))
          (ih1.trans (max_le_max_right _ (le_max_right _ _)))
    exact (hproto (P.protos (e1 coin).1)).trans
      (max_le_max_right _ (le_sup (f := fun s0 => protoLeafMax CautiousLeafCC.paramK (P.protos s0))
        (mem_univ _)))
  · intro x y b hF
    obtain ⟨hcaut, hbad⟩ := hP x y b hF
    let Sgood : Finset (BitString r) := univ.filter fun s => (P.protos s).run x y = .direct b
    let Sbad : Finset (BitString r) := univ.filter fun s => (P.protos s).run x y = .direct (!b)
    have hdisj : Disjoint Sgood Sbad := by
      rw [disjoint_left]; intro s h1 h2
      have e1' := (mem_filter.mp h1).2
      have e2' := (mem_filter.mp h2).2
      rw [e1'] at e2'; cases b <;> simp at e2'
    have hSbad_le : 4 * r * Sbad.card < 2 ^ r := by
      have hsub : Sbad ⊆ univ.filter fun s => P.evalBranch s x y ≠ b := fun s hs => by
        have h := (mem_filter.mp hs).2
        exact mem_filter.mpr ⟨mem_univ _, by
          simp [CautiousBPPNP1CC.evalBranch_eq, h, CautiousLeafCC.eval_direct]⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card hsub)) hbad
    obtain ⟨hbad_cover, hgood_count⟩ :=
      shift_cover_prob_ge_three_fourths hr Sgood Sbad hdisj hSbad_le
    refine ⟨fun coin => ?_, ?_⟩
    · simp only [ZPPNP1CC.evalBranch_eq, P', Protocol.run_map]
      cases hlf : (P.protos (e1 coin).1).run x y with
      | query U flip =>
        left
        have hok := hcaut (e1 coin).1 (by simp [hlf, CautiousLeafCC.isQuery_query])
        simpa [mapLeaf, CautiousBPPNP1CC.evalBranch_eq, hlf, CautiousLeafCC.eval_direct,
          CautiousLeafCC.eval_query] using hok
      | direct b' =>
        by_cases hbb : b' = b
        · subst hbb
          simp only [mapLeaf]
          cases (shiftUnion b' (e1 coin).2).eval x y <;> simp
        · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
          subst hb'
          have htrue : (shiftUnion (!b) (e1 coin).2).eval x y = true := by
            rw [hshiftUnion_eval]
            obtain ⟨s', hs'⟩ := hbad_cover (e1 coin).2
            exact ⟨s', fun i hi => hs' i (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩
          right; simp [mapLeaf, htrue]
    · have hsub : (univ.filter fun p : BitString r × (Fin (4 * r) → BitString r) =>
          (p.1 ∉ Sgood ∧ p.1 ∉ Sbad) ∨
          (p.1 ∈ Sgood ∧ ∀ s' : BitString r, ∃ i : Fin (4 * r), s' + p.2 i ∈ Sgood)) ⊆
          (univ.filter fun coin : Fin (r + 4 * r * r) → Bool =>
            P'.evalBranch coin x y = some b).map e1.toEmbedding := by
        intro p hp
        refine mem_map.mpr ⟨e1.symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩, e1.apply_symm_apply p⟩
        simp only [ZPPNP1CC.evalBranch_eq, P', Protocol.run_map, e1.apply_symm_apply]
        rcases (mem_filter.mp hp).2 with ⟨hng, hnb⟩ | ⟨hg, hcov⟩
        · cases hlf : (P.protos p.1).run x y with
          | query U flip =>
            have hok := hcaut p.1 (by simp [hlf, CautiousLeafCC.isQuery_query])
            simpa [mapLeaf, CautiousBPPNP1CC.evalBranch_eq, hlf, CautiousLeafCC.eval_direct,
              CautiousLeafCC.eval_query] using hok
          | direct b' =>
            cases b <;> cases b'
            · exact absurd (mem_filter.mpr ⟨mem_univ p.1, hlf⟩) hng
            · exact absurd (mem_filter.mpr ⟨mem_univ p.1, hlf⟩) hnb
            · exact absurd (mem_filter.mpr ⟨mem_univ p.1, hlf⟩) hnb
            · exact absurd (mem_filter.mpr ⟨mem_univ p.1, hlf⟩) hng
        · have hlf : (P.protos p.1).run x y = .direct b := (mem_filter.mp hg).2
          rw [hlf]
          have hfalse : (shiftUnion b p.2).eval x y = false := by
            cases hval : (shiftUnion b p.2).eval x y with
            | false => rfl
            | true =>
              obtain ⟨s', hs'⟩ := (hshiftUnion_eval b p.2 x y).mp hval
              obtain ⟨i, hi⟩ := hcov s'
              exact absurd (mem_filter.mp hi).2 (hs' i)
          simp [mapLeaf, hfalse]
      have hcard_le := card_le_card hsub
      rw [card_map] at hcard_le
      have hnat : 3 * 2 ^ (r + 4 * r * r) ≤
          4 * (univ.filter fun coin : Fin (r + 4 * r * r) → Bool =>
            P'.evalBranch coin x y = some b).card := by
        have hpow : 2 ^ r * (2 ^ r) ^ (4 * r) = 2 ^ (r + 4 * r * r) := by
          rw [← pow_mul, ← pow_add]; ring_nf
        rw [← hpow]
        exact hgood_count.trans (Nat.mul_le_mul_left 4 hcard_le)
      have hreal : (3 : ℝ) * (2 : ℝ) ^ (r + 4 * r * r) ≤
          4 * ((univ.filter fun coin : Fin (r + 4 * r * r) → Bool =>
            P'.evalBranch coin x y = some b).card : ℝ) := by
        exact_mod_cast hnat
      change (3 / 4 : ℝ) * (2 : ℝ) ^ (r + 4 * r * r) ≤ _
      linarith

/-! ### Putting it together: Theorem 1(ii) and Theorem 1(iii) -/

/-- Numeric bound for amplification repetitions: for any `r₀ ≥ 1`, choosing
`t = 12 * (Nat.log 2 r₀ + 10)` satisfies `r = 2 * t * r₀ ≥ 12` and
`(8 / 9)^t * (4 * r) < 1`. -/
private theorem amp_reps_bound (r₀ : ℕ) (hr₀ : 1 ≤ r₀) :
    let t := 12 * (Nat.log 2 r₀ + 10)
    1 ≤ t ∧ 12 ≤ 2 * t * r₀ ∧
    (8 / 9 : ℝ) ^ t * (4 * ((2 * t * r₀ : ℕ) : ℝ)) < 1 := by
  intro t
  have ht : 1 ≤ t := by simp only [t]; omega
  have hr : 12 ≤ 2 * t * r₀ := by
    have : 120 ≤ t := by simp only [t]; omega
    nlinarith
  refine ⟨ht, hr, ?_⟩
  set L := Nat.log 2 r₀ + 10
  have hL : 10 ≤ L := by omega
  have h98 : (4 : ℝ) < (9 / 8 : ℝ) ^ 12 := by norm_num
  have hpow98 : (4 : ℝ) ^ L < (9 / 8 : ℝ) ^ t := by
    have ht_eq : t = 12 * L := rfl
    rw [ht_eq, pow_mul]
    exact pow_lt_pow_left₀ h98 (by positivity) (by omega)
  have hr₀_lt : r₀ < 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r₀
    have hpow : 2 ^ (Nat.log 2 r₀).succ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h96L : 96 * L ≤ 2 ^ L := by
    have haux : ∀ k, 10 ≤ k → 96 * k ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have h96 : 96 ≤ 2 ^ m :=
          le_trans (by decide : 96 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) hm)
        rw [Nat.mul_succ, pow_succ]; omega
    exact haux L hL
  have hprod : 4 * (2 * t * r₀) < 4 ^ L := by
    have h1 : 4 * (2 * t * r₀) = (96 * L) * r₀ := by simp only [t]; ring
    rw [h1]
    have h2 : (96 * L) * r₀ < 2 ^ L * 2 ^ L :=
      Nat.mul_lt_mul_of_le_of_lt h96L hr₀_lt (by positivity)
    have h3 : 2 ^ L * 2 ^ L = 4 ^ L := by rw [← mul_pow]; norm_num
    omega
  have hprodR : (4 * ((2 * t * r₀ : ℕ) : ℝ)) < (4 : ℝ) ^ L := by exact_mod_cast hprod
  have hinv : (8 / 9 : ℝ) ^ t * (9 / 8 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
  have hlt : (8 / 9 : ℝ) ^ t * (4 * ((2 * t * r₀ : ℕ) : ℝ)) < (8 / 9 : ℝ) ^ t * (9 / 8 : ℝ) ^ t :=
    mul_lt_mul_of_pos_left (hprodR.trans hpow98) (by positivity)
  linarith

/-- Helper turning real-valued error bound `(8/9)^t` into `4 * r * bad < 2 ^ r`. -/
private theorem mul_card_bad_lt_two_pow {r t r₀ good bad : ℕ}
    (htot : good + bad = 2 ^ r)
    (hprob : (1 - (8 / 9 : ℝ) ^ t) * (2 : ℝ) ^ r ≤ good)
    (hr : r = 2 * t * r₀)
    (herr : (8 / 9 : ℝ) ^ t * (4 * ((2 * t * r₀ : ℕ) : ℝ)) < 1) :
    4 * r * bad < 2 ^ r := by
  have htotR : (good : ℝ) + (bad : ℝ) = (2 : ℝ) ^ r := by exact_mod_cast htot
  have hbadR : (bad : ℝ) ≤ (8 / 9 : ℝ) ^ t * (2 : ℝ) ^ r := by linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hltR : (4 * (r : ℝ)) * (bad : ℝ) < (2 : ℝ) ^ r := by
    have hmul := mul_le_mul_of_nonneg_left hbadR (by positivity : (0 : ℝ) ≤ 4 * r)
    have h1 : (4 * (r : ℝ)) * ((8 / 9 : ℝ) ^ t * (2 : ℝ) ^ r) =
        ((8 / 9 : ℝ) ^ t * (4 * ((2 * t * r₀ : ℕ) : ℝ))) * (2 : ℝ) ^ r := by
      rw [hr]; ring
    rw [h1] at hmul
    exact lt_of_le_of_lt hmul (by nlinarith)
  exact_mod_cast (by simpa [Nat.cast_mul, Nat.cast_pow] using hltR :
    ((4 * r * bad : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ))

private theorem coeff_bound (r₀ L C : ℕ) (hr₀_pos : 1 ≤ r₀)
    (hC : 2592 * r₀ * L ^ 2 ≤ C) :
    let t := 12 * L
    (1 + 4 * (2 * t * r₀)) * (2 * t) ≤ C ∧ 2 * t * r₀ ≤ C := by
  intro t
  by_cases hL : L = 0
  · subst hL; simp [t]
  · have ht_pos : 1 ≤ t := by omega
    have htr : 1 ≤ t * r₀ := Nat.mul_pos ht_pos hr₀_pos
    have h1 : 1 + 4 * (2 * t * r₀) ≤ 9 * t * r₀ := by
      have : 1 + 8 * (t * r₀) ≤ 9 * (t * r₀) := by omega
      linarith
    have h2 : (1 + 4 * (2 * t * r₀)) * (2 * t) ≤ 18 * t ^ 2 * r₀ := by
      calc (1 + 4 * (2 * t * r₀)) * (2 * t) ≤ (9 * t * r₀) * (2 * t) :=
            Nat.mul_le_mul_right _ h1
        _ = 18 * t ^ 2 * r₀ := by ring
    have h3 : 18 * t ^ 2 * r₀ = 2592 * r₀ * L ^ 2 := by simp only [t]; ring
    have hcoeff : (1 + 4 * (2 * t * r₀)) * (2 * t) ≤ C := by omega
    refine ⟨hcoeff, ?_⟩
    have ht2 : 1 ≤ 2 * t := by omega
    calc 2 * t * r₀ ≤ (1 + 4 * (2 * t * r₀)) * 1 := by omega
      _ ≤ (1 + 4 * (2 * t * r₀)) * (2 * t) := Nat.mul_le_mul_left _ ht2
      _ ≤ C := hcoeff

/-- **Theorem 1(ii)**: For every `n` and every partial Boolean function `f : {0,1}^n → {0,1}`,
`CautiousBPP^{NP[1]dt}(f) ≤ ZPP^{NP[1]dt}(f)` and
`ZPP^{NP[1]dt}(f) ≤ C * CautiousBPP^{NP[1]dt}(f) * log₂ n * (log₂ log₂ n + 1)²`. -/
theorem theorem1_dt {n : ℕ} (f : PartialBoolFun (Fin n → Bool)) :
    cautiousBPPNP1DT f ≤ zppNP1DT f ∧
    zppNP1DT f ≤
      (3000 * (Nat.log 2 (72 * (n + 1)) + 2) *
        (Nat.log 2 (Nat.log 2 (72 * (n + 1)) + 2) + 10) ^ 2 : ℕ) * cautiousBPPNP1DT f := by
  refine ⟨cautiousBPPNP1DT_le_zppNP1DT f, ?_⟩
  set C : ℕ := 3000 * (Nat.log 2 (72 * (n + 1)) + 2) *
    (Nat.log 2 (Nat.log 2 (72 * (n + 1)) + 2) + 10) ^ 2
  have hC_pos : 0 < C := by positivity
  by_cases hne : Nonempty { T : CautiousBPPNP1DT n // T.Solves (3 / 4) f }
  · have : Nonempty { T : CautiousBPPNP1DT n // T.Solves (3 / 4) f } := hne
    set r₀ := Nat.clog 2 (72 * (n + 1))
    set L := Nat.log 2 r₀ + 10
    set t := 12 * L
    have hr₀_pos : 1 ≤ r₀ := Nat.clog_pos (by norm_num) (by omega)
    have hr₀_le : r₀ ≤ Nat.log 2 (72 * (n + 1)) + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have hL_le : L ≤ Nat.log 2 (Nat.log 2 (72 * (n + 1)) + 2) + 10 := by
      have : Nat.log 2 r₀ ≤ Nat.log 2 (Nat.log 2 (72 * (n + 1)) + 2) :=
        Nat.log_mono_right (by omega)
      omega
    have hC_ge : 2592 * r₀ * L ^ 2 ≤ C :=
      Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (by omega)) (Nat.pow_le_pow_left hL_le 2)
    have hcoeff : (1 + 4 * (2 * t * r₀)) * (2 * t) ≤ C := (coeff_bound r₀ L C hr₀_pos hC_ge).1
    rw [cautiousBPPNP1DT_eq, cautiousBPPNP1DTWith_eq, ENat.mul_iInf]
    refine le_iInf fun ⟨T, hT⟩ => ?_
    obtain ⟨T1, hr1, hd1, hw1, hT1⟩ := cautiousBPPNP1DT_sparsify T hT
    obtain ⟨ht_pos, hr_ge12, herr_lt⟩ := amp_reps_bound r₀ hr₀_pos
    have h23 : (2 / 3 : ℝ) = 1 / 2 + 1 / 6 := by norm_num
    rw [h23] at hT1
    obtain ⟨T2, hr2, hd2, hw2, hT2⟩ :=
      cautiousBPPNP1DT_amplify (ε := 1 / 6) (by norm_num) (by norm_num) T1 hT1 t ht_pos
    have h89 : (1 - 4 * (1 / 6 : ℝ) ^ 2) = 8 / 9 := by norm_num
    rw [h89] at hT2
    have hT2r : T2.r = 2 * t * r₀ := by rw [hr2, hr1]
    have hT2_err : ∀ z b, f z = some b →
        (∀ s, ((T2.trees s).eval z).isQuery = true → T2.evalBranch s z = b) ∧
        4 * T2.r * (univ.filter fun s => T2.evalBranch s z ≠ b).card < 2 ^ T2.r := by
      intro z b hfz
      obtain ⟨hc, hp⟩ := hT2 z b hfz
      refine ⟨hc, mul_card_bad_lt_two_pow ?_ hp hT2r herr_lt⟩
      exact (card_filter_add_card_filter_not (s := univ)
        (fun s : Fin T2.r → Bool => T2.evalBranch s z = b)).trans (by simp)
    have hr2_ge : 12 ≤ T2.r := by rw [hT2r]; exact hr_ge12
    obtain ⟨T3, hd3, hw3, hT3⟩ := cautiousToZPP_DT T2 hr2_ge hT2_err
    refine (zppNP1DT_le_cost hT3).trans ?_
    have hcost : T3.cost ≤ C * T.cost := by
      have hd2' : T2.maxDepth ≤ 2 * t * T.maxDepth := hd2.trans (Nat.mul_le_mul_left _ hd1)
      have hw2' : T2.maxWidth ≤ T.maxWidth := hw2.trans hw1
      have h3 : T3.cost ≤ (1 + 4 * T2.r) * T2.maxDepth + T2.maxWidth := by
        rw [ZPPNP1DT.cost_eq]
        have : max T2.maxWidth (4 * T2.r * T2.maxDepth) ≤ T2.maxWidth + 4 * T2.r * T2.maxDepth :=
          max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        linarith
      have hTcost : T.cost = T.maxDepth + T.maxWidth := rfl
      rw [hT2r] at h3
      calc T3.cost ≤ (1 + 4 * (2 * t * r₀)) * T2.maxDepth + T2.maxWidth := h3
        _ ≤ (1 + 4 * (2 * t * r₀)) * (2 * t * T.maxDepth) + T.maxWidth :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hd2') hw2'
        _ = ((1 + 4 * (2 * t * r₀)) * (2 * t)) * T.maxDepth + T.maxWidth := by
          rw [← Nat.mul_assoc]
        _ ≤ C * T.maxDepth + C * T.maxWidth :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hcoeff) (Nat.le_mul_of_pos_left _ hC_pos)
        _ = C * (T.maxDepth + T.maxWidth) := (Nat.mul_add _ _ _).symm
        _ = C * T.cost := by rw [hTcost]
    exact_mod_cast hcost
  · have : IsEmpty { T : CautiousBPPNP1DT n // T.Solves (3 / 4) f } := not_nonempty_iff.mp hne
    have htop : cautiousBPPNP1DT f = ⊤ := by
      rw [cautiousBPPNP1DT_eq, cautiousBPPNP1DTWith_eq, iInf_of_empty]
    rw [htop, ENat.mul_top (by exact_mod_cast hC_pos.ne')]
    exact le_top

/-- **Theorem 1(iii)**: For finite domains `X × Y` with `|X| * |Y| ≤ 2^N` and every partial
two-party function `F : X × Y → {0,1}`,
`CautiousBPP^{NP[1]cc}(F) ≤ ZPP^{NP[1]cc}(F)` and
`ZPP^{NP[1]cc}(F) ≤ O((CautiousBPP^{NP[1]cc}(F) + 1) * log N * (log log N)^2)`. -/
theorem theorem1_cc {X Y : Type*} [Fintype X] [Fintype Y]
    (F : PartialTwoPartyFun X Y) {N : ℕ}
    (hN : (Fintype.card X : ℝ) * Fintype.card Y ≤ (2 : ℝ) ^ N) :
    cautiousBPPNP1CC F ≤ zppNP1CC F ∧
    zppNP1CC F ≤
      (3000 * (Nat.log 2 (72 * (N + 1)) + 2) *
        (Nat.log 2 (Nat.log 2 (72 * (N + 1)) + 2) + 10) ^ 2 : ℕ) *
        (cautiousBPPNP1CC F + 1) := by
  refine ⟨cautiousBPPNP1CC_le_zppNP1CC F, ?_⟩
  set C : ℕ := 3000 * (Nat.log 2 (72 * (N + 1)) + 2) *
    (Nat.log 2 (Nat.log 2 (72 * (N + 1)) + 2) + 10) ^ 2
  have hC_pos : 0 < C := by positivity
  by_cases hne : Nonempty { P : CautiousBPPNP1CC X Y // P.Solves (3 / 4) F }
  · have : Nonempty { P : CautiousBPPNP1CC X Y // P.Solves (3 / 4) F } := hne
    set r₀ := Nat.clog 2 (72 * (N + 1))
    set L := Nat.log 2 r₀ + 10
    set t := 12 * L
    have hr₀_pos : 1 ≤ r₀ := Nat.clog_pos (by norm_num) (by omega)
    have hr₀_le : r₀ ≤ Nat.log 2 (72 * (N + 1)) + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have hL_le : L ≤ Nat.log 2 (Nat.log 2 (72 * (N + 1)) + 2) + 10 := by
      have : Nat.log 2 r₀ ≤ Nat.log 2 (Nat.log 2 (72 * (N + 1)) + 2) :=
        Nat.log_mono_right (by omega)
      omega
    have hC_ge : 2592 * r₀ * L ^ 2 ≤ C :=
      Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (by omega)) (Nat.pow_le_pow_left hL_le 2)
    obtain ⟨hcoeff, hP2r_le⟩ := coeff_bound r₀ L C hr₀_pos hC_ge
    rw [cautiousBPPNP1CC_eq, cautiousBPPNP1CCWith_eq, ENat.iInf_add, ENat.mul_iInf]
    refine le_iInf fun ⟨P, hP⟩ => ?_
    obtain ⟨P1, hr1, hd1, hk1, hP1⟩ := cautiousBPPNP1CC_sparsify P hP hN
    obtain ⟨ht_pos, hr_ge12, herr_lt⟩ := amp_reps_bound r₀ hr₀_pos
    have h23 : (2 / 3 : ℝ) = 1 / 2 + 1 / 6 := by norm_num
    rw [h23] at hP1
    obtain ⟨P2, hr2, hd2, hk2, hP2⟩ :=
      cautiousBPPNP1CC_amplify (ε := 1 / 6) (by norm_num) (by norm_num) P1 hP1 t ht_pos
    have h89 : (1 - 4 * (1 / 6 : ℝ) ^ 2) = 8 / 9 := by norm_num
    rw [h89] at hP2
    have hP2r : P2.r = 2 * t * r₀ := by rw [hr2, hr1]
    have hP2_err : ∀ x y b, F x y = some b →
        (∀ s, ((P2.protos s).run x y).isQuery = true → P2.evalBranch s x y = b) ∧
        4 * P2.r * (univ.filter fun s => P2.evalBranch s x y ≠ b).card < 2 ^ P2.r := by
      intro x y b hF
      obtain ⟨hc, hp⟩ := hP2 x y b hF
      refine ⟨hc, mul_card_bad_lt_two_pow ?_ hp hP2r herr_lt⟩
      exact (card_filter_add_card_filter_not (s := univ)
        (fun s : Fin P2.r → Bool => P2.evalBranch s x y = b)).trans (by simp)
    have hr2_ge : 12 ≤ P2.r := by rw [hP2r]; exact hr_ge12
    obtain ⟨P3, hd3, hk3, hP3⟩ := cautiousToZPP_CC P2 hr2_ge hP2_err
    refine (zppNP1CC_le_cost hP3).trans ?_
    have hcost : P3.cost ≤ C * (P.cost + 1) := by
      have hd2' : P2.maxDepth ≤ 2 * t * P.maxDepth := hd2.trans (Nat.mul_le_mul_left _ hd1)
      have hk2' : P2.maxK ≤ P.maxK := hk2.trans hk1
      have h3 : P3.cost ≤ (1 + 4 * P2.r) * P2.maxDepth + P2.maxK + P2.r := by
        rw [ZPPNP1CC.cost_eq]
        have : max P2.maxK (P2.r + 4 * P2.r * P2.maxDepth) ≤
            P2.maxK + (P2.r + 4 * P2.r * P2.maxDepth) :=
          max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        linarith
      have hPcost : P.cost = P.maxDepth + P.maxK := rfl
      rw [hP2r] at h3
      calc P3.cost ≤ (1 + 4 * (2 * t * r₀)) * P2.maxDepth + P2.maxK + 2 * t * r₀ := h3
        _ ≤ (1 + 4 * (2 * t * r₀)) * (2 * t * P.maxDepth) + P.maxK + 2 * t * r₀ :=
          Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hd2') hk2') _
        _ = ((1 + 4 * (2 * t * r₀)) * (2 * t)) * P.maxDepth + P.maxK + 2 * t * r₀ := by
          rw [← Nat.mul_assoc]
        _ ≤ C * P.maxDepth + C * P.maxK + C :=
          Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_right _ hcoeff) (Nat.le_mul_of_pos_left _ hC_pos))
            hP2r_le
        _ = C * (P.maxDepth + P.maxK + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        _ = C * (P.cost + 1) := by rw [hPcost]
    exact_mod_cast hcost
  · have : IsEmpty { P : CautiousBPPNP1CC X Y // P.Solves (3 / 4) F } := not_nonempty_iff.mp hne
    have htop : cautiousBPPNP1CC F = ⊤ := by
      rw [cautiousBPPNP1CC_eq, cautiousBPPNP1CCWith_eq, iInf_of_empty]
    rw [htop, top_add, ENat.mul_top (by exact_mod_cast hC_pos.ne')]
    exact le_top

end Papers.lipics_stacs_2019_59
