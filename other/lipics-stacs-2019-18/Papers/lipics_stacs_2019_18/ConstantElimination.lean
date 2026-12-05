module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_18.StructuredDNNF

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Constant Elimination for Complete Structured DNNFs (Section 4.3, Lemma 4)

This module formalizes Section 4.3 (**Lemma 4**) of `lipics-stacs-2019-18`:
eliminating all unlabeled constant leaves `.constLeaf` from a `CompleteStructuredDNNF`
(whenever `2 ≤ D.vtree.vars.card`) while preserving evaluation semantics, determinism,
the underlying variable set `vtree.vars`, and the width bound `width ≤ D.width`.

We perform a clean bottom-up 3-way structural recursion over `StructuredLayers` returning
either:
- a purely constant tuple (`.isConst`, when `vars = ∅`),
- a unary function of a single variable (`.isUnary x`, when `vars = {x}`), or
- a constant-free (`IsNonExtended`) valid `StructuredLayers` (`.isReal T' L'`, when `2 ≤ |vars|`).
-/

public section

namespace Papers.lipics_stacs_2019_18

section ConstantElimination

private def twoLitLeaf {ι : Type*} (x : ι) : StructuredLayers ι (.leaf x) 2 :=
  .leaf x 2 (fun i => decide (i.val = 1))

private def boolToFin2 (b : Bool) : Fin 2 :=
  if b then 1 else 0

private theorem eval_twoLitLeaf {ι : Type*} (x : ι) (σ : ι → Bool) (b : Bool) :
    (twoLitLeaf x).eval σ (boolToFin2 b) = (σ x == b) := by
  cases b <;> simp [twoLitLeaf, boolToFin2]

private theorem eval_twoLitLeaf_eq {ι : Type*} (x : ι) (σ : ι → Bool) (i : Fin 2) :
    (twoLitLeaf x).eval σ i = true ↔ σ x = decide (i.val = 1) := by
  fin_cases i <;> simp [twoLitLeaf]

private def prodBoolEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (m * 2) :=
  finProdFinEquiv

private def prodBool4Equiv (m : ℕ) : Fin m × (Fin 2 × Fin 2) ≃ Fin (m * 4) :=
  (Equiv.prodCongrRight (fun _ => finProdFinEquiv)).trans finProdFinEquiv

private inductive ElimData (ι : Type*) (n : ℕ) : Type _
  | isConst (val : Fin n → Bool)
  | isUnary (x : ι) (fn : Bool → Fin n → Bool)
  | isReal (T' : ExtVtree ι) (L' : StructuredLayers ι T' n)

private def ElimData.Valid {ι : Type*} [DecidableEq ι] {T : ExtVtree ι} {n : ℕ}
    (L : StructuredLayers ι T n) : ElimData ι n → Prop
  | .isConst val => T.vars = ∅ ∧ ∀ σ g, L.eval σ g = val g
  | .isUnary x fn => T.vars = {x} ∧ ∀ σ g, L.eval σ g = fn (σ x) g
  | .isReal T' L' =>
    T'.IsNonExtended ∧ T'.IsValid ∧ T'.vars = T.vars ∧
    2 ≤ T'.vars.card ∧ L'.width ≤ L.width ∧
    (∀ σ g, L'.eval σ g = L.eval σ g) ∧
    (L.IsDeterministic → L'.IsDeterministic)

private theorem fin2_eq_of_decide_eq {a b : Fin 2}
    (h : decide (a.val = 1) = decide (b.val = 1)) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

private def mergeConstRight {ι : Type*}
    {nl nr : ℕ} (numOr numAnd : ℕ)
    (andIn : Fin numAnd → Fin nl × Fin nr)
    (orIn : Fin numOr → Finset (Fin numAnd))
    (TL' : ExtVtree ι) (L' : StructuredLayers ι TL' nl) (cR : Fin nr → Bool) :
    ElimData ι numOr :=
  match TL', L' with
  | .node lS rS, .node leftS rightS _ numAndL andInL orInL =>
    let orIn' : Fin numOr → Finset (Fin numAndL) := fun g =>
      (orIn g).biUnion fun a => if cR (andIn a).2 then orInL (andIn a).1 else ∅
    .isReal (.node lS rS) (.node leftS rightS numOr numAndL andInL orIn')
  | _, _ => .isConst (fun _ => false)

private def mergeConstLeft {ι : Type*}
    {nl nr : ℕ} (numOr numAnd : ℕ)
    (andIn : Fin numAnd → Fin nl × Fin nr)
    (orIn : Fin numOr → Finset (Fin numAnd))
    (cL : Fin nl → Bool) (TR' : ExtVtree ι) (R' : StructuredLayers ι TR' nr) :
    ElimData ι numOr :=
  match TR', R' with
  | .node lS rS, .node leftS rightS _ numAndR andInR orInR =>
    let orIn' : Fin numOr → Finset (Fin numAndR) := fun g =>
      (orIn g).biUnion fun a => if cL (andIn a).1 then orInR (andIn a).2 else ∅
    .isReal (.node lS rS) (.node leftS rightS numOr numAndR andInR orIn')
  | _, _ => .isConst (fun _ => false)

private def combineElimNode {ι : Type*}
    {nl nr : ℕ} (numOr numAnd : ℕ)
    (andIn : Fin numAnd → Fin nl × Fin nr)
    (orIn : Fin numOr → Finset (Fin numAnd)) :
    ElimData ι nl → ElimData ι nr → ElimData ι numOr
  | .isConst cL, .isConst cR =>
    .isConst (fun g => decide (∃ a ∈ orIn g, cL (andIn a).1 = true ∧ cR (andIn a).2 = true))
  | .isConst cL, .isUnary y fR =>
    .isUnary y (fun b g =>
      decide (∃ a ∈ orIn g, cL (andIn a).1 = true ∧ fR b (andIn a).2 = true))
  | .isUnary x fL, .isConst cR =>
    .isUnary x (fun b g =>
      decide (∃ a ∈ orIn g, fL b (andIn a).1 = true ∧ cR (andIn a).2 = true))
  | .isUnary x fL, .isUnary y fR =>
    let lx := twoLitLeaf x
    let ry := twoLitLeaf y
    let andIn' : Fin (numAnd * 4) → Fin 2 × Fin 2 := fun k => (prodBool4Equiv numAnd).symm k |>.2
    let orIn' : Fin numOr → Finset (Fin (numAnd * 4)) := fun g =>
      Finset.univ.filter fun k =>
        let p := (prodBool4Equiv numAnd).symm k
        p.1 ∈ orIn g ∧ fL (decide (p.2.1.val = 1)) (andIn p.1).1 = true ∧
          fR (decide (p.2.2.val = 1)) (andIn p.1).2 = true
    .isReal (.node (.leaf x) (.leaf y)) (.node lx ry numOr (numAnd * 4) andIn' orIn')
  | .isReal TL' L', .isConst cR => mergeConstRight numOr numAnd andIn orIn TL' L' cR
  | .isConst cL, .isReal TR' R' => mergeConstLeft numOr numAnd andIn orIn cL TR' R'
  | .isReal TL' L', .isUnary y fR =>
    let ry := twoLitLeaf y
    let andIn' : Fin (numAnd * 2) → Fin nl × Fin 2 := fun k =>
      let p := (prodBoolEquiv numAnd).symm k
      ((andIn p.1).1, p.2)
    let orIn' : Fin numOr → Finset (Fin (numAnd * 2)) := fun g =>
      Finset.univ.filter fun k =>
        let p := (prodBoolEquiv numAnd).symm k
        p.1 ∈ orIn g ∧ fR (decide (p.2.val = 1)) (andIn p.1).2 = true
    .isReal (.node TL' (.leaf y)) (.node L' ry numOr (numAnd * 2) andIn' orIn')
  | .isUnary x fL, .isReal TR' R' =>
    let lx := twoLitLeaf x
    let andIn' : Fin (numAnd * 2) → Fin 2 × Fin nr := fun k =>
      let p := (prodBoolEquiv numAnd).symm k
      (p.2, (andIn p.1).2)
    let orIn' : Fin numOr → Finset (Fin (numAnd * 2)) := fun g =>
      Finset.univ.filter fun k =>
        let p := (prodBoolEquiv numAnd).symm k
        p.1 ∈ orIn g ∧ fL (decide (p.2.val = 1)) (andIn p.1).1 = true
    .isReal (.node (.leaf x) TR') (.node lx R' numOr (numAnd * 2) andIn' orIn')
  | .isReal TL' L', .isReal TR' R' =>
    .isReal (.node TL' TR') (.node L' R' numOr numAnd andIn orIn)

private def elimBot {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) → ElimData ι n
  | _, _, .leaf x _ lit => .isUnary x (fun b g => b == lit g)
  | _, _, .constLeaf _ val => .isConst val
  | _, _, .node left right numOr numAnd andIn orIn =>
    combineElimNode numOr numAnd andIn orIn (elimBot left) (elimBot right)

private theorem elimBot_valid {ι : Type*} [DecidableEq ι] :
    {T : ExtVtree ι} → (hval : T.IsValid) → {n : ℕ} → (L : StructuredLayers ι T n) →
    (elimBot L).Valid L
  | .leaf x, _, n, .leaf _ _ lit => by
    refine ⟨rfl, fun σ g => rfl⟩
  | .constLeaf, _, n, .constLeaf _ val => by
    refine ⟨rfl, fun σ g => rfl⟩
  | .node l r, ⟨hvl, hvr, hdisj⟩, numOr, .node left right _ numAnd andIn orIn => by
    have ihL := elimBot_valid hvl left
    have ihR := elimBot_valid hvr right
    dsimp only [elimBot]
    cases hEL : elimBot left <;> cases hER : elimBot right <;>
      simp only [hEL] at ihL <;> simp only [hER] at ihR
    · -- isConst, isConst
      obtain ⟨hvarsL, hevL⟩ := ihL
      obtain ⟨hvarsR, hevR⟩ := ihR
      refine ⟨by simp [hvarsL, hvarsR], fun σ g => ?_⟩
      rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff]
      simp [hevL, hevR]
    · -- isConst, isUnary
      obtain ⟨hvarsL, hevL⟩ := ihL
      obtain ⟨hvarsR, hevR⟩ := ihR
      refine ⟨by simp [hvarsL, hvarsR], fun σ g => ?_⟩
      rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff]
      simp [hevL, hevR]
    · -- isConst, isReal
      obtain ⟨hvarsL, hevL⟩ := ihL
      rename_i TR' R'
      obtain ⟨hneR, hvalR, hvarsR, hcardR, hwR, hevR, hdetR⟩ := ihR
      cases TR' with
      | leaf y => simp at hcardR
      | constLeaf => simp at hcardR
      | node lS rS =>
        cases R' with
        | node leftS rightS numOrR numAndR andInR orInR =>
          obtain ⟨hneLS, hneRS⟩ := hneR
          obtain ⟨hvalLS, hvalRS, hdisjS⟩ := hvalR
          dsimp only [combineElimNode, mergeConstLeft, ElimData.Valid]
          refine ⟨⟨hneLS, hneRS⟩, ⟨hvalLS, hvalRS, hdisjS⟩,
            by simpa [hvarsL] using hvarsR, hcardR, ?_, ?_, ?_⟩
          · exact max_le (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans hwR (le_trans (le_max_right _ _) (le_max_right _ _))))
          · intro σ g
            rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff, StructuredLayers.eval_node_iff]
            simp only [Finset.mem_biUnion]
            constructor
            · rintro ⟨b, ⟨a, ha, hif⟩, hls, hrs⟩
              split_ifs at hif with hcL
              · refine ⟨a, ha, ?_, ?_⟩
                · rw [hevL]; exact hcL
                · rw [← hevR, StructuredLayers.eval_node_iff]
                  exact ⟨b, hif, hls, hrs⟩
              · simp at hif
            · rintro ⟨a, ha, hl, hr⟩
              rw [hevL] at hl
              rw [← hevR, StructuredLayers.eval_node_iff] at hr
              obtain ⟨b, hb, hls, hrs⟩ := hr
              exact ⟨b, ⟨a, ha, by simp [hl, hb]⟩, hls, hrs⟩
          · intro hdet
            obtain ⟨hdl, hdr, hdnode⟩ := hdet
            obtain ⟨hdlS, hdrS, hdnodeS⟩ := hdetR hdr
            refine ⟨hdlS, hdrS, fun g b₁ b₂ hb₁ hb₂ hne σ ⟨hls1, hrs1, hls2, hrs2⟩ => ?_⟩
            simp only [Finset.mem_biUnion] at hb₁ hb₂
            obtain ⟨a₁, ha₁, hif1⟩ := hb₁
            obtain ⟨a₂, ha₂, hif2⟩ := hb₂
            split_ifs at hif1 with hc1
            · split_ifs at hif2 with hc2
              · by_cases haeq : a₁ = a₂
                · subst haeq
                  exact hdnodeS (andIn a₁).2 b₁ b₂ hif1 hif2 hne σ ⟨hls1, hrs1, hls2, hrs2⟩
                · have hL1 : left.eval σ (andIn a₁).1 = true := (hevL σ _).trans hc1
                  have hL2 : left.eval σ (andIn a₂).1 = true := (hevL σ _).trans hc2
                  have hR1 : right.eval σ (andIn a₁).2 = true := by
                    rw [← hevR, StructuredLayers.eval_node_iff]
                    exact ⟨b₁, hif1, hls1, hrs1⟩
                  have hR2 : right.eval σ (andIn a₂).2 = true := by
                    rw [← hevR, StructuredLayers.eval_node_iff]
                    exact ⟨b₂, hif2, hls2, hrs2⟩
                  exact hdnode g a₁ a₂ ha₁ ha₂ haeq σ ⟨hL1, hR1, hL2, hR2⟩
              · simp at hif2
            · simp at hif1
    · -- isUnary, isConst
      obtain ⟨hvarsL, hevL⟩ := ihL
      obtain ⟨hvarsR, hevR⟩ := ihR
      refine ⟨by simp [hvarsL, hvarsR], fun σ g => ?_⟩
      rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff]
      simp [hevL, hevR]
    · -- isUnary, isUnary
      rename_i x fnL y fnR
      obtain ⟨hvarsL, hevL⟩ := ihL
      obtain ⟨hvarsR, hevR⟩ := ihR
      have hxy : x ≠ y := by
        intro heq
        subst heq
        rw [hvarsL, hvarsR, Finset.disjoint_singleton] at hdisj
        exact hdisj rfl
      refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, by simp [hxy]⟩,
        by simp [hvarsL, hvarsR],
        by simp [Finset.card_pair hxy],
        max_le (le_max_left _ _) (max_le (Nat.zero_le _) (Nat.zero_le _)), ?_, ?_⟩
      · intro σ g
        rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff, StructuredLayers.eval_node_iff]
        constructor
        · rintro ⟨k, hk, hxk, hyk⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [eval_twoLitLeaf_eq] at hxk hyk
          refine ⟨(prodBool4Equiv numAnd).symm k |>.1, hk.1, ?_, ?_⟩
          · rw [hevL, hxk]; exact hk.2.1
          · rw [hevR, hyk]; exact hk.2.2
        · rintro ⟨a, ha, hl, hr⟩
          rw [hevL] at hl
          rw [hevR] at hr
          let bx := boolToFin2 (σ x)
          let by_ := boolToFin2 (σ y)
          have hbx : decide (bx.val = 1) = σ x := by
            cases hσ : σ x <;> simp [bx, boolToFin2, hσ]
          have hby : decide (by_.val = 1) = σ y := by
            cases hσ : σ y <;> simp [by_, boolToFin2, hσ]
          refine ⟨prodBool4Equiv numAnd (a, bx, by_), ?_, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
            exact ⟨ha, hbx ▸ hl, hby ▸ hr⟩
          · simp only [Equiv.symm_apply_apply, eval_twoLitLeaf_eq, hbx]
          · simp only [Equiv.symm_apply_apply, eval_twoLitLeaf_eq, hby]
      · intro hdet
        obtain ⟨_, _, hdnode⟩ := hdet
        refine ⟨trivial, trivial, fun g k₁ k₂ hk₁ hk₂ hne σ ⟨hx1, hy1, hx2, hy2⟩ => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        rw [eval_twoLitLeaf_eq] at hx1 hy1 hx2 hy2
        dsimp only at hx1 hy1 hx2 hy2
        set p₁ := (prodBool4Equiv numAnd).symm k₁
        set p₂ := (prodBool4Equiv numAnd).symm k₂
        have hp21 : p₁.2.1 = p₂.2.1 :=
          fin2_eq_of_decide_eq (hx1.symm.trans hx2)
        have hp22 : p₁.2.2 = p₂.2.2 :=
          fin2_eq_of_decide_eq (hy1.symm.trans hy2)
        have hpa : p₁.1 ≠ p₂.1 := by
          intro heq
          apply hne
          apply (prodBool4Equiv numAnd).symm.injective
          exact Prod.ext heq (Prod.ext hp21 hp22)
        have hL1 : left.eval σ (andIn p₁.1).1 = true := by
          rw [hevL, hx1]; exact hk₁.2.1
        have hR1 : right.eval σ (andIn p₁.1).2 = true := by
          rw [hevR, hy1]; exact hk₁.2.2
        have hL2 : left.eval σ (andIn p₂.1).1 = true := by
          rw [hevL, hx2]; exact hk₂.2.1
        have hR2 : right.eval σ (andIn p₂.1).2 = true := by
          rw [hevR, hy2]; exact hk₂.2.2
        exact hdnode g p₁.1 p₂.1 hk₁.1 hk₂.1 hpa σ ⟨hL1, hR1, hL2, hR2⟩
    · -- isUnary, isReal
      rename_i x fnL TR' R'
      obtain ⟨hvarsL, hevL⟩ := ihL
      obtain ⟨hneR, hvalR, hvarsR, hcardR, hwR, hevR, hdetR⟩ := ihR
      have hdisj' : Disjoint (ExtVtree.leaf x).vars TR'.vars := by
        rw [ExtVtree.vars_leaf, ← hvarsL, hvarsR]
        exact hdisj
      refine ⟨⟨trivial, hneR⟩, ⟨trivial, hvalR, hdisj'⟩,
        by simp [hvarsL, hvarsR],
        by
          simp only [ExtVtree.vars_leaf, ExtVtree.vars_node]
          exact le_trans hcardR (Finset.card_le_card Finset.subset_union_right),
        max_le (le_max_left _ _) (max_le (Nat.zero_le _)
          (le_trans hwR (le_trans (le_max_right _ _) (le_max_right _ _)))),
        ?_, ?_⟩
      · intro σ g
        rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff, StructuredLayers.eval_node_iff]
        constructor
        · rintro ⟨k, hk, hx, hr⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [eval_twoLitLeaf_eq] at hx
          dsimp only at hx hr
          refine ⟨(prodBoolEquiv numAnd).symm k |>.1, hk.1, ?_, ?_⟩
          · rw [hevL, hx]; exact hk.2
          · rw [← hevR]; exact hr
        · rintro ⟨a, ha, hl, hr⟩
          rw [hevL] at hl
          let bx := boolToFin2 (σ x)
          have hbx : decide (bx.val = 1) = σ x := by
            cases hσ : σ x <;> simp [bx, boolToFin2, hσ]
          refine ⟨prodBoolEquiv numAnd (a, bx), ?_, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
            exact ⟨ha, hbx ▸ hl⟩
          · simp only [Equiv.symm_apply_apply, eval_twoLitLeaf_eq, hbx]
          · simp only [Equiv.symm_apply_apply]; rw [hevR]; exact hr
      · intro hdet
        obtain ⟨_, hdr, hdnode⟩ := hdet
        refine ⟨trivial, hdetR hdr, fun g k₁ k₂ hk₁ hk₂ hne σ ⟨hx1, hr1, hx2, hr2⟩ => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        rw [eval_twoLitLeaf_eq] at hx1 hx2
        dsimp only at hx1 hr1 hx2 hr2
        set p₁ := (prodBoolEquiv numAnd).symm k₁
        set p₂ := (prodBoolEquiv numAnd).symm k₂
        have hp2 : p₁.2 = p₂.2 :=
          fin2_eq_of_decide_eq (hx1.symm.trans hx2)
        have hpa : p₁.1 ≠ p₂.1 := by
          intro heq
          apply hne
          apply (prodBoolEquiv numAnd).symm.injective
          exact Prod.ext heq hp2
        have hL1 : left.eval σ (andIn p₁.1).1 = true := by
          rw [hevL, hx1]; exact hk₁.2
        have hL2 : left.eval σ (andIn p₂.1).1 = true := by
          rw [hevL, hx2]; exact hk₂.2
        have hR1 : right.eval σ (andIn p₁.1).2 = true := by rw [← hevR]; exact hr1
        have hR2 : right.eval σ (andIn p₂.1).2 = true := by rw [← hevR]; exact hr2
        exact hdnode g p₁.1 p₂.1 hk₁.1 hk₂.1 hpa σ ⟨hL1, hR1, hL2, hR2⟩
    · -- isReal, isConst
      rename_i TL' L' cR
      obtain ⟨hneL, hvalL, hvarsL, hcardL, hwL, hevL, hdetL⟩ := ihL
      obtain ⟨hvarsR, hevR⟩ := ihR
      cases TL' with
      | leaf x => simp at hcardL
      | constLeaf => simp at hcardL
      | node lS rS =>
        cases L' with
        | node leftS rightS numOrL numAndL andInL orInL =>
          obtain ⟨hneLS, hneRS⟩ := hneL
          obtain ⟨hvalLS, hvalRS, hdisjS⟩ := hvalL
          dsimp only [combineElimNode, mergeConstRight, ElimData.Valid]
          refine ⟨⟨hneLS, hneRS⟩, ⟨hvalLS, hvalRS, hdisjS⟩,
            by simpa [hvarsR] using hvarsL, hcardL, ?_, ?_, ?_⟩
          · exact max_le (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans hwL (le_trans (le_max_left _ _) (le_max_right _ _))))
          · intro σ g
            rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff, StructuredLayers.eval_node_iff]
            simp only [Finset.mem_biUnion]
            constructor
            · rintro ⟨b, ⟨a, ha, hif⟩, hls, hrs⟩
              split_ifs at hif with hcR
              · refine ⟨a, ha, ?_, ?_⟩
                · rw [← hevL, StructuredLayers.eval_node_iff]
                  exact ⟨b, hif, hls, hrs⟩
                · rw [hevR]; exact hcR
              · simp at hif
            · rintro ⟨a, ha, hl, hr⟩
              rw [hevR] at hr
              rw [← hevL, StructuredLayers.eval_node_iff] at hl
              obtain ⟨b, hb, hls, hrs⟩ := hl
              exact ⟨b, ⟨a, ha, by simp [hr, hb]⟩, hls, hrs⟩
          · intro hdet
            obtain ⟨hdl, _, hdnode⟩ := hdet
            obtain ⟨hdlS, hdrS, hdnodeS⟩ := hdetL hdl
            refine ⟨hdlS, hdrS, fun g b₁ b₂ hb₁ hb₂ hne σ ⟨hls1, hrs1, hls2, hrs2⟩ => ?_⟩
            simp only [Finset.mem_biUnion] at hb₁ hb₂
            obtain ⟨a₁, ha₁, hif1⟩ := hb₁
            obtain ⟨a₂, ha₂, hif2⟩ := hb₂
            split_ifs at hif1 with hc1
            · split_ifs at hif2 with hc2
              · by_cases haeq : a₁ = a₂
                · subst haeq
                  exact hdnodeS (andIn a₁).1 b₁ b₂ hif1 hif2 hne σ ⟨hls1, hrs1, hls2, hrs2⟩
                · have hR1 : right.eval σ (andIn a₁).2 = true := (hevR σ _).trans hc1
                  have hR2 : right.eval σ (andIn a₂).2 = true := (hevR σ _).trans hc2
                  have hL1 : left.eval σ (andIn a₁).1 = true := by
                    rw [← hevL, StructuredLayers.eval_node_iff]
                    exact ⟨b₁, hif1, hls1, hrs1⟩
                  have hL2 : left.eval σ (andIn a₂).1 = true := by
                    rw [← hevL, StructuredLayers.eval_node_iff]
                    exact ⟨b₂, hif2, hls2, hrs2⟩
                  exact hdnode g a₁ a₂ ha₁ ha₂ haeq σ ⟨hL1, hR1, hL2, hR2⟩
              · simp at hif2
            · simp at hif1
    · -- isReal, isUnary
      rename_i TL' L' y fnR
      obtain ⟨hneL, hvalL, hvarsL, hcardL, hwL, hevL, hdetL⟩ := ihL
      obtain ⟨hvarsR, hevR⟩ := ihR
      have hdisj' : Disjoint TL'.vars (ExtVtree.leaf y).vars := by
        rw [ExtVtree.vars_leaf, hvarsL, ← hvarsR]
        exact hdisj
      refine ⟨⟨hneL, trivial⟩, ⟨hvalL, trivial, hdisj'⟩,
        by simp [hvarsL, hvarsR],
        by
          simp only [ExtVtree.vars_leaf, ExtVtree.vars_node]
          exact le_trans hcardL (Finset.card_le_card Finset.subset_union_left),
        max_le (le_max_left _ _) (max_le
          (le_trans hwL (le_trans (le_max_left _ _) (le_max_right _ _))) (Nat.zero_le _)),
        ?_, ?_⟩
      · intro σ g
        rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff, StructuredLayers.eval_node_iff]
        constructor
        · rintro ⟨k, hk, hl, hy⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [eval_twoLitLeaf_eq] at hy
          dsimp only at hl hy
          refine ⟨(prodBoolEquiv numAnd).symm k |>.1, hk.1, ?_, ?_⟩
          · rw [← hevL]; exact hl
          · rw [hevR, hy]; exact hk.2
        · rintro ⟨a, ha, hl, hr⟩
          rw [hevR] at hr
          let by_ := boolToFin2 (σ y)
          have hby : decide (by_.val = 1) = σ y := by
            cases hσ : σ y <;> simp [by_, boolToFin2, hσ]
          refine ⟨prodBoolEquiv numAnd (a, by_), ?_, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
            exact ⟨ha, hby ▸ hr⟩
          · simp only [Equiv.symm_apply_apply]; rw [hevL]; exact hl
          · simp only [Equiv.symm_apply_apply, eval_twoLitLeaf_eq, hby]
      · intro hdet
        obtain ⟨hdl, _, hdnode⟩ := hdet
        refine ⟨hdetL hdl, trivial, fun g k₁ k₂ hk₁ hk₂ hne σ ⟨hl1, hy1, hl2, hy2⟩ => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        rw [eval_twoLitLeaf_eq] at hy1 hy2
        dsimp only at hl1 hy1 hl2 hy2
        set p₁ := (prodBoolEquiv numAnd).symm k₁
        set p₂ := (prodBoolEquiv numAnd).symm k₂
        have hp2 : p₁.2 = p₂.2 :=
          fin2_eq_of_decide_eq (hy1.symm.trans hy2)
        have hpa : p₁.1 ≠ p₂.1 := by
          intro heq
          apply hne
          apply (prodBoolEquiv numAnd).symm.injective
          exact Prod.ext heq hp2
        have hR1 : right.eval σ (andIn p₁.1).2 = true := by
          rw [hevR, hy1]; exact hk₁.2
        have hR2 : right.eval σ (andIn p₂.1).2 = true := by
          rw [hevR, hy2]; exact hk₂.2
        have hL1 : left.eval σ (andIn p₁.1).1 = true := by rw [← hevL]; exact hl1
        have hL2 : left.eval σ (andIn p₂.1).1 = true := by rw [← hevL]; exact hl2
        exact hdnode g p₁.1 p₂.1 hk₁.1 hk₂.1 hpa σ ⟨hL1, hR1, hL2, hR2⟩
    · -- isReal, isReal
      rename_i TL' L' TR' R'
      obtain ⟨hneL, hvalL, hvarsL, hcardL, hwL, hevL, hdetL⟩ := ihL
      obtain ⟨hneR, hvalR, hvarsR, hcardR, hwR, hevR, hdetR⟩ := ihR
      have hdisj' : Disjoint TL'.vars TR'.vars := by
        rw [hvarsL, hvarsR]; exact hdisj
      refine ⟨⟨hneL, hneR⟩, ⟨hvalL, hvalR, hdisj'⟩,
        by simp [hvarsL, hvarsR],
        by
          simp only [ExtVtree.vars_node]
          exact le_trans hcardL (Finset.card_le_card Finset.subset_union_left),
        max_le (le_max_left _ _) (max_le
          (le_trans hwL (le_trans (le_max_left _ _) (le_max_right _ _)))
          (le_trans hwR (le_trans (le_max_right _ _) (le_max_right _ _)))),
        ?_, ?_⟩
      · intro σ g
        rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff, StructuredLayers.eval_node_iff]
        simp [hevL, hevR]
      · intro hdet
        obtain ⟨hdl, hdr, hdnode⟩ := hdet
        refine ⟨hdetL hdl, hdetR hdr, fun g a₁ a₂ ha₁ ha₂ hne σ h => ?_⟩
        simp only [hevL, hevR] at h
        exact hdnode g a₁ a₂ ha₁ ha₂ hne σ h

private def elimConstantsAux {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) :
    (e : ElimData ι D.rootCount) → e.Valid D.layers → CompleteStructuredDNNF ι
  | .isReal T' L', hv =>
    { vtree := T'
      validVtree := hv.2.1
      rootCount := D.rootCount
      layers := L'
      root := D.root }
  | .isConst _, _ => D
  | .isUnary _ _, _ => D

private theorem isNonExtended_elimConstantsAux {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (h2 : 2 ≤ D.vtree.vars.card) :
    ∀ (e : ElimData ι D.rootCount) (hv : e.Valid D.layers),
      (elimConstantsAux D e hv).vtree.IsNonExtended
  | .isConst _, hv => by have : D.vtree.vars = ∅ := hv.1; simp [this] at h2
  | .isUnary _ _, hv => by have : D.vtree.vars = {_} := hv.1; simp [this] at h2
  | .isReal _ _, hv => hv.1

private theorem vars_elimConstantsAux {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) :
    ∀ (e : ElimData ι D.rootCount) (hv : e.Valid D.layers),
      (elimConstantsAux D e hv).vtree.vars = D.vtree.vars
  | .isConst _, _ => rfl
  | .isUnary _ _, _ => rfl
  | .isReal _ _, hv => hv.2.2.1

private theorem width_elimConstantsAux_le {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) :
    ∀ (e : ElimData ι D.rootCount) (hv : e.Valid D.layers),
      (elimConstantsAux D e hv).width ≤ D.width
  | .isConst _, _ => le_rfl
  | .isUnary _ _, _ => le_rfl
  | .isReal _ _, hv => hv.2.2.2.2.1

private theorem eval_elimConstantsAux {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (σ : ι → Bool) :
    ∀ (e : ElimData ι D.rootCount) (hv : e.Valid D.layers),
      (elimConstantsAux D e hv).eval σ = D.eval σ
  | .isConst _, _ => rfl
  | .isUnary _ _, _ => rfl
  | .isReal _ _, hv => hv.2.2.2.2.2.1 σ D.root

private theorem isDeterministic_elimConstantsAux {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (hdet : D.IsDeterministic) :
    ∀ (e : ElimData ι D.rootCount) (hv : e.Valid D.layers),
      (elimConstantsAux D e hv).IsDeterministic
  | .isConst _, _ => hdet
  | .isUnary _ _, _ => hdet
  | .isReal _ _, hv => hv.2.2.2.2.2.2 hdet

/-- **Lemma 4 (Constant Elimination)**: given a `CompleteStructuredDNNF`, eliminate all
unlabeled constant leaves (`.constLeaf`) whenever at least two variables appear in `D.vtree`,
preserving equivalence, determinism, variable set, and width `≤ D.width`. -/
def CompleteStructuredDNNF.elimConstants {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) : CompleteStructuredDNNF ι :=
  elimConstantsAux D (elimBot D.layers) (elimBot_valid D.validVtree D.layers)

/-- Whenever `2 ≤ D.vtree.vars.card`, `D.elimConstants.vtree` is non-extended (has no
`.constLeaf`). -/
theorem CompleteStructuredDNNF.isNonExtended_elimConstants {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (h2 : 2 ≤ D.vtree.vars.card) :
    D.elimConstants.vtree.IsNonExtended :=
  isNonExtended_elimConstantsAux D h2 _ _

/-- Constant elimination preserves the underlying variable set `vtree.vars`. -/
theorem CompleteStructuredDNNF.vars_elimConstants {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) :
    D.elimConstants.vtree.vars = D.vtree.vars :=
  vars_elimConstantsAux D _ _

/-- Constant elimination does not increase width. -/
theorem CompleteStructuredDNNF.width_elimConstants_le {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) :
    D.elimConstants.width ≤ D.width :=
  width_elimConstantsAux_le D _ _

/-- Constant elimination preserves evaluation semantics. -/
theorem CompleteStructuredDNNF.eval_elimConstants {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (σ : ι → Bool) :
    D.elimConstants.eval σ = D.eval σ :=
  eval_elimConstantsAux D σ _ _

/-- Constant elimination preserves determinism. -/
theorem CompleteStructuredDNNF.isDeterministic_elimConstants {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (hdet : D.IsDeterministic) :
    D.elimConstants.IsDeterministic :=
  isDeterministic_elimConstantsAux D hdet _ _

private theorem rootCount_elimConstantsAux {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) :
    ∀ (e : ElimData ι D.rootCount) (hv : e.Valid D.layers),
      (elimConstantsAux D e hv).rootCount = D.rootCount
  | .isConst _, _ => rfl
  | .isUnary _ _, _ => rfl
  | .isReal _ _, _ => rfl

private theorem eval_layers_elimConstantsAux {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (σ : ι → Bool) :
    ∀ (e : ElimData ι D.rootCount) (hv : e.Valid D.layers) (g : Fin D.rootCount),
      (elimConstantsAux D e hv).layers.eval σ
        (Fin.cast (rootCount_elimConstantsAux D e hv).symm g) = D.layers.eval σ g
  | .isConst _, _, _ => rfl
  | .isUnary _ _, _, _ => rfl
  | .isReal _ _, hv, g => hv.2.2.2.2.2.1 σ g

/-- Constant elimination preserves `rootCount`. -/
theorem CompleteStructuredDNNF.rootCount_elimConstants {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) :
    D.elimConstants.rootCount = D.rootCount :=
  rootCount_elimConstantsAux D _ _

/-- Constant elimination preserves evaluation of every root-bag gate. -/
theorem CompleteStructuredDNNF.eval_layers_elimConstants {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (σ : ι → Bool) (g : Fin D.rootCount) :
    D.elimConstants.layers.eval σ (Fin.cast D.rootCount_elimConstants.symm g) =
      D.layers.eval σ g :=
  eval_layers_elimConstantsAux D σ _ _ g

end ConstantElimination

end Papers.lipics_stacs_2019_18
