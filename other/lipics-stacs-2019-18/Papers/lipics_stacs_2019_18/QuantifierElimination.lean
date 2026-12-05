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

public import Papers.lipics_stacs_2019_18.ConstantElimination
public import Papers.lipics_stacs_2019_18.Preliminaries

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Existential Quantifier Elimination on Complete Structured DNNFs (Section 4.4)

This module formalizes Section 4.4 of `lipics-stacs-2019-18`:
- `shapeOf`: the shape of an assignment at a vtree node (`Finset (Fin n)` of root gates
  satisfiable by extending on the forgotten variables `Z ∩ T.vars`).
- `joinShapes` (`S₁ ⋈ S₂`) and **Lemma 6** (`joinShapes_eq`, `joinShapes_piecewise`), proving
  inductive compositionality of shapes across internal vtree nodes.
- **Theorem 5** (`CompleteStructuredDNNF.projectExists`,
  `CompleteStructuredDNNF.projectNotExists`, `exists_projected_dnnf_pair`): given a
  `CompleteStructuredDNNF` `D` of width `w` and `Z : Finset ι`, computes a deterministic
  complete structured d-DNNF of width `≤ 2 ^ w` with designated gates computing `∃ Z D` and
  `¬ ∃ Z D`, plus constant elimination (**Lemma 4**).
-/

public section

namespace Papers.lipics_stacs_2019_18

section Shapes

/-- The shape of an assignment `τ : ι → Bool` at a subtree `L : StructuredLayers ι T n` with
respect to quantified variable set `Z`: the set of root gates `g : Fin n` satisfied by some
extension `σ` of `τ` agreeing outside `Z ∩ T.vars`. -/
noncomputable def shapeOf {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → {n : ℕ} → StructuredLayers ι T n → (ι → Bool) → Finset (Fin n)
  | T, _, L, τ =>
    let : DecidablePred (fun g =>
        ∃ σ : ι → Bool, (∀ x ∉ Z ∩ T.vars, σ x = τ x) ∧ L.eval σ g = true) :=
      Classical.decPred _
    Finset.univ.filter fun g =>
      ∃ σ : ι → Bool, (∀ x ∉ Z ∩ T.vars, σ x = τ x) ∧ L.eval σ g = true

/-- Membership characterization of `shapeOf`. -/
theorem mem_shapeOf {ι : Type*} [DecidableEq ι] (Z : Finset ι)
    {T : ExtVtree ι} {n : ℕ} (L : StructuredLayers ι T n) (τ : ι → Bool) (g : Fin n) :
    g ∈ shapeOf Z L τ ↔
      ∃ σ : ι → Bool, (∀ x ∉ Z ∩ T.vars, σ x = τ x) ∧ L.eval σ g = true := by
  simp [shapeOf]

/-- `shapeOf Z L τ` depends only on the values of `τ` on `T.vars \ Z` (`kept(T)`). -/
theorem shapeOf_congr {ι : Type*} [DecidableEq ι] (Z : Finset ι)
    {T : ExtVtree ι} {n : ℕ} (L : StructuredLayers ι T n)
    {τ₁ τ₂ : ι → Bool} (hτ : ∀ x ∈ T.vars \ Z, τ₁ x = τ₂ x) :
    shapeOf Z L τ₁ = shapeOf Z L τ₂ := by
  ext g
  simp only [mem_shapeOf]
  constructor
  · rintro ⟨σ₁, hσ₁, hev₁⟩
    refine ⟨fun x => if x ∈ Z ∩ T.vars then σ₁ x else τ₂ x, fun x hx => by simp [hx], ?_⟩
    rw [← hev₁]
    apply L.eval_congr
    intro x hx
    by_cases hxZ : x ∈ Z
    · simp [hx, hxZ]
    · simp only [Finset.mem_inter, hxZ, false_and, ↓reduceIte]
      rw [← hτ x (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩)]
      exact (hσ₁ x (by simp [hxZ])).symm
  · rintro ⟨σ₂, hσ₂, hev₂⟩
    refine ⟨fun x => if x ∈ Z ∩ T.vars then σ₂ x else τ₁ x, fun x hx => by simp [hx], ?_⟩
    rw [← hev₂]
    apply L.eval_congr
    intro x hx
    by_cases hxZ : x ∈ Z
    · simp [hx, hxZ]
    · simp only [Finset.mem_inter, hxZ, false_and, ↓reduceIte]
      rw [hτ x (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩)]
      exact (hσ₂ x (by simp [hxZ])).symm

/-- The join operator `S₁ ⋈ S₂` of shapes across an internal vtree node (Section 4.4). -/
def joinShapes {nl nr numOr numAnd : ℕ}
    (andInputs : Fin numAnd → Fin nl × Fin nr)
    (orInputs : Fin numOr → Finset (Fin numAnd))
    (S₁ : Finset (Fin nl)) (S₂ : Finset (Fin nr)) : Finset (Fin numOr) :=
  Finset.univ.filter fun g => ∃ a ∈ orInputs g, (andInputs a).1 ∈ S₁ ∧ (andInputs a).2 ∈ S₂

/-- Membership in `joinShapes`. -/
@[simp] theorem mem_joinShapes {nl nr numOr numAnd : ℕ}
    {andInputs : Fin numAnd → Fin nl × Fin nr}
    {orInputs : Fin numOr → Finset (Fin numAnd)}
    {S₁ : Finset (Fin nl)} {S₂ : Finset (Fin nr)} {g : Fin numOr} :
    g ∈ joinShapes andInputs orInputs S₁ S₂ ↔
      ∃ a ∈ orInputs g, (andInputs a).1 ∈ S₁ ∧ (andInputs a).2 ∈ S₂ := by
  simp [joinShapes]

/-- **Lemma 6 (Inductive Shape Composition)**: at a valid internal vtree node `.node l r`,
the shape of `τ` equals `shapeOf Z left τ ⋈ shapeOf Z right τ`. -/
theorem joinShapes_eq {ι : Type*} [DecidableEq ι] (Z : Finset ι)
    {l r : ExtVtree ι} (hdisj : Disjoint l.vars r.vars)
    {nl nr numOr numAnd : ℕ}
    (left : StructuredLayers ι l nl) (right : StructuredLayers ι r nr)
    (andInputs : Fin numAnd → Fin nl × Fin nr)
    (orInputs : Fin numOr → Finset (Fin numAnd)) (τ : ι → Bool) :
    shapeOf Z (.node left right numOr numAnd andInputs orInputs) τ =
      joinShapes andInputs orInputs (shapeOf Z left τ) (shapeOf Z right τ) := by
  ext g
  simp only [mem_shapeOf, mem_joinShapes, StructuredLayers.eval_node_iff]
  constructor
  · rintro ⟨σ, hσ, a, ha, hl, hr⟩
    refine ⟨a, ha, ?_, ?_⟩
    · refine ⟨fun x => if x ∈ Z ∩ l.vars then σ x else τ x, fun x hx => by simp [hx], ?_⟩
      rw [← hl]
      apply left.eval_congr
      intro x hx
      by_cases hxZ : x ∈ Z
      · simp [hx, hxZ]
      · simp only [Finset.mem_inter, hxZ, false_and, ↓reduceIte]
        exact (hσ x (by simp [hxZ])).symm
    · refine ⟨fun x => if x ∈ Z ∩ r.vars then σ x else τ x, fun x hx => by simp [hx], ?_⟩
      rw [← hr]
      apply right.eval_congr
      intro x hx
      by_cases hxZ : x ∈ Z
      · simp [hx, hxZ]
      · simp only [Finset.mem_inter, hxZ, false_and, ↓reduceIte]
        exact (hσ x (by simp [hxZ])).symm
  · rintro ⟨a, ha, ⟨σ₁, hσ₁, hl⟩, ⟨σ₂, hσ₂, hr⟩⟩
    let σ : ι → Bool := fun x =>
      if x ∈ Z ∩ l.vars then σ₁ x else if x ∈ Z ∩ r.vars then σ₂ x else τ x
    refine ⟨σ, ?_, a, ha, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_inter, ExtVtree.vars_node, Finset.mem_union] at hx
      dsimp only [σ]
      have hx1 : ¬ (x ∈ Z ∧ x ∈ l.vars) := fun ⟨hz, hxl⟩ => hx ⟨hz, Or.inl hxl⟩
      have hx2 : ¬ (x ∈ Z ∧ x ∈ r.vars) := fun ⟨hz, hxr⟩ => hx ⟨hz, Or.inr hxr⟩
      simp [hx1, hx2]
    · rw [← hl]
      apply left.eval_congr
      intro x hx
      by_cases hxZ : x ∈ Z
      · simp [σ, hx, hxZ]
      · simp only [σ, Finset.mem_inter, hxZ, false_and, ↓reduceIte]
        exact (hσ₁ x (by simp [hxZ])).symm
    · rw [← hr]
      apply right.eval_congr
      intro x hx
      have hnl : x ∉ l.vars := Finset.disjoint_right.mp hdisj hx
      by_cases hxZ : x ∈ Z
      · simp [σ, hx, hxZ, hnl]
      · simp only [σ, Finset.mem_inter, hxZ, false_and, ↓reduceIte]
        exact (hσ₂ x (by simp [hxZ])).symm

/-- **Lemma 6 (Split-assignment form)**: if `τ₁` has shape `S₁` on `left`, `τ₂` has shape `S₂`
on `right`, and `τ` agrees with `τ₁` on `l.vars \ Z` and with `τ₂` on `r.vars \ Z`, then `τ`
has shape `S₁ ⋈ S₂`. -/
theorem joinShapes_piecewise {ι : Type*} [DecidableEq ι] (Z : Finset ι)
    {l r : ExtVtree ι} (hdisj : Disjoint l.vars r.vars)
    {nl nr numOr numAnd : ℕ}
    (left : StructuredLayers ι l nl) (right : StructuredLayers ι r nr)
    (andInputs : Fin numAnd → Fin nl × Fin nr)
    (orInputs : Fin numOr → Finset (Fin numAnd))
    {τ₁ τ₂ τ : ι → Bool}
    (h₁ : ∀ x ∈ l.vars \ Z, τ x = τ₁ x)
    (h₂ : ∀ x ∈ r.vars \ Z, τ x = τ₂ x) :
    shapeOf Z (.node left right numOr numAnd andInputs orInputs) τ =
      joinShapes andInputs orInputs (shapeOf Z left τ₁) (shapeOf Z right τ₂) := by
  rw [joinShapes_eq Z hdisj left right andInputs orInputs τ]
  rw [shapeOf_congr Z left h₁, shapeOf_congr Z right h₂]

end Shapes

/-! ### Constructing the Projected d-DNNF (Theorem 5) -/

section Projection

private noncomputable def finsetPowEquiv (n : ℕ) : Finset (Fin n) ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Finset (Fin n))).trans (finCongr (by simp))

private structure ProjSubResult (ι : Type*) {T : ExtVtree ι} {n : ℕ}
    (Z : Finset ι) (L : StructuredLayers ι T n) : Type _ where
  vtree' : ExtVtree ι
  numOut : ℕ
  layers' : StructuredLayers ι vtree' numOut
  shapeAt : Fin numOut → Finset (Fin n)

private def ProjSubResult.Valid {ι : Type*} [DecidableEq ι] {T : ExtVtree ι} {n : ℕ}
    {Z : Finset ι} {L : StructuredLayers ι T n} (R : ProjSubResult ι Z L) : Prop :=
  R.vtree'.IsValid ∧
  R.vtree'.vars ⊆ T.vars \ Z ∧
  R.layers'.width ≤ 2 ^ L.width ∧
  R.layers'.IsDeterministic ∧
  Function.Injective R.shapeAt ∧
  (∀ σ : ι → Bool, ∃ i : Fin R.numOut, R.shapeAt i = shapeOf Z L σ) ∧
  (∀ (σ : ι → Bool) (i : Fin R.numOut), R.layers'.eval σ i = true ↔ shapeOf Z L σ = R.shapeAt i)

private noncomputable def projSub {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) → ProjSubResult ι Z L
  | _, n, .leaf x _ lit =>
    if _hx : x ∈ Z ∨ n = 0 then
      { vtree' := .constLeaf
        numOut := 1
        layers' := .constLeaf 1 (fun _ => true)
        shapeAt := fun _ =>
          Finset.univ.filter fun g => ∃ b : Bool, (b == lit g) = true }
    else
      { vtree' := .leaf x
        numOut := 2
        layers' := .leaf x 2 (fun i => decide (i.val = 1))
        shapeAt := fun i => Finset.univ.filter fun g => (decide (i.val = 1) == lit g) = true }
  | _, _, .constLeaf _ val =>
    { vtree' := .constLeaf
      numOut := 1
      layers' := .constLeaf 1 (fun _ => true)
      shapeAt := fun _ => Finset.univ.filter fun g => val g = true }
  | _, _, .node left right numOr _ andIn orIn =>
    let resL := projSub Z left
    let resR := projSub Z right
    let e := finsetPowEquiv numOr
    let nl' := resL.numOut
    let nr' := resR.numOut
    let andIn' : Fin (nl' * nr') → Fin nl' × Fin nr' := finProdFinEquiv.symm
    let orIn' : Fin (2 ^ numOr) → Finset (Fin (nl' * nr')) := fun k =>
      Finset.univ.filter fun a =>
        let p := andIn' a
        joinShapes andIn orIn (resL.shapeAt p.1) (resR.shapeAt p.2) = e.symm k
    { vtree' := .node resL.vtree' resR.vtree'
      numOut := 2 ^ numOr
      layers' := .node resL.layers' resR.layers' (2 ^ numOr) (nl' * nr') andIn' orIn'
      shapeAt := e.symm }

private theorem inter_singleton_of_notMem {ι : Type*} [DecidableEq ι]
    {Z : Finset ι} {x : ι} (hx : x ∉ Z) : Z ∩ {x} = ∅ := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨hyZ, rfl⟩
  exact hx hyZ

private theorem inter_singleton_of_mem {ι : Type*} [DecidableEq ι]
    {Z : Finset ι} {x : ι} (hx : x ∈ Z) : Z ∩ {x} = {x} := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_singleton, and_iff_right_iff_imp]
  rintro rfl
  exact hx

private theorem shapeOf_leaf_notMem {ι : Type*} [DecidableEq ι] {Z : Finset ι} {x : ι}
    (hx : x ∉ Z) {n : ℕ} (lit : Fin n → Bool) (σ : ι → Bool) :
    shapeOf Z (StructuredLayers.leaf x n lit) σ =
      Finset.univ.filter (fun g => (σ x == lit g) = true) := by
  ext g
  simp only [mem_shapeOf, StructuredLayers.eval_leaf, ExtVtree.vars_leaf, Finset.mem_filter,
    Finset.mem_univ, true_and, inter_singleton_of_notMem hx]
  constructor
  · rintro ⟨σ', hσ', hev⟩
    rw [hσ' x (Finset.notMem_empty x)] at hev
    exact hev
  · intro hev
    exact ⟨σ, fun _ _ => rfl, hev⟩

private theorem projSub_valid {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → (hval : T.IsValid) → {n : ℕ} → (L : StructuredLayers ι T n) →
    (projSub Z L).Valid
  | _, _, n, .leaf x _ lit => by
    by_cases hx : x ∈ Z ∨ n = 0
    · have hps : projSub Z (.leaf x n lit) =
          { vtree' := .constLeaf
            numOut := 1
            layers' := .constLeaf 1 (fun _ => true)
            shapeAt := fun _ =>
              Finset.univ.filter fun g => ∃ b : Bool, (b == lit g) = true } := by
        simp [projSub, hx]
      rw [hps]
      dsimp only [ProjSubResult.Valid]
      refine ⟨trivial, Finset.empty_subset _, Nat.zero_le _, trivial, ?_, ?_, ?_⟩
      · intro i j _
        exact @Subsingleton.elim (Fin 1) _ i j
      · intro σ
        refine ⟨0, ?_⟩
        rcases hx with hxZ | hn0
        · ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_shapeOf,
            ExtVtree.vars_leaf, StructuredLayers.eval_leaf, inter_singleton_of_mem hxZ]
          constructor
          · rintro ⟨b, hb⟩
            exact ⟨fun y => if y = x then b else σ y, fun y hy => by
              simp only [Finset.mem_singleton] at hy
              simp [hy], by simpa using hb⟩
          · rintro ⟨σ', _, hσ'⟩
            exact ⟨σ' x, hσ'⟩
        · subst hn0
          ext g
          exact g.elim0
      · intro σ i
        have hi0 : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
        subst hi0
        simp only [StructuredLayers.eval_constLeaf, true_iff]
        rcases hx with hxZ | hn0
        · ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_shapeOf,
            ExtVtree.vars_leaf, StructuredLayers.eval_leaf, inter_singleton_of_mem hxZ]
          constructor
          · rintro ⟨σ', _, hσ'⟩
            exact ⟨σ' x, hσ'⟩
          · rintro ⟨b, hb⟩
            exact ⟨fun y => if y = x then b else σ y, fun y hy => by
              simp only [Finset.mem_singleton] at hy
              simp [hy], by simpa using hb⟩
        · subst hn0
          ext g
          exact g.elim0
    · have hps : projSub Z (.leaf x n lit) =
          { vtree' := .leaf x
            numOut := 2
            layers' := .leaf x 2 (fun i => decide (i.val = 1))
            shapeAt := fun i =>
              Finset.univ.filter fun g => (decide (i.val = 1) == lit g) = true } := by
        simp [projSub, hx]
      rw [hps]
      dsimp only [ProjSubResult.Valid]
      push Not at hx
      obtain ⟨hxZ, hn0⟩ := hx
      have hne0 : 0 < n := Nat.pos_of_ne_zero hn0
      have hinter : Disjoint ({x} : Finset ι) Z := Finset.disjoint_singleton_left.mpr hxZ
      refine ⟨trivial, by
        simp [Finset.sdiff_eq_self_iff_disjoint.mpr hinter],
        Nat.zero_le _, trivial, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only at hij
        have hg0 := Finset.ext_iff.mp hij ⟨0, hne0⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg0
        fin_cases i <;> fin_cases j <;> simp_all
      · intro σ
        refine ⟨if σ x then 1 else 0, ?_⟩
        rw [shapeOf_leaf_notMem hxZ]
        cases hσ : σ x <;> ext g <;> simp
      · intro σ i
        rw [shapeOf_leaf_notMem hxZ]
        rw [StructuredLayers.eval_leaf]
        constructor
        · intro hev
          have hσ : σ x = decide (i.val = 1) := beq_iff_eq.mp hev
          ext g
          simp [hσ]
        · intro heq
          have hg0 := Finset.ext_iff.mp heq ⟨0, hne0⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg0
          cases hσ : σ x <;> fin_cases i <;> simp_all
  | _, _, n, .constLeaf _ val => by
    dsimp only [projSub, ProjSubResult.Valid]
    refine ⟨trivial, Finset.empty_subset _, Nat.zero_le _, trivial, ?_, ?_, ?_⟩
    · intro i j _
      exact @Subsingleton.elim (Fin 1) _ i j
    · intro σ
      refine ⟨0, ?_⟩
      ext g
      simp only [mem_shapeOf, StructuredLayers.eval_constLeaf, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun hv => ⟨σ, fun _ _ => rfl, hv⟩, fun ⟨_, _, hv⟩ => hv⟩
    · intro σ i
      simp only [StructuredLayers.eval_constLeaf, true_iff]
      ext g
      simp only [mem_shapeOf, StructuredLayers.eval_constLeaf, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _, hv⟩ => hv, fun hv => ⟨σ, fun _ _ => rfl, hv⟩⟩
  | .node l r, ⟨hvl, hvr, hdisj⟩, _, .node left right numOr numAnd andIn orIn => by
    have ihL := projSub_valid Z hvl left
    have ihR := projSub_valid Z hvr right
    obtain ⟨hvalL, hsubL, hwL, hdetL, hinjL, hcovL, hevL⟩ := ihL
    obtain ⟨hvalR, hsubR, hwR, hdetR, hinjR, hcovR, hevR⟩ := ihR
    dsimp only [projSub, ProjSubResult.Valid]
    have hdisj' : Disjoint (projSub Z left).vtree'.vars (projSub Z right).vtree'.vars :=
      hdisj.mono (hsubL.trans Finset.sdiff_subset) (hsubR.trans Finset.sdiff_subset)
    refine ⟨⟨hvalL, hvalR, hdisj'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ExtVtree.vars_node, Finset.union_sdiff_distrib]
      exact Finset.union_subset_union hsubL hsubR
    · rw [StructuredLayers.width_node]
      exact max_le (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
        (max_le (le_trans hwL (Nat.pow_le_pow_right (by norm_num)
            (le_trans (le_max_left _ _) (le_max_right _ _))))
          (le_trans hwR (Nat.pow_le_pow_right (by norm_num)
            (le_trans (le_max_right _ _) (le_max_right _ _)))))
    · refine ⟨hdetL, hdetR, fun k a₁ a₂ _ _ hne σ ⟨hl₁, hr₁, hl₂, hr₂⟩ => ?_⟩
      rw [hevL] at hl₁ hl₂
      rw [hevR] at hr₁ hr₂
      have hi : (finProdFinEquiv.symm a₁).1 = (finProdFinEquiv.symm a₂).1 :=
        hinjL (hl₁.symm.trans hl₂)
      have hj : (finProdFinEquiv.symm a₁).2 = (finProdFinEquiv.symm a₂).2 :=
        hinjR (hr₁.symm.trans hr₂)
      exact hne (finProdFinEquiv.symm.injective (Prod.ext hi hj))
    · exact (finsetPowEquiv numOr).symm.injective
    · intro σ
      refine ⟨finsetPowEquiv numOr (shapeOf Z (.node left right numOr numAnd andIn orIn) σ), ?_⟩
      simp
    · intro σ k
      rw [StructuredLayers.eval_node_iff, joinShapes_eq Z hdisj left right andIn orIn σ]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, hjoin, hl, hr⟩
        rw [hevL] at hl
        rw [hevR] at hr
        rw [hl, hr]
        exact hjoin
      · intro hsh
        obtain ⟨i, hi⟩ := hcovL σ
        obtain ⟨j, hj⟩ := hcovR σ
        refine ⟨finProdFinEquiv (i, j), ?_, ?_, ?_⟩
        · simp only [Equiv.symm_apply_apply]
          rw [hi, hj]
          exact hsh
        · simp only [Equiv.symm_apply_apply, hevL, hi]
        · simp only [Equiv.symm_apply_apply, hevR, hj]

private theorem root_mem_shapeOf_iff {ι : Type*} [DecidableEq ι] (Z : Finset ι)
    (D : CompleteStructuredDNNF ι) (τ : ι → Bool) :
    D.root ∈ shapeOf Z D.layers τ ↔
      ∃ σ : ι → Bool, (∀ x ∉ Z, σ x = τ x) ∧ D.eval σ = true := by
  rw [mem_shapeOf]
  constructor
  · rintro ⟨σ, hσ, hev⟩
    refine ⟨fun x => if x ∈ Z then σ x else τ x, fun x hx => by simp [hx], ?_⟩
    rw [← hev]
    apply D.layers.eval_congr
    intro x hx
    by_cases hxZ : x ∈ Z
    · simp [hxZ]
    · simp only [hxZ, ↓reduceIte]
      exact (hσ x (by simp [hxZ])).symm
  · rintro ⟨σ, hσ, hev⟩
    refine ⟨fun x => if x ∈ Z ∩ D.vtree.vars then σ x else τ x, fun x hx => by simp [hx], ?_⟩
    rw [← hev]
    apply D.layers.eval_congr
    intro x hx
    by_cases hxZ : x ∈ Z
    · simp [hx, hxZ]
    · simp only [Finset.mem_inter, hxZ, false_and, ↓reduceIte]
      exact (hσ x hxZ).symm

private def leafPair {ι : Type*} (x : ι) (litVal : Bool) :
    Bool → Σ T' : ExtVtree ι, StructuredLayers ι T' 2
  | true => ⟨.constLeaf, .constLeaf 2 (fun i => decide (i.val = 0))⟩
  | false => ⟨.leaf x, .leaf x 2 (fun i => if i.val = 0 then litVal else !litVal)⟩

private noncomputable def projectRawAux {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → {n : ℕ} → StructuredLayers ι T n → Fin n →
    Σ T' : ExtVtree ι, StructuredLayers ι T' 2
  | _, _, .leaf x _ lit, rootGate =>
    leafPair x (lit rootGate) (decide (x ∈ Z))
  | _, _, .constLeaf _ val, rootGate =>
    ⟨.constLeaf, .constLeaf 2 (fun i => if i.val = 0 then val rootGate else !(val rootGate))⟩
  | _, _, .node left right _ _ andIn orIn, rootGate =>
    let resL := projSub Z left
    let resR := projSub Z right
    let nl' := resL.numOut
    let nr' := resR.numOut
    let andIn' : Fin (nl' * nr') → Fin nl' × Fin nr' := finProdFinEquiv.symm
    let orIn' : Fin 2 → Finset (Fin (nl' * nr')) := fun g =>
      Finset.univ.filter fun a =>
        let p := andIn' a
        if g.val = 0 then
          rootGate ∈ joinShapes andIn orIn (resL.shapeAt p.1) (resR.shapeAt p.2)
        else
          rootGate ∉ joinShapes andIn orIn (resL.shapeAt p.1) (resR.shapeAt p.2)
    ⟨.node resL.vtree' resR.vtree', .node resL.layers' resR.layers' 2 (nl' * nr') andIn' orIn'⟩

private theorem projectRawAux_valid {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → (hval : T.IsValid) → {n : ℕ} → (L : StructuredLayers ι T n) →
    (rootGate : Fin n) → (projectRawAux Z L rootGate).1.IsValid
  | _, _, _, .leaf x _ _, _ => by
    dsimp only [projectRawAux]
    cases decide (x ∈ Z) <;> trivial
  | _, _, _, .constLeaf _ _, _ => trivial
  | _, hval, _, .node left right _ _ _ _, _ => by
    obtain ⟨hvl, hvr, hdisj⟩ := hval
    have hvL := projSub_valid Z hvl left
    have hvR := projSub_valid Z hvr right
    refine ⟨hvL.1, hvR.1, ?_⟩
    exact hdisj.mono (hvL.2.1.trans Finset.sdiff_subset) (hvR.2.1.trans Finset.sdiff_subset)

private noncomputable def projectRaw {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) (r : Fin 2) :
    CompleteStructuredDNNF ι where
  vtree := (projectRawAux Z D.layers D.root).1
  validVtree := projectRawAux_valid Z D.validVtree D.layers D.root
  rootCount := 2
  layers := (projectRawAux Z D.layers D.root).2
  root := r

private theorem projectRawAux_width_le {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → (hval : T.IsValid) → {n : ℕ} → (L : StructuredLayers ι T n) →
    (rootGate : Fin n) → (projectRawAux Z L rootGate).2.width ≤ 2 ^ L.width
  | _, _, _, .leaf x _ _, _ => by
    dsimp only [projectRawAux]
    cases decide (x ∈ Z) <;> simp [leafPair, StructuredLayers.width]
  | _, _, _, .constLeaf _ _, _ => by
    simp [projectRawAux, StructuredLayers.width]
  | _, hval, _, .node left right numOr _ _ _, rootGate => by
    have h1 : 1 ≤ numOr := Nat.pos_of_ne_zero (Fin.pos rootGate).ne'
    have h2w : 2 ≤ 2 ^ numOr := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ numOr := Nat.pow_le_pow_right (by norm_num) h1
    obtain ⟨hvl, hvr, _⟩ := hval
    have hvL := projSub_valid Z hvl left
    have hvR := projSub_valid Z hvr right
    dsimp only [projectRawAux]; rw [StructuredLayers.width_node]
    exact max_le (le_trans h2w (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))
      (max_le (le_trans hvL.2.2.1 (Nat.pow_le_pow_right (by norm_num)
          (le_trans (le_max_left _ _) (le_max_right _ _))))
        (le_trans hvR.2.2.1 (Nat.pow_le_pow_right (by norm_num)
          (le_trans (le_max_right _ _) (le_max_right _ _)))))

private theorem projectRawAux_isDeterministic {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → (hval : T.IsValid) → {n : ℕ} → (L : StructuredLayers ι T n) →
    (rootGate : Fin n) → (projectRawAux Z L rootGate).2.IsDeterministic
  | _, _, _, .leaf x _ _, _ => by
    dsimp only [projectRawAux]
    cases decide (x ∈ Z) <;> trivial
  | _, _, _, .constLeaf _ _, _ => trivial
  | _, hval, _, .node left right _ _ _ _, _ => by
    obtain ⟨hvl, hvr, _⟩ := hval
    have hvL := projSub_valid Z hvl left
    have hvR := projSub_valid Z hvr right
    dsimp only [projectRawAux]
    refine ⟨hvL.2.2.2.1, hvR.2.2.2.1, fun g a₁ a₂ _ _ hne σ ⟨hl₁, hr₁, hl₂, hr₂⟩ => ?_⟩
    rw [hvL.2.2.2.2.2.2] at hl₁ hl₂
    rw [hvR.2.2.2.2.2.2] at hr₁ hr₂
    have hi : (finProdFinEquiv.symm a₁).1 = (finProdFinEquiv.symm a₂).1 :=
      hvL.2.2.2.2.1 (hl₁.symm.trans hl₂)
    have hj : (finProdFinEquiv.symm a₁).2 = (finProdFinEquiv.symm a₂).2 :=
      hvR.2.2.2.2.1 (hr₁.symm.trans hr₂)
    exact hne (finProdFinEquiv.symm.injective (Prod.ext hi hj))

private theorem projectRawAux_vars_subset {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → (hval : T.IsValid) → {n : ℕ} → (L : StructuredLayers ι T n) →
    (rootGate : Fin n) → (projectRawAux Z L rootGate).1.vars ⊆ T.vars \ Z
  | _, _, _, .leaf x _ _, _ => by
    dsimp only [projectRawAux]
    cases hdec : decide (x ∈ Z)
    · have hxZ : x ∉ Z := of_decide_eq_false hdec
      have hinter : Disjoint ({x} : Finset ι) Z := Finset.disjoint_singleton_left.mpr hxZ
      simp [leafPair, Finset.sdiff_eq_self_iff_disjoint.mpr hinter]
    · simp [leafPair]
  | _, _, _, .constLeaf _ _, _ => by
    simp [projectRawAux]
  | _, hval, _, .node left right _ _ _ _, _ => by
    obtain ⟨hvl, hvr, _⟩ := hval
    have hvL := projSub_valid Z hvl left
    have hvR := projSub_valid Z hvr right
    dsimp only [projectRawAux]; simp only [ExtVtree.vars_node]
    rw [Finset.union_sdiff_distrib]
    exact Finset.union_subset_union hvL.2.1 hvR.2.1

private theorem projectRawAux_eval_zero {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → (hval : T.IsValid) → {n : ℕ} → (L : StructuredLayers ι T n) →
    (rootGate : Fin n) → (τ : ι → Bool) →
    (projectRawAux Z L rootGate).2.eval τ 0 = true ↔
      rootGate ∈ shapeOf Z L τ
  | _, _, _, .leaf x _ lit, rootGate, τ => by
    dsimp only [projectRawAux]
    cases hdec : decide (x ∈ Z)
    · have hxZ : x ∉ Z := of_decide_eq_false hdec
      simp only [leafPair, StructuredLayers.eval_leaf, Fin.val_zero, ↓reduceIte, beq_iff_eq]
      rw [shapeOf_leaf_notMem hxZ]
      simp
    · have hxZ : x ∈ Z := of_decide_eq_true hdec
      simp only [leafPair, StructuredLayers.eval_constLeaf, Fin.val_zero, decide_true, true_iff,
        mem_shapeOf,
        ExtVtree.vars_leaf, inter_singleton_of_mem hxZ]
      exact ⟨fun y => if y = x then lit rootGate else τ y, fun y hy => by
        simp only [Finset.mem_singleton] at hy
        simp [hy], by simp⟩
  | _, _, _, .constLeaf _ val, rootGate, τ => by
    simp only [projectRawAux, StructuredLayers.eval_constLeaf, Fin.val_zero, ↓reduceIte,
      mem_shapeOf]
    exact ⟨fun hv => ⟨τ, fun _ _ => rfl, hv⟩, fun ⟨_, _, hv⟩ => hv⟩
  | _, hval, _, .node left right _ _ andIn orIn, rootGate, τ => by
    obtain ⟨hvl, hvr, hdisj⟩ := hval
    have hvL := projSub_valid Z hvl left
    have hvR := projSub_valid Z hvr right
    dsimp only [projectRawAux]
    rw [StructuredLayers.eval_node_iff, joinShapes_eq Z hdisj left right andIn orIn τ]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, ↓reduceIte]
    constructor
    · rintro ⟨a, ha, hl, hr⟩
      rw [hvL.2.2.2.2.2.2] at hl
      rw [hvR.2.2.2.2.2.2] at hr
      rw [← hl, ← hr] at ha
      exact ha
    · intro hroot
      obtain ⟨i, hi⟩ := hvL.2.2.2.2.2.1 τ
      obtain ⟨j, hj⟩ := hvR.2.2.2.2.2.1 τ
      refine ⟨finProdFinEquiv (i, j), ?_, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        rw [hi, hj]
        exact hroot
      · simp only [Equiv.symm_apply_apply, hvL.2.2.2.2.2.2, hi]
      · simp only [Equiv.symm_apply_apply, hvR.2.2.2.2.2.2, hj]

private theorem projectRawAux_eval_one {ι : Type*} [DecidableEq ι] (Z : Finset ι) :
    {T : ExtVtree ι} → (hval : T.IsValid) → {n : ℕ} → (L : StructuredLayers ι T n) →
    (rootGate : Fin n) → (τ : ι → Bool) →
    (projectRawAux Z L rootGate).2.eval τ 1 = true ↔
      rootGate ∉ shapeOf Z L τ
  | _, _, _, .leaf x _ lit, rootGate, τ => by
    dsimp only [projectRawAux]
    cases hdec : decide (x ∈ Z)
    · have hxZ : x ∉ Z := of_decide_eq_false hdec
      simp only [leafPair, StructuredLayers.eval_leaf, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        beq_iff_eq]
      rw [shapeOf_leaf_notMem hxZ]
      simp [Bool.eq_not]
    · have hxZ : x ∈ Z := of_decide_eq_true hdec
      simp only [leafPair, StructuredLayers.eval_constLeaf, Fin.val_one, Nat.one_ne_zero,
        decide_false,
        Bool.false_eq_true, false_iff, not_not, mem_shapeOf, ExtVtree.vars_leaf,
        inter_singleton_of_mem hxZ]
      exact ⟨fun y => if y = x then lit rootGate else τ y, fun y hy => by
        simp only [Finset.mem_singleton] at hy
        simp [hy], by simp⟩
  | _, _, _, .constLeaf _ val, rootGate, τ => by
    cases hval : val rootGate
    · simp [projectRawAux, mem_shapeOf, hval]
    · simp only [projectRawAux, StructuredLayers.eval_constLeaf, Fin.val_one, Nat.one_ne_zero,
        ↓reduceIte,
        hval, Bool.not_true, Bool.false_eq_true, false_iff, not_not, mem_shapeOf]
      exact ⟨τ, fun _ _ => rfl, trivial⟩
  | _, hval, _, .node left right _ _ andIn orIn, rootGate, τ => by
    obtain ⟨hvl, hvr, hdisj⟩ := hval
    have hvL := projSub_valid Z hvl left
    have hvR := projSub_valid Z hvr right
    dsimp only [projectRawAux]
    rw [StructuredLayers.eval_node_iff, joinShapes_eq Z hdisj left right andIn orIn τ]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_one, Nat.one_ne_zero,
      ↓reduceIte]
    constructor
    · rintro ⟨a, ha, hl, hr⟩
      rw [hvL.2.2.2.2.2.2] at hl
      rw [hvR.2.2.2.2.2.2] at hr
      rw [← hl, ← hr] at ha
      exact ha
    · intro hroot
      obtain ⟨i, hi⟩ := hvL.2.2.2.2.2.1 τ
      obtain ⟨j, hj⟩ := hvR.2.2.2.2.2.1 τ
      refine ⟨finProdFinEquiv (i, j), ?_, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        rw [hi, hj]
        exact hroot
      · simp only [Equiv.symm_apply_apply, hvL.2.2.2.2.2.2, hi]
      · simp only [Equiv.symm_apply_apply, hvR.2.2.2.2.2.2, hj]

/-- **Theorem 5 (Positive Projected Circuit)**: given a `CompleteStructuredDNNF` `D` and
variable set `Z`, constructs a deterministic complete structured d-DNNF of width `≤ 2 ^ D.width`
computing `∃ Z D` (with constants eliminated by **Lemma 4** whenever `2 ≤ |vars|`). -/
noncomputable def CompleteStructuredDNNF.projectExists {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) : CompleteStructuredDNNF ι :=
  (projectRaw D Z 0).elimConstants

/-- **Theorem 5 (Negated Projected Circuit)**: given a `CompleteStructuredDNNF` `D` and
variable set `Z`, constructs a deterministic complete structured d-DNNF of width `≤ 2 ^ D.width`
computing `¬ ∃ Z D` (with constants eliminated by **Lemma 4** whenever `2 ≤ |vars|`). -/
noncomputable def CompleteStructuredDNNF.projectNotExists {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) : CompleteStructuredDNNF ι :=
  (projectRaw D Z 1).elimConstants

/-- `D.projectExists Z` computes `∃ Z D`. -/
theorem CompleteStructuredDNNF.eval_projectExists {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) (τ : ι → Bool) :
    (D.projectExists Z).eval τ = true ↔
      ∃ σ : ι → Bool, (∀ x ∉ Z, σ x = τ x) ∧ D.eval σ = true := by
  rw [CompleteStructuredDNNF.projectExists, CompleteStructuredDNNF.eval_elimConstants]
  change (projectRawAux Z D.layers D.root).2.eval τ 0 = true ↔ _
  rw [projectRawAux_eval_zero Z D.validVtree, root_mem_shapeOf_iff]

/-- `D.projectNotExists Z` computes `¬ ∃ Z D`. -/
theorem CompleteStructuredDNNF.eval_projectNotExists {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) (τ : ι → Bool) :
    (D.projectNotExists Z).eval τ = true ↔
      ¬ ∃ σ : ι → Bool, (∀ x ∉ Z, σ x = τ x) ∧ D.eval σ = true := by
  rw [CompleteStructuredDNNF.projectNotExists, CompleteStructuredDNNF.eval_elimConstants]
  change (projectRawAux Z D.layers D.root).2.eval τ 1 = true ↔ _
  rw [projectRawAux_eval_one Z D.validVtree, root_mem_shapeOf_iff]

/-- Width bound for `D.projectExists Z`: `≤ 2 ^ D.width`. -/
theorem CompleteStructuredDNNF.width_projectExists_le {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) :
    (D.projectExists Z).width ≤ 2 ^ D.width :=
  le_trans (projectRaw D Z 0).width_elimConstants_le
    (projectRawAux_width_le Z D.validVtree D.layers D.root)

/-- Width bound for `D.projectNotExists Z`: `≤ 2 ^ D.width`. -/
theorem CompleteStructuredDNNF.width_projectNotExists_le {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) :
    (D.projectNotExists Z).width ≤ 2 ^ D.width :=
  le_trans (projectRaw D Z 1).width_elimConstants_le
    (projectRawAux_width_le Z D.validVtree D.layers D.root)

/-- `D.projectExists Z` is deterministic. -/
theorem CompleteStructuredDNNF.isDeterministic_projectExists {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) :
    (D.projectExists Z).IsDeterministic :=
  (projectRaw D Z 0).isDeterministic_elimConstants
    (projectRawAux_isDeterministic Z D.validVtree D.layers D.root)

/-- `D.projectNotExists Z` is deterministic. -/
theorem CompleteStructuredDNNF.isDeterministic_projectNotExists {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) :
    (D.projectNotExists Z).IsDeterministic :=
  (projectRaw D Z 1).isDeterministic_elimConstants
    (projectRawAux_isDeterministic Z D.validVtree D.layers D.root)

/-- Variable set bound for `D.projectExists Z`. -/
theorem CompleteStructuredDNNF.vars_projectExists_subset {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) :
    (D.projectExists Z).vtree.vars ⊆ D.vtree.vars \ Z := by
  rw [CompleteStructuredDNNF.projectExists, CompleteStructuredDNNF.vars_elimConstants]
  exact projectRawAux_vars_subset Z D.validVtree D.layers D.root

/-- Variable set bound for `D.projectNotExists Z`. -/
theorem CompleteStructuredDNNF.vars_projectNotExists_subset {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) :
    (D.projectNotExists Z).vtree.vars ⊆ D.vtree.vars \ Z := by
  rw [CompleteStructuredDNNF.projectNotExists, CompleteStructuredDNNF.vars_elimConstants]
  exact projectRawAux_vars_subset Z D.validVtree D.layers D.root

/-- Non-extendedness of `D.projectExists Z` when `2 ≤ (D.projectExists Z).vtree.vars.card`. -/
theorem CompleteStructuredDNNF.isNonExtended_projectExists {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι)
    (h2 : 2 ≤ (D.projectExists Z).vtree.vars.card) :
    (D.projectExists Z).vtree.IsNonExtended := by
  rw [CompleteStructuredDNNF.projectExists]
  apply CompleteStructuredDNNF.isNonExtended_elimConstants
  rwa [← CompleteStructuredDNNF.vars_elimConstants (projectRaw D Z 0)]

/-- Non-extendedness of `D.projectNotExists Z` when
`2 ≤ (D.projectNotExists Z).vtree.vars.card`. -/
theorem CompleteStructuredDNNF.isNonExtended_projectNotExists {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι)
    (h2 : 2 ≤ (D.projectNotExists Z).vtree.vars.card) :
    (D.projectNotExists Z).vtree.IsNonExtended := by
  rw [CompleteStructuredDNNF.projectNotExists]
  apply CompleteStructuredDNNF.isNonExtended_elimConstants
  rwa [← CompleteStructuredDNNF.vars_elimConstants (projectRaw D Z 1)]

/-- **Theorem 5 (Shared-Circuit Existential Quantification)**: for any `CompleteStructuredDNNF`
`D` and variable set `Z`, there exists a deterministic `CompleteStructuredDNNF` `D'` of width
`≤ 2 ^ D.width` (with `vtree.vars ⊆ D.vtree.vars \ Z` and non-extended whenever `2 ≤ |vars|`)
containing two designated root gates `gPos, gNeg : Fin D'.rootCount` computing `∃ Z D` and
`¬ ∃ Z D`, respectively. -/
theorem exists_projected_dnnf_pair {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι) :
    ∃ (D' : CompleteStructuredDNNF ι) (gPos gNeg : Fin D'.rootCount),
      D'.IsDeterministic ∧
      D'.width ≤ 2 ^ D.width ∧
      D'.vtree.vars ⊆ D.vtree.vars \ Z ∧
      (2 ≤ D'.vtree.vars.card → D'.vtree.IsNonExtended) ∧
      (∀ τ, D'.layers.eval τ gPos = true ↔
        ∃ σ : ι → Bool, (∀ x ∉ Z, σ x = τ x) ∧ D.eval σ = true) ∧
      (∀ τ, D'.layers.eval τ gNeg = true ↔
        ¬ ∃ σ : ι → Bool, (∀ x ∉ Z, σ x = τ x) ∧ D.eval σ = true) := by
  let D0 := projectRaw D Z 0
  let D' := D0.elimConstants
  let gPos : Fin D'.rootCount := Fin.cast D0.rootCount_elimConstants.symm (0 : Fin 2)
  let gNeg : Fin D'.rootCount := Fin.cast D0.rootCount_elimConstants.symm (1 : Fin 2)
  refine ⟨D', gPos, gNeg,
    D0.isDeterministic_elimConstants
      (projectRawAux_isDeterministic Z D.validVtree D.layers D.root),
    le_trans D0.width_elimConstants_le
      (projectRawAux_width_le Z D.validVtree D.layers D.root),
    ?_, fun h2 => D0.isNonExtended_elimConstants ?_, ?_, ?_⟩
  · rw [CompleteStructuredDNNF.vars_elimConstants]
    exact projectRawAux_vars_subset Z D.validVtree D.layers D.root
  · rwa [← CompleteStructuredDNNF.vars_elimConstants D0]
  · intro τ
    change D0.elimConstants.layers.eval τ (Fin.cast D0.rootCount_elimConstants.symm (0 : Fin 2)) =
      true ↔ _
    rw [D0.eval_layers_elimConstants τ (0 : Fin 2)]
    change (projectRawAux Z D.layers D.root).2.eval τ 0 = true ↔ _
    rw [projectRawAux_eval_zero Z D.validVtree, root_mem_shapeOf_iff]
  · intro τ
    change D0.elimConstants.layers.eval τ (Fin.cast D0.rootCount_elimConstants.symm (1 : Fin 2)) =
      true ↔ _
    rw [D0.eval_layers_elimConstants τ (1 : Fin 2)]
    change (projectRawAux Z D.layers D.root).2.eval τ 1 = true ↔ _
    rw [projectRawAux_eval_one Z D.validVtree, root_mem_shapeOf_iff]

/-- Size bound for deduplicated existential projection (**Theorem 5** + **Observation 3**):
whenever `2 ≤ (D.projectExists Z).width` and `2 ≤ |vars|`, deduplication yields size
`≤ 2 * (2 ^ D.width + (2 ^ D.width) ^ 2) * (D.vtree.vars \ Z).card`. -/
theorem CompleteStructuredDNNF.size_dedup_projectExists_le {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (Z : Finset ι)
    (hw2 : 2 ≤ (D.projectExists Z).width)
    (h2 : 2 ≤ (D.projectExists Z).vtree.vars.card) :
    (D.projectExists Z).dedup.size ≤
      2 * (2 ^ D.width + (2 ^ D.width) ^ 2) * (D.vtree.vars \ Z).card := by
  have h1 := (D.projectExists Z).size_dedup_le (D.isNonExtended_projectExists Z h2) hw2
  have hwle := D.width_projectExists_le Z
  have hcard : (D.projectExists Z).vtree.vars.card ≤ (D.vtree.vars \ Z).card :=
    Finset.card_le_card (D.vars_projectExists_subset Z)
  refine h1.trans (Nat.mul_le_mul ?_ hcard)
  refine Nat.mul_le_mul_left 2 (Nat.add_le_add hwle (Nat.pow_le_pow_left hwle 2))

end Projection

/-! ### Multi-Block QBF Prefix Elimination via Theorem 5 -/

section PrefixElimination

/-- Eliminate a quantifier prefix `blocks` from a `CompleteStructuredDNNF` `D`, producing a
deterministic circuit for `evalPrefix blocks D.eval` (when `neg = false`) or its negation
(when `neg = true`). Each block invokes Theorem 5 (`projectExists` or `projectNotExists`)
once, using `∀ X φ ≡ ¬ ∃ X ¬ φ`. -/
noncomputable def elimBlocks {ι : Type*} [DecidableEq ι] :
    Bool → List (QuantKind × Finset ι) → CompleteStructuredDNNF ι → CompleteStructuredDNNF ι
  | false, [], D => D
  | true, [], D => D.projectNotExists ∅
  | false, (.ex, X) :: rest, D => (elimBlocks false rest D).projectExists X
  | true, (.ex, X) :: rest, D => (elimBlocks false rest D).projectNotExists X
  | false, (.all, X) :: rest, D => (elimBlocks true rest D).projectNotExists X
  | true, (.all, X) :: rest, D => (elimBlocks true rest D).projectExists X

private theorem eval_elimBlocks_aux {ι : Type*} [DecidableEq ι]
    (blocks : List (QuantKind × Finset ι)) (D : CompleteStructuredDNNF ι) :
    (∀ σ, (elimBlocks false blocks D).eval σ = QuantifiedCNF.evalPrefix blocks D.eval σ) ∧
    (∀ σ, (elimBlocks true blocks D).eval σ = !(QuantifiedCNF.evalPrefix blocks D.eval σ)) := by
  induction blocks with
  | nil =>
    refine ⟨fun _ => rfl, fun σ => ?_⟩
    rw [elimBlocks, Bool.eq_iff_iff, CompleteStructuredDNNF.eval_projectNotExists]
    simp only [QuantifiedCNF.evalPrefix_nil, Bool.not_eq_true', Finset.notMem_empty,
      not_false_eq_true, forall_const]
    constructor
    · intro h
      by_contra hne
      have ht : D.eval σ = true := by cases h0 : D.eval σ <;> simp_all
      exact h ⟨σ, fun _ => rfl, ht⟩
    · rintro h ⟨τ, hτ, hD⟩
      have hEq : τ = σ := funext hτ
      rw [hEq, h] at hD
      exact Bool.false_ne_true hD
  | cons b rest ih =>
    rcases b with ⟨q, X⟩
    cases q
    · constructor
      · intro σ
        rw [elimBlocks, Bool.eq_iff_iff, CompleteStructuredDNNF.eval_projectExists,
          QuantifiedCNF.evalPrefix_ex_cons]
        exact exists_congr fun τ => and_congr_right fun _ => by rw [ih.1 τ]
      · intro σ
        rw [elimBlocks, Bool.eq_iff_iff, CompleteStructuredDNNF.eval_projectNotExists,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, QuantifiedCNF.evalPrefix_ex_cons]
        exact not_congr (exists_congr fun τ => and_congr_right fun _ => by rw [ih.1 τ])
    · constructor
      · intro σ
        rw [elimBlocks, Bool.eq_iff_iff, CompleteStructuredDNNF.eval_projectNotExists,
          QuantifiedCNF.evalPrefix_all_cons]
        simp only [ih.2, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
        push Not
        rfl
      · intro σ
        rw [elimBlocks, Bool.eq_iff_iff, CompleteStructuredDNNF.eval_projectExists,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, QuantifiedCNF.evalPrefix_all_cons]
        simp only [ih.2, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
        push Not
        rfl

/-- Evaluation correctness of `elimBlocks false`. -/
theorem eval_elimBlocks {ι : Type*} [DecidableEq ι]
    (blocks : List (QuantKind × Finset ι)) (D : CompleteStructuredDNNF ι) (σ : ι → Bool) :
    (elimBlocks false blocks D).eval σ = QuantifiedCNF.evalPrefix blocks D.eval σ :=
  (eval_elimBlocks_aux blocks D).1 σ

/-- Determinism of `elimBlocks` when `D` is deterministic. -/
theorem isDeterministic_elimBlocks {ι : Type*} [DecidableEq ι]
    (neg : Bool) (blocks : List (QuantKind × Finset ι)) (D : CompleteStructuredDNNF ι)
    (hD : D.IsDeterministic) : (elimBlocks neg blocks D).IsDeterministic := by
  induction blocks generalizing neg with
  | nil =>
    cases neg
    · exact hD
    · exact D.isDeterministic_projectNotExists ∅
  | cons b rest _ =>
    rcases b with ⟨q, X⟩
    cases neg <;> cases q <;> simp only [elimBlocks]
    · exact CompleteStructuredDNNF.isDeterministic_projectExists _ _
    · exact CompleteStructuredDNNF.isDeterministic_projectNotExists _ _
    · exact CompleteStructuredDNNF.isDeterministic_projectNotExists _ _
    · exact CompleteStructuredDNNF.isDeterministic_projectExists _ _

/-- Width bound for `elimBlocks`: when the innermost quantifier is `.ex` (so the `true, []`
branch is never reached), `elimBlocks` invokes Theorem 5 once per block, yielding
`width ≤ iterExp blocks.length D.width`. -/
theorem width_elimBlocks_le {ι : Type*} [DecidableEq ι]
    (neg : Bool) (blocks : List (QuantKind × Finset ι)) (D : CompleteStructuredDNNF ι)
    (hinner : ∀ hne : blocks ≠ [], (blocks.getLast hne).1 = .ex)
    (hneg : neg = true → blocks ≠ []) :
    (elimBlocks neg blocks D).width ≤ iterExp blocks.length D.width := by
  induction blocks generalizing neg with
  | nil =>
    cases neg
    · exact le_rfl
    · exact absurd rfl (hneg rfl)
  | cons b rest ih =>
    rcases b with ⟨q, X⟩
    have hrest_inner : ∀ hne : rest ≠ [], (rest.getLast hne).1 = .ex := fun hne => by
      have hgl : ((q, X) :: rest).getLast (List.cons_ne_nil _ _) = rest.getLast hne :=
        List.getLast_cons hne
      rw [← hgl]
      exact hinner (List.cons_ne_nil _ _)
    cases q
    · have ih0 := ih false hrest_inner (fun h => by cases h)
      cases neg <;> simp only [elimBlocks, List.length_cons, iterExp_succ]
      · exact (CompleteStructuredDNNF.width_projectExists_le _ _).trans
          (Nat.pow_le_pow_right (by norm_num) ih0)
      · exact (CompleteStructuredDNNF.width_projectNotExists_le _ _).trans
          (Nat.pow_le_pow_right (by norm_num) ih0)
    · have hrest_ne : rest ≠ [] := by
        intro hnil
        subst hnil
        have hgl := hinner (List.cons_ne_nil _ _)
        simp at hgl
      have ih1 := ih true hrest_inner (fun _ => hrest_ne)
      cases neg <;> simp only [elimBlocks, List.length_cons, iterExp_succ]
      · exact (CompleteStructuredDNNF.width_projectNotExists_le _ _).trans
          (Nat.pow_le_pow_right (by norm_num) ih1)
      · exact (CompleteStructuredDNNF.width_projectExists_le _ _).trans
          (Nat.pow_le_pow_right (by norm_num) ih1)

/-- Variable set bound for `elimBlocks`: every bound block variable is eliminated. -/
theorem vars_elimBlocks_subset {ι : Type*} [DecidableEq ι]
    (neg : Bool) (blocks : List (QuantKind × Finset ι)) (D : CompleteStructuredDNNF ι) :
    (elimBlocks neg blocks D).vtree.vars ⊆
      D.vtree.vars \ blocks.foldr (fun b acc => b.2 ∪ acc) ∅ := by
  induction blocks generalizing neg with
  | nil =>
    cases neg
    · simp [elimBlocks]
    · simpa [elimBlocks] using D.vars_projectNotExists_subset ∅
  | cons b rest ih =>
    rcases b with ⟨q, X⟩
    have hsub : ∀ E : CompleteStructuredDNNF ι,
        E.vtree.vars ⊆ D.vtree.vars \ rest.foldr (fun b acc => b.2 ∪ acc) ∅ →
        E.vtree.vars \ X ⊆ D.vtree.vars \ (X ∪ rest.foldr (fun b acc => b.2 ∪ acc) ∅) := by
      intro E hE v hv
      rw [Finset.mem_sdiff] at hv ⊢
      have h1 := Finset.mem_sdiff.mp (hE hv.1)
      exact ⟨h1.1, fun hmem => (Finset.mem_union.mp hmem).elim hv.2 h1.2⟩
    cases neg <;> cases q <;> simp only [elimBlocks, List.foldr_cons]
    · exact (CompleteStructuredDNNF.vars_projectExists_subset _ _).trans (hsub _ (ih false))
    · exact (CompleteStructuredDNNF.vars_projectNotExists_subset _ _).trans (hsub _ (ih true))
    · exact (CompleteStructuredDNNF.vars_projectNotExists_subset _ _).trans (hsub _ (ih false))
    · exact (CompleteStructuredDNNF.vars_projectExists_subset _ _).trans (hsub _ (ih true))

/-- Non-extendedness of `elimBlocks` when the resulting vtree has at least 2 variables. -/
theorem isNonExtended_elimBlocks {ι : Type*} [DecidableEq ι]
    (neg : Bool) (blocks : List (QuantKind × Finset ι)) (D : CompleteStructuredDNNF ι)
    (hD : 2 ≤ D.vtree.vars.card → D.vtree.IsNonExtended)
    (h2 : 2 ≤ (elimBlocks neg blocks D).vtree.vars.card) :
    (elimBlocks neg blocks D).vtree.IsNonExtended := by
  cases blocks with
  | nil =>
    cases neg
    · exact hD h2
    · exact D.isNonExtended_projectNotExists ∅ h2
  | cons b rest =>
    rcases b with ⟨q, X⟩
    cases neg <;> cases q
    · exact CompleteStructuredDNNF.isNonExtended_projectExists _ _ h2
    · exact CompleteStructuredDNNF.isNonExtended_projectNotExists _ _ h2
    · exact CompleteStructuredDNNF.isNonExtended_projectNotExists _ _ h2
    · exact CompleteStructuredDNNF.isNonExtended_projectExists _ _ h2

end PrefixElimination

/-! ### Bottom-Up Model Counting on Deterministic Structured DNNFs -/

section ModelCounting

/-- Bottom-up model count of every gate in a `StructuredLayers`, over assignments to `T.vars`. -/
def StructuredLayers.modelCounts {ι : Type*} :
    {T : ExtVtree ι} → {k : ℕ} → StructuredLayers ι T k → (Fin k → ℕ)
  | _, _, .leaf _ _ _ => fun _ => 1
  | _, _, .constLeaf _ val => fun g => if val g then 1 else 0
  | _, _, .node left right _ _ andIn orIn => fun g =>
      ∑ a ∈ orIn g, left.modelCounts (andIn a).1 * right.modelCounts (andIn a).2

private theorem card_filter_prod_ext {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    (hdisj : Disjoint A B) (pA : (A → Bool) → Bool) (pB : (B → Bool) → Bool) :
    (Finset.univ.filter fun α : (A ∪ B : Finset ι) → Bool =>
      (pA (fun x => α ⟨x.1, Finset.mem_union_left B x.2⟩) &&
      pB (fun x => α ⟨x.1, Finset.mem_union_right A x.2⟩)) = true).card =
    (Finset.univ.filter fun α : A → Bool => pA α = true).card *
    (Finset.univ.filter fun β : B → Bool => pB β = true).card := by
  classical
  let e : ((A ∪ B : Finset ι) → Bool) ≃ (A → Bool) × (B → Bool) :=
    { toFun := fun α =>
        (fun x => α ⟨x.1, Finset.mem_union_left B x.2⟩,
         fun x => α ⟨x.1, Finset.mem_union_right A x.2⟩)
      invFun := fun p x =>
        if hx : x.1 ∈ A then p.1 ⟨x.1, hx⟩
        else p.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
      left_inv := fun α => by
        funext x
        by_cases hx : x.1 ∈ A
        · simp [hx]
        · simp [hx]
      right_inv := fun ⟨α, β⟩ => by
        ext x
        · simp [x.2]
        · have hxA : x.1 ∉ A := Finset.disjoint_right.mp hdisj x.2
          simp [hxA] }
  rw [← Finset.card_product]
  refine Finset.card_bij (fun α _ => e α) ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hα
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα.2⟩⟩
  · intro α₁ _ α₂ _ h; exact e.injective h
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    rw [Bool.and_eq_true]
    change pA (e (e.symm p)).1 = true ∧ pB (e (e.symm p)).2 = true
    rw [e.apply_symm_apply]
    exact ⟨h1, h2⟩

/-- For any valid vtree `T` and deterministic `StructuredLayers` `L`, `L.modelCounts g` equals
the number of assignments to `T.vars` satisfying gate `g`. -/
theorem StructuredLayers.modelCounts_eq_card {ι : Type*} [DecidableEq ι] :
    {T : ExtVtree ι} → {k : ℕ} → (L : StructuredLayers ι T k) →
    T.IsValid → L.IsDeterministic → ∀ g : Fin k,
    L.modelCounts g =
      (Finset.univ.filter fun α : T.vars → Bool =>
        L.eval (fun v => if hv : v ∈ T.vars then α ⟨v, hv⟩ else false) g = true).card
  | .leaf x, _, .leaf _ _ pol, _, _, g => by
    classical
    simp only [StructuredLayers.modelCounts, ExtVtree.vars, StructuredLayers.eval, beq_iff_eq]
    have hcard : (Finset.univ.filter fun α : ({x} : Finset ι) → Bool =>
        (if hv : x ∈ ({x} : Finset ι) then α ⟨x, hv⟩ else false) = pol g).card = 1 := by
      have huniq : Finset.univ.filter (fun α : ({x} : Finset ι) → Bool =>
          (if hv : x ∈ ({x} : Finset ι) then α ⟨x, hv⟩ else false) = pol g) =
          {fun _ => pol g} := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ↓reduceDIte]
        constructor
        · intro h; funext y; have hy : y = ⟨x, Finset.mem_singleton_self x⟩ := by
            ext; exact Finset.mem_singleton.mp y.2
          rw [hy, h]
        · intro h; rw [h]
      rw [huniq, Finset.card_singleton]
    exact hcard.symm
  | .constLeaf, _, .constLeaf _ val, _, _, g => by
    classical
    simp only [StructuredLayers.modelCounts, StructuredLayers.eval_constLeaf]
    by_cases hv : val g = true
    · simp only [hv, ↓reduceIte, Finset.filter_true]
      symm
      rw [Finset.card_eq_one]
      refine ⟨fun x => (Finset.notMem_empty _ x.2).elim, ?_⟩
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext x
      exact (Finset.notMem_empty _ x.2).elim
    · simp [hv]
  | .node T₁ T₂, _, .node left right _ _ andIn orIn, hvalid, hdet, g => by
    classical
    obtain ⟨hv₁, hv₂, hdisj⟩ := hvalid
    obtain ⟨hd₁, hd₂, hmut⟩ := hdet
    simp only [StructuredLayers.modelCounts]
    let S : Fin _ → Finset ((T₁.node T₂).vars → Bool) := fun a =>
      Finset.univ.filter fun α =>
        left.eval (fun v => if hv : v ∈ (T₁.node T₂).vars then α ⟨v, hv⟩ else false)
          (andIn a).1 = true ∧
        right.eval (fun v => if hv : v ∈ (T₁.node T₂).vars then α ⟨v, hv⟩ else false)
          (andIn a).2 = true
    have hfilter_eq : (Finset.univ.filter fun α : (T₁.node T₂).vars → Bool =>
        (StructuredLayers.node left right _ _ andIn orIn).eval
          (fun v => if hv : v ∈ (T₁.node T₂).vars then α ⟨v, hv⟩ else false) g = true) =
        (orIn g).biUnion S := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S,
        StructuredLayers.eval_node, Bool.and_eq_true, decide_eq_true_eq]
    rw [hfilter_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [left.modelCounts_eq_card hv₁ hd₁ (andIn a).1,
        right.modelCounts_eq_card hv₂ hd₂ (andIn a).2]
      have hS_eq : S a = Finset.univ.filter fun α : (T₁.node T₂).vars → Bool =>
          (left.eval
            (fun v => if hv : v ∈ T₁.vars then α ⟨v, Finset.mem_union_left _ hv⟩ else false)
            (andIn a).1 &&
          right.eval
            (fun v => if hv : v ∈ T₂.vars then α ⟨v, Finset.mem_union_right _ hv⟩ else false)
            (andIn a).2) = true := by
        ext α
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
        refine and_congr ?_ ?_
        · rw [left.eval_congr
            (σ₂ := fun v => if hv : v ∈ T₁.vars then α ⟨v, Finset.mem_union_left _ hv⟩ else false)
            (fun v hv => by simp [hv])]
        · rw [right.eval_congr
            (σ₂ := fun v => if hv : v ∈ T₂.vars then α ⟨v, Finset.mem_union_right _ hv⟩ else false)
            (fun v hv => by simp [hv])]
      rw [hS_eq]
      exact (card_filter_prod_ext hdisj
        (fun α => left.eval (fun v => if hv : v ∈ T₁.vars then α ⟨v, hv⟩ else false) (andIn a).1)
        (fun β => right.eval (fun v => if hv : v ∈ T₂.vars then β ⟨v, hv⟩ else false)
          (andIn a).2)).symm
    · intro a₁ ha₁ a₂ ha₂ hne
      change Disjoint (S a₁) (S a₂)
      rw [Finset.disjoint_left]
      intro α h1 h2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hmut g a₁ a₂ ha₁ ha₂ hne _ ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Model count of a `CompleteStructuredDNNF` over a declared variable set `S ⊇ D.vtree.vars`:
multiplies the root count on `D.vtree.vars` by `2 ^ (S \ D.vtree.vars).card`. -/
def CompleteStructuredDNNF.modelCountOn {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (S : Finset ι) : ℕ :=
  D.layers.modelCounts D.root * 2 ^ (S \ D.vtree.vars).card

/-- For a deterministic `CompleteStructuredDNNF` `D` with `D.vtree.vars ⊆ S`,
`D.modelCountOn S` equals the exact number of satisfying assignments over `S`. -/
theorem CompleteStructuredDNNF.modelCountOn_eq_card {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (hdet : D.IsDeterministic) {S : Finset ι}
    (hsub : D.vtree.vars ⊆ S) :
    D.modelCountOn S =
      (Finset.univ.filter fun α : S → Bool =>
        D.eval (fun v => if hv : v ∈ S then α ⟨v, hv⟩ else false) = true).card := by
  classical
  unfold CompleteStructuredDNNF.modelCountOn
  rw [D.layers.modelCounts_eq_card D.validVtree hdet D.root]
  have hS_eq : D.vtree.vars ∪ (S \ D.vtree.vars) = S := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint D.vtree.vars (S \ D.vtree.vars) := Finset.disjoint_sdiff
  have h2 : 2 ^ (S \ D.vtree.vars).card =
      (Finset.univ.filter fun _ : (S \ D.vtree.vars : Finset ι) → Bool => true = true).card := by
    simp [Finset.card_univ]
  rw [h2, ← card_filter_prod_ext hdisj
    (fun α => D.layers.eval (fun v => if hv : v ∈ D.vtree.vars then α ⟨v, hv⟩ else false) D.root)
    (fun _ => true)]
  refine Finset.card_bij
    (fun (α : (D.vtree.vars ∪ (S \ D.vtree.vars) : Finset ι) → Bool) _ =>
      fun x : S => α ⟨x.1, (Finset.ext_iff.mp hS_eq x.1).mpr x.2⟩) ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_true] at hα ⊢
    change D.layers.eval _ D.root = true
    have heq := D.layers.eval_congr
      (σ₁ := fun v => if hv : v ∈ D.vtree.vars then α ⟨v, Finset.mem_union_left _ hv⟩ else false)
      (σ₂ := fun v => if hv : v ∈ S then α ⟨v, (Finset.ext_iff.mp hS_eq v).mpr hv⟩ else false)
      (fun v hv => by have hvS : v ∈ S := hsub hv; simp [hv, hvS]) D.root
    exact heq ▸ hα
  · intro α₁ _ α₂ _ h
    funext x
    have := congrFun h ⟨x.1, (Finset.ext_iff.mp hS_eq x.1).mp x.2⟩
    simpa using this
  · intro β hβ
    refine ⟨fun x => β ⟨x.1, (Finset.ext_iff.mp hS_eq x.1).mp x.2⟩, ?_, by funext x; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_true] at hβ ⊢
    change D.layers.eval _ D.root = true at hβ
    have heq := D.layers.eval_congr
      (σ₁ := fun v => if hv : v ∈ D.vtree.vars then β ⟨v, hsub hv⟩ else false)
      (σ₂ := fun v => if hv : v ∈ S then β ⟨v, hv⟩ else false)
      (fun v hv => by have hvS : v ∈ S := hsub hv; simp [hv, hvS]) D.root
    exact heq.symm ▸ hβ

end ModelCounting

end Papers.lipics_stacs_2019_18
