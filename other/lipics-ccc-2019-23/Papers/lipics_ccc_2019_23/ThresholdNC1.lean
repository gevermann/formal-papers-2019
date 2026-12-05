module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Carboni Oliveira, Rahul Santhanam,
   Srikanth Srinivasan, "Parity Helps to Compute Majority", lipics-ccc-2019-23, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2019.23. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.UnboundedFanIn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 2.2: `UnboundedCircuit` Combinators and Block-DNF Simulation of `NC¹`

This module provides reusable unbounded-fan-in De Morgan circuit (`BooleanCircuit.UnboundedCircuit`)
combinators and the generic block-DNF depth-reduction simulation from bounded-fan-in circuits
(`BooleanCircuit.Circuit`) to constant-depth unbounded-fan-in circuits, used in the proof of
Lemma 7 of Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `ucConst`, `ucCompl`, `ucMapInput`: constant, negation, and input-renaming combinators on
  `BooleanCircuit.UnboundedCircuit`.

## Main results

* `ucBigInf_exists`, `ucBigSup_exists`: unbounded-fan-in conjunction and disjunction of a family
  of `UnboundedCircuit`s with depth overhead `+ 1` and additive size `+ 1`.
* `circuit_to_unbounded_blockDNF`: simulates any fan-in-2 `Circuit` of depth `≤ K * b` by an
  `UnboundedCircuit` of `altDepth ≤ 2 * K` and size `≤ K * C.size * (2 ^ b + 2 ^ (2 ^ b) + 1)`.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset BooleanCircuit

/-! ### Section 1: `UnboundedCircuit` Combinators -/

private lemma fin_strong_rec_ub {n : ℕ} (P : Fin n → Prop)
    (h : ∀ k : Fin n, (∀ j : Fin k.val, P ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) → P k) :
    ∀ k : Fin n, P k := fun k ↦
  (Nat.strongRecOn (motive := fun m ↦ ∀ hm : m < n, P ⟨m, hm⟩) k.val fun m ih hm ↦
    h ⟨m, hm⟩ fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hm)) k.isLt

private lemma finset_inf_bool_eq_true_iff {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    s.inf f = true ↔ ∀ i ∈ s, f i = true := by
  simpa [top_eq_true] using (Finset.inf_eq_top_iff (S := s) (f := f))

private lemma finset_sup_bool_eq_true_iff {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    s.sup f = true ↔ ∃ i ∈ s, f i = true := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hbot : s.sup f = false := by
      rw [← bot_eq_false, Finset.sup_eq_bot_iff]
      intro i hi
      rw [bot_eq_false]
      exact Bool.eq_false_iff.mpr (hnone i hi)
    rw [hbot] at h; exact Bool.false_ne_true h
  · rintro ⟨i, hi, hfi⟩
    have hle : f i ≤ s.sup f := Finset.le_sup hi
    rw [hfi] at hle
    cases h : s.sup f
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl

private noncomputable def ucGateCastLE {α : Type*} {k m : ℕ} (h : k ≤ m) :
    UnboundedGate α k → UnboundedGate α m
  | .compl w => .compl (w.castLE h)
  | .inf ws =>
    let _ := Classical.decEq (Wire α m)
    .inf (ws.image (Wire.castLE h))
  | .sup ws =>
    let _ := Classical.decEq (Wire α m)
    .sup (ws.image (Wire.castLE h))

private lemma ucGateCastLE_evalVal {α : Type*} {k m : ℕ} (h : k ≤ m) (v : α → Bool)
    (prev : Fin m → Bool) (g : UnboundedGate α k) :
    (ucGateCastLE h g).evalVal v prev = g.evalVal v (fun j ↦ prev (j.castLE h)) := by
  classical
  cases g with
  | compl w => simp [ucGateCastLE]
  | inf ws =>
    simp only [ucGateCastLE, UnboundedGate.evalVal_inf, Finset.inf_image]
    congr 1; funext w; exact Wire.evalVal_castLE h v prev w
  | sup ws =>
    simp only [ucGateCastLE, UnboundedGate.evalVal_sup, Finset.sup_image]
    congr 1; funext w; exact Wire.evalVal_castLE h v prev w

private lemma ucGateCastLE_altDepthVal {α : Type*} {k m : ℕ} (h : k ≤ m)
    (prev : Fin m → ℕ) (g : UnboundedGate α k) :
    (ucGateCastLE h g).altDepthVal prev = g.altDepthVal (fun j ↦ prev (j.castLE h)) := by
  classical
  cases g with
  | compl w => simp [ucGateCastLE]
  | inf ws =>
    simp only [ucGateCastLE, UnboundedGate.altDepthVal_inf, Finset.sup_image]
    congr 2; funext w; exact Wire.depthVal_castLE h prev w
  | sup ws =>
    simp only [ucGateCastLE, UnboundedGate.altDepthVal_sup, Finset.sup_image]
    congr 2; funext w; exact Wire.depthVal_castLE h prev w

/-- Zero-gate constant `UnboundedCircuit` outputting `b`. -/
def ucConst {α : Type*} (b : Bool) : UnboundedCircuit α where
  size := 0
  gates k := Fin.elim0 k
  output := .const b

theorem ucConst_size {α : Type*} (b : Bool) : (ucConst (α := α) b).size = 0 := by
  rfl

theorem ucConst_eval {α : Type*} (b : Bool) (v : α → Bool) :
    (ucConst b).eval v = b := by
  simp [ucConst, UnboundedCircuit.eval_def]

theorem ucConst_altDepth {α : Type*} (b : Bool) :
    (ucConst (α := α) b).altDepth = 0 := by
  simp [ucConst, UnboundedCircuit.altDepth_def, UnboundedCircuit.wireAltDepth_def]

private noncomputable def ucGateMapInput {α β : Type*} {k : ℕ} (f : α → β) :
    UnboundedGate α k → UnboundedGate β k
  | .compl w => .compl (w.mapInput f)
  | .inf ws =>
    let _ := Classical.decEq (Wire β k)
    .inf (ws.image (Wire.mapInput f))
  | .sup ws =>
    let _ := Classical.decEq (Wire β k)
    .sup (ws.image (Wire.mapInput f))

/-- Rename the input variables of an `UnboundedCircuit` along `f : α → β`. -/
noncomputable def ucMapInput {α β : Type*} (f : α → β) (C : UnboundedCircuit α) :
    UnboundedCircuit β where
  size := C.size
  gates k := ucGateMapInput f (C.gates k)
  output := C.output.mapInput f

theorem ucMapInput_size {α β : Type*} (f : α → β) (C : UnboundedCircuit α) :
    (ucMapInput f C).size = C.size := by
  rfl

private lemma ucMapInput_gateVal {α β : Type*} (f : α → β) (C : UnboundedCircuit α)
    (v : β → Bool) (k : Fin C.size) :
    (ucMapInput f C).gateVal v k = C.gateVal (v ∘ f) k := by
  refine fin_strong_rec_ub (fun k ↦ (ucMapInput f C).gateVal v k = C.gateVal (v ∘ f) k)
    (fun k ih ↦ ?_) k
  classical
  have h1 := UnboundedCircuit.gateVal_eq (ucMapInput f C) v k
  have h2 := UnboundedCircuit.gateVal_eq C (v ∘ f) k
  rw [h1, h2]
  have hgate : (ucMapInput f C).gates k = ucGateMapInput f (C.gates k) := rfl
  rw [hgate]
  cases h : C.gates k with
  | compl w =>
    simp only [ucGateMapInput, UnboundedGate.evalVal_compl, Wire.evalVal_mapInput]
    congr 2; funext j; exact ih j
  | inf ws =>
    simp only [ucGateMapInput, UnboundedGate.evalVal_inf, Finset.inf_image]
    congr 1; funext w
    dsimp only [Function.comp_apply]
    rw [Wire.evalVal_mapInput]
    congr 1; funext j; exact ih j
  | sup ws =>
    simp only [ucGateMapInput, UnboundedGate.evalVal_sup, Finset.sup_image]
    congr 1; funext w
    dsimp only [Function.comp_apply]
    rw [Wire.evalVal_mapInput]
    congr 1; funext j; exact ih j

theorem ucMapInput_eval {α β : Type*} (f : α → β) (C : UnboundedCircuit α) (v : β → Bool) :
    (ucMapInput f C).eval v = C.eval (v ∘ f) := by
  rw [UnboundedCircuit.eval_def, UnboundedCircuit.eval_def, UnboundedCircuit.wireVal_def,
    UnboundedCircuit.wireVal_def]
  change Wire.evalVal v (fun j : Fin C.size ↦ (ucMapInput f C).gateVal v j)
    (C.output.mapInput f) = _
  rw [Wire.evalVal_mapInput]
  congr 1; funext j; exact ucMapInput_gateVal f C v j

private lemma ucMapInput_gateAltDepth {α β : Type*} (f : α → β) (C : UnboundedCircuit α)
    (k : Fin C.size) :
    (ucMapInput f C).gateAltDepth k = C.gateAltDepth k := by
  refine fin_strong_rec_ub (fun k ↦ (ucMapInput f C).gateAltDepth k = C.gateAltDepth k)
    (fun k ih ↦ ?_) k
  classical
  have h1 := UnboundedCircuit.gateAltDepth_eq (ucMapInput f C) k
  have h2 := UnboundedCircuit.gateAltDepth_eq C k
  rw [h1, h2]
  have hgate : (ucMapInput f C).gates k = ucGateMapInput f (C.gates k) := rfl
  rw [hgate]
  cases h : C.gates k with
  | compl w =>
    simp only [ucGateMapInput, UnboundedGate.altDepthVal_compl, Wire.depthVal_mapInput]
    congr 1; funext j; exact ih j
  | inf ws =>
    simp only [ucGateMapInput, UnboundedGate.altDepthVal_inf, Finset.sup_image]
    congr 2; funext w
    dsimp only [Function.comp_apply]
    rw [Wire.depthVal_mapInput]
    congr 1; funext j; exact ih j
  | sup ws =>
    simp only [ucGateMapInput, UnboundedGate.altDepthVal_sup, Finset.sup_image]
    congr 2; funext w
    dsimp only [Function.comp_apply]
    rw [Wire.depthVal_mapInput]
    congr 1; funext j; exact ih j

theorem ucMapInput_altDepth {α β : Type*} (f : α → β) (C : UnboundedCircuit α) :
    (ucMapInput f C).altDepth = C.altDepth := by
  rw [UnboundedCircuit.altDepth_def, UnboundedCircuit.altDepth_def,
    UnboundedCircuit.wireAltDepth_def, UnboundedCircuit.wireAltDepth_def]
  change Wire.depthVal (fun j : Fin C.size ↦ (ucMapInput f C).gateAltDepth j)
    (C.output.mapInput f) = _
  rw [Wire.depthVal_mapInput]
  congr 1; funext j; exact ucMapInput_gateAltDepth f C j

private noncomputable def ucAppendGate {α : Type*} (U : UnboundedCircuit α)
    (g : UnboundedGate α U.size) : UnboundedCircuit α where
  size := U.size + 1
  gates k :=
    if hk : k.val < U.size then U.gates ⟨k.val, hk⟩
    else ucGateCastLE (by omega) g
  output := .gate ⟨U.size, Nat.lt_succ_self _⟩

private lemma ucAppendGate_gateVal_lt {α : Type*} (U : UnboundedCircuit α)
    (g : UnboundedGate α U.size) (v : α → Bool) (k : Fin U.size) :
    (ucAppendGate U g).gateVal v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = U.gateVal v k := by
  refine fin_strong_rec_ub
    (fun k ↦ (ucAppendGate U g).gateVal v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = U.gateVal v k)
    (fun k ih ↦ ?_) k
  rw [UnboundedCircuit.gateVal_eq, UnboundedCircuit.gateVal_eq]
  simp only [ucAppendGate, k.isLt, dite_true]
  congr 1; funext j; exact ih j

private lemma ucAppendGate_gateAltDepth_lt {α : Type*} (U : UnboundedCircuit α)
    (g : UnboundedGate α U.size) (k : Fin U.size) :
    (ucAppendGate U g).gateAltDepth ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = U.gateAltDepth k := by
  refine fin_strong_rec_ub
    (fun k ↦ (ucAppendGate U g).gateAltDepth ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = U.gateAltDepth k)
    (fun k ih ↦ ?_) k
  rw [UnboundedCircuit.gateAltDepth_eq, UnboundedCircuit.gateAltDepth_eq]
  simp only [ucAppendGate, k.isLt, dite_true]
  congr 1; funext j; exact ih j

private lemma ucAppendGate_eval {α : Type*} (U : UnboundedCircuit α)
    (g : UnboundedGate α U.size) (v : α → Bool) :
    (ucAppendGate U g).eval v = g.evalVal v (fun j ↦ U.gateVal v j) := by
  rw [UnboundedCircuit.eval_def]
  simp only [ucAppendGate, UnboundedCircuit.wireVal_gate]
  rw [UnboundedCircuit.gateVal_eq]
  simp only [lt_self_iff_false, dite_false, ucGateCastLE_evalVal]
  congr 1; funext j; exact ucAppendGate_gateVal_lt U g v j

private lemma ucAppendGate_altDepth {α : Type*} (U : UnboundedCircuit α)
    (g : UnboundedGate α U.size) :
    (ucAppendGate U g).altDepth = g.altDepthVal (fun j ↦ U.gateAltDepth j) := by
  rw [UnboundedCircuit.altDepth_def, UnboundedCircuit.wireAltDepth_def]
  simp only [ucAppendGate, Wire.depthVal_gate]
  rw [UnboundedCircuit.gateAltDepth_eq]
  simp only [lt_self_iff_false, dite_false, ucGateCastLE_altDepthVal]
  congr 1; funext j; exact ucAppendGate_gateAltDepth_lt U g j

/-- Negate the output of an `UnboundedCircuit`, adding one negation gate and zero `altDepth`. -/
noncomputable def ucCompl {α : Type*} (U : UnboundedCircuit α) : UnboundedCircuit α :=
  ucAppendGate U (.compl U.output)

theorem ucCompl_size {α : Type*} (U : UnboundedCircuit α) :
    (ucCompl U).size = U.size + 1 := by
  rfl

theorem ucCompl_eval {α : Type*} (U : UnboundedCircuit α) (v : α → Bool) :
    (ucCompl U).eval v = !(U.eval v) := by
  rw [ucCompl, ucAppendGate_eval, UnboundedGate.evalVal_compl, UnboundedCircuit.eval_def,
    UnboundedCircuit.wireVal_def, Bool.compl_eq_bnot]

theorem ucCompl_altDepth {α : Type*} (U : UnboundedCircuit α) :
    (ucCompl U).altDepth = U.altDepth := by
  rw [ucCompl, ucAppendGate_altDepth, UnboundedGate.altDepthVal_compl,
    UnboundedCircuit.altDepth_def, UnboundedCircuit.wireAltDepth_def]

private def ucWireSubst {α β : Type*} {s k : ℕ} (inWires : β → Wire α s) :
    Wire β k → Wire α (s + k)
  | .const b => .const b
  | .input x => (inWires x).castLE (Nat.le_add_right s k)
  | .gate j => .gate ⟨s + j.val, by omega⟩

private noncomputable def ucGateSubst {α β : Type*} {s k : ℕ} (inWires : β → Wire α s) :
    UnboundedGate β k → UnboundedGate α (s + k)
  | .compl w => .compl (ucWireSubst inWires w)
  | .inf ws =>
    let _ := Classical.decEq (Wire α (s + k))
    .inf (ws.image (ucWireSubst inWires))
  | .sup ws =>
    let _ := Classical.decEq (Wire α (s + k))
    .sup (ws.image (ucWireSubst inWires))

private noncomputable def ucAppendWithInputs {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) : UnboundedCircuit α where
  size := U.size + G.size
  gates k :=
    if hk : k.val < U.size then U.gates ⟨k.val, hk⟩
    else
      let j : Fin G.size := ⟨k.val - U.size, by omega⟩
      ucGateCastLE (by dsimp only [j]; omega) (ucGateSubst inWires (G.gates j))
  output := ucWireSubst inWires G.output

private lemma ucAppendWithInputs_gateVal_left {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) (v : α → Bool) (k : Fin U.size) :
    (ucAppendWithInputs U G inWires).gateVal v ⟨k.val, Nat.lt_of_lt_of_le k.isLt
      (Nat.le_add_right _ _)⟩ = U.gateVal v k := by
  refine fin_strong_rec_ub
    (fun k ↦ (ucAppendWithInputs U G inWires).gateVal v
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩ = U.gateVal v k)
    (fun k ih ↦ ?_) k
  rw [UnboundedCircuit.gateVal_eq, UnboundedCircuit.gateVal_eq]
  simp only [ucAppendWithInputs, k.isLt, dite_true]
  congr 1; funext j; exact ih j

private lemma ucAppendWithInputs_gateAltDepth_left {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) (k : Fin U.size) :
    (ucAppendWithInputs U G inWires).gateAltDepth ⟨k.val, Nat.lt_of_lt_of_le k.isLt
      (Nat.le_add_right _ _)⟩ = U.gateAltDepth k := by
  refine fin_strong_rec_ub
    (fun k ↦ (ucAppendWithInputs U G inWires).gateAltDepth
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩ = U.gateAltDepth k)
    (fun k ih ↦ ?_) k
  rw [UnboundedCircuit.gateAltDepth_eq, UnboundedCircuit.gateAltDepth_eq]
  simp only [ucAppendWithInputs, k.isLt, dite_true]
  congr 1; funext j; exact ih j

private lemma ucAppendWithInputs_size_le {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) :
    U.size ≤ (ucAppendWithInputs U G inWires).size :=
  Nat.le_add_right U.size G.size

private lemma ucAppendWithInputs_wireVal_left {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) (v : α → Bool)
    (w : Wire α U.size) :
    (ucAppendWithInputs U G inWires).wireVal v le_rfl
        (w.castLE (ucAppendWithInputs_size_le U G inWires)) =
      U.wireVal v le_rfl w := by
  rw [UnboundedCircuit.wireVal_def, UnboundedCircuit.wireVal_def, Wire.evalVal_castLE]
  congr 1; funext j; exact ucAppendWithInputs_gateVal_left U G inWires v j

private lemma ucAppendWithInputs_wireAltDepth_left {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) (w : Wire α U.size) :
    (ucAppendWithInputs U G inWires).wireAltDepth le_rfl
        (w.castLE (ucAppendWithInputs_size_le U G inWires)) =
      U.wireAltDepth le_rfl w := by
  rw [UnboundedCircuit.wireAltDepth_def, UnboundedCircuit.wireAltDepth_def, Wire.depthVal_castLE]
  congr 1; funext j; exact ucAppendWithInputs_gateAltDepth_left U G inWires j

private lemma ucWireSubst_evalVal {α β : Type*} {s k : ℕ} (inWires : β → Wire α s)
    (v : α → Bool) (prev : Fin (s + k) → Bool) (w : Wire β k) :
    (ucWireSubst inWires w).evalVal v prev =
      w.evalVal (fun x ↦ (inWires x).evalVal v (fun j ↦ prev ⟨j.val, by omega⟩))
        (fun j ↦ prev ⟨s + j.val, by omega⟩) := by
  cases w with
  | const b => cases b <;> rfl
  | input x => simp only [ucWireSubst, Wire.evalVal_castLE, Wire.evalVal_input]; rfl
  | gate j => rfl

private lemma ucAppendWithInputs_gateVal_right {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) (v : α → Bool) (k : Fin G.size) :
    (ucAppendWithInputs U G inWires).gateVal v
      ⟨U.size + k.val, Nat.add_lt_add_left k.isLt U.size⟩ =
      G.gateVal (fun x ↦ U.wireVal v le_rfl (inWires x)) k := by
  refine fin_strong_rec_ub
    (fun k ↦ (ucAppendWithInputs U G inWires).gateVal v
      ⟨U.size + k.val, Nat.add_lt_add_left k.isLt U.size⟩ =
      G.gateVal (fun x ↦ U.wireVal v le_rfl (inWires x)) k)
    (fun k ih ↦ ?_) k
  classical
  have h1 := UnboundedCircuit.gateVal_eq (ucAppendWithInputs U G inWires) v
    ⟨U.size + k.val, Nat.add_lt_add_left k.isLt U.size⟩
  have h2 := UnboundedCircuit.gateVal_eq G (fun x ↦ U.wireVal v le_rfl (inWires x)) k
  rw [h1, h2]
  have hnot : ¬ U.size + k.val < U.size := by omega
  have hgate : (ucAppendWithInputs U G inWires).gates
      ⟨U.size + k.val, Nat.add_lt_add_left k.isLt U.size⟩ =
      ucGateCastLE (by dsimp; omega) (ucGateSubst inWires (G.gates k)) := by
    change (if hk : U.size + k.val < U.size then _ else _) = _
    simp only [hnot, dite_false]
    have hsub : ∀ (j : Fin G.size) (h : U.size + j.val ≤ U.size + k.val),
        j = k → ucGateCastLE h (ucGateSubst inWires (G.gates j)) =
          ucGateCastLE (by omega) (ucGateSubst inWires (G.gates k)) := by
      rintro j h rfl; rfl
    exact hsub _ _ (by ext; exact Nat.add_sub_cancel_left _ _)
  rw [hgate, ucGateCastLE_evalVal]
  simp only [Fin.val_castLE]
  have hwire : ∀ (w : Wire β k.val),
      (ucWireSubst inWires w).evalVal v
        (fun j : Fin (U.size + k.val) ↦
          (ucAppendWithInputs U G inWires).gateVal v
            ⟨j.val, Nat.lt_trans j.isLt (Nat.add_lt_add_left k.isLt U.size)⟩) =
      w.evalVal (fun x ↦ U.wireVal v le_rfl (inWires x))
        (fun j : Fin k.val ↦ G.gateVal (fun x ↦ U.wireVal v le_rfl (inWires x))
          ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
    intro w
    rw [ucWireSubst_evalVal]
    congr 1
    · funext x
      rw [UnboundedCircuit.wireVal_def]
      congr 1; funext j; exact ucAppendWithInputs_gateVal_left U G inWires v j
    · funext j; exact ih j
  cases hg : G.gates k with
  | compl w => simp only [ucGateSubst, UnboundedGate.evalVal_compl, hwire w]
  | inf ws =>
    simp only [ucGateSubst, UnboundedGate.evalVal_inf, Finset.inf_image]
    congr 1; funext w; exact hwire w
  | sup ws =>
    simp only [ucGateSubst, UnboundedGate.evalVal_sup, Finset.sup_image]
    congr 1; funext w; exact hwire w

private lemma ucAppendWithInputs_eval {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) (v : α → Bool) :
    (ucAppendWithInputs U G inWires).eval v =
      G.eval (fun x ↦ U.wireVal v le_rfl (inWires x)) := by
  rw [UnboundedCircuit.eval_def, UnboundedCircuit.eval_def, UnboundedCircuit.wireVal_def,
    UnboundedCircuit.wireVal_def]
  change Wire.evalVal v
      (fun j : Fin (U.size + G.size) ↦ (ucAppendWithInputs U G inWires).gateVal v j)
      (ucWireSubst inWires G.output) = _
  rw [ucWireSubst_evalVal]
  congr 1
  · funext x
    rw [UnboundedCircuit.wireVal_def]
    congr 1; funext j; exact ucAppendWithInputs_gateVal_left U G inWires v j
  · funext j; exact ucAppendWithInputs_gateVal_right U G inWires v j

private lemma ucAppendWithInputs_gateAltDepth_right_le {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) {d : ℕ}
    (hd : ∀ x, U.wireAltDepth le_rfl (inWires x) ≤ d) (k : Fin G.size) :
    (ucAppendWithInputs U G inWires).gateAltDepth
      ⟨U.size + k.val, Nat.add_lt_add_left k.isLt U.size⟩ ≤
      G.gateAltDepth k + d := by
  refine fin_strong_rec_ub
    (fun k ↦ (ucAppendWithInputs U G inWires).gateAltDepth
      ⟨U.size + k.val, Nat.add_lt_add_left k.isLt U.size⟩ ≤
      G.gateAltDepth k + d)
    (fun k ih ↦ ?_) k
  classical
  have h1 := UnboundedCircuit.gateAltDepth_eq (ucAppendWithInputs U G inWires)
    ⟨U.size + k.val, Nat.add_lt_add_left k.isLt U.size⟩
  have h2 := UnboundedCircuit.gateAltDepth_eq G k
  rw [h1, h2]
  have hnot : ¬ U.size + k.val < U.size := by omega
  have hgate : (ucAppendWithInputs U G inWires).gates
      ⟨U.size + k.val, Nat.add_lt_add_left k.isLt U.size⟩ =
      ucGateCastLE (by dsimp; omega) (ucGateSubst inWires (G.gates k)) := by
    change (if hk : U.size + k.val < U.size then _ else _) = _
    simp only [hnot, dite_false]
    have hsub : ∀ (j : Fin G.size) (h : U.size + j.val ≤ U.size + k.val),
        j = k → ucGateCastLE h (ucGateSubst inWires (G.gates j)) =
          ucGateCastLE (by omega) (ucGateSubst inWires (G.gates k)) := by
      rintro j h rfl; rfl
    exact hsub _ _ (by ext; exact Nat.add_sub_cancel_left _ _)
  rw [hgate, ucGateCastLE_altDepthVal]
  simp only [Fin.val_castLE]
  have hwire_le : ∀ (w : Wire β k.val),
      (ucWireSubst inWires w).depthVal
        (fun j : Fin (U.size + k.val) ↦
          (ucAppendWithInputs U G inWires).gateAltDepth
            ⟨j.val, Nat.lt_trans j.isLt (Nat.add_lt_add_left k.isLt U.size)⟩) ≤
      w.depthVal (fun j : Fin k.val ↦ G.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) +
        d := by
    intro w
    cases w with
    | const b => simp [ucWireSubst]
    | input x =>
      simp only [ucWireSubst, Wire.depthVal_castLE, Wire.depthVal_input, zero_add, Fin.val_castLE]
      have hleft : (inWires x).depthVal (fun j : Fin U.size ↦
          (ucAppendWithInputs U G inWires).gateAltDepth
            ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
          U.wireAltDepth le_rfl (inWires x) := by
        rw [UnboundedCircuit.wireAltDepth_def]
        congr 1; funext j; exact ucAppendWithInputs_gateAltDepth_left U G inWires j
      rw [hleft]; exact hd x
    | gate j =>
      simp only [ucWireSubst, Wire.depthVal_gate]
      exact ih j
  cases hg : G.gates k with
  | compl w =>
    simp only [ucGateSubst, UnboundedGate.altDepthVal_compl]
    exact hwire_le w
  | inf ws =>
    simp only [ucGateSubst, UnboundedGate.altDepthVal_inf, Finset.sup_image]
    rw [Nat.add_right_comm]
    refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
    exact le_trans (hwire_le w) (Nat.add_le_add_right (Finset.le_sup hw) d)
  | sup ws =>
    simp only [ucGateSubst, UnboundedGate.altDepthVal_sup, Finset.sup_image]
    rw [Nat.add_right_comm]
    refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
    exact le_trans (hwire_le w) (Nat.add_le_add_right (Finset.le_sup hw) d)

private lemma ucAppendWithInputs_altDepth_le {α β : Type*} (U : UnboundedCircuit α)
    (G : UnboundedCircuit β) (inWires : β → Wire α U.size) {d : ℕ}
    (hd : ∀ x, U.wireAltDepth le_rfl (inWires x) ≤ d) :
    (ucAppendWithInputs U G inWires).altDepth ≤ G.altDepth + d := by
  rw [UnboundedCircuit.altDepth_def, UnboundedCircuit.altDepth_def,
    UnboundedCircuit.wireAltDepth_def, UnboundedCircuit.wireAltDepth_def]
  change Wire.depthVal
      (fun j : Fin (U.size + G.size) ↦ (ucAppendWithInputs U G inWires).gateAltDepth j)
      (ucWireSubst inWires G.output) ≤ _
  cases h : G.output with
  | const b => simp [ucWireSubst]
  | input x =>
    simp only [ucWireSubst, Wire.depthVal_castLE, Wire.depthVal_input, zero_add]
    have hleft : (inWires x).depthVal (fun j : Fin U.size ↦
        (ucAppendWithInputs U G inWires).gateAltDepth
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        U.wireAltDepth le_rfl (inWires x) := by
      rw [UnboundedCircuit.wireAltDepth_def]
      congr 1; funext j; exact ucAppendWithInputs_gateAltDepth_left U G inWires j
    exact le_trans (le_of_eq hleft) (hd x)
  | gate j =>
    simp only [ucWireSubst, Wire.depthVal_gate]
    exact ucAppendWithInputs_gateAltDepth_right_le U G inWires hd j

private lemma ucPack_exists {α : Type*} :
    ∀ (m : ℕ) (D : Fin m → UnboundedCircuit α),
      ∃ (U : UnboundedCircuit α) (ws : Fin m → Wire α U.size),
        U.size = ∑ i : Fin m, (D i).size ∧
        (∀ (i : Fin m) (v : α → Bool), U.wireVal v le_rfl (ws i) = (D i).eval v) ∧
        (∀ i : Fin m, U.wireAltDepth le_rfl (ws i) ≤ (D i).altDepth)
  | 0, _ => ⟨ucConst false, Fin.elim0, by simp [ucConst], fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | m + 1, D => by
    obtain ⟨U, ws, hsize, hval, hdep⟩ := ucPack_exists m (fun i ↦ D i.castSucc)
    let U' := ucAppendWithInputs U (D (Fin.last m)) (fun x ↦ .input x)
    let ws' : Fin (m + 1) → Wire α U'.size :=
      Fin.snoc (α := fun _ ↦ Wire α U'.size)
        (fun i ↦ (ws i).castLE (ucAppendWithInputs_size_le U (D (Fin.last m)) (fun x ↦ .input x)))
        U'.output
    refine ⟨U', ws', ?_, ?_, ?_⟩
    · simp only [U', ucAppendWithInputs, hsize, Fin.sum_univ_castSucc]
    · intro i v
      refine Fin.lastCases ?_ ?_ i
      · simp only [ws', Fin.snoc_last]
        rw [← UnboundedCircuit.eval_def, ucAppendWithInputs_eval]
        congr 1; funext x; simp [UnboundedCircuit.wireVal_input]
      · intro j
        simp only [ws', Fin.snoc_castSucc]
        rw [ucAppendWithInputs_wireVal_left, hval j v]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [ws', Fin.snoc_last]
        rw [← UnboundedCircuit.altDepth_def]
        have hle := ucAppendWithInputs_altDepth_le U (D (Fin.last m)) (fun x ↦ .input x)
          (d := 0) (fun x ↦ by simp [UnboundedCircuit.wireAltDepth_def])
        omega
      · intro j
        simp only [ws', Fin.snoc_castSucc]
        rw [ucAppendWithInputs_wireAltDepth_left]
        exact hdep j

/-- Unbounded-fan-in conjunction of `m` circuits, increasing size by `1` and `altDepth` by `1`. -/
theorem ucBigInf_exists {α : Type*} {m : ℕ} (D : Fin m → UnboundedCircuit α) :
    ∃ U : UnboundedCircuit α,
      U.size = (∑ i : Fin m, (D i).size) + 1 ∧
      U.altDepth ≤ (Finset.univ.sup fun i : Fin m ↦ (D i).altDepth) + 1 ∧
      ∀ v : α → Bool, U.eval v = decide (∀ i : Fin m, (D i).eval v = true) := by
  classical
  obtain ⟨P, ws, hsize, hval, hdep⟩ := ucPack_exists m D
  let U := ucAppendGate P (.inf (Finset.univ.image ws))
  refine ⟨U, by simp [U, ucAppendGate, hsize], ?_, ?_⟩
  · dsimp only [U]
    rw [ucAppendGate_altDepth, UnboundedGate.altDepthVal_inf, Finset.sup_image]
    refine Nat.add_le_add_right (Finset.sup_le fun i _ ↦ ?_) 1
    dsimp only [Function.comp_apply]
    have hi : (ws i).depthVal (fun j ↦ P.gateAltDepth j) = P.wireAltDepth le_rfl (ws i) :=
      (UnboundedCircuit.wireAltDepth_def P le_rfl (ws i)).symm
    rw [hi]
    exact le_trans (hdep i)
      (Finset.le_sup (f := fun i : Fin m ↦ (D i).altDepth) (Finset.mem_univ i))
  · intro v
    dsimp only [U]
    rw [ucAppendGate_eval, UnboundedGate.evalVal_inf, Bool.eq_iff_iff,
      finset_inf_bool_eq_true_iff, decide_eq_true_eq]
    constructor
    · intro h i
      have hi := h (ws i) (Finset.mem_image_of_mem ws (Finset.mem_univ i))
      rw [← UnboundedCircuit.wireVal_def P v le_rfl (ws i), hval i v] at hi
      exact hi
    · intro h w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      rw [← UnboundedCircuit.wireVal_def P v le_rfl (ws i), hval i v]
      exact h i

/-- Unbounded-fan-in disjunction of `m` circuits, increasing size by `1` and `altDepth` by `1`. -/
theorem ucBigSup_exists {α : Type*} {m : ℕ} (D : Fin m → UnboundedCircuit α) :
    ∃ U : UnboundedCircuit α,
      U.size = (∑ i : Fin m, (D i).size) + 1 ∧
      U.altDepth ≤ (Finset.univ.sup fun i : Fin m ↦ (D i).altDepth) + 1 ∧
      ∀ v : α → Bool, U.eval v = decide (∃ i : Fin m, (D i).eval v = true) := by
  classical
  obtain ⟨P, ws, hsize, hval, hdep⟩ := ucPack_exists m D
  let U := ucAppendGate P (.sup (Finset.univ.image ws))
  refine ⟨U, by simp [U, ucAppendGate, hsize], ?_, ?_⟩
  · dsimp only [U]
    rw [ucAppendGate_altDepth, UnboundedGate.altDepthVal_sup, Finset.sup_image]
    refine Nat.add_le_add_right (Finset.sup_le fun i _ ↦ ?_) 1
    dsimp only [Function.comp_apply]
    have hi : (ws i).depthVal (fun j ↦ P.gateAltDepth j) = P.wireAltDepth le_rfl (ws i) :=
      (UnboundedCircuit.wireAltDepth_def P le_rfl (ws i)).symm
    rw [hi]
    exact le_trans (hdep i)
      (Finset.le_sup (f := fun i : Fin m ↦ (D i).altDepth) (Finset.mem_univ i))
  · intro v
    dsimp only [U]
    rw [ucAppendGate_eval, UnboundedGate.evalVal_sup, Bool.eq_iff_iff,
      finset_sup_bool_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hwt⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      rw [← UnboundedCircuit.wireVal_def P v le_rfl (ws i), hval i v] at hwt
      exact ⟨i, hwt⟩
    · rintro ⟨i, hi⟩
      refine ⟨ws i, Finset.mem_image_of_mem ws (Finset.mem_univ i), ?_⟩
      rw [← UnboundedCircuit.wireVal_def P v le_rfl (ws i), hval i v]
      exact hi

/-! ### Section 2: DNF Realization and Block-DNF Simulation (`Circuit` → `UnboundedCircuit`) -/

private lemma dnf_unbounded_exists {m : ℕ} (φ : (Fin m → Bool) → Bool) :
    ∃ G : UnboundedCircuit (Fin m),
      G.size ≤ m + 2 ^ m + 1 ∧
      G.altDepth ≤ 2 ∧
      ∀ v : Fin m → Bool, G.eval v = φ v := by
  classical
  let S : List (Fin m → Bool) := (Finset.univ.filter fun a : Fin m → Bool ↦ φ a = true).toList
  have hS_len : S.length ≤ 2 ^ m := by
    calc S.length = (Finset.univ.filter fun a : Fin m → Bool ↦ φ a = true).card :=
          Finset.length_toList _
      _ ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
      _ = 2 ^ m := by simp
  let G : UnboundedCircuit (Fin m) :=
    { size := m + S.length + 1
      gates := fun k ↦
        if hk1 : k.val < m then
          .compl (.input ⟨k.val, hk1⟩)
        else if hk2 : k.val < m + S.length then
          let a := S[k.val - m]'(by omega)
          .inf (Finset.univ.image fun i : Fin m ↦
            if a i then .input i else .gate ⟨i.val, by omega⟩)
        else
          .sup (Finset.univ.image fun j : Fin S.length ↦ .gate ⟨m + j.val, by omega⟩)
      output := .gate ⟨m + S.length, by omega⟩ }
  have hG_size : G.size = m + S.length + 1 := rfl
  have hG_out : G.output = .gate ⟨m + S.length, by rw [hG_size]; omega⟩ := rfl
  have hcompl_val : ∀ (v : Fin m → Bool) (i : Fin m),
      G.gateVal v ⟨i.val, by rw [hG_size]; omega⟩ = !(v i) := by
    intro v i
    rw [UnboundedCircuit.gateVal_eq]
    simp [G, i.isLt, Bool.compl_eq_bnot]
  have hcompl_dep : ∀ i : Fin m, G.gateAltDepth ⟨i.val, by rw [hG_size]; omega⟩ = 0 := by
    intro i
    rw [UnboundedCircuit.gateAltDepth_eq]
    simp [G, i.isLt]
  have hterm_val : ∀ (v : Fin m → Bool) (j : Fin S.length),
      G.gateVal v ⟨m + j.val, by rw [hG_size]; omega⟩ = decide (v = S[j.val]) := by
    intro v j
    rw [UnboundedCircuit.gateVal_eq]
    have h1 : ¬ m + j.val < m := by omega
    have h2 : m + j.val < m + S.length := by omega
    simp only [G, h1, h2, dite_false, dite_true, UnboundedGate.evalVal_inf]
    rw [Bool.eq_iff_iff, finset_inf_bool_eq_true_iff, decide_eq_true_eq]
    have hSget : S[m + j.val - m]'(by omega) = S[j.val] := by congr 1; omega
    constructor
    · intro h
      funext i
      have hi := h
        (if (S[m + j.val - m]'(by omega)) i then .input i else .gate ⟨i.val, by omega⟩)
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [hSget] at hi
      cases ha : S[j.val] i
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, Wire.evalVal_gate] at hi
        have hc := hcompl_val v i
        rw [hc] at hi
        cases hv : v i <;> simp_all
      · simp only [ha, ↓reduceIte, Wire.evalVal_input] at hi
        exact hi
    · rintro rfl w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      rw [hSget]
      cases ha : S[j.val] i
      · simp only [Bool.false_eq_true, ↓reduceIte, Wire.evalVal_gate]
        have hc := hcompl_val S[j.val] i
        rw [hc, ha]; rfl
      · simp only [ha, ↓reduceIte, Wire.evalVal_input]
  have hterm_dep : ∀ j : Fin S.length,
      G.gateAltDepth ⟨m + j.val, by rw [hG_size]; omega⟩ = 1 := by
    intro j
    rw [UnboundedCircuit.gateAltDepth_eq]
    have h1 : ¬ m + j.val < m := by omega
    have h2 : m + j.val < m + S.length := by omega
    simp only [G, h1, h2, dite_false, dite_true, UnboundedGate.altDepthVal_inf, Finset.sup_image]
    suffices h0 : (Finset.univ.sup ((fun w : Wire (Fin m) (m + j.val) ↦
        w.depthVal (fun r ↦ G.gateAltDepth ⟨r.val, by rw [hG_size]; omega⟩)) ∘
        fun i : Fin m ↦ if (S[m + j.val - m]'(by omega)) i then .input i
          else .gate ⟨i.val, by omega⟩)) = 0 by
      rw [h0]
    rw [← Nat.le_zero]
    refine Finset.sup_le fun i _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs
    · simp
    · simp [hcompl_dep i]
  refine ⟨G, by rw [hG_size]; omega, ?_, ?_⟩
  · rw [UnboundedCircuit.altDepth_def, UnboundedCircuit.wireAltDepth_def, hG_out]
    simp only [Wire.depthVal_gate]
    rw [UnboundedCircuit.gateAltDepth_eq]
    have h1 : ¬ m + S.length < m := by omega
    have hgate : G.gates ⟨m + S.length, by rw [hG_size]; omega⟩ =
        .sup (Finset.univ.image fun j : Fin S.length ↦ .gate ⟨m + j.val, by dsimp; omega⟩) := by
      simp [G, h1]
    rw [hgate, UnboundedGate.altDepthVal_sup, Finset.sup_image]
    have hle1 : (Finset.univ.sup ((fun w : Wire (Fin m) (m + S.length) ↦
        w.depthVal (fun r ↦ G.gateAltDepth ⟨r.val, by rw [hG_size]; omega⟩)) ∘
        fun j : Fin S.length ↦ Wire.gate ⟨m + j.val, by omega⟩)) ≤ 1 := by
      refine Finset.sup_le fun j _ ↦ ?_
      dsimp only [Function.comp_apply, Wire.depthVal_gate]
      rw [hterm_dep j]
    exact Nat.add_le_add_right hle1 1
  · intro v
    rw [UnboundedCircuit.eval_def, hG_out]
    simp only [UnboundedCircuit.wireVal_gate]
    rw [UnboundedCircuit.gateVal_eq]
    have h1 : ¬ m + S.length < m := by omega
    have hgate : G.gates ⟨m + S.length, by rw [hG_size]; omega⟩ =
        .sup (Finset.univ.image fun j : Fin S.length ↦ .gate ⟨m + j.val, by dsimp; omega⟩) := by
      simp [G, h1]
    rw [hgate, UnboundedGate.evalVal_sup, Bool.eq_iff_iff, finset_sup_bool_eq_true_iff]
    constructor
    · rintro ⟨w, hw, hwt⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      simp only [Wire.evalVal_gate] at hwt
      rw [hterm_val v j, decide_eq_true_eq] at hwt
      have hmem : S[j.val] ∈ S := List.getElem_mem _
      have hmem' : S[j.val] ∈ Finset.univ.filter (fun a : Fin m → Bool ↦ φ a = true) :=
        Finset.mem_toList.mp hmem
      rw [hwt]
      exact (Finset.mem_filter.mp hmem').2
    · intro hφ
      have hmem : v ∈ S := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩)
      obtain ⟨j, hj, hSv⟩ := List.getElem_of_mem hmem
      refine ⟨.gate ⟨m + j, by dsimp; omega⟩,
        Finset.mem_image_of_mem (fun r : Fin S.length ↦ Wire.gate ⟨m + r.val, by dsimp; omega⟩)
          (Finset.mem_univ ⟨j, hj⟩), ?_⟩
      simp only [Wire.evalVal_gate]
      rw [hterm_val v ⟨j, hj⟩, decide_eq_true_eq]
      exact hSv.symm

private lemma exists_small_support_of_depth_le {α : Type*} (C : Circuit α) (base : ℕ) :
    ∀ (t : ℕ) (w : Wire α C.size), C.wireDepth le_rfl w ≤ base + t →
      ∃ (m : ℕ) (wires : Fin m → Wire α C.size) (φ : (Fin m → Bool) → Bool),
        m ≤ 2 ^ t ∧
        (∀ i : Fin m, C.wireDepth le_rfl (wires i) ≤ base) ∧
        ∀ v : α → Bool, C.wireVal v le_rfl w = φ (fun i ↦ C.wireVal v le_rfl (wires i))
  | 0, w, hw =>
    ⟨1, fun _ ↦ w, fun a ↦ a 0, by norm_num, fun _ ↦ hw, fun _ ↦ rfl⟩
  | t + 1, w, hw => by
    by_cases hbase : C.wireDepth le_rfl w ≤ base
    · exact ⟨1, fun _ ↦ w, fun a ↦ a 0, Nat.one_le_two_pow, fun _ ↦ hbase, fun _ ↦ rfl⟩
    · cases w with
      | const b => simp at hbase
      | input x => simp at hbase
      | gate k =>
        have hk_dep : C.gateDepth k ≤ base + t + 1 := by
          simp only [Circuit.wireDepth_gate] at hw; omega
        rw [Circuit.gateDepth_eq] at hk_dep
        cases hg : C.gates k with
        | compl w₁ =>
          rw [hg, Gate.depthVal_compl] at hk_dep
          have hw₁_dep : C.wireDepth le_rfl (w₁.castLE (le_of_lt k.isLt)) ≤ base + t := by
            rw [Circuit.wireDepth_castLE, Circuit.wireDepth_def]
            have : w₁.depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
                ≤ base + t := by omega
            exact this
          obtain ⟨m₁, ws₁, φ₁, hm₁, hdep₁, heval₁⟩ :=
            exists_small_support_of_depth_le C base t (w₁.castLE (le_of_lt k.isLt)) hw₁_dep
          refine ⟨m₁, ws₁, fun a ↦ !(φ₁ a),
            le_trans hm₁ (Nat.pow_le_pow_right (by norm_num) (by omega)),
            hdep₁, fun v ↦ ?_⟩
          rw [Circuit.wireVal_gate, Circuit.gateVal_eq, hg, Gate.evalVal_compl, Bool.compl_eq_bnot]
          have h1 : w₁.evalVal v (fun j ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
              C.wireVal v le_rfl (w₁.castLE (le_of_lt k.isLt)) := by
            rw [Circuit.wireVal_castLE, Circuit.wireVal_def]
          rw [h1, heval₁ v]
        | inf w₁ w₂ =>
          rw [hg, Gate.depthVal_inf] at hk_dep
          have hw₁_dep : C.wireDepth le_rfl (w₁.castLE (le_of_lt k.isLt)) ≤ base + t := by
            rw [Circuit.wireDepth_castLE, Circuit.wireDepth_def]; omega
          have hw₂_dep : C.wireDepth le_rfl (w₂.castLE (le_of_lt k.isLt)) ≤ base + t := by
            rw [Circuit.wireDepth_castLE, Circuit.wireDepth_def]; omega
          obtain ⟨m₁, ws₁, φ₁, hm₁, hdep₁, heval₁⟩ :=
            exists_small_support_of_depth_le C base t (w₁.castLE (le_of_lt k.isLt)) hw₁_dep
          obtain ⟨m₂, ws₂, φ₂, hm₂, hdep₂, heval₂⟩ :=
            exists_small_support_of_depth_le C base t (w₂.castLE (le_of_lt k.isLt)) hw₂_dep
          let ws : Fin (m₁ + m₂) → Wire α C.size := Fin.addCases ws₁ ws₂
          let φ : (Fin (m₁ + m₂) → Bool) → Bool := fun a ↦
            φ₁ (fun i ↦ a (Fin.castAdd m₂ i)) && φ₂ (fun j ↦ a (Fin.natAdd m₁ j))
          refine ⟨m₁ + m₂, ws, φ, by rw [pow_succ']; omega, ?_, fun v ↦ ?_⟩
          · intro i
            refine Fin.addCases (fun i₁ ↦ by simpa [ws] using hdep₁ i₁)
              (fun i₂ ↦ by simpa [ws] using hdep₂ i₂) i
          · rw [Circuit.wireVal_gate, Circuit.gateVal_eq, hg, Gate.evalVal_inf]
            have h1 : w₁.evalVal v (fun j ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
                C.wireVal v le_rfl (w₁.castLE (le_of_lt k.isLt)) := by
              rw [Circuit.wireVal_castLE, Circuit.wireVal_def]
            have h2 : w₂.evalVal v (fun j ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
                C.wireVal v le_rfl (w₂.castLE (le_of_lt k.isLt)) := by
              rw [Circuit.wireVal_castLE, Circuit.wireVal_def]
            rw [h1, h2, heval₁ v, heval₂ v]
            dsimp only [φ]
            simp only [ws, Fin.addCases_left, Fin.addCases_right]
            cases φ₁ (fun i ↦ C.wireVal v le_rfl (ws₁ i)) <;>
              cases φ₂ (fun j ↦ C.wireVal v le_rfl (ws₂ j)) <;> rfl
        | sup w₁ w₂ =>
          rw [hg, Gate.depthVal_sup] at hk_dep
          have hw₁_dep : C.wireDepth le_rfl (w₁.castLE (le_of_lt k.isLt)) ≤ base + t := by
            rw [Circuit.wireDepth_castLE, Circuit.wireDepth_def]; omega
          have hw₂_dep : C.wireDepth le_rfl (w₂.castLE (le_of_lt k.isLt)) ≤ base + t := by
            rw [Circuit.wireDepth_castLE, Circuit.wireDepth_def]; omega
          obtain ⟨m₁, ws₁, φ₁, hm₁, hdep₁, heval₁⟩ :=
            exists_small_support_of_depth_le C base t (w₁.castLE (le_of_lt k.isLt)) hw₁_dep
          obtain ⟨m₂, ws₂, φ₂, hm₂, hdep₂, heval₂⟩ :=
            exists_small_support_of_depth_le C base t (w₂.castLE (le_of_lt k.isLt)) hw₂_dep
          let ws : Fin (m₁ + m₂) → Wire α C.size := Fin.addCases ws₁ ws₂
          let φ : (Fin (m₁ + m₂) → Bool) → Bool := fun a ↦
            φ₁ (fun i ↦ a (Fin.castAdd m₂ i)) || φ₂ (fun j ↦ a (Fin.natAdd m₁ j))
          refine ⟨m₁ + m₂, ws, φ, by rw [pow_succ']; omega, ?_, fun v ↦ ?_⟩
          · intro i
            refine Fin.addCases (fun i₁ ↦ by simpa [ws] using hdep₁ i₁)
              (fun i₂ ↦ by simpa [ws] using hdep₂ i₂) i
          · rw [Circuit.wireVal_gate, Circuit.gateVal_eq, hg, Gate.evalVal_sup]
            have h1 : w₁.evalVal v (fun j ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
                C.wireVal v le_rfl (w₁.castLE (le_of_lt k.isLt)) := by
              rw [Circuit.wireVal_castLE, Circuit.wireVal_def]
            have h2 : w₂.evalVal v (fun j ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
                C.wireVal v le_rfl (w₂.castLE (le_of_lt k.isLt)) := by
              rw [Circuit.wireVal_castLE, Circuit.wireVal_def]
            rw [h1, h2, heval₁ v, heval₂ v]
            dsimp only [φ]
            simp only [ws, Fin.addCases_left, Fin.addCases_right]
            cases φ₁ (fun i ↦ C.wireVal v le_rfl (ws₁ i)) <;>
              cases φ₂ (fun j ↦ C.wireVal v le_rfl (ws₂ j)) <;> rfl

private lemma circuit_layer_simulation {α : Type*} (C : Circuit α) (b : ℕ) :
    ∀ r : ℕ, ∃ (U : UnboundedCircuit α)
      (rep : ∀ (w : Wire α C.size), C.wireDepth le_rfl w ≤ r * b → Wire α U.size),
      U.size ≤ r * C.size * (2 ^ b + 2 ^ (2 ^ b) + 1) ∧
      (∀ (w : Wire α C.size) (hw : C.wireDepth le_rfl w ≤ r * b) (v : α → Bool),
        U.wireVal v le_rfl (rep w hw) = C.wireVal v le_rfl w) ∧
      (∀ w hw, U.wireAltDepth le_rfl (rep w hw) ≤ 2 * r)
  | 0 => by
    refine ⟨ucConst false, fun w hw ↦ ?_, by simp [ucConst], ?_, ?_⟩
    · cases w with
      | const c => exact .const c
      | input x => exact .input x
      | gate k =>
        have h1 : 1 ≤ C.gateDepth k := by
          rw [Circuit.gateDepth_eq]
          cases C.gates k <;> simp
        simp at hw; omega
    · intro w hw v
      cases w with
      | const c => simp
      | input x => simp
      | gate k =>
        have h1 : 1 ≤ C.gateDepth k := by
          rw [Circuit.gateDepth_eq]
          cases C.gates k <;> simp
        simp at hw; omega
    · intro w hw
      cases w with
      | const c => simp [UnboundedCircuit.wireAltDepth_def]
      | input x => simp [UnboundedCircuit.wireAltDepth_def]
      | gate k =>
        have h1 : 1 ≤ C.gateDepth k := by
          rw [Circuit.gateDepth_eq]
          cases C.gates k <;> simp
        simp at hw; omega
  | r + 1 => by
    obtain ⟨U₀, rep₀, hsize₀, hval₀, hdep₀⟩ := circuit_layer_simulation C b r
    have hstep : ∀ j ≤ C.size, ∃ (U : UnboundedCircuit α) (hsz : U₀.size ≤ U.size)
        (gRep : ∀ (k : Fin C.size), k.val < j → C.gateDepth k ≤ (r + 1) * b → Wire α U.size),
        U.size ≤ U₀.size + j * (2 ^ b + 2 ^ (2 ^ b) + 1) ∧
        (∀ (w : Wire α U₀.size) (v : α → Bool),
          U.wireVal v le_rfl (w.castLE hsz) = U₀.wireVal v le_rfl w) ∧
        (∀ w, U.wireAltDepth le_rfl (w.castLE hsz) = U₀.wireAltDepth le_rfl w) ∧
        (∀ (k : Fin C.size) (hkj : k.val < j) (hk : C.gateDepth k ≤ (r + 1) * b) (v : α → Bool),
          U.wireVal v le_rfl (gRep k hkj hk) = C.gateVal v k) ∧
        (∀ k hkj hk, U.wireAltDepth le_rfl (gRep k hkj hk) ≤ 2 * (r + 1)) := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨U₀, le_rfl, fun _ hlt _ ↦ absurd hlt (Nat.not_lt_zero _), by simp,
          fun _ _ ↦ by simp, fun _ ↦ by simp,
          fun _ hlt _ _ ↦ absurd hlt (Nat.not_lt_zero _),
          fun _ hlt _ ↦ absurd hlt (Nat.not_lt_zero _)⟩
      | succ j ih =>
        obtain ⟨U, hsz, gRep, hsizeU, hvalU, hdepU, hgval, hgdep⟩ := ih (Nat.le_of_succ_le hj)
        let k₀ : Fin C.size := ⟨j, hj⟩
        by_cases hk₀ : C.gateDepth k₀ ≤ (r + 1) * b
        · have hw_dep : C.wireDepth le_rfl (.gate k₀) ≤ r * b + b := by
            simp only [Circuit.wireDepth_gate]; linarith
          obtain ⟨m, ws, φ, hm, hws_dep, hφ⟩ :=
            exists_small_support_of_depth_le C (r * b) b (.gate k₀) hw_dep
          obtain ⟨G, hG_sz, hG_dep, hG_eval⟩ := dnf_unbounded_exists φ
          let inWires : Fin m → Wire α U.size := fun i ↦
            (rep₀ (ws i) (hws_dep i)).castLE hsz
          let U' := ucAppendWithInputs U G inWires
          have hsz' : U₀.size ≤ U'.size := le_trans hsz (ucAppendWithInputs_size_le U G inWires)
          have hG_sz_le : G.size ≤ 2 ^ b + 2 ^ (2 ^ b) + 1 := by
            have hpow : 2 ^ m ≤ 2 ^ (2 ^ b) := Nat.pow_le_pow_right (by norm_num) hm
            omega
          refine ⟨U', hsz', fun k _hkj hk ↦
            if hlt : k.val < j then (gRep k hlt hk).castLE (ucAppendWithInputs_size_le U G inWires)
            else U'.output, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [U', ucAppendWithInputs]
            calc U.size + G.size
                ≤ U₀.size + j * (2 ^ b + 2 ^ (2 ^ b) + 1) + (2 ^ b + 2 ^ (2 ^ b) + 1) :=
                  Nat.add_le_add hsizeU hG_sz_le
              _ = U₀.size + (j + 1) * (2 ^ b + 2 ^ (2 ^ b) + 1) := by ring
          · intro w v
            have hcast : w.castLE hsz' =
                (w.castLE hsz).castLE (ucAppendWithInputs_size_le U G inWires) := by
              cases w <;> rfl
            dsimp only [U']
            rw [hcast, ucAppendWithInputs_wireVal_left, hvalU]
          · intro w
            have hcast : w.castLE hsz' =
                (w.castLE hsz).castLE (ucAppendWithInputs_size_le U G inWires) := by
              cases w <;> rfl
            dsimp only [U']
            rw [hcast, ucAppendWithInputs_wireAltDepth_left, hdepU]
          · intro k hkj hk v
            dsimp only
            split_ifs with hlt
            · dsimp only [U']; rw [ucAppendWithInputs_wireVal_left, hgval k hlt hk v]
            · have hkeq : k = k₀ := by ext; dsimp only [k₀]; omega
              subst hkeq
              rw [← UnboundedCircuit.eval_def, ucAppendWithInputs_eval, hG_eval]
              have hin : (fun i ↦ U.wireVal v le_rfl (inWires i)) =
                  (fun i ↦ C.wireVal v le_rfl (ws i)) := by
                funext i
                dsimp only [inWires]
                rw [hvalU, hval₀]
              rw [hin, ← hφ v, Circuit.wireVal_gate]
          · intro k hkj hk
            dsimp only
            split_ifs with hlt
            · dsimp only [U']; rw [ucAppendWithInputs_wireAltDepth_left]; exact hgdep k hlt hk
            · rw [← UnboundedCircuit.altDepth_def]
              dsimp only [U']
              have hle := ucAppendWithInputs_altDepth_le U G inWires (d := 2 * r) (fun i ↦ by
                dsimp only [inWires]; rw [hdepU]; exact hdep₀ (ws i) (hws_dep i))
              omega
        · refine ⟨U, hsz, fun k hkj hk ↦ gRep k (by
            by_contra hge
            have hkeq : k = k₀ := by ext; dsimp only [k₀]; omega
            exact hk₀ (hkeq ▸ hk)) hk, ?_, hvalU, hdepU, ?_, ?_⟩
          · calc U.size ≤ U₀.size + j * (2 ^ b + 2 ^ (2 ^ b) + 1) := hsizeU
              _ ≤ U₀.size + (j + 1) * (2 ^ b + 2 ^ (2 ^ b) + 1) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) _
          · intro k hkj hk v; exact hgval k _ hk v
          · intro k hkj hk; exact hgdep k _ hk
    obtain ⟨U, hsz, gRep, hsizeU, _, _, hgval, hgdep⟩ := hstep C.size le_rfl
    refine ⟨U, fun w hw ↦ ?_, ?_, ?_, ?_⟩
    · cases w with
      | const c => exact .const c
      | input x => exact .input x
      | gate k => exact gRep k k.isLt (by simpa using hw)
    · calc U.size ≤ U₀.size + C.size * (2 ^ b + 2 ^ (2 ^ b) + 1) := hsizeU
        _ ≤ r * C.size * (2 ^ b + 2 ^ (2 ^ b) + 1) + C.size * (2 ^ b + 2 ^ (2 ^ b) + 1) :=
            Nat.add_le_add_right hsize₀ _
        _ = (r + 1) * C.size * (2 ^ b + 2 ^ (2 ^ b) + 1) := by ring
    · intro w hw v
      cases w with
      | const c => simp
      | input x => simp
      | gate k => simpa using hgval k k.isLt (by simpa using hw) v
    · intro w hw
      cases w with
      | const c => simp [UnboundedCircuit.wireAltDepth_def]
      | input x => simp [UnboundedCircuit.wireAltDepth_def]
      | gate k => exact hgdep k k.isLt (by simpa using hw)

/-- Block-DNF depth reduction: any fan-in-2 circuit `C` of depth `≤ K * b` is computed by an
`UnboundedCircuit` of `altDepth ≤ 2 * K` and size `≤ K * C.size * (2 ^ b + 2 ^ (2 ^ b) + 1)`. -/
theorem circuit_to_unbounded_blockDNF {α : Type*} (C : Circuit α) (K b : ℕ)
    (hdepth : C.depth ≤ K * b) :
    ∃ U : UnboundedCircuit α,
      U.altDepth ≤ 2 * K ∧
      U.size ≤ K * C.size * (2 ^ b + 2 ^ (2 ^ b) + 1) ∧
      ∀ v : α → Bool, U.eval v = C.eval v := by
  obtain ⟨U₀, rep, hsize, hval, hdep⟩ := circuit_layer_simulation C b K
  have hout : C.wireDepth le_rfl C.output ≤ K * b := by rwa [← Circuit.depth_def]
  let U : UnboundedCircuit α := ⟨U₀.size, U₀.gates, rep C.output hout⟩
  refine ⟨U, ?_, hsize, ?_⟩
  · have halt : U.altDepth = U₀.wireAltDepth le_rfl (rep C.output hout) := by
      rw [UnboundedCircuit.altDepth_def, UnboundedCircuit.wireAltDepth_def,
        UnboundedCircuit.wireAltDepth_def]
      congr 1; funext j
      refine fin_strong_rec_ub (fun k ↦ U.gateAltDepth k = U₀.gateAltDepth k) (fun k ih ↦ ?_) j
      rw [UnboundedCircuit.gateAltDepth_eq, UnboundedCircuit.gateAltDepth_eq]
      dsimp only [U]
      congr 1; funext r; exact ih r
    rw [halt]; exact hdep C.output hout
  · intro v
    have hev : U.eval v = U₀.wireVal v le_rfl (rep C.output hout) := by
      rw [UnboundedCircuit.eval_def, UnboundedCircuit.wireVal_def, UnboundedCircuit.wireVal_def]
      dsimp only [U]
      congr 1; funext j
      refine fin_strong_rec_ub (fun k ↦ U.gateVal v k = U₀.gateVal v k) (fun k ih ↦ ?_) j
      rw [UnboundedCircuit.gateVal_eq, UnboundedCircuit.gateVal_eq]
      dsimp only [U]
      congr 1; funext r; exact ih r
    rw [hev, hval C.output hout v, ← Circuit.eval_def]

end Papers.lipics_ccc_2019_23
