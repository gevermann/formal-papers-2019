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

public import Papers.lipics_ccc_2019_23.Defs
import Mathlib.Tactic.Linarith

/-!
# `AC⁰[⊕]` Circuit Combinators

Reusable constructors, substitutions, compositions, layer-collapsing gates, and restriction
operations on `AC0ParityCircuit n` (`Computability.RazborovYaoKleene.ModPCircuit 2 (Fin n)`).

## Main definitions

* `constCircuit`, `varCircuit`, `complCircuit`, `substInputCircuit`, `restrictCircuit`:
  basic wires, free-depth negation, input-to-wire/constant substitution, and partial restrictions.
* `packCircuits`, `composeCircuit`: parallel packing and sequential composition of `AC⁰[⊕]`
  circuits with exact size and `altDepth` bounds.
* `bigAndCircuit`, `bigOrCircuit`, `bigXorCircuit`: unbounded fan-in AND, OR, and Parity layers.
* `bigOrCollapse`, `bigAndCollapse`, `bigXorCollapse`: layer-collapsing OR/AND/Parity over
  subcircuits sharing the same output gate type without increasing `altDepth`.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset BooleanCircuit Computability.RazborovYaoKleene
open Cslib (BitString BooleanFunction)
open Cslib.BitString (PartialAssignment)

private lemma fin_strong_rec {n : ℕ} (P : Fin n → Prop)
    (h : ∀ k : Fin n, (∀ j : Fin k.val, P ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) → P k) :
    ∀ k : Fin n, P k := fun k ↦
  (Nat.strongRecOn (motive := fun m ↦ ∀ hm : m < n, P ⟨m, hm⟩) k.val fun m ih hm ↦
    h ⟨m, hm⟩ fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hm)) k.isLt

/-! ### Wire and gate helpers -/

/-- Substitute each input variable `i : Fin n` by a wire in `Wire (Fin m) k`. -/
def substWire {n m k : ℕ} (σ : Fin n → Wire (Fin m) k) : Wire (Fin n) 0 → Wire (Fin m) k
  | .const b => .const b
  | .input i => σ i
  | .gate j => Fin.elim0 j

/-- Substitute each input variable `i : Fin n` by `Fin m ⊕ Bool` (another variable or a constant),
leaving internal gate indices untouched. -/
def wireSubstInput {n m k : ℕ} (σ : Fin n → Fin m ⊕ Bool) : Wire (Fin n) k → Wire (Fin m) k
  | .const b => .const b
  | .input i => match σ i with | .inl j => .input j | .inr b => .const b
  | .gate j => .gate j

lemma wireSubstInput_evalVal {n m k : ℕ} (σ : Fin n → Fin m ⊕ Bool)
    (x : BitString m) (prev : Fin k → Bool) (w : Wire (Fin n) k) :
    (wireSubstInput σ w).evalVal x prev =
      w.evalVal (fun i ↦ match σ i with | .inl j => x j | .inr b => b) prev := by
  cases w with
  | const b => simp [wireSubstInput]
  | input i => cases h : σ i <;> simp [wireSubstInput, h]
  | gate j => simp [wireSubstInput]

lemma wireSubstInput_depthVal {n m k : ℕ} (σ : Fin n → Fin m ⊕ Bool)
    (prev : Fin k → ℕ) (w : Wire (Fin n) k) :
    (wireSubstInput σ w).depthVal prev = w.depthVal prev := by
  cases w with
  | const b => simp [wireSubstInput]
  | input i => cases h : σ i <;> simp [wireSubstInput, h]
  | gate j => simp [wireSubstInput]

/-- Shift gate indices of a `ModPGate 2` by `s` and lift to `s + k` gates. -/
def modPGateShift {α : Type*} [DecidableEq α] {k : ℕ} (s : ℕ) :
    ModPGate 2 α k → ModPGate 2 α (s + k)
  | .compl w => .compl (w.shiftGates s)
  | .inf ws => .inf (ws.image (Wire.shiftGates s))
  | .sup ws => .sup (ws.image (Wire.shiftGates s))
  | .modP ws => .modP (ws.image (Wire.shiftGates s))

private lemma shiftGates_injective {α : Type*} {k : ℕ} (s : ℕ) :
    Function.Injective (Wire.shiftGates (α := α) (k := k) s) := by
  intro w₁ w₂ h
  cases w₁ with
  | const b₁ => cases w₂ <;> simp_all [Wire.shiftGates_def]
  | input i₁ => cases w₂ <;> simp_all [Wire.shiftGates_def]
  | gate j₁ =>
    cases w₂ with
    | const _ | input _ => simp [Wire.shiftGates_def] at h
    | gate j₂ =>
      simp only [Wire.shiftGates_def, Wire.gate.injEq, Fin.ext_iff] at h
      congr 1; ext; omega

lemma modPGateShift_evalBool {α : Type*} [DecidableEq α] {k : ℕ} (s : ℕ) (v : α → Bool)
    (prev : Fin (s + k) → Bool) (g : ModPGate 2 α k) :
    (modPGateShift s g).evalBool v prev =
      g.evalBool v (fun j ↦ prev ⟨s + j.val, by omega⟩) := by
  cases g with
  | compl w => simp [modPGateShift, Wire.evalVal_shiftGates]
  | inf ws =>
    simp only [modPGateShift, ModPGate.evalBool_inf, Finset.inf_image]
    congr 1; funext w; exact Wire.evalVal_shiftGates s v prev w
  | sup ws =>
    simp only [modPGateShift, ModPGate.evalBool_sup, Finset.sup_image]
    congr 1; funext w; exact Wire.evalVal_shiftGates s v prev w
  | modP ws =>
    simp only [modPGateShift, ModPGate.evalBool_modP]
    congr 2
    rw [Finset.filter_image, Finset.card_image_of_injective _ (shiftGates_injective s)]
    congr 2; ext w
    simp [Wire.evalVal_shiftGates]

lemma modPGateShift_altDepthVal {α : Type*} [DecidableEq α] {k : ℕ} (s : ℕ)
    (prev : Fin (s + k) → ℕ) (g : ModPGate 2 α k) :
    (modPGateShift s g).altDepthVal prev =
      g.altDepthVal (fun j ↦ prev ⟨s + j.val, by omega⟩) := by
  cases g with
  | compl w => simp [modPGateShift, Wire.depthVal_shiftGates]
  | inf ws =>
    simp only [modPGateShift, ModPGate.altDepthVal_inf, Finset.sup_image]
    congr 2; funext w; exact Wire.depthVal_shiftGates s prev w
  | sup ws =>
    simp only [modPGateShift, ModPGate.altDepthVal_sup, Finset.sup_image]
    congr 2; funext w; exact Wire.depthVal_shiftGates s prev w
  | modP ws =>
    simp only [modPGateShift, ModPGate.altDepthVal_modP, Finset.sup_image]
    congr 2; funext w; exact Wire.depthVal_shiftGates s prev w

/-- Cast gate index bound of a `ModPGate 2` from `k` to `m` (`k ≤ m`). -/
def modPGateCastLE {α : Type*} [DecidableEq α] {k m : ℕ} (h : k ≤ m) :
    ModPGate 2 α k → ModPGate 2 α m
  | .compl w => .compl (w.castLE h)
  | .inf ws => .inf (ws.image (Wire.castLE h))
  | .sup ws => .sup (ws.image (Wire.castLE h))
  | .modP ws => .modP (ws.image (Wire.castLE h))

private lemma castLE_injective {α : Type*} {k m : ℕ} (h : k ≤ m) :
    Function.Injective (Wire.castLE (α := α) h) := by
  intro w₁ w₂ heq
  cases w₁ with
  | const b₁ => cases w₂ <;> simp_all [Wire.castLE_def]
  | input i₁ => cases w₂ <;> simp_all [Wire.castLE_def]
  | gate j₁ =>
    cases w₂ with
    | const _ | input _ => simp [Wire.castLE_def] at heq
    | gate j₂ =>
      simp only [Wire.castLE_def, Wire.gate.injEq, Fin.ext_iff] at heq
      congr 1; ext; exact heq

lemma modPGateCastLE_evalBool {α : Type*} [DecidableEq α] {k m : ℕ} (h : k ≤ m) (v : α → Bool)
    (prev : Fin m → Bool) (g : ModPGate 2 α k) :
    (modPGateCastLE h g).evalBool v prev =
      g.evalBool v (fun j ↦ prev (j.castLE h)) := by
  cases g with
  | compl w => simp [modPGateCastLE, Wire.evalVal_castLE]
  | inf ws =>
    simp only [modPGateCastLE, ModPGate.evalBool_inf, Finset.inf_image]
    congr 1; funext w; exact Wire.evalVal_castLE h v prev w
  | sup ws =>
    simp only [modPGateCastLE, ModPGate.evalBool_sup, Finset.sup_image]
    congr 1; funext w; exact Wire.evalVal_castLE h v prev w
  | modP ws =>
    simp only [modPGateCastLE, ModPGate.evalBool_modP]
    congr 2
    rw [Finset.filter_image, Finset.card_image_of_injective _ (castLE_injective h)]
    congr 2; ext w
    simp [Wire.evalVal_castLE]

lemma modPGateCastLE_altDepthVal {α : Type*} [DecidableEq α] {k m : ℕ} (h : k ≤ m)
    (prev : Fin m → ℕ) (g : ModPGate 2 α k) :
    (modPGateCastLE h g).altDepthVal prev =
      g.altDepthVal (fun j ↦ prev (j.castLE h)) := by
  cases g with
  | compl w => simp [modPGateCastLE, Wire.depthVal_castLE]
  | inf ws =>
    simp only [modPGateCastLE, ModPGate.altDepthVal_inf, Finset.sup_image]
    congr 2; funext w; exact Wire.depthVal_castLE h prev w
  | sup ws =>
    simp only [modPGateCastLE, ModPGate.altDepthVal_sup, Finset.sup_image]
    congr 2; funext w; exact Wire.depthVal_castLE h prev w
  | modP ws =>
    simp only [modPGateCastLE, ModPGate.altDepthVal_modP, Finset.sup_image]
    congr 2; funext w; exact Wire.depthVal_castLE h prev w

/-! ### Basic constructors: constant, variable, complement, input substitution -/

/-- Constant `AC⁰[⊕]` circuit of size `0` and alternating depth `0`. -/
def constCircuit (n : ℕ) (b : Bool) : AC0ParityCircuit n :=
  ⟨0, fun k ↦ Fin.elim0 k, .const b⟩

@[simp] theorem constCircuit_size (n : ℕ) (b : Bool) : (constCircuit n b).size = 0 := by
  unfold constCircuit; rfl
@[simp] theorem constCircuit_altDepth (n : ℕ) (b : Bool) : (constCircuit n b).altDepth = 0 := by
  simp [constCircuit, ModPCircuit.altDepth_def]
@[simp] theorem constCircuit_eval (n : ℕ) (b : Bool) (x : BitString n) :
    (constCircuit n b).eval x = b := by
  simp [constCircuit, ModPCircuit.eval_def]

/-- Input projection `AC⁰[⊕]` circuit of size `0` and alternating depth `0`. -/
def varCircuit {n : ℕ} (i : Fin n) : AC0ParityCircuit n :=
  ⟨0, fun k ↦ Fin.elim0 k, .input i⟩

@[simp] theorem varCircuit_size {n : ℕ} (i : Fin n) : (varCircuit i).size = 0 := by
  unfold varCircuit; rfl
@[simp] theorem varCircuit_altDepth {n : ℕ} (i : Fin n) : (varCircuit i).altDepth = 0 := by
  simp [varCircuit, ModPCircuit.altDepth_def]
@[simp] theorem varCircuit_eval {n : ℕ} (i : Fin n) (x : BitString n) :
    (varCircuit i).eval x = x i := by
  simp [varCircuit, ModPCircuit.eval_def]

/-- Negate the output of an `AC⁰[⊕]` circuit without increasing `altDepth` (adds `1` gate). -/
def complCircuit {n : ℕ} (C : AC0ParityCircuit n) : AC0ParityCircuit n where
  size := C.size + 1
  gates k :=
    if hk : k.val < C.size then C.gates ⟨k.val, hk⟩
    else .compl (C.output.castLE (by omega))
  output := .gate ⟨C.size, Nat.lt_succ_self C.size⟩

@[simp] theorem complCircuit_size {n : ℕ} (C : AC0ParityCircuit n) :
    (complCircuit C).size = C.size + 1 := by
  unfold complCircuit; rfl

private lemma complCircuit_gateVal_lt {n : ℕ} (C : AC0ParityCircuit n) (x : BitString n)
    (k : Fin C.size) :
    (complCircuit C).gateVal x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = C.gateVal x k := by
  refine fin_strong_rec
    (fun k ↦ (complCircuit C).gateVal x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = C.gateVal x k)
    (fun k ih ↦ ?_) k
  rw [ModPCircuit.gateVal_eq, ModPCircuit.gateVal_eq]
  simp only [complCircuit, k.isLt, dite_true]
  congr 1; funext j; exact ih j

theorem complCircuit_eval {n : ℕ} (C : AC0ParityCircuit n) (x : BitString n) :
    (complCircuit C).eval x = !(C.eval x) := by
  rw [ModPCircuit.eval_def, ModPCircuit.eval_def]
  simp only [complCircuit, Wire.evalVal_gate]
  rw [ModPCircuit.gateVal_eq]
  simp only [lt_self_iff_false, dite_false, ModPGate.evalBool_compl, Wire.evalVal_castLE]
  congr 2; funext j
  exact complCircuit_gateVal_lt C x j

private lemma complCircuit_gateAltDepth_lt {n : ℕ} (C : AC0ParityCircuit n) (k : Fin C.size) :
    (complCircuit C).gateAltDepth ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = C.gateAltDepth k := by
  refine fin_strong_rec
    (fun k ↦ (complCircuit C).gateAltDepth ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = C.gateAltDepth k)
    (fun k ih ↦ ?_) k
  rw [ModPCircuit.gateAltDepth_eq, ModPCircuit.gateAltDepth_eq]
  simp only [complCircuit, k.isLt, dite_true]
  congr 1; funext j; exact ih j

@[simp] theorem complCircuit_altDepth {n : ℕ} (C : AC0ParityCircuit n) :
    (complCircuit C).altDepth = C.altDepth := by
  rw [ModPCircuit.altDepth_def, ModPCircuit.altDepth_def]
  simp only [complCircuit, Wire.depthVal_gate]
  rw [ModPCircuit.gateAltDepth_eq]
  simp only [lt_self_iff_false, dite_false, ModPGate.altDepthVal_compl, Wire.depthVal_castLE]
  congr 1; funext j
  exact complCircuit_gateAltDepth_lt C j

/-- Substitute inputs of `C` by `σ : Fin n → Fin m ⊕ Bool` (another variable or constant).
Preserves `size`, `altDepth`, and output gate type. Note: for `modP` gates, distinct wires in
`s` that map to the same constant or variable are reduced modulo `2` via symmetric difference
(keeping wires appearing an odd number of times in the fiber). -/
def modPGateSubstInput {n m k : ℕ} (σ : Fin n → Fin m ⊕ Bool) :
    ModPGate 2 (Fin n) k → ModPGate 2 (Fin m) k
  | .compl w => .compl (wireSubstInput σ w)
  | .inf ws => .inf (ws.image (wireSubstInput σ))
  | .sup ws => .sup (ws.image (wireSubstInput σ))
  | .modP ws =>
    .modP ((ws.image (wireSubstInput σ)).filter fun u ↦
      (ws.filter fun w ↦ wireSubstInput σ w = u).card % 2 = 1)

private lemma modPGateSubstInput_evalBool {n m k : ℕ} (σ : Fin n → Fin m ⊕ Bool)
    (x : BitString m) (prev : Fin k → Bool) (g : ModPGate 2 (Fin n) k) :
    (modPGateSubstInput σ g).evalBool x prev =
      g.evalBool (fun i ↦ match σ i with | .inl j => x j | .inr b => b) prev := by
  set y : BitString n := fun i ↦ match σ i with | .inl j => x j | .inr b => b
  cases g with
  | compl w =>
    simp only [modPGateSubstInput, ModPGate.evalBool_compl, wireSubstInput_evalVal]; rfl
  | inf ws =>
    simp only [modPGateSubstInput, ModPGate.evalBool_inf, Finset.inf_image]
    congr 1; funext w; exact wireSubstInput_evalVal σ x prev w
  | sup ws =>
    simp only [modPGateSubstInput, ModPGate.evalBool_sup, Finset.sup_image]
    congr 1; funext w; exact wireSubstInput_evalVal σ x prev w
  | modP ws =>
    simp only [modPGateSubstInput, ModPGate.evalBool_modP]
    congr 1
    have hsum : (ws.filter fun w ↦ w.evalVal y prev = true).card =
        ∑ u ∈ (ws.image (wireSubstInput σ)).filter (fun u ↦ u.evalVal x prev = true),
          (ws.filter fun w ↦ wireSubstInput σ w = u).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := wireSubstInput σ)
        (t := (ws.image (wireSubstInput σ)).filter (fun u ↦ u.evalVal x prev = true))]
      · apply Finset.sum_congr rfl
        intro u hu
        simp only [mem_filter] at hu
        rw [Finset.card_eq_sum_ones]
        congr 1; ext w
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨hw, _⟩, rfl⟩; exact ⟨hw, rfl⟩
        · rintro ⟨hw, rfl⟩
          exact ⟨⟨hw, (wireSubstInput_evalVal σ x prev w).symm.trans hu.2⟩, rfl⟩
      · intro w hw
        simp only [mem_filter, mem_image] at hw ⊢
        exact ⟨⟨w, hw.1, rfl⟩, by rw [wireSubstInput_evalVal]; exact hw.2⟩
    have hmod : (ws.filter fun w ↦ w.evalVal y prev = true).card % 2 =
        (((ws.image (wireSubstInput σ)).filter fun u ↦
            (ws.filter fun w ↦ wireSubstInput σ w = u).card % 2 = 1).filter
          fun u ↦ u.evalVal x prev = true).card % 2 := by
      rw [hsum, Finset.sum_nat_mod]
      have hfilt : (((ws.image (wireSubstInput σ)).filter fun u ↦
            (ws.filter fun w ↦ wireSubstInput σ w = u).card % 2 = 1).filter
          fun u ↦ u.evalVal x prev = true).card =
          ∑ u ∈ (ws.image (wireSubstInput σ)).filter (fun u ↦ u.evalVal x prev = true),
            (ws.filter fun w ↦ wireSubstInput σ w = u).card % 2 := by
        rw [Finset.card_eq_sum_ones, Finset.filter_comm, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _
        have hlt := Nat.mod_lt (ws.filter fun w ↦ wireSubstInput σ w = u).card
          (by decide : 0 < 2)
        split_ifs <;> omega
      rw [hfilt, Finset.sum_nat_mod]
    rw [hmod]

private lemma modPGateSubstInput_altDepthVal_le {n m k : ℕ} (σ : Fin n → Fin m ⊕ Bool)
    {prev₁ prev₂ : Fin k → ℕ} (hprev : ∀ j, prev₁ j ≤ prev₂ j) (g : ModPGate 2 (Fin n) k) :
    (modPGateSubstInput σ g).altDepthVal prev₁ ≤ g.altDepthVal prev₂ := by
  have hwire : ∀ w : Wire (Fin n) k, (wireSubstInput σ w).depthVal prev₁ ≤ w.depthVal prev₂ := by
    intro w
    rw [wireSubstInput_depthVal]
    cases w with
    | const _ | input _ => simp
    | gate j => simpa using hprev j
  cases g with
  | compl w =>
    simp only [modPGateSubstInput, ModPGate.altDepthVal_compl]
    exact hwire w
  | inf ws =>
    simp only [modPGateSubstInput, ModPGate.altDepthVal_inf]
    refine Nat.add_le_add_right (Finset.sup_le fun u hu ↦ ?_) 1
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    exact (hwire w).trans (Finset.le_sup hw)
  | sup ws =>
    simp only [modPGateSubstInput, ModPGate.altDepthVal_sup]
    refine Nat.add_le_add_right (Finset.sup_le fun u hu ↦ ?_) 1
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    exact (hwire w).trans (Finset.le_sup hw)
  | modP ws =>
    simp only [modPGateSubstInput, ModPGate.altDepthVal_modP]
    refine Nat.add_le_add_right (Finset.sup_le fun u hu ↦ ?_) 1
    obtain ⟨hu', _⟩ := Finset.mem_filter.mp hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu'
    exact (hwire w).trans (Finset.le_sup hw)

/-- Substitute inputs of an `AC⁰[⊕]` circuit by `σ : Fin n → Fin m ⊕ Bool`. -/
def substInputCircuit {n m : ℕ} (σ : Fin n → Fin m ⊕ Bool)
    (C : AC0ParityCircuit n) : AC0ParityCircuit m where
  size := C.size
  gates k := modPGateSubstInput σ (C.gates k)
  output := wireSubstInput σ C.output

@[simp] theorem substInputCircuit_size {n m : ℕ} (σ : Fin n → Fin m ⊕ Bool)
    (C : AC0ParityCircuit n) : (substInputCircuit σ C).size = C.size := by
  unfold substInputCircuit; rfl

theorem substInputCircuit_eval {n m : ℕ} (σ : Fin n → Fin m ⊕ Bool)
    (C : AC0ParityCircuit n) (x : BitString m) :
    (substInputCircuit σ C).eval x =
      C.eval (fun i ↦ match σ i with | .inl j => x j | .inr b => b) := by
  let M : AC0ParityCircuit m :=
    ⟨C.size, fun k ↦ modPGateSubstInput σ (C.gates k), wireSubstInput σ C.output⟩
  have hgate : ∀ k : Fin C.size,
      M.gateVal x k =
        C.gateVal (fun i ↦ match σ i with | .inl j => x j | .inr b => b) k :=
    fin_strong_rec _ fun k ih ↦ by
      rw [ModPCircuit.gateVal_eq M x k, ModPCircuit.gateVal_eq]
      dsimp only [M]
      rw [modPGateSubstInput_evalBool]
      congr 1; funext j; exact ih j
  change M.eval x = _
  rw [ModPCircuit.eval_def, ModPCircuit.eval_def]
  change (wireSubstInput σ C.output).evalVal x (fun j : Fin C.size ↦ M.gateVal x j) = _
  rw [wireSubstInput_evalVal]
  congr 1; funext j; exact hgate j

theorem substInputCircuit_altDepth_le {n m : ℕ} (σ : Fin n → Fin m ⊕ Bool)
    (C : AC0ParityCircuit n) :
    (substInputCircuit σ C).altDepth ≤ C.altDepth := by
  let M : AC0ParityCircuit m :=
    ⟨C.size, fun k ↦ modPGateSubstInput σ (C.gates k), wireSubstInput σ C.output⟩
  have hgate : ∀ k : Fin C.size, M.gateAltDepth k ≤ C.gateAltDepth k :=
    fin_strong_rec _ fun k ih ↦ by
      rw [ModPCircuit.gateAltDepth_eq M k, ModPCircuit.gateAltDepth_eq]
      dsimp only [M]
      exact modPGateSubstInput_altDepthVal_le σ ih (C.gates k)
  change M.altDepth ≤ C.altDepth
  rw [ModPCircuit.altDepth_def, ModPCircuit.altDepth_def]
  change (wireSubstInput σ C.output).depthVal (fun j : Fin C.size ↦ M.gateAltDepth j) ≤ _
  rw [wireSubstInput_depthVal]
  cases C.output with
  | const _ | input _ => simp
  | gate j => simpa using hgate j

theorem substInputCircuit_hasOrOutput {n m : ℕ} (σ : Fin n → Fin m ⊕ Bool)
    {C : AC0ParityCircuit n} (h : HasOrOutput C) :
    HasOrOutput (substInputCircuit σ C) := by
  unfold substInputCircuit
  rcases h with ⟨k, hk, s, hs⟩
  refine ⟨k, ?_, s.image (wireSubstInput σ), ?_⟩
  · simp [hk, wireSubstInput]
  · simp [hs, modPGateSubstInput]

/-- Restrict an `AC⁰[⊕]` circuit by a partial assignment `ρ`. -/
def restrictCircuit {n : ℕ} (ρ : PartialAssignment (Fin n))
    (C : AC0ParityCircuit n) : AC0ParityCircuit n :=
  substInputCircuit (fun i ↦ match ρ i with | none => .inl i | some b => .inr b) C

theorem restrictCircuit_eval {n : ℕ} (ρ : PartialAssignment (Fin n))
    (C : AC0ParityCircuit n) (x : BitString n) :
    (restrictCircuit ρ C).eval x = C.eval (ρ.fill x) := by
  rw [restrictCircuit, substInputCircuit_eval]
  congr 1; funext i
  cases h : ρ i <;> simp [PartialAssignment.fill, h]

theorem restrictCircuit_size {n : ℕ} (ρ : PartialAssignment (Fin n))
    (C : AC0ParityCircuit n) : (restrictCircuit ρ C).size = C.size := by
  unfold restrictCircuit; exact substInputCircuit_size _ C

theorem restrictCircuit_altDepth_le {n : ℕ} (ρ : PartialAssignment (Fin n))
    (C : AC0ParityCircuit n) : (restrictCircuit ρ C).altDepth ≤ C.altDepth :=
  substInputCircuit_altDepth_le _ C

/-! ### Parallel packing of circuits -/

/-- Prefix sum of sizes of `D 0, ..., D (i - 1)`. -/
def packOffset {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (i : ℕ) : ℕ :=
  ∑ j : Fin m with j.val < i, (D j).size

lemma packOffset_zero {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    packOffset D 0 = 0 := by
  simp [packOffset]

lemma packOffset_succ {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (i : Fin m) :
    packOffset D (i.val + 1) = packOffset D i.val + (D i).size := by
  unfold packOffset
  have hsplit : (univ.filter fun j : Fin m ↦ j.val < i.val + 1) =
      insert i (univ.filter fun j : Fin m ↦ j.val < i.val) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  ring

lemma packOffset_mono {m n : ℕ} (D : Fin m → AC0ParityCircuit n) {a b : ℕ} (h : a ≤ b) :
    packOffset D a ≤ packOffset D b := by
  unfold packOffset
  exact Finset.sum_le_sum_of_subset fun j hj ↦ by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢; omega

lemma packOffset_eq_sum {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    packOffset D m = ∑ j : Fin m, (D j).size := by
  unfold packOffset
  congr 1; ext j; simp

private lemma exists_pack_block {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    {k : ℕ} (hk : k < ∑ j : Fin m, (D j).size) :
    ∃ i : Fin m, packOffset D i.val ≤ k ∧ k < packOffset D i.val + (D i).size := by
  have hlt : k < packOffset D m := by rwa [packOffset_eq_sum]
  induction m with
  | zero => simp [packOffset] at hlt
  | succ m' ih =>
    by_cases hlast : k < packOffset D m'
    · let D' : Fin m' → AC0ParityCircuit n := fun j ↦ D j.castSucc
      have hpo : ∀ a ≤ m', packOffset D' a = packOffset D a := by
        intro a ha
        unfold packOffset
        refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj
        · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective m' h
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact ⟨⟨j.val, by omega⟩, by simp [hj], rfl⟩
        · intro j _; rfl
      have hlt' : k < ∑ j : Fin m', (D' j).size := by
        rw [← packOffset_eq_sum, hpo m' le_rfl]; exact hlast
      obtain ⟨i, hi1, hi2⟩ := ih D' hlt' (by rwa [packOffset_eq_sum])
      refine ⟨i.castSucc, ?_, ?_⟩
      · simpa [hpo i.val (Nat.le_of_lt i.isLt)] using hi1
      · simpa [D', hpo i.val (Nat.le_of_lt i.isLt)] using hi2
    · refine ⟨Fin.last m', Nat.le_of_not_lt hlast, ?_⟩
      rw [← packOffset_succ D (Fin.last m')]
      exact hlt

private lemma pack_block_unique {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    {i₁ i₂ : Fin m} {k : ℕ}
    (h1a : packOffset D i₁.val ≤ k) (h1b : k < packOffset D i₁.val + (D i₁).size)
    (h2a : packOffset D i₂.val ≤ k) (h2b : k < packOffset D i₂.val + (D i₂).size) :
    i₁ = i₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := packOffset_mono D (show i₁.val + 1 ≤ i₂.val by omega)
    rw [packOffset_succ] at this; omega
  · have := packOffset_mono D (show i₂.val + 1 ≤ i₁.val by omega)
    rw [packOffset_succ] at this; omega

/-- Concatenate `m` circuits `D : Fin m → AC0ParityCircuit n` into a single gate array of size
`∑ i, (D i).size` (with dummy output wire `.const false`). -/
noncomputable def packCircuits {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    AC0ParityCircuit n where
  size := ∑ i : Fin m, (D i).size
  gates k :=
    let i := (exists_pack_block D k.isLt).choose
    let hi := (exists_pack_block D k.isLt).choose_spec
    let s := packOffset D i.val
    have hi1 : s ≤ k.val := hi.1
    have hi2 : k.val < s + (D i).size := hi.2
    let idx : Fin (D i).size := ⟨k.val - s, by omega⟩
    modPGateCastLE (show s + idx.val ≤ k.val by dsimp [idx]; omega)
      (modPGateShift s ((D i).gates idx))
  output := .const false

@[simp] theorem packCircuits_size {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    (packCircuits D).size = ∑ i : Fin m, (D i).size := by
  unfold packCircuits; rfl

/-- Wire inside `packCircuits D` referencing the output of `D i`. -/
noncomputable def packWire {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (i : Fin m) :
    Wire (Fin n) (packCircuits D).size :=
  ((D i).output.shiftGates (packOffset D i.val)).castLE (by
    rw [packCircuits_size, ← packOffset_succ, ← packOffset_eq_sum]
    exact packOffset_mono D i.isLt)

private lemma packCircuits_gates_eq {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (k : Fin (packCircuits D).size) (i : Fin m) (idx : Fin (D i).size)
    (hk : k.val = packOffset D i.val + idx.val) :
    (packCircuits D).gates k =
      modPGateCastLE (show packOffset D i.val + idx.val ≤ k.val by omega)
        (modPGateShift (packOffset D i.val) ((D i).gates idx)) := by
  dsimp only [packCircuits]
  set i' := (exists_pack_block D k.isLt).choose
  have hi' := (exists_pack_block D k.isLt).choose_spec
  have heqi : i' = i := pack_block_unique D hi'.1 hi'.2 (by omega) (by omega)
  have hval : k.val - packOffset D i'.val = idx.val := by subst heqi; omega
  subst heqi
  have hlt' : k.val - packOffset D i'.val < (D i').size := Nat.sub_lt_left_of_lt_add hi'.1 hi'.2
  have hidx : (⟨k.val - packOffset D i'.val, hlt'⟩ : Fin (D i').size) = idx := Fin.ext hval
  generalize_proofs h1 h2
  clear hk hval
  revert h2
  cases hidx
  intro h2
  rfl

lemma packCircuits_gateVal {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (x : BitString n)
    (i : Fin m) (idx : Fin (D i).size) :
    (packCircuits D).gateVal x ⟨packOffset D i.val + idx.val, by
      rw [packCircuits_size]
      have h1 := packOffset_succ D i
      have h2 := packOffset_mono D (show i.val + 1 ≤ m by omega)
      rw [packOffset_eq_sum] at h2; omega⟩ =
      (D i).gateVal x idx := by
  have hall : ∀ k : Fin (packCircuits D).size, ∀ (i : Fin m) (idx : Fin (D i).size),
      k.val = packOffset D i.val + idx.val →
      (packCircuits D).gateVal x k = (D i).gateVal x idx :=
    fin_strong_rec _ fun k ih i idx hk ↦ by
      rw [ModPCircuit.gateVal_eq, ModPCircuit.gateVal_eq, packCircuits_gates_eq D k i idx hk,
        modPGateCastLE_evalBool, modPGateShift_evalBool]
      congr 1; funext j
      exact ih ⟨packOffset D i.val + j.val, by omega⟩ i ⟨j.val, Nat.lt_trans j.isLt idx.isLt⟩ rfl
  exact hall ⟨packOffset D i.val + idx.val, _⟩ i idx rfl

lemma packCircuits_gateAltDepth {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (i : Fin m) (idx : Fin (D i).size) :
    (packCircuits D).gateAltDepth ⟨packOffset D i.val + idx.val, by
      rw [packCircuits_size]
      have h1 := packOffset_succ D i
      have h2 := packOffset_mono D (show i.val + 1 ≤ m by omega)
      rw [packOffset_eq_sum] at h2; omega⟩ =
      (D i).gateAltDepth idx := by
  have hall : ∀ k : Fin (packCircuits D).size, ∀ (i : Fin m) (idx : Fin (D i).size),
      k.val = packOffset D i.val + idx.val →
      (packCircuits D).gateAltDepth k = (D i).gateAltDepth idx :=
    fin_strong_rec _ fun k ih i idx hk ↦ by
      rw [ModPCircuit.gateAltDepth_eq, ModPCircuit.gateAltDepth_eq,
        packCircuits_gates_eq D k i idx hk,
        modPGateCastLE_altDepthVal, modPGateShift_altDepthVal]
      congr 1; funext j
      exact ih ⟨packOffset D i.val + j.val, by omega⟩ i ⟨j.val, Nat.lt_trans j.isLt idx.isLt⟩ rfl
  exact hall ⟨packOffset D i.val + idx.val, _⟩ i idx rfl

lemma packWire_evalVal {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (x : BitString n) (i : Fin m) :
    (packWire D i).evalVal x (fun j ↦ (packCircuits D).gateVal x j) = (D i).eval x := by
  rw [packWire, Wire.evalVal_castLE, Wire.evalVal_shiftGates, ModPCircuit.eval_def]
  congr 1; funext j
  exact packCircuits_gateVal D x i j

lemma packWire_depthVal {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (i : Fin m) :
    (packWire D i).depthVal (fun j ↦ (packCircuits D).gateAltDepth j) = (D i).altDepth := by
  rw [packWire, Wire.depthVal_castLE, Wire.depthVal_shiftGates, ModPCircuit.altDepth_def]
  congr 1; funext j
  exact packCircuits_gateAltDepth D i j

/-! ### Circuit composition -/

/-- Substitute input `i` by `packWire D i` and shift gate indices by `(packCircuits D).size`. -/
noncomputable def wireCompose {m n k : ℕ} (D : Fin m → AC0ParityCircuit n) :
    Wire (Fin m) k → Wire (Fin n) ((packCircuits D).size + k)
  | .const b => .const b
  | .input i => (packWire D i).castLE (Nat.le_add_right _ _)
  | .gate j => .gate ⟨(packCircuits D).size + j.val, by omega⟩

/-- Substitute input wires of a `ModPGate 2` via `wireCompose D`, reducing duplicate `modP`
wires modulo `2`. -/
noncomputable def modPGateCompose {m n k : ℕ} (D : Fin m → AC0ParityCircuit n) :
    ModPGate 2 (Fin m) k → ModPGate 2 (Fin n) ((packCircuits D).size + k)
  | .compl w => .compl (wireCompose D w)
  | .inf ws => .inf (ws.image (wireCompose D))
  | .sup ws => .sup (ws.image (wireCompose D))
  | .modP ws =>
    .modP ((ws.image (wireCompose D)).filter fun u ↦
      (ws.filter fun w ↦ wireCompose D w = u).card % 2 = 1)

/-- Compose an outer circuit `C : AC0ParityCircuit m` with `m` inner circuits
`D : Fin m → AC0ParityCircuit n`. -/
noncomputable def composeCircuit {m n : ℕ} (C : AC0ParityCircuit m)
    (D : Fin m → AC0ParityCircuit n) : AC0ParityCircuit n where
  size := (packCircuits D).size + C.size
  gates k :=
    if hk : k.val < (packCircuits D).size then
      (packCircuits D).gates ⟨k.val, hk⟩
    else
      let idx : Fin C.size := ⟨k.val - (packCircuits D).size, by omega⟩
      modPGateCastLE (show (packCircuits D).size + idx.val ≤ k.val by dsimp [idx]; omega)
        (modPGateCompose D (C.gates idx))
  output := wireCompose D C.output

@[simp] theorem composeCircuit_size {m n : ℕ} (C : AC0ParityCircuit m)
    (D : Fin m → AC0ParityCircuit n) :
    (composeCircuit C D).size = (∑ i : Fin m, (D i).size) + C.size := by
  unfold composeCircuit; exact congrArg (· + C.size) (packCircuits_size D)

private lemma composeCircuit_gates_ge {m n : ℕ} (C : AC0ParityCircuit m)
    (D : Fin m → AC0ParityCircuit n) (k : Fin (composeCircuit C D).size)
    (idx : Fin C.size) (hk : k.val = (packCircuits D).size + idx.val) :
    (composeCircuit C D).gates k =
      modPGateCastLE (show (packCircuits D).size + idx.val ≤ k.val by omega)
        (modPGateCompose D (C.gates idx)) := by
  dsimp only [composeCircuit]
  have hnot : ¬ (k.val < (packCircuits D).size) := by omega
  simp only [hnot, dite_false]
  have hlt : k.val - (packCircuits D).size < C.size := by
    have h1 := composeCircuit_size C D
    have h2 := packCircuits_size D
    have _h3 := k.isLt
    omega
  have hval : k.val - (packCircuits D).size = idx.val := by omega
  have hidx : (⟨k.val - (packCircuits D).size, hlt⟩ : Fin C.size) = idx := Fin.ext hval
  generalize_proofs h1 h2
  clear hk hval
  revert h2
  cases hidx
  intro h2
  rfl

private lemma lt_composeCircuit_size {m n : ℕ} (C : AC0ParityCircuit m)
    (D : Fin m → AC0ParityCircuit n) (k : Fin (packCircuits D).size) :
    k.val < (composeCircuit C D).size := by
  have := composeCircuit_size C D
  have := packCircuits_size D
  have := k.isLt
  omega

private lemma composeCircuit_gateVal_lt {m n : ℕ} (C : AC0ParityCircuit m)
    (D : Fin m → AC0ParityCircuit n) (x : BitString n) (k : Fin (packCircuits D).size) :
    (composeCircuit C D).gateVal x ⟨k.val, lt_composeCircuit_size C D k⟩ =
      (packCircuits D).gateVal x k := by
  refine fin_strong_rec
    (fun k ↦ (composeCircuit C D).gateVal x ⟨k.val, lt_composeCircuit_size C D k⟩ =
      (packCircuits D).gateVal x k)
    (fun k ih ↦ ?_) k
  rw [ModPCircuit.gateVal_eq, ModPCircuit.gateVal_eq]
  simp only [composeCircuit, k.isLt, dite_true]
  congr 1; funext j; exact ih j

private lemma composeCircuit_gateAltDepth_lt {m n : ℕ} (C : AC0ParityCircuit m)
    (D : Fin m → AC0ParityCircuit n) (k : Fin (packCircuits D).size) :
    (composeCircuit C D).gateAltDepth ⟨k.val, lt_composeCircuit_size C D k⟩ =
      (packCircuits D).gateAltDepth k := by
  refine fin_strong_rec
    (fun k ↦ (composeCircuit C D).gateAltDepth ⟨k.val, lt_composeCircuit_size C D k⟩ =
      (packCircuits D).gateAltDepth k)
    (fun k ih ↦ ?_) k
  rw [ModPCircuit.gateAltDepth_eq, ModPCircuit.gateAltDepth_eq]
  simp only [composeCircuit, k.isLt, dite_true]
  congr 1; funext j; exact ih j

private lemma wireCompose_evalVal {m n k : ℕ}
    (D : Fin m → AC0ParityCircuit n) (x : BitString n)
    (prev : Fin ((packCircuits D).size + k) → Bool)
    (hprev : ∀ j : Fin (packCircuits D).size,
      prev ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ =
        (packCircuits D).gateVal x j)
    (w : Wire (Fin m) k) :
    (wireCompose D w).evalVal x prev =
      w.evalVal (fun i ↦ (D i).eval x)
        (fun j ↦ prev ⟨(packCircuits D).size + j.val, by omega⟩) := by
  cases w with
  | const b => simp [wireCompose]
  | input i =>
    simp only [wireCompose, Wire.evalVal_castLE, Wire.evalVal_input]
    have : (fun j : Fin (packCircuits D).size ↦
        prev (j.castLE (Nat.le_add_right _ _))) = fun j ↦ (packCircuits D).gateVal x j := by
      funext j; exact hprev j
    rw [this, packWire_evalVal]
  | gate j => simp [wireCompose]

theorem composeCircuit_eval {m n : ℕ} (C : AC0ParityCircuit m)
    (D : Fin m → AC0ParityCircuit n) (x : BitString n) :
    (composeCircuit C D).eval x = C.eval (fun i ↦ (D i).eval x) := by
  have hsize : (composeCircuit C D).size = (packCircuits D).size + C.size := by
    rw [composeCircuit_size, packCircuits_size]
  have hgate : ∀ idx : Fin C.size,
      (composeCircuit C D).gateVal x ⟨(packCircuits D).size + idx.val, by omega⟩ =
        C.gateVal (fun i ↦ (D i).eval x) idx :=
    fin_strong_rec _ fun idx ih ↦ by
      rw [ModPCircuit.gateVal_eq, ModPCircuit.gateVal_eq,
        composeCircuit_gates_ge C D ⟨(packCircuits D).size + idx.val, by omega⟩ idx rfl,
        modPGateCastLE_evalBool]
      simp only [Fin.val_castLE]
      set prev : Fin ((packCircuits D).size + idx.val) → Bool := fun j ↦
        (composeCircuit C D).gateVal x ⟨j.val, by omega⟩
      have hprev : ∀ j : Fin (packCircuits D).size,
          prev ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ =
            (packCircuits D).gateVal x j := fun j ↦ composeCircuit_gateVal_lt C D x j
      have hprev_hi : (fun j : Fin idx.val ↦ prev ⟨(packCircuits D).size + j.val, by omega⟩) =
          (fun j : Fin idx.val ↦ C.gateVal (fun i ↦ (D i).eval x)
            ⟨j.val, Nat.lt_trans j.isLt idx.isLt⟩) := by
        funext j; exact ih j
      cases hg : C.gates idx with
      | compl w =>
        simp only [modPGateCompose, ModPGate.evalBool_compl]
        rw [wireCompose_evalVal D x prev hprev w, hprev_hi]
      | inf ws =>
        simp only [modPGateCompose, ModPGate.evalBool_inf, Finset.inf_image, Function.comp_def]
        congr 1; funext w
        rw [wireCompose_evalVal D x prev hprev w, hprev_hi]
      | sup ws =>
        simp only [modPGateCompose, ModPGate.evalBool_sup, Finset.sup_image, Function.comp_def]
        congr 1; funext w
        rw [wireCompose_evalVal D x prev hprev w, hprev_hi]
      | modP ws =>
        simp only [modPGateCompose, ModPGate.evalBool_modP]
        congr 1
        set y : BitString m := fun i ↦ (D i).eval x
        set p' : Fin idx.val → Bool := fun j ↦ C.gateVal y ⟨j.val, Nat.lt_trans j.isLt idx.isLt⟩
        have hwval : ∀ w : Wire (Fin m) idx.val,
            (wireCompose D w).evalVal x prev = w.evalVal y p' := fun w ↦ by
          rw [wireCompose_evalVal D x prev hprev w, hprev_hi]
        have hsum : (ws.filter fun w ↦ w.evalVal y p' = true).card =
            ∑ u ∈ (ws.image (wireCompose D)).filter (fun u ↦ u.evalVal x prev = true),
              (ws.filter fun w ↦ wireCompose D w = u).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := wireCompose D)]
          · apply Finset.sum_congr rfl
            intro u hu
            simp only [mem_filter] at hu
            rw [Finset.card_eq_sum_ones]
            congr 1; ext w
            simp only [mem_filter]
            constructor
            · rintro ⟨⟨hw, _⟩, rfl⟩; exact ⟨hw, rfl⟩
            · rintro ⟨hw, rfl⟩; exact ⟨⟨hw, by rw [← hwval w]; exact hu.2⟩, rfl⟩
          · intro w hw
            simp only [mem_filter, mem_image] at hw ⊢
            exact ⟨⟨w, hw.1, rfl⟩, by rw [hwval w]; exact hw.2⟩
        have hmod : (ws.filter fun w ↦ w.evalVal y p' = true).card % 2 =
            (((ws.image (wireCompose D)).filter fun u ↦
                (ws.filter fun w ↦ wireCompose D w = u).card % 2 = 1).filter
              fun u ↦ u.evalVal x prev = true).card % 2 := by
          rw [hsum, Finset.sum_nat_mod]
          have hfilt : (((ws.image (wireCompose D)).filter fun u ↦
                (ws.filter fun w ↦ wireCompose D w = u).card % 2 = 1).filter
              fun u ↦ u.evalVal x prev = true).card =
              ∑ u ∈ (ws.image (wireCompose D)).filter (fun u ↦ u.evalVal x prev = true),
                (ws.filter fun w ↦ wireCompose D w = u).card % 2 := by
            rw [Finset.card_eq_sum_ones, Finset.filter_comm, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro u _
            have hlt := Nat.mod_lt (ws.filter fun w ↦ wireCompose D w = u).card
              (by decide : 0 < 2)
            split_ifs <;> omega
          rw [hfilt, Finset.sum_nat_mod]
        rw [hmod]
  have heval : (composeCircuit C D).eval x =
      (wireCompose D C.output).evalVal x
        (fun j : Fin ((packCircuits D).size + C.size) ↦
          (composeCircuit C D).gateVal x ⟨j.val, by omega⟩) := by
    rw [ModPCircuit.eval_def]; rfl
  have hw := wireCompose_evalVal D x
    (fun j : Fin ((packCircuits D).size + C.size) ↦
      (composeCircuit C D).gateVal x ⟨j.val, by omega⟩)
    (composeCircuit_gateVal_lt C D x) C.output
  rw [heval, ModPCircuit.eval_def, hw]
  congr 1; funext j; exact hgate j

theorem composeCircuit_altDepth_le {m n : ℕ} (C : AC0ParityCircuit m)
    (D : Fin m → AC0ParityCircuit n) :
    (composeCircuit C D).altDepth ≤ C.altDepth + univ.sup (fun i : Fin m ↦ (D i).altDepth) := by
  have hsize : (composeCircuit C D).size = (packCircuits D).size + C.size := by
    rw [composeCircuit_size, packCircuits_size]
  set d₀ := univ.sup (fun i : Fin m ↦ (D i).altDepth)
  have hwire : ∀ {k : ℕ} (prev : Fin ((packCircuits D).size + k) → ℕ),
      (∀ j : Fin (packCircuits D).size,
        prev ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ =
          (packCircuits D).gateAltDepth j) →
      ∀ (prev' : Fin k → ℕ),
      (∀ j : Fin k, prev ⟨(packCircuits D).size + j.val, by omega⟩ ≤ prev' j + d₀) →
      ∀ (w : Wire (Fin m) k),
      (wireCompose D w).depthVal prev ≤ w.depthVal prev' + d₀ := by
    intro k prev hlo prev' hhi w
    cases w with
    | const _ => simp [wireCompose]
    | input i =>
      simp only [wireCompose, Wire.depthVal_castLE, Wire.depthVal_input, zero_add]
      have : (fun j : Fin (packCircuits D).size ↦
          prev (j.castLE (Nat.le_add_right _ _))) = fun j ↦ (packCircuits D).gateAltDepth j := by
        funext j; exact hlo j
      rw [this, packWire_depthVal]
      exact Finset.le_sup (f := fun i : Fin m ↦ (D i).altDepth) (mem_univ i)
    | gate j => simpa [wireCompose] using hhi j
  have hgate : ∀ idx : Fin C.size,
      (composeCircuit C D).gateAltDepth ⟨(packCircuits D).size + idx.val, by omega⟩ ≤
        C.gateAltDepth idx + d₀ :=
    fin_strong_rec _ fun idx ih ↦ by
      rw [ModPCircuit.gateAltDepth_eq, ModPCircuit.gateAltDepth_eq,
        composeCircuit_gates_ge C D ⟨(packCircuits D).size + idx.val, by omega⟩ idx rfl,
        modPGateCastLE_altDepthVal]
      simp only [Fin.val_castLE]
      set prev : Fin ((packCircuits D).size + idx.val) → ℕ := fun j ↦
        (composeCircuit C D).gateAltDepth ⟨j.val, by omega⟩
      have hlo : ∀ j : Fin (packCircuits D).size,
          prev ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ =
            (packCircuits D).gateAltDepth j := fun j ↦ composeCircuit_gateAltDepth_lt C D j
      cases hg : C.gates idx with
      | compl w =>
        simp only [modPGateCompose, ModPGate.altDepthVal_compl]
        exact hwire prev hlo _ ih w
      | inf ws =>
        simp only [modPGateCompose, ModPGate.altDepthVal_inf]
        have hsup : (ws.image (wireCompose D)).sup (fun u ↦ u.depthVal prev) ≤
            ws.sup (fun w ↦ w.depthVal
              (fun j ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt idx.isLt⟩)) + d₀ := by
          refine Finset.sup_le fun u hu ↦ ?_
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          exact (hwire prev hlo _ ih w).trans (Nat.add_le_add_right (Finset.le_sup hw) d₀)
        omega
      | sup ws =>
        simp only [modPGateCompose, ModPGate.altDepthVal_sup]
        have hsup : (ws.image (wireCompose D)).sup (fun u ↦ u.depthVal prev) ≤
            ws.sup (fun w ↦ w.depthVal
              (fun j ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt idx.isLt⟩)) + d₀ := by
          refine Finset.sup_le fun u hu ↦ ?_
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          exact (hwire prev hlo _ ih w).trans (Nat.add_le_add_right (Finset.le_sup hw) d₀)
        omega
      | modP ws =>
        simp only [modPGateCompose, ModPGate.altDepthVal_modP]
        have hsup : ((ws.image (wireCompose D)).filter fun u ↦
            (ws.filter fun w ↦ wireCompose D w = u).card % 2 = 1).sup (fun u ↦ u.depthVal prev) ≤
            ws.sup (fun w ↦ w.depthVal
              (fun j ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt idx.isLt⟩)) + d₀ := by
          refine Finset.sup_le fun u hu ↦ ?_
          obtain ⟨hu', _⟩ := Finset.mem_filter.mp hu
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu'
          exact (hwire prev hlo _ ih w).trans (Nat.add_le_add_right (Finset.le_sup hw) d₀)
        omega
  have halt : (composeCircuit C D).altDepth =
      (wireCompose D C.output).depthVal
        (fun j : Fin ((packCircuits D).size + C.size) ↦
          (composeCircuit C D).gateAltDepth ⟨j.val, by omega⟩) := by
    rw [ModPCircuit.altDepth_def]; rfl
  rw [halt, ModPCircuit.altDepth_def]
  exact hwire _ (composeCircuit_gateAltDepth_lt C D) _ hgate C.output

/-! ### Unbounded fan-in AND, OR, and Parity layers -/

/-- Single unbounded AND gate over `Fin m` inputs (size `1`, `altDepth = 1`). -/
def singleAndCircuit (m : ℕ) : AC0ParityCircuit m where
  size := 1
  gates k := .inf (univ.image (fun i : Fin m ↦ Wire.input (k := k.val) i))
  output := .gate ⟨0, by decide⟩

/-- Single unbounded OR gate over `Fin m` inputs (size `1`, `altDepth = 1`). -/
def singleOrCircuit (m : ℕ) : AC0ParityCircuit m where
  size := 1
  gates k := .sup (univ.image (fun i : Fin m ↦ Wire.input (k := k.val) i))
  output := .gate ⟨0, by decide⟩

/-- Single unbounded Parity gate over `Fin m` inputs (size `1`, `altDepth = 1`). -/
def singleXorCircuit (m : ℕ) : AC0ParityCircuit m where
  size := 1
  gates k := .modP (univ.image (fun i : Fin m ↦ Wire.input (k := k.val) i))
  output := .gate ⟨0, by decide⟩

private lemma finset_sup_bool_eq_true {m : ℕ} (f : Fin m → Bool) :
    univ.sup f = true ↔ ∃ i : Fin m, f i = true := by
  constructor
  · intro h
    by_contra hnone; push Not at hnone
    have hbot : univ.sup f = false := by
      rw [← bot_eq_false, Finset.sup_eq_bot_iff]; intro i _
      cases hi : f i <;> simp_all [bot_eq_false]
    rw [hbot] at h; cases h
  · rintro ⟨i, hi⟩
    have hle : f i ≤ univ.sup f := Finset.le_sup (f := f) (mem_univ i)
    rw [hi] at hle
    cases h : univ.sup f with
    | false => rw [h] at hle; exact absurd hle (by decide)
    | true => rfl

private lemma finset_sup_pred_add_one_le {m : ℕ} (g f : Fin m → ℕ)
    (h : ∀ i : Fin m, g i + 1 = f i) :
    univ.sup g + 1 ≤ max 1 (univ.sup f) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hsup : univ.sup g ≤ univ.sup f - 1 := by
      refine Finset.sup_le fun i _ ↦ ?_
      have hi := h i
      have hfi : f i ≤ univ.sup f := Finset.le_sup (f := f) (mem_univ i)
      omega
    have i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hi₀ := h i₀
    have hfi₀ : f i₀ ≤ univ.sup f := Finset.le_sup (f := f) (mem_univ i₀)
    exact (show univ.sup g + 1 ≤ univ.sup f by omega).trans (le_max_right _ _)

theorem singleAndCircuit_eval (m : ℕ) (x : BitString m) :
    (singleAndCircuit m).eval x = andFun m x := by
  rw [Bool.eq_iff_iff, andFun_eq_true_iff, ModPCircuit.eval_def]
  unfold singleAndCircuit
  simp only [Wire.evalVal_gate]
  rw [ModPCircuit.gateVal_eq]
  simp only [ModPGate.evalBool_inf, Finset.inf_image, Function.comp_def, Wire.evalVal_input]
  rw [← top_eq_true, Finset.inf_eq_top_iff]
  simp [top_eq_true]

theorem singleOrCircuit_eval (m : ℕ) (x : BitString m) :
    (singleOrCircuit m).eval x = orFun m x := by
  rw [Bool.eq_iff_iff, orFun_eq_true_iff, ModPCircuit.eval_def]
  unfold singleOrCircuit
  simp only [Wire.evalVal_gate]
  rw [ModPCircuit.gateVal_eq]
  simp only [ModPGate.evalBool_sup, Finset.sup_image, Function.comp_def, Wire.evalVal_input]
  exact finset_sup_bool_eq_true x

theorem singleXorCircuit_eval (m : ℕ) (x : BitString m) :
    (singleXorCircuit m).eval x =
      decide ((univ.filter fun i : Fin m ↦ x i = true).card % 2 ≠ 0) := by
  rw [ModPCircuit.eval_def]
  unfold singleXorCircuit
  simp only [Wire.evalVal_gate]
  rw [ModPCircuit.gateVal_eq]
  simp only [ModPGate.evalBool_modP]
  congr 2
  rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h ↦ by injection h)]
  congr 1

@[simp] theorem singleAndCircuit_altDepth (m : ℕ) : (singleAndCircuit m).altDepth = 1 := by
  rw [ModPCircuit.altDepth_def]
  unfold singleAndCircuit
  simp only [Wire.depthVal_gate]
  rw [ModPCircuit.gateAltDepth_eq]
  simp

@[simp] theorem singleOrCircuit_altDepth (m : ℕ) : (singleOrCircuit m).altDepth = 1 := by
  rw [ModPCircuit.altDepth_def]
  unfold singleOrCircuit
  simp only [Wire.depthVal_gate]
  rw [ModPCircuit.gateAltDepth_eq]
  simp

@[simp] theorem singleXorCircuit_altDepth (m : ℕ) : (singleXorCircuit m).altDepth = 1 := by
  rw [ModPCircuit.altDepth_def]
  unfold singleXorCircuit
  simp only [Wire.depthVal_gate]
  rw [ModPCircuit.gateAltDepth_eq]
  simp

/-- Unbounded fan-in AND of `m` circuits `D : Fin m → AC0ParityCircuit n`. -/
noncomputable def bigAndCircuit {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    AC0ParityCircuit n :=
  composeCircuit (singleAndCircuit m) D

/-- Unbounded fan-in OR of `m` circuits `D : Fin m → AC0ParityCircuit n`. -/
noncomputable def bigOrCircuit {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    AC0ParityCircuit n :=
  composeCircuit (singleOrCircuit m) D

/-- Unbounded fan-in Parity of `m` circuits `D : Fin m → AC0ParityCircuit n`. -/
noncomputable def bigXorCircuit {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    AC0ParityCircuit n :=
  composeCircuit (singleXorCircuit m) D

theorem bigAndCircuit_eval {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (x : BitString n) :
    (bigAndCircuit D).eval x = decide (∀ i : Fin m, (D i).eval x = true) := by
  rw [Bool.eq_iff_iff, bigAndCircuit, composeCircuit_eval, singleAndCircuit_eval,
    andFun_eq_true_iff, decide_eq_true_eq]

theorem bigOrCircuit_eval {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (x : BitString n) :
    (bigOrCircuit D).eval x = decide (∃ i : Fin m, (D i).eval x = true) := by
  rw [Bool.eq_iff_iff, bigOrCircuit, composeCircuit_eval, singleOrCircuit_eval,
    orFun_eq_true_iff, decide_eq_true_eq]

theorem bigXorCircuit_eval {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (x : BitString n) :
    (bigXorCircuit D).eval x =
      decide ((univ.filter fun i : Fin m ↦ (D i).eval x = true).card % 2 ≠ 0) := by
  rw [bigXorCircuit, composeCircuit_eval, singleXorCircuit_eval]

theorem bigAndCircuit_size {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    (bigAndCircuit D).size = (∑ i : Fin m, (D i).size) + 1 := by
  unfold bigAndCircuit; rw [composeCircuit_size]; rfl

theorem bigOrCircuit_size {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    (bigOrCircuit D).size = (∑ i : Fin m, (D i).size) + 1 := by
  unfold bigOrCircuit; rw [composeCircuit_size]; rfl

theorem bigXorCircuit_size {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    (bigXorCircuit D).size = (∑ i : Fin m, (D i).size) + 1 := by
  unfold bigXorCircuit; rw [composeCircuit_size]; rfl

theorem bigAndCircuit_altDepth_le {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    (bigAndCircuit D).altDepth ≤ univ.sup (fun i : Fin m ↦ (D i).altDepth) + 1 := by
  unfold bigAndCircuit
  have := composeCircuit_altDepth_le (singleAndCircuit m) D
  rw [singleAndCircuit_altDepth] at this; omega

theorem bigOrCircuit_altDepth_le {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    (bigOrCircuit D).altDepth ≤ univ.sup (fun i : Fin m ↦ (D i).altDepth) + 1 := by
  unfold bigOrCircuit
  have := composeCircuit_altDepth_le (singleOrCircuit m) D
  rw [singleOrCircuit_altDepth] at this; omega

theorem bigXorCircuit_altDepth_le {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    (bigXorCircuit D).altDepth ≤ univ.sup (fun i : Fin m ↦ (D i).altDepth) + 1 := by
  unfold bigXorCircuit
  have := composeCircuit_altDepth_le (singleXorCircuit m) D
  rw [singleXorCircuit_altDepth] at this; omega

theorem bigAndCircuit_hasAndOutput {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    HasAndOutput (bigAndCircuit D) := by
  refine ⟨⟨(packCircuits D).size, by rw [bigAndCircuit_size, packCircuits_size]; omega⟩, ?_, ?_⟩
  · unfold bigAndCircuit composeCircuit singleAndCircuit; simp [wireCompose]
  · change ∃ s, (composeCircuit (singleAndCircuit m) D).gates ⟨(packCircuits D).size, _⟩ = .inf s
    rw [composeCircuit_gates_ge (singleAndCircuit m) D _
      ⟨0, by unfold singleAndCircuit; exact Nat.zero_lt_one⟩ (by simp)]
    simp only [singleAndCircuit, modPGateCastLE, modPGateCompose]
    exact ⟨_, rfl⟩

theorem bigOrCircuit_hasOrOutput {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    HasOrOutput (bigOrCircuit D) := by
  refine ⟨⟨(packCircuits D).size, by rw [bigOrCircuit_size, packCircuits_size]; omega⟩, ?_, ?_⟩
  · unfold bigOrCircuit composeCircuit singleOrCircuit; simp [wireCompose]
  · change ∃ s, (composeCircuit (singleOrCircuit m) D).gates ⟨(packCircuits D).size, _⟩ = .sup s
    rw [composeCircuit_gates_ge (singleOrCircuit m) D _
      ⟨0, by unfold singleOrCircuit; exact Nat.zero_lt_one⟩ (by simp)]
    simp only [singleOrCircuit, modPGateCastLE, modPGateCompose]
    exact ⟨_, rfl⟩

theorem bigXorCircuit_hasParityOutput {m n : ℕ} (D : Fin m → AC0ParityCircuit n) :
    HasParityOutput (bigXorCircuit D) := by
  refine ⟨⟨(packCircuits D).size, by rw [bigXorCircuit_size, packCircuits_size]; omega⟩, ?_, ?_⟩
  · unfold bigXorCircuit composeCircuit singleXorCircuit; simp [wireCompose]
  · change ∃ s, (composeCircuit (singleXorCircuit m) D).gates ⟨(packCircuits D).size, _⟩ = .modP s
    rw [composeCircuit_gates_ge (singleXorCircuit m) D _
      ⟨0, by unfold singleXorCircuit; exact Nat.zero_lt_one⟩ (by simp)]
    simp only [singleXorCircuit, modPGateCastLE, modPGateCompose]
    exact ⟨_, rfl⟩

/-! ### Layer-collapsing OR, AND, and Parity combinators -/

/-- Lift a wire from gate `k` of `D i` into `packCircuits D`. -/
private noncomputable def liftPackWire {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (i : Fin m)
    {k : ℕ} (hk : k ≤ (D i).size) (w : Wire (Fin n) k) :
    Wire (Fin n) (packCircuits D).size :=
  (w.shiftGates (packOffset D i.val)).castLE (by
    rw [packCircuits_size]
    have h1 := packOffset_succ D i
    have h2 := packOffset_mono D (show i.val + 1 ≤ m by omega)
    rw [packOffset_eq_sum] at h2; omega)

private lemma liftPackWire_evalVal {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (i : Fin m)
    {k : ℕ} (hk : k ≤ (D i).size) (w : Wire (Fin n) k) (x : BitString n) :
    (liftPackWire D i hk w).evalVal x (fun j ↦ (packCircuits D).gateVal x j) =
      w.evalVal x (fun j : Fin k ↦ (D i).gateVal x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  rw [liftPackWire, Wire.evalVal_castLE, Wire.evalVal_shiftGates]
  congr 1; funext j
  exact packCircuits_gateVal D x i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

private lemma liftPackWire_depthVal {m n : ℕ} (D : Fin m → AC0ParityCircuit n) (i : Fin m)
    {k : ℕ} (hk : k ≤ (D i).size) (w : Wire (Fin n) k) :
    (liftPackWire D i hk w).depthVal (fun j ↦ (packCircuits D).gateAltDepth j) =
      w.depthVal (fun j : Fin k ↦ (D i).gateAltDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  rw [liftPackWire, Wire.depthVal_castLE, Wire.depthVal_shiftGates]
  congr 1; funext j
  exact packCircuits_gateAltDepth D i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

/-- Append one final gate `g` to a circuit `P` as the new output gate. -/
def appendGate {n : ℕ} (P : AC0ParityCircuit n)
    (g : ModPGate 2 (Fin n) P.size) : AC0ParityCircuit n where
  size := P.size + 1
  gates k :=
    if hk : k.val < P.size then P.gates ⟨k.val, hk⟩
    else modPGateCastLE (by omega) g
  output := .gate ⟨P.size, Nat.lt_succ_self P.size⟩

@[simp] theorem appendGate_size {n : ℕ} (P : AC0ParityCircuit n)
    (g : ModPGate 2 (Fin n) P.size) : (appendGate P g).size = P.size + 1 := by
  unfold appendGate; rfl

private lemma appendGate_gateVal_lt {n : ℕ} (P : AC0ParityCircuit n)
    (g : ModPGate 2 (Fin n) P.size) (x : BitString n) (k : Fin P.size) :
    (appendGate P g).gateVal x ⟨k.val, by rw [appendGate_size]; exact Nat.lt_succ_of_lt k.isLt⟩ =
      P.gateVal x k := by
  refine fin_strong_rec
    (fun k ↦ (appendGate P g).gateVal x
      ⟨k.val, by rw [appendGate_size]; exact Nat.lt_succ_of_lt k.isLt⟩ = P.gateVal x k)
    (fun k ih ↦ ?_) k
  rw [ModPCircuit.gateVal_eq, ModPCircuit.gateVal_eq]
  simp only [appendGate, k.isLt, dite_true]
  congr 1; funext j; exact ih j

private lemma appendGate_gateAltDepth_lt {n : ℕ} (P : AC0ParityCircuit n)
    (g : ModPGate 2 (Fin n) P.size) (k : Fin P.size) :
    (appendGate P g).gateAltDepth
        ⟨k.val, by rw [appendGate_size]; exact Nat.lt_succ_of_lt k.isLt⟩ =
      P.gateAltDepth k := by
  refine fin_strong_rec
    (fun k ↦ (appendGate P g).gateAltDepth
      ⟨k.val, by rw [appendGate_size]; exact Nat.lt_succ_of_lt k.isLt⟩ = P.gateAltDepth k)
    (fun k ih ↦ ?_) k
  rw [ModPCircuit.gateAltDepth_eq, ModPCircuit.gateAltDepth_eq]
  simp only [appendGate, k.isLt, dite_true]
  congr 1; funext j; exact ih j

lemma appendGate_eval {n : ℕ} (P : AC0ParityCircuit n) (g : ModPGate 2 (Fin n) P.size)
    (x : BitString n) :
    (appendGate P g).eval x = g.evalBool x (fun j ↦ P.gateVal x j) := by
  rw [ModPCircuit.eval_def]
  simp only [appendGate, Wire.evalVal_gate]
  rw [ModPCircuit.gateVal_eq]
  simp only [lt_self_iff_false, dite_false]
  rw [modPGateCastLE_evalBool]
  congr 1; funext j; exact appendGate_gateVal_lt P g x j

lemma appendGate_altDepth {n : ℕ} (P : AC0ParityCircuit n) (g : ModPGate 2 (Fin n) P.size) :
    (appendGate P g).altDepth = g.altDepthVal (fun j ↦ P.gateAltDepth j) := by
  rw [ModPCircuit.altDepth_def]
  simp only [appendGate, Wire.depthVal_gate]
  rw [ModPCircuit.gateAltDepth_eq]
  simp only [lt_self_iff_false, dite_false]
  rw [modPGateCastLE_altDepthVal]
  congr 1; funext j; exact appendGate_gateAltDepth_lt P g j

/-- Layer-collapsing OR over `m` circuits whose outputs are OR gates: does not increase `altDepth`
(when `m ≥ 1`, and has `altDepth = 1` when `m = 0`), with `size = (∑ i, (D i).size) + 1`. -/
noncomputable def bigOrCollapse {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hOr : ∀ i, HasOrOutput (D i)) : AC0ParityCircuit n :=
  let ws : Finset (Wire (Fin n) (packCircuits D).size) :=
    univ.biUnion fun i : Fin m ↦
      let k := (hOr i).choose
      let s := (hOr i).choose_spec.2.choose
      s.image (liftPackWire D i (Nat.le_of_lt k.isLt))
  appendGate (packCircuits D) (.sup ws)

theorem bigOrCollapse_size {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hOr : ∀ i, HasOrOutput (D i)) :
    (bigOrCollapse D hOr).size = (∑ i : Fin m, (D i).size) + 1 := by
  unfold bigOrCollapse; rw [appendGate_size, packCircuits_size]

theorem bigOrCollapse_hasOrOutput {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hOr : ∀ i, HasOrOutput (D i)) :
    HasOrOutput (bigOrCollapse D hOr) := by
  refine ⟨⟨(packCircuits D).size, by rw [bigOrCollapse_size, packCircuits_size]; omega⟩, ?_, ?_⟩
  · unfold bigOrCollapse appendGate; rfl
  · unfold bigOrCollapse appendGate
    simp only [lt_self_iff_false, dite_false, modPGateCastLE]
    exact ⟨_, rfl⟩

theorem bigOrCollapse_eval {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hOr : ∀ i, HasOrOutput (D i)) (x : BitString n) :
    (bigOrCollapse D hOr).eval x = decide (∃ i : Fin m, (D i).eval x = true) := by
  rw [bigOrCollapse, appendGate_eval, ModPGate.evalBool_sup, Finset.sup_biUnion]
  dsimp only
  have hsub : ∀ i : Fin m,
      (((hOr i).choose_spec.2.choose).image
        (liftPackWire D i (Nat.le_of_lt (hOr i).choose.isLt))).sup
          (fun w ↦ w.evalVal x (fun j ↦ (packCircuits D).gateVal x j)) =
        (D i).eval x := by
    intro i
    have hkout := (hOr i).choose_spec.1
    have hkgate := (hOr i).choose_spec.2.choose_spec
    rw [Finset.sup_image]
    conv_rhs => rw [ModPCircuit.eval_def, hkout, Wire.evalVal_gate, ModPCircuit.gateVal_eq,
      hkgate, ModPGate.evalBool_sup]
    congr 1; funext w
    exact liftPackWire_evalVal D i (Nat.le_of_lt (hOr i).choose.isLt) w x
  have hsup : (univ.sup fun i : Fin m ↦
      (((hOr i).choose_spec.2.choose).image
        (liftPackWire D i (Nat.le_of_lt (hOr i).choose.isLt))).sup
          (fun w ↦ w.evalVal x (fun j ↦ (packCircuits D).gateVal x j))) =
      univ.sup (fun i : Fin m ↦ (D i).eval x) := Finset.sup_congr rfl (fun i _ ↦ hsub i)
  rw [hsup, Bool.eq_iff_iff, decide_eq_true_eq]
  exact finset_sup_bool_eq_true (fun i ↦ (D i).eval x)

theorem bigOrCollapse_altDepth_le {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hOr : ∀ i, HasOrOutput (D i)) :
    (bigOrCollapse D hOr).altDepth ≤ max 1 (univ.sup (fun i : Fin m ↦ (D i).altDepth)) := by
  rw [bigOrCollapse, appendGate_altDepth, ModPGate.altDepthVal_sup, Finset.sup_biUnion]
  dsimp only
  refine finset_sup_pred_add_one_le _ (fun i ↦ (D i).altDepth) fun i ↦ ?_
  have hkout := (hOr i).choose_spec.1
  have hkgate := (hOr i).choose_spec.2.choose_spec
  rw [Finset.sup_image]
  conv_rhs => rw [ModPCircuit.altDepth_def, hkout, Wire.depthVal_gate,
    ModPCircuit.gateAltDepth_eq, hkgate, ModPGate.altDepthVal_sup]
  congr 2; funext w
  exact liftPackWire_depthVal D i (Nat.le_of_lt (hOr i).choose.isLt) w

/-- Layer-collapsing AND over `m` circuits whose outputs are AND gates. -/
noncomputable def bigAndCollapse {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hAnd : ∀ i, HasAndOutput (D i)) : AC0ParityCircuit n :=
  let ws : Finset (Wire (Fin n) (packCircuits D).size) :=
    univ.biUnion fun i : Fin m ↦
      let k := (hAnd i).choose
      let s := (hAnd i).choose_spec.2.choose
      s.image (liftPackWire D i (Nat.le_of_lt k.isLt))
  appendGate (packCircuits D) (.inf ws)

theorem bigAndCollapse_size {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hAnd : ∀ i, HasAndOutput (D i)) :
    (bigAndCollapse D hAnd).size = (∑ i : Fin m, (D i).size) + 1 := by
  unfold bigAndCollapse; rw [appendGate_size, packCircuits_size]

theorem bigAndCollapse_hasAndOutput {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hAnd : ∀ i, HasAndOutput (D i)) :
    HasAndOutput (bigAndCollapse D hAnd) := by
  refine ⟨⟨(packCircuits D).size, by rw [bigAndCollapse_size, packCircuits_size]; omega⟩, ?_, ?_⟩
  · unfold bigAndCollapse appendGate; rfl
  · unfold bigAndCollapse appendGate
    simp only [lt_self_iff_false, dite_false, modPGateCastLE]
    exact ⟨_, rfl⟩

theorem bigAndCollapse_eval {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hAnd : ∀ i, HasAndOutput (D i)) (x : BitString n) :
    (bigAndCollapse D hAnd).eval x = decide (∀ i : Fin m, (D i).eval x = true) := by
  rw [bigAndCollapse, appendGate_eval, ModPGate.evalBool_inf, Finset.inf_biUnion]
  dsimp only
  have hsub : ∀ i : Fin m,
      (((hAnd i).choose_spec.2.choose).image
        (liftPackWire D i (Nat.le_of_lt (hAnd i).choose.isLt))).inf
          (fun w ↦ w.evalVal x (fun j ↦ (packCircuits D).gateVal x j)) =
        (D i).eval x := by
    intro i
    have hkout := (hAnd i).choose_spec.1
    have hkgate := (hAnd i).choose_spec.2.choose_spec
    rw [Finset.inf_image]
    conv_rhs => rw [ModPCircuit.eval_def, hkout, Wire.evalVal_gate, ModPCircuit.gateVal_eq,
      hkgate, ModPGate.evalBool_inf]
    congr 1; funext w
    exact liftPackWire_evalVal D i (Nat.le_of_lt (hAnd i).choose.isLt) w x
  have hinf : (univ.inf fun i : Fin m ↦
      (((hAnd i).choose_spec.2.choose).image
        (liftPackWire D i (Nat.le_of_lt (hAnd i).choose.isLt))).inf
          (fun w ↦ w.evalVal x (fun j ↦ (packCircuits D).gateVal x j))) =
      univ.inf (fun i : Fin m ↦ (D i).eval x) := Finset.inf_congr rfl (fun i _ ↦ hsub i)
  rw [hinf, Bool.eq_iff_iff, decide_eq_true_eq, ← top_eq_true, Finset.inf_eq_top_iff]
  simp [top_eq_true]

theorem bigAndCollapse_altDepth_le {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hAnd : ∀ i, HasAndOutput (D i)) :
    (bigAndCollapse D hAnd).altDepth ≤ max 1 (univ.sup (fun i : Fin m ↦ (D i).altDepth)) := by
  rw [bigAndCollapse, appendGate_altDepth, ModPGate.altDepthVal_inf, Finset.sup_biUnion]
  dsimp only
  refine finset_sup_pred_add_one_le _ (fun i ↦ (D i).altDepth) fun i ↦ ?_
  have hkout := (hAnd i).choose_spec.1
  have hkgate := (hAnd i).choose_spec.2.choose_spec
  rw [Finset.sup_image]
  conv_rhs => rw [ModPCircuit.altDepth_def, hkout, Wire.depthVal_gate,
    ModPCircuit.gateAltDepth_eq, hkgate, ModPGate.altDepthVal_inf]
  congr 2; funext w
  exact liftPackWire_depthVal D i (Nat.le_of_lt (hAnd i).choose.isLt) w

/-- Layer-collapsing Parity over `m` circuits whose outputs are Parity gates: keeps only wires
appearing in an odd number of subcircuit output fan-ins so shared input/constant wires cancel
properly modulo `2`, without increasing `altDepth`. -/
noncomputable def bigXorCollapse {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hXor : ∀ i, HasParityOutput (D i)) : AC0ParityCircuit n :=
  let sAt (i : Fin m) : Finset (Wire (Fin n) (packCircuits D).size) :=
    let k := (hXor i).choose
    let s := (hXor i).choose_spec.2.choose
    s.image (liftPackWire D i (Nat.le_of_lt k.isLt))
  let ws : Finset (Wire (Fin n) (packCircuits D).size) :=
    (univ.biUnion sAt).filter fun w ↦ (univ.filter fun i : Fin m ↦ w ∈ sAt i).card % 2 = 1
  appendGate (packCircuits D) (.modP ws)

theorem bigXorCollapse_size {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hXor : ∀ i, HasParityOutput (D i)) :
    (bigXorCollapse D hXor).size = (∑ i : Fin m, (D i).size) + 1 := by
  unfold bigXorCollapse; rw [appendGate_size, packCircuits_size]

theorem bigXorCollapse_hasParityOutput {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hXor : ∀ i, HasParityOutput (D i)) :
    HasParityOutput (bigXorCollapse D hXor) := by
  refine ⟨⟨(packCircuits D).size, by rw [bigXorCollapse_size, packCircuits_size]; omega⟩, ?_, ?_⟩
  · unfold bigXorCollapse appendGate; rfl
  · unfold bigXorCollapse appendGate
    simp only [lt_self_iff_false, dite_false, modPGateCastLE]
    exact ⟨_, rfl⟩

theorem bigXorCollapse_eval {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hXor : ∀ i, HasParityOutput (D i)) (x : BitString n) :
    (bigXorCollapse D hXor).eval x =
      decide ((univ.filter fun i : Fin m ↦ (D i).eval x = true).card % 2 ≠ 0) := by
  rw [bigXorCollapse, appendGate_eval, ModPGate.evalBool_modP]
  congr 1
  let sAt (i : Fin m) : Finset (Wire (Fin n) (packCircuits D).size) :=
    ((hXor i).choose_spec.2.choose).image
      (liftPackWire D i (Nat.le_of_lt (hXor i).choose.isLt))
  have hsub : ∀ i : Fin m,
      ((sAt i).filter fun w ↦ w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true).card % 2 =
        if (D i).eval x = true then 1 else 0 := by
    intro i
    have hkout := (hXor i).choose_spec.1
    have hkgate := (hXor i).choose_spec.2.choose_spec
    have hinj : Function.Injective (liftPackWire D i (Nat.le_of_lt (hXor i).choose.isLt)) :=
      (castLE_injective _).comp (shiftGates_injective _)
    have hcard : ((sAt i).filter fun w ↦
        w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true).card =
        (((hXor i).choose_spec.2.choose).filter fun w ↦ w.evalVal x (fun j ↦ (D i).gateVal x
          ⟨j.val, Nat.lt_trans j.isLt (hXor i).choose.isLt⟩) = true).card := by
      simp only [sAt]
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      congr 1; ext w
      simp [liftPackWire_evalVal]
    rw [hcard]
    conv_rhs => rw [ModPCircuit.eval_def, hkout, Wire.evalVal_gate, ModPCircuit.gateVal_eq,
      hkgate, ModPGate.evalBool_modP]
    set c := (((hXor i).choose_spec.2.choose).filter fun w ↦ w.evalVal x (fun j ↦ (D i).gateVal x
      ⟨j.val, Nat.lt_trans j.isLt (hXor i).choose.isLt⟩) = true).card
    have hlt := Nat.mod_lt c (by decide : 0 < 2)
    by_cases hc : c % 2 = 0 <;> simp [hc]
    omega
  have hL : ((univ.biUnion sAt |>.filter fun w ↦
        (univ.filter fun i : Fin m ↦ w ∈ sAt i).card % 2 = 1).filter
      fun w ↦ w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true).card % 2 =
      (∑ i : Fin m, ((sAt i).filter fun w ↦
        w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true).card) % 2 := by
    have hswap : (∑ i : Fin m, ((sAt i).filter fun w ↦
          w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true).card) =
        ∑ w ∈ (univ.biUnion sAt).filter (fun w ↦
          w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true),
          (univ.filter fun i : Fin m ↦ w ∈ sAt i).card := by
      symm
      trans (∑ w ∈ (univ.biUnion sAt).filter (fun w ↦
          w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true),
          ∑ i : Fin m, if w ∈ sAt i then 1 else 0)
      · apply Finset.sum_congr rfl
        intro w _
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        congr 1; ext w
        simp only [mem_filter, mem_biUnion, mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨⟨i, h.1⟩, h.2⟩, h.1⟩⟩
    rw [hswap, Finset.sum_nat_mod]
    have hfilt : (((univ.biUnion sAt).filter fun w ↦
          (univ.filter fun i : Fin m ↦ w ∈ sAt i).card % 2 = 1).filter
        fun w ↦ w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true).card =
        ∑ w ∈ (univ.biUnion sAt).filter (fun w ↦
          w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true),
          (univ.filter fun i : Fin m ↦ w ∈ sAt i).card % 2 := by
      rw [Finset.card_eq_sum_ones, Finset.filter_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      have hlt := Nat.mod_lt (univ.filter fun i : Fin m ↦ w ∈ sAt i).card (by decide : 0 < 2)
      split_ifs <;> omega
    rw [hfilt, Finset.sum_nat_mod]
  have hR : (∑ i : Fin m, ((sAt i).filter fun w ↦
      w.evalVal x (fun j ↦ (packCircuits D).gateVal x j) = true).card) % 2 =
      (univ.filter fun i : Fin m ↦ (D i).eval x = true).card % 2 := by
    rw [Finset.sum_nat_mod]
    simp_rw [hsub]
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hL, hR]

theorem bigXorCollapse_altDepth_le {m n : ℕ} (D : Fin m → AC0ParityCircuit n)
    (hXor : ∀ i, HasParityOutput (D i)) :
    (bigXorCollapse D hXor).altDepth ≤ max 1 (univ.sup (fun i : Fin m ↦ (D i).altDepth)) := by
  rw [bigXorCollapse, appendGate_altDepth, ModPGate.altDepthVal_modP]
  dsimp only
  let sAt (i : Fin m) : Finset (Wire (Fin n) (packCircuits D).size) :=
    ((hXor i).choose_spec.2.choose).image
      (liftPackWire D i (Nat.le_of_lt (hXor i).choose.isLt))
  refine (Nat.add_le_add_right
    ((Finset.sup_mono (Finset.filter_subset _ _)).trans_eq
      (Finset.sup_biUnion univ sAt)) 1).trans ?_
  refine finset_sup_pred_add_one_le _ (fun i ↦ (D i).altDepth) fun i ↦ ?_
  have hkout := (hXor i).choose_spec.1
  have hkgate := (hXor i).choose_spec.2.choose_spec
  simp only [sAt, Finset.sup_image]
  conv_rhs => rw [ModPCircuit.altDepth_def, hkout, Wire.depthVal_gate,
    ModPCircuit.gateAltDepth_eq, hkgate, ModPGate.altDepthVal_modP]
  congr 2; funext w
  exact liftPackWire_depthVal D i (Nat.le_of_lt (hXor i).choose.isLt) w

/-! ### Embedding `AC⁰` (`UnboundedCircuit`) into `AC⁰[⊕]` -/

/-- Embed an unbounded-fan-in `AC⁰` circuit into `AC⁰[⊕]` preserving size, evaluation, and
alternating depth. -/
def ofUnboundedCircuit {n : ℕ} (C : BooleanCircuit.UnboundedCircuit (Fin n)) :
    AC0ParityCircuit n :=
  Computability.RazborovYaoKleene.toModPCircuit 2 C

@[simp] theorem ofUnboundedCircuit_size {n : ℕ} (C : BooleanCircuit.UnboundedCircuit (Fin n)) :
    (ofUnboundedCircuit C).size = C.size := by
  unfold ofUnboundedCircuit
  exact Computability.RazborovYaoKleene.size_toModPCircuit 2 C

@[simp] theorem ofUnboundedCircuit_eval {n : ℕ} (C : BooleanCircuit.UnboundedCircuit (Fin n))
    (x : BitString n) :
    (ofUnboundedCircuit C).eval x = C.eval x := by
  unfold ofUnboundedCircuit
  exact Computability.RazborovYaoKleene.eval_toModPCircuit 2 C x

@[simp] theorem ofUnboundedCircuit_altDepth {n : ℕ} (C : BooleanCircuit.UnboundedCircuit (Fin n)) :
    (ofUnboundedCircuit C).altDepth = C.altDepth := by
  unfold ofUnboundedCircuit
  exact Computability.RazborovYaoKleene.altDepth_toModPCircuit 2 C

end Papers.lipics_ccc_2019_23
