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

public import Papers.lipics_ccc_2019_23.BalancedSwitching
public import Papers.lipics_ccc_2019_23.CircuitCombinators
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2019_23.OneSidedApprox

/-!
# Section 3.2 (Helpers): Circuit Restriction, DNF/Polynomial Conversion, and Two-Step Composition

Auxiliary circuit-restriction, complement-stripping, DNF/decision-tree conversion, polynomial
restriction, and two-step balanced random restriction composition lemmas supporting Lemma 24 and
Theorems 2 and 21 of Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms.

## Main definitions

* `gateSubCircuit`, `stripCompl`: sub-circuit extraction and complement-gate stripping.
* `freeEquivL`, `composeBalL`, `extendFreeL`, `restrictToFree`: balanced restriction composition
  and circuit restriction to free coordinates.
* `decisionTreeToDNF`, `restrictProbPoly`: decision-tree-to-DNF conversion and probabilistic
  polynomial restriction.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset MvPolynomial PaperLib.BooleanCube BooleanCircuit Computability.RazborovYaoKleene
open Cslib (BitString BooleanFunction DecisionTree)
open Cslib.BitString (PartialAssignment bitVal)
open Cslib.Logic.PL

private lemma fin_strong_rec {n : ℕ} (P : Fin n → Prop)
    (h : ∀ k : Fin n, (∀ j : Fin k.val, P ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) → P k) :
    ∀ k : Fin n, P k := fun k ↦
  (Nat.strongRecOn (motive := fun m ↦ ∀ hm : m < n, P ⟨m, hm⟩) k.val fun m ih hm ↦
    h ⟨m, hm⟩ fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hm)) k.isLt

/-! ### Circuit sub-circuits and complement-stripping -/

/-- Sub-circuit of `C` outputting the value of internal gate `k`. -/
@[expose] noncomputable def gateSubCircuit {n : ℕ} (C : AC0ParityCircuit n) (k : Fin C.size) :
    AC0ParityCircuit n := ⟨C.size, C.gates, .gate k⟩

lemma gateSubCircuit_eval {n : ℕ} (C : AC0ParityCircuit n) (k : Fin C.size)
    (x : BitString n) : (gateSubCircuit C k).eval x = C.gateVal x k := by
  have heq : ∀ j : Fin C.size, (gateSubCircuit C k).gateVal x j = C.gateVal x j :=
    fin_strong_rec _ fun j ih ↦ by
      rw [ModPCircuit.gateVal_eq (gateSubCircuit C k) x j, ModPCircuit.gateVal_eq C x j]
      dsimp only [gateSubCircuit]; congr 1; funext u; exact ih u
  rw [ModPCircuit.eval_def]
  change (Wire.gate k : Wire (Fin n) C.size).evalVal x
      (fun j : Fin C.size ↦ (gateSubCircuit C k).gateVal x j) = _
  simp only [Wire.evalVal_gate]; exact heq k

lemma gateSubCircuit_altDepth {n : ℕ} (C : AC0ParityCircuit n) (k : Fin C.size) :
    (gateSubCircuit C k).altDepth = C.gateAltDepth k := by
  have heq : ∀ j : Fin C.size, (gateSubCircuit C k).gateAltDepth j = C.gateAltDepth j :=
    fin_strong_rec _ fun j ih ↦ by
      rw [ModPCircuit.gateAltDepth_eq (gateSubCircuit C k) j, ModPCircuit.gateAltDepth_eq C j]
      dsimp only [gateSubCircuit]; congr 1; funext u; exact ih u
  rw [ModPCircuit.altDepth_def]
  change (Wire.gate k : Wire (Fin n) C.size).depthVal
      (fun j : Fin C.size ↦ (gateSubCircuit C k).gateAltDepth j) = _
  simp only [Wire.depthVal_gate]; exact heq k

/-- Strip nested complement gates starting at gate `k`, returning the underlying wire and parity
flip bit. -/
def stripComplGate {n : ℕ} (C : AC0ParityCircuit n) (k : Fin C.size) :
    Wire (Fin n) C.size × Bool :=
  match C.gates k with
  | .compl (.const b) => (.const b, true)
  | .compl (.input i) => (.input i, true)
  | .compl (.gate j) =>
    let res := stripComplGate C ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩; (res.1, !res.2)
  | _ => (.gate k, false)
termination_by k.val

/-- Strip leading complement gates from wire `w`, returning a non-complement wire and parity flip
bit. -/
def stripCompl {n : ℕ} (C : AC0ParityCircuit n) :
    Wire (Fin n) C.size → Wire (Fin n) C.size × Bool
  | .const b => (.const b, false) | .input i => (.input i, false) | .gate k => stripComplGate C k

private lemma stripComplGate_spec {n : ℕ} (C : AC0ParityCircuit n) (k : Fin C.size) :
    (∀ x, C.gateVal x k =
        xor ((stripComplGate C k).1.evalVal x (C.gateVal x)) (stripComplGate C k).2) ∧
      (stripComplGate C k).1.depthVal C.gateAltDepth = C.gateAltDepth k ∧
      (∀ k₀, (stripComplGate C k).1 = .gate k₀ → ∀ w', C.gates k₀ ≠ .compl w') := by
  refine fin_strong_rec (fun k ↦ (∀ x, C.gateVal x k =
      xor ((stripComplGate C k).1.evalVal x (C.gateVal x)) (stripComplGate C k).2) ∧
    (stripComplGate C k).1.depthVal C.gateAltDepth = C.gateAltDepth k ∧
    (∀ k₀, (stripComplGate C k).1 = .gate k₀ → ∀ w', C.gates k₀ ≠ .compl w')) (fun k ih ↦ ?_) k
  rw [stripComplGate]; cases hg : C.gates k with
  | compl w => cases w with
    | const b =>
      refine ⟨fun x ↦ ?_, ?_, fun _ hk ↦ by simp at hk⟩
      · rw [ModPCircuit.gateVal_eq, hg, ModPGate.evalBool_compl]; cases b <;> rfl
      · rw [ModPCircuit.gateAltDepth_eq, hg, ModPGate.altDepthVal_compl]; rfl
    | input i =>
      refine ⟨fun x ↦ ?_, ?_, fun _ hk ↦ by simp at hk⟩
      · rw [ModPCircuit.gateVal_eq, hg, ModPGate.evalBool_compl]
        simp only [Wire.evalVal_input]; cases x i <;> decide
      · rw [ModPCircuit.gateAltDepth_eq, hg, ModPGate.altDepthVal_compl]; rfl
    | gate j =>
      rcases ih j with ⟨ih_ev, ih_dp, ih_nc⟩
      refine ⟨fun x ↦ ?_, ?_, ih_nc⟩
      · rw [ModPCircuit.gateVal_eq, hg, ModPGate.evalBool_compl, Wire.evalVal_gate, ih_ev x]
        dsimp only []
        cases ((stripComplGate C ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).1.evalVal x (C.gateVal x)) <;>
          cases (stripComplGate C ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).2 <;> decide
      · rw [ModPCircuit.gateAltDepth_eq, hg, ModPGate.altDepthVal_compl, Wire.depthVal_gate]
        exact ih_dp
  | inf _ | sup _ | modP _ =>
    exact ⟨fun _ ↦ by simp, rfl, fun k₀ hk w' hcmp ↦ by
      simp only [Wire.gate.injEq] at hk; subst hk; rw [hg] at hcmp; cases hcmp⟩

lemma stripCompl_spec {n : ℕ} (C : AC0ParityCircuit n) (w : Wire (Fin n) C.size) :
    (∀ x, w.evalVal x (C.gateVal x) =
        xor ((stripCompl C w).1.evalVal x (C.gateVal x)) (stripCompl C w).2) ∧
      (stripCompl C w).1.depthVal C.gateAltDepth = w.depthVal C.gateAltDepth ∧
      (∀ k₀, (stripCompl C w).1 = .gate k₀ → ∀ w', C.gates k₀ ≠ .compl w') := by
  cases w with
  | const _ | input _ =>
    exact ⟨fun _ ↦ by simp [stripCompl], rfl, fun _ hk ↦ by simp [stripCompl] at hk⟩
  | gate k => simpa [stripCompl] using stripComplGate_spec C k

/-! ### Transparent two-step balanced restriction composition (upper bound) -/

/-- Order-preserving bijection between `Fin ℓ₁` and the free coordinates `ρ₁.free`. -/
@[expose] noncomputable def freeEquivL {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n))
    (hρ₁ : #ρ₁.free = ℓ₁) : Fin ℓ₁ ≃ ρ₁.free := (ρ₁.free.orderIsoOfFin hρ₁).toEquiv

/-- Compose a partial assignment `ρ₁` with a secondary assignment `ρ₂` on its free coordinates. -/
@[expose] noncomputable def composeBalL {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n))
    (hρ₁ : #ρ₁.free = ℓ₁) (ρ₂ : PartialAssignment (Fin ℓ₁)) : PartialAssignment (Fin n) :=
  fun i ↦ if hi : i ∈ ρ₁.free then ρ₂ ((freeEquivL ρ₁ hρ₁).symm ⟨i, hi⟩) else ρ₁ i

/-- Extend a bitstring `y` on `ℓ₁` free coordinates to `Fin n`, defaulting non-free coordinates to
`false`. -/
@[expose] noncomputable def extendFreeL {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n))
    (hρ₁ : #ρ₁.free = ℓ₁) (y : BitString ℓ₁) : BitString n :=
  fun i ↦ if hi : i ∈ ρ₁.free then y ((freeEquivL ρ₁ hρ₁).symm ⟨i, hi⟩) else false

/-- Evaluating `extendFreeL ρ₁ hρ₁ y` at a free coordinate `i ∈ ρ₁.free`. -/
lemma extendFreeL_of_mem {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁)
    (y : BitString ℓ₁) {i : Fin n} (hi : i ∈ ρ₁.free) :
    extendFreeL ρ₁ hρ₁ y i = y ((freeEquivL ρ₁ hρ₁).symm ⟨i, hi⟩) := by
  simp only [extendFreeL, hi, ↓reduceDIte]

lemma composeBalL_fill {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁)
    (ρ₂ : PartialAssignment (Fin ℓ₁)) (x : BitString n) :
    (composeBalL ρ₁ hρ₁ ρ₂).fill x =
      ρ₁.fill (extendFreeL ρ₁ hρ₁ (ρ₂.fill fun j ↦ x (freeEquivL ρ₁ hρ₁ j).1)) := by
  ext i; by_cases hi : i ∈ ρ₁.free
  · have hnone : ρ₁ i = none := PartialAssignment.mem_free.mp hi
    simp only [PartialAssignment.fill, composeBalL, hi, ↓reduceDIte, extendFreeL, hnone,
      Option.getD_none]
    cases ρ₂ ((freeEquivL ρ₁ hρ₁).symm ⟨i, hi⟩) <;> simp
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp fun h ↦ hi (PartialAssignment.mem_free.mpr h)
    simp [PartialAssignment.fill, composeBalL, hb]

private lemma card_true_false_of_isBalancedL {n ℓ h : ℕ} {ρ : PartialAssignment (Fin n)}
    (hfr : #ρ.free = ℓ) (hbal : IsBalanced ρ) (hh : 2 * h = n - ℓ) :
    #{i : Fin n | ρ i = some true} = h ∧ #{i : Fin n | ρ i = some false} = h := by
  have hd1 : Disjoint (univ.filter fun i : Fin n ↦ ρ i = some true)
      (univ.filter fun i : Fin n ↦ ρ i = some false) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
  have hd2 : Disjoint ((univ.filter fun i : Fin n ↦ ρ i = some true) ∪
      (univ.filter fun i : Fin n ↦ ρ i = some false)) ρ.free := by
    rw [Finset.disjoint_left]; intro i hi hfr'; rw [PartialAssignment.mem_free] at hfr'
    simp only [mem_union, mem_filter, mem_univ, true_and] at hi
    rcases hi with h1 | h1 <;> simp [hfr'] at h1
  have hu : ((univ.filter fun i : Fin n ↦ ρ i = some true) ∪
      (univ.filter fun i : Fin n ↦ ρ i = some false)) ∪ ρ.free = univ := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and, PartialAssignment.mem_free,
      iff_true]
    rcases ρ i with _ | (_ | _) <;> simp
  have htot : #{i : Fin n | ρ i = some true} + #{i : Fin n | ρ i = some false} + #ρ.free = n := by
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hu, card_univ, Fintype.card_fin]
  have hbal' : #{i : Fin n | ρ i = some true} = #{i : Fin n | ρ i = some false} := hbal
  omega

private def mkBalPartialL {n : ℕ} (q₁ q₂ : Finset (Fin n)) : PartialAssignment (Fin n) :=
  fun i ↦ if i ∈ q₁ then some true else if i ∈ q₂ then some false else none

private lemma mkBalPartialL_free {n : ℕ} (q₁ q₂ : Finset (Fin n)) :
    (mkBalPartialL q₁ q₂).free = (q₁ ∪ q₂)ᶜ := by
  ext i; simp only [mkBalPartialL, PartialAssignment.mem_free, mem_compl, mem_union]
  by_cases h1 : i ∈ q₁ <;> by_cases h2 : i ∈ q₂ <;> simp [h1, h2]

private lemma mkBalPartialL_true {n : ℕ} (q₁ q₂ : Finset (Fin n)) :
    univ.filter (fun i : Fin n ↦ mkBalPartialL q₁ q₂ i = some true) = q₁ := by
  ext i
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mkBalPartialL]
  by_cases h1 : i ∈ q₁
  · simp [h1]
  · by_cases h2 : i ∈ q₂ <;> simp [h1, h2]

private lemma mkBalPartialL_false {n : ℕ} (q₁ q₂ : Finset (Fin n)) (hd : Disjoint q₁ q₂) :
    univ.filter (fun i : Fin n ↦ mkBalPartialL q₁ q₂ i = some false) = q₂ := by
  ext i
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mkBalPartialL]
  by_cases h1 : i ∈ q₁
  · simp [h1, Finset.disjoint_left.mp hd h1]
  · by_cases h2 : i ∈ q₂ <;> simp [h1, h2]

private lemma choose_eq_div_real {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have h : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
    (n.factorial : ℝ) := by
    rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  exact eq_div_of_mul_eq (by positivity) h

private lemma balancedWithFree_card_mul {n ℓ₁ ℓ : ℕ} (hℓ : ℓ ≤ ℓ₁) (hℓ₁n : ℓ₁ ≤ n)
    (heven₁ : Even (n - ℓ₁)) (heven : Even (n - ℓ)) :
    (#(balancedWithFree n ℓ) : ℝ) * ((((n - ℓ) / 2).choose ((n - ℓ₁) / 2) : ℕ) : ℝ) ^ 2 =
      (#(balancedWithFree n ℓ₁) : ℝ) * (#(balancedWithFree ℓ₁ ℓ) : ℝ) := by
  set h₁ := (n - ℓ₁) / 2; set h := (n - ℓ) / 2
  have hh₁ : 2 * h₁ = n - ℓ₁ := by rcases heven₁ with ⟨k, hk⟩; omega
  have hh : 2 * h = n - ℓ := by rcases heven with ⟨k, hk⟩; omega
  have heven₂ : Even (ℓ₁ - ℓ) := by
    rcases heven with ⟨k, hk⟩; rcases heven₁ with ⟨k₁, hk₁⟩; exact ⟨k - k₁, by omega⟩
  rw [card_balancedWithFree (hℓ.trans hℓ₁n) heven, card_balancedWithFree hℓ₁n heven₁,
    card_balancedWithFree hℓ heven₂]; push_cast
  rw [show n - ℓ₁ = 2 * h₁ from hh₁.symm, show n - ℓ = 2 * h from hh.symm,
    show ℓ₁ - ℓ = 2 * (h - h₁) by omega, show 2 * h / 2 = h by omega,
    show 2 * h₁ / 2 = h₁ by omega, show 2 * (h - h₁) / 2 = h - h₁ by omega,
    choose_eq_div_real (hℓ.trans hℓ₁n), choose_eq_div_real (by omega : h ≤ 2 * h),
    choose_eq_div_real (by omega : h₁ ≤ h), choose_eq_div_real hℓ₁n,
    choose_eq_div_real (by omega : h₁ ≤ 2 * h₁), choose_eq_div_real hℓ,
    choose_eq_div_real (by omega : h - h₁ ≤ 2 * (h - h₁)),
    show 2 * h - h = h by omega, show 2 * h₁ - h₁ = h₁ by omega,
    show 2 * (h - h₁) - (h - h₁) = h - h₁ by omega, show n - ℓ = 2 * h by omega,
    show n - ℓ₁ = 2 * h₁ by omega, show ℓ₁ - ℓ = 2 * (h - h₁) by omega]
  have hf : ((n.factorial : ℝ) ≠ 0) ∧ ((ℓ.factorial : ℝ) ≠ 0) ∧ ((ℓ₁.factorial : ℝ) ≠ 0) ∧
      (((2 * h).factorial : ℝ) ≠ 0) ∧ (((2 * h₁).factorial : ℝ) ≠ 0) ∧
      (((2 * (h - h₁)).factorial : ℝ) ≠ 0) ∧ ((h.factorial : ℝ) ≠ 0) ∧
      ((h₁.factorial : ℝ) ≠ 0) ∧ (((h - h₁).factorial : ℝ) ≠ 0) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity, by positivity⟩
  field_simp [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2]

private lemma balancedWithFreeProb_composeL_le {n ℓ₁ ℓ : ℕ} (hℓ : ℓ ≤ ℓ₁) (hℓ₁n : ℓ₁ ≤ n)
    (heven₁ : Even (n - ℓ₁)) (heven : Even (n - ℓ)) (ev : PartialAssignment (Fin n) → Prop) :
    balancedWithFreeProb n ℓ ev ≤
      (∑ ρ₁ ∈ balancedWithFree n ℓ₁, if h : #ρ₁.free = ℓ₁ then
        balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBalL ρ₁ h ρ₂)) else 0) /
        (#(balancedWithFree n ℓ₁) : ℝ) := by
  classical
  set h₁ := (n - ℓ₁) / 2; set h := (n - ℓ) / 2
  have hh₁ : 2 * h₁ = n - ℓ₁ := by rcases heven₁ with ⟨k, hk⟩; omega
  have hh : 2 * h = n - ℓ := by rcases heven with ⟨k, hk⟩; omega
  let S := (balancedWithFree n ℓ₁).sigma fun ρ₁ ↦
    if hρ : #ρ₁.free = ℓ₁ then (balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBalL ρ₁ hρ ρ₂)
    else ∅
  let B := (balancedWithFree n ℓ).filter ev
  have hcard_le : #B * (h.choose h₁) ^ 2 ≤ #S := by
    let P := B.sigma fun ρ ↦
      (univ.filter fun i : Fin n ↦ ρ i = some true).powersetCard h₁ ×ˢ
        (univ.filter fun i : Fin n ↦ ρ i = some false).powersetCard h₁
    have hP_card : #P = #B * (h.choose h₁) ^ 2 := by
      rw [card_sigma, ← smul_eq_mul, ← sum_const]; refine sum_congr rfl fun ρ hρ ↦ ?_
      have hρb := (mem_filter.mp hρ).1
      obtain ⟨hc1, hc2⟩ := card_true_false_of_isBalancedL
        (PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρb).1)
        (mem_balancedWithFree.mp hρb).2 hh
      rw [card_product, card_powersetCard, card_powersetCard, hc1, hc2, sq]
    rw [← hP_card]
    let Φ : (Σ _ : PartialAssignment (Fin n), Finset (Fin n) × Finset (Fin n)) →
        (Σ _ : PartialAssignment (Fin n), PartialAssignment (Fin ℓ₁)) := fun x ↦
      let ρ₁ := mkBalPartialL x.2.1 x.2.2
      ⟨ρ₁, if hρ₁ : #ρ₁.free = ℓ₁ then fun j ↦ x.1 (freeEquivL ρ₁ hρ₁ j).1 else fun _ ↦ none⟩
    have hdisj_of : ∀ x ∈ P, Disjoint x.2.1 x.2.2 := fun x hx ↦ by
      rcases mem_sigma.mp hx with ⟨_, hq⟩; rcases mem_product.mp hq with ⟨hq₁, hq₂⟩
      refine Finset.disjoint_of_subset_left (mem_powersetCard.mp hq₁).1
        (Finset.disjoint_of_subset_right (mem_powersetCard.mp hq₂).1 ?_)
      rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
    have hinv_eq : ∀ x ∈ P, ∃ hfr : #(Φ x).1.free = ℓ₁, composeBalL (Φ x).1 hfr (Φ x).2 = x.1 := by
      intro x hx; rcases mem_sigma.mp hx with ⟨_, hq⟩; rcases mem_product.mp hq with ⟨hq₁, hq₂⟩
      rcases mem_powersetCard.mp hq₁ with ⟨hq₁_sub, hq₁_card⟩
      rcases mem_powersetCard.mp hq₂ with ⟨hq₂_sub, hq₂_card⟩
      have hdisj := hdisj_of x hx
      have hfr : #(mkBalPartialL x.2.1 x.2.2).free = ℓ₁ := by
        rw [mkBalPartialL_free, card_compl, Fintype.card_fin, card_union_of_disjoint hdisj,
          hq₁_card, hq₂_card]; omega
      refine ⟨hfr, funext fun i ↦ ?_⟩; by_cases hi : i ∈ (mkBalPartialL x.2.1 x.2.2).free
      · simp only [composeBalL, hi, ↓reduceDIte, Φ, hfr]
        exact congrArg x.1 (by simp)
      · simp only [composeBalL, hi, ↓reduceDIte, Φ]
        rw [mkBalPartialL_free, mem_compl, not_not, mem_union] at hi; rcases hi with h1 | h2
        · simp [mkBalPartialL, h1, (mem_filter.mp (hq₁_sub h1)).2]
        · simp [mkBalPartialL, Finset.disjoint_right.mp hdisj h2, h2,
            (mem_filter.mp (hq₂_sub h2)).2]
    refine Finset.card_le_card_of_injOn Φ (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    · rcases mem_sigma.mp hx with ⟨hρ, hq⟩; rcases mem_filter.mp hρ with ⟨hρ_bal, hev⟩
      have hρ_free := PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hρ_bal).1
      rcases mem_product.mp hq with ⟨hq₁, hq₂⟩
      rcases mem_powersetCard.mp hq₁ with ⟨hq₁_sub, hq₁_card⟩
      rcases mem_powersetCard.mp hq₂ with ⟨hq₂_sub, hq₂_card⟩
      have hdisj := hdisj_of x hx; let ρ₁ := mkBalPartialL x.2.1 x.2.2
      have hρ₁_free_eq : ρ₁.free = (x.2.1 ∪ x.2.2)ᶜ := mkBalPartialL_free x.2.1 x.2.2
      have hρ₁_free : #ρ₁.free = ℓ₁ := by
        rw [hρ₁_free_eq, card_compl, Fintype.card_fin, card_union_of_disjoint hdisj,
          hq₁_card, hq₂_card]; omega
      have hρ₁_true := mkBalPartialL_true x.2.1 x.2.2
      have hρ₁_false := mkBalPartialL_false x.2.1 x.2.2 hdisj
      have hρ₁_mem : ρ₁ ∈ balancedWithFree n ℓ₁ := by
        rw [mem_balancedWithFree, PartialAssignment.mem_withFree]
        refine ⟨hρ₁_free, ?_⟩; change #{i | ρ₁ i = some true} = #{i | ρ₁ i = some false}
        rw [hρ₁_true, hρ₁_false, hq₁_card, hq₂_card]
      let ρ₂ : PartialAssignment (Fin ℓ₁) := fun j ↦ x.1 (freeEquivL ρ₁ hρ₁_free j).1
      obtain ⟨hfr', hcomp_eq⟩ := hinv_eq x hx
      have hcomp_eq' : composeBalL ρ₁ hρ₁_free ρ₂ = x.1 := by
        dsimp only [Φ] at hcomp_eq
        simp only [show mkBalPartialL x.2.1 x.2.2 = ρ₁ from rfl, hρ₁_free, ↓reduceDIte] at hcomp_eq
        exact hcomp_eq
      have hρ₂_mem : ρ₂ ∈ balancedWithFree ℓ₁ ℓ := by
        set e := freeEquivL ρ₁ hρ₁_free
        have hsub_fr : x.1.free ⊆ ρ₁.free := fun i hi ↦ by
          rw [PartialAssignment.mem_free] at hi; rw [hρ₁_free_eq, mem_compl, mem_union]
          rintro (h1 | h2)
          · have := (mem_filter.mp (hq₁_sub h1)).2; rw [hi] at this; cases this
          · have := (mem_filter.mp (hq₂_sub h2)).2; rw [hi] at this; cases this
        have hfr2_card : #ρ₂.free = ℓ := by
          rw [← hρ_free]; refine Finset.card_bij (fun j _ ↦ (e j).1) (fun j hj ↦ ?_)
            (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun i hi ↦ ?_)
          · have hj' : ρ₂ j = none := PartialAssignment.mem_free.mp hj
            exact PartialAssignment.mem_free.mpr hj'
          · refine ⟨e.symm ⟨i, hsub_fr hi⟩, PartialAssignment.mem_free.mpr ?_, by simp⟩
            dsimp only [ρ₂]; rw [show (e (e.symm ⟨i, hsub_fr hi⟩)).1 = i by simp]
            exact PartialAssignment.mem_free.mp hi
        have hval2 : ∀ b : Bool, #(univ.filter fun j : Fin ℓ₁ ↦ ρ₂ j = some b) = h - h₁ := by
          intro b; obtain ⟨hcT, hcF⟩ := card_true_false_of_isBalancedL hρ_free
            (mem_balancedWithFree.mp hρ_bal).2 hh
          have hsub_b : (univ.filter fun i : Fin n ↦ ρ₁ i = some b) ⊆
              (univ.filter fun i : Fin n ↦ x.1 i = some b) := fun i hi ↦ by
            simp only [mem_filter, mem_univ, true_and] at hi ⊢; rw [← hcomp_eq', composeBalL]
            have hif : i ∉ ρ₁.free := fun hm ↦ by
              have := PartialAssignment.mem_free.mp hm; rw [this] at hi; cases hi
            simp only [hif, ↓reduceDIte]; exact hi
          have hcard_diff : #((univ.filter fun i : Fin n ↦ x.1 i = some b) \
              (univ.filter fun i : Fin n ↦ ρ₁ i = some b)) = h - h₁ := by
            rw [card_sdiff_of_subset hsub_b]; cases b
            · rw [hρ₁_false, hq₂_card, hcF]
            · rw [hρ₁_true, hq₁_card, hcT]
          rw [← hcard_diff]; refine Finset.card_bij (fun j _ ↦ (e j).1) (fun j hj ↦ ?_)
            (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun i hi ↦ ?_)
          · have hif := PartialAssignment.mem_free.mp (e j).2
            exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩,
              fun hc ↦ by rw [mem_filter] at hc; rw [hif] at hc; cases hc.2⟩
          · rcases mem_sdiff.mp hi with ⟨hxb, hρ₁ne⟩
            have hif : i ∈ ρ₁.free := by
              rw [PartialAssignment.mem_free]; by_contra hne
              obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
              have hxb' := (mem_filter.mp hxb).2; cases b <;> cases c
              · exact hρ₁ne (mem_filter.mpr ⟨mem_univ _, hc⟩)
              · have := (mem_filter.mp (hq₁_sub (by
                    rw [← hρ₁_true]; exact mem_filter.mpr ⟨mem_univ _, hc⟩))).2
                rw [this] at hxb'; cases hxb'
              · have := (mem_filter.mp (hq₂_sub (by
                    rw [← hρ₁_false]; exact mem_filter.mpr ⟨mem_univ _, hc⟩))).2
                rw [this] at hxb'; cases hxb'
              · exact hρ₁ne (mem_filter.mpr ⟨mem_univ _, hc⟩)
            refine ⟨e.symm ⟨i, hif⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
            dsimp only [ρ₂]; rw [show (e (e.symm ⟨i, hif⟩)).1 = i by simp]
            exact (mem_filter.mp hxb).2
        rw [mem_balancedWithFree, PartialAssignment.mem_withFree]
        exact ⟨hfr2_card, by
          change #{j | ρ₂ j = some true} = #{j | ρ₂ j = some false}; rw [hval2 true, hval2 false]⟩
      refine mem_sigma.mpr ⟨hρ₁_mem, ?_⟩
      change (if hρ₁' : #ρ₁.free = ℓ₁ then fun j ↦ x.1 (freeEquivL ρ₁ hρ₁' j).1 else fun _ ↦ none) ∈
        if hρ : #ρ₁.free = ℓ₁ then (balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBalL ρ₁ hρ ρ₂)
        else ∅
      simp only [hρ₁_free, ↓reduceDIte]; refine mem_filter.mpr ⟨hρ₂_mem, ?_⟩
      change ev (composeBalL ρ₁ hρ₁_free ρ₂); rw [hcomp_eq']; exact hev
    · have hfst : (Φ x₁).1 = (Φ x₂).1 := congrArg Sigma.fst heq
      have hq₁_eq : x₁.2.1 = x₂.2.1 := by
        rw [← mkBalPartialL_true x₁.2.1 x₁.2.2, ← mkBalPartialL_true x₂.2.1 x₂.2.2]
        congr 1; ext i; exact iff_of_eq (congrArg (fun ρ ↦ ρ i = some true) hfst)
      have hq₂_eq : x₁.2.2 = x₂.2.2 := by
        rw [← mkBalPartialL_false x₁.2.1 x₁.2.2 (hdisj_of x₁ hx₁),
          ← mkBalPartialL_false x₂.2.1 x₂.2.2 (hdisj_of x₂ hx₂)]
        congr 1; ext i; exact iff_of_eq (congrArg (fun ρ ↦ ρ i = some false) hfst)
      obtain ⟨hfr₁, hc₁⟩ := hinv_eq x₁ hx₁; obtain ⟨hfr₂, hc₂⟩ := hinv_eq x₂ hx₂
      have hx1_eq : x₁.1 = x₂.1 := by
        rw [← hc₁, ← hc₂]
        have hcomp_congr : ∀ (a b : Σ _ : PartialAssignment (Fin n), PartialAssignment (Fin ℓ₁))
            (ha : #a.1.free = ℓ₁) (hb : #b.1.free = ℓ₁),
            a = b → composeBalL a.1 ha a.2 = composeBalL b.1 hb b.2 := by
          rintro _ _ ha hb rfl; rfl
        exact hcomp_congr (Φ x₁) (Φ x₂) hfr₁ hfr₂ heq
      cases x₁; cases x₂; dsimp only at hx1_eq hq₁_eq hq₂_eq
      subst hx1_eq; congr 1; exact Prod.ext hq₁_eq hq₂_eq
  have hS_card : #S = ∑ ρ₁ ∈ balancedWithFree n ℓ₁,
      if hρ : #ρ₁.free = ℓ₁ then
        #((balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBalL ρ₁ hρ ρ₂)) else 0 := by
    rw [card_sigma]; refine sum_congr rfl fun ρ₁ _ ↦ ?_; split_ifs <;> simp
  have hS_r : (#B : ℝ) * ((h.choose h₁ : ℕ) : ℝ) ^ 2 ≤
      ∑ ρ₁ ∈ balancedWithFree n ℓ₁, if hρ : #ρ₁.free = ℓ₁ then
        (#((balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBalL ρ₁ hρ ρ₂)) : ℝ) else 0 := by
    have h1 : ((#B * h.choose h₁ ^ 2 : ℕ) : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr hcard_le
    rw [hS_card, Nat.cast_sum] at h1
    have h2 : (∑ x ∈ balancedWithFree n ℓ₁, ((if hρ : #x.free = ℓ₁ then
          #((balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBalL x hρ ρ₂)) else 0 : ℕ) : ℝ)) =
        ∑ ρ₁ ∈ balancedWithFree n ℓ₁, if hρ : #ρ₁.free = ℓ₁ then
          (#((balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBalL ρ₁ hρ ρ₂)) : ℝ) else 0 :=
      Finset.sum_congr rfl fun ρ₁ _ ↦ by split_ifs <;> simp
    push_cast at h1; linarith
  have hch_pos : (0 : ℝ) < ((h.choose h₁ : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast pow_pos (Nat.choose_pos (by omega)) 2
  rw [balancedWithFreeProb_eq_card_div]
  calc (#B : ℝ) / (#(balancedWithFree n ℓ) : ℝ)
      = ((#B : ℝ) * ((h.choose h₁ : ℕ) : ℝ) ^ 2) /
          ((#(balancedWithFree n ℓ) : ℝ) * ((h.choose h₁ : ℕ) : ℝ) ^ 2) :=
            (mul_div_mul_right _ _ hch_pos.ne').symm
    _ ≤ (∑ ρ₁ ∈ balancedWithFree n ℓ₁, if hρ : #ρ₁.free = ℓ₁ then
          (#((balancedWithFree ℓ₁ ℓ).filter fun ρ₂ ↦ ev (composeBalL ρ₁ hρ ρ₂)) : ℝ) else 0) /
          ((#(balancedWithFree n ℓ₁) : ℝ) * (#(balancedWithFree ℓ₁ ℓ) : ℝ)) := by
          rw [balancedWithFree_card_mul hℓ hℓ₁n heven₁ heven]
          exact div_le_div_of_nonneg_right hS_r (by positivity)
    _ = (∑ ρ₁ ∈ balancedWithFree n ℓ₁, if hρ : #ρ₁.free = ℓ₁ then
          balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBalL ρ₁ hρ ρ₂)) else 0) /
          (#(balancedWithFree n ℓ₁) : ℝ) := by
          rw [mul_comm (#(balancedWithFree n ℓ₁) : ℝ), ← div_div, Finset.sum_div]
          congr 2; ext ρ₁; split_ifs
          · exact (balancedWithFreeProb_eq_card_div _ _ _).symm
          · simp

/-! ### Restricting `AC⁰[⊕]` circuits to free coordinates -/

/-- Restrict a circuit wire in `Fin n` coordinates to the `m` free coordinates of `ρ`. -/
@[expose] noncomputable def wireRestrictToFree {n m : ℕ} (ρ : PartialAssignment (Fin n))
    (hρ : #ρ.free = m) {k : ℕ} : Wire (Fin n) k → Wire (Fin m) k
  | .const b => .const b
  | .input i => match ρ i with
    | some b => .const b
    | none => if hi : i ∈ ρ.free then .input ((freeEquivL ρ hρ).symm ⟨i, hi⟩) else .const false
  | .gate j => .gate j

private lemma wireRestrictToFree_eval {n m : ℕ} (ρ : PartialAssignment (Fin n)) (hρ : #ρ.free = m)
    {k : ℕ} (w : Wire (Fin n) k) (y : BitString m) (prev : Fin k → Bool) :
    (wireRestrictToFree ρ hρ w).evalVal y prev = w.evalVal (ρ.fill (extendFreeL ρ hρ y)) prev := by
  cases w with
  | const _ | gate _ => simp [wireRestrictToFree]
  | input i => dsimp only [wireRestrictToFree]; cases hri : ρ i with
    | some b => simp [PartialAssignment.fill, hri]
    | none => simp [PartialAssignment.mem_free.mpr hri, PartialAssignment.fill, hri, extendFreeL]

/-- Restrict an `AC⁰[⊕]` circuit on `n` inputs to the `m` free coordinates of `ρ`. -/
@[expose] noncomputable def restrictToFree {n m : ℕ} (ρ : PartialAssignment (Fin n))
    (hρ : #ρ.free = m) (C : AC0ParityCircuit n) : AC0ParityCircuit m where
  size := C.size
  gates k := match C.gates k with
    | .compl w => .compl (wireRestrictToFree ρ hρ w)
    | .inf s => .inf (s.image (wireRestrictToFree ρ hρ))
    | .sup s => .sup (s.image (wireRestrictToFree ρ hρ))
    | .modP s => .modP ((s.image (wireRestrictToFree ρ hρ)).filter fun u ↦
        (s.filter fun w ↦ wireRestrictToFree ρ hρ w = u).card % 2 = 1)
  output := wireRestrictToFree ρ hρ C.output

lemma restrictToFree_gateVal {n m : ℕ} (ρ : PartialAssignment (Fin n)) (hρ : #ρ.free = m)
    (C : AC0ParityCircuit n) (y : BitString m) (k : Fin C.size) :
    (restrictToFree ρ hρ C).gateVal y k = C.gateVal (ρ.fill (extendFreeL ρ hρ y)) k := by
  refine fin_strong_rec (fun k ↦ (restrictToFree ρ hρ C).gateVal y k =
      C.gateVal (ρ.fill (extendFreeL ρ hρ y)) k) (fun k ih ↦ ?_) k
  have hw : ∀ w : Wire (Fin n) k.val,
      (wireRestrictToFree ρ hρ w).evalVal y (fun j : Fin k.val ↦
          (restrictToFree ρ hρ C).gateVal y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
        w.evalVal (ρ.fill (extendFreeL ρ hρ y)) (fun j : Fin k.val ↦
          C.gateVal (ρ.fill (extendFreeL ρ hρ y)) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := fun w ↦ by
    rw [wireRestrictToFree_eval]; cases w with
    | const _ | input _ => simp
    | gate j => simp only [Wire.evalVal_gate]; exact ih j
  rw [ModPCircuit.gateVal_eq (restrictToFree ρ hρ C) y k, ModPCircuit.gateVal_eq C _ k]
  cases hg : C.gates k with
  | compl w =>
    rw [show (restrictToFree ρ hρ C).gates k = .compl (wireRestrictToFree ρ hρ w) by
      dsimp only [restrictToFree]; rw [hg], ModPGate.evalBool_compl, ModPGate.evalBool_compl, hw w]
  | inf s =>
    rw [show (restrictToFree ρ hρ C).gates k = .inf (s.image (wireRestrictToFree ρ hρ)) by
      dsimp only [restrictToFree]; rw [hg], ModPGate.evalBool_inf, ModPGate.evalBool_inf,
      Finset.inf_image]
    congr 1; funext w; exact hw w
  | sup s =>
    rw [show (restrictToFree ρ hρ C).gates k = .sup (s.image (wireRestrictToFree ρ hρ)) by
      dsimp only [restrictToFree]; rw [hg], ModPGate.evalBool_sup, ModPGate.evalBool_sup,
      Finset.sup_image]
    congr 1; funext w; exact hw w
  | modP s =>
    rw [show (restrictToFree ρ hρ C).gates k = .modP ((s.image (wireRestrictToFree ρ hρ)).filter
        fun u ↦ (s.filter fun w ↦ wireRestrictToFree ρ hρ w = u).card % 2 = 1) by
      dsimp only [restrictToFree]; rw [hg], ModPGate.evalBool_modP, ModPGate.evalBool_modP]
    congr 2; let f := wireRestrictToFree ρ hρ (k := k.val)
    let pL : Fin k.val → Bool := fun j ↦
      (restrictToFree ρ hρ C).gateVal y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    let pR : Fin k.val → Bool := fun j ↦
      C.gateVal (ρ.fill (extendFreeL ρ hρ y)) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    have hcard_lhs : (((s.image f).filter (fun u ↦ (s.filter fun w ↦ f w = u).card % 2 = 1)).filter
        (fun u ↦ u.evalVal y pL = true)).card % 2 =
        (∑ u ∈ (s.image f).filter (fun u ↦ u.evalVal y pL = true),
          (s.filter fun w ↦ f w = u).card) % 2 := by
      have hsub : ((s.image f).filter (fun u ↦ (s.filter fun w ↦ f w = u).card % 2 = 1)).filter
          (fun u ↦ u.evalVal y pL = true) = ((s.image f).filter (fun u ↦ u.evalVal y pL =
            true)).filter
            (fun u ↦ (s.filter fun w ↦ f w = u).card % 2 = 1) := by
        ext u; simp only [Finset.mem_filter]; tauto
      rw [hsub, Finset.sum_nat_mod]
      congr 1
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hlt := Nat.mod_lt (s.filter fun w ↦ f w = u).card (by norm_num : 0 < 2)
      split_ifs <;> omega
    have hcard_rhs : (s.filter (fun w ↦ w.evalVal (ρ.fill (extendFreeL ρ hρ y)) pR = true)).card =
        ∑ u ∈ (s.image f).filter (fun u ↦ u.evalVal y pL = true), (s.filter fun w ↦ f w =
          u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨f w, ⟨⟨w, h1, rfl⟩, by rwa [hw w]⟩, h1, rfl⟩,
          fun ⟨_, ⟨_, h2⟩, h1, h3⟩ ↦
            ⟨h1, by rw [← hw w]; change (f w).evalVal y pL = true; rwa [h3]⟩⟩
      · intro u₁ _ u₂ _ hne
        exact Finset.disjoint_left.mpr fun w hw1 hw2 ↦
          hne ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
    rw [hcard_lhs, hcard_rhs]

lemma restrictToFree_eval {n m : ℕ} (ρ : PartialAssignment (Fin n)) (hρ : #ρ.free = m)
    (C : AC0ParityCircuit n) (y : BitString m) :
    (restrictToFree ρ hρ C).eval y = C.eval (ρ.fill (extendFreeL ρ hρ y)) := by
  rw [ModPCircuit.eval_def (restrictToFree ρ hρ C), ModPCircuit.eval_def C]
  change (wireRestrictToFree ρ hρ C.output).evalVal y
      (fun j : Fin C.size ↦ (restrictToFree ρ hρ C).gateVal y j) =
    C.output.evalVal (ρ.fill (extendFreeL ρ hρ y)) (C.gateVal (ρ.fill (extendFreeL ρ hρ y)))
  rw [wireRestrictToFree_eval]; congr 1; funext j; exact restrictToFree_gateVal ρ hρ C y j

lemma restrictToFree_gateAltDepth {n m : ℕ} (ρ : PartialAssignment (Fin n))
    (hρ : #ρ.free = m) (C : AC0ParityCircuit n) (k : Fin C.size) :
    (restrictToFree ρ hρ C).gateAltDepth k = C.gateAltDepth k := by
  refine fin_strong_rec (fun k ↦ (restrictToFree ρ hρ C).gateAltDepth k = C.gateAltDepth k)
    (fun k ih ↦ ?_) k
  have hw : ∀ w : Wire (Fin n) k.val,
      (wireRestrictToFree ρ hρ w).depthVal (fun j : Fin k.val ↦
          (restrictToFree ρ hρ C).gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
        w.depthVal (fun j : Fin k.val ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
          fun w ↦ by
    cases w with
    | const _ => simp [wireRestrictToFree]
    | input i =>
      dsimp only [wireRestrictToFree]; cases ρ i with | some _ => simp | none => split_ifs <;> simp
    | gate j => simp only [wireRestrictToFree, Wire.depthVal_gate]; exact ih j
  rw [ModPCircuit.gateAltDepth_eq (restrictToFree ρ hρ C) k, ModPCircuit.gateAltDepth_eq C k]
  cases hg : C.gates k with
  | compl w =>
    rw [show (restrictToFree ρ hρ C).gates k = .compl (wireRestrictToFree ρ hρ w) by
      dsimp only [restrictToFree]; rw [hg], ModPGate.altDepthVal_compl, ModPGate.altDepthVal_compl]
    exact hw w
  | inf s =>
    rw [show (restrictToFree ρ hρ C).gates k = .inf (s.image (wireRestrictToFree ρ hρ)) by
      dsimp only [restrictToFree]; rw [hg], ModPGate.altDepthVal_inf, ModPGate.altDepthVal_inf,
      Finset.sup_image]
    congr 2; funext w; exact hw w
  | sup s =>
    rw [show (restrictToFree ρ hρ C).gates k = .sup (s.image (wireRestrictToFree ρ hρ)) by
      dsimp only [restrictToFree]; rw [hg], ModPGate.altDepthVal_sup, ModPGate.altDepthVal_sup,
      Finset.sup_image]
    congr 2; funext w; exact hw w
  | modP s =>
    rw [show (restrictToFree ρ hρ C).gates k = .modP ((s.image (wireRestrictToFree ρ hρ)).filter
        fun u ↦ (s.filter fun w ↦ wireRestrictToFree ρ hρ w = u).card % 2 = 1) by
      dsimp only [restrictToFree]; rw [hg], ModPGate.altDepthVal_modP, ModPGate.altDepthVal_modP]
    congr 1; refine le_antisymm (Finset.sup_le fun u hu ↦ ?_) (Finset.sup_le fun w hw_s ↦ ?_)
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨w, hw_s, rfl⟩
      rw [hw w]; exact Finset.le_sup hw_s
    · cases w with
      | const _ | input _ => simp
      | gate j =>
        let u : Wire (Fin m) k.val := .gate j
        have hu_mem : u ∈ (s.image (wireRestrictToFree ρ hρ)).filter fun u' ↦
            (s.filter fun w' ↦ wireRestrictToFree ρ hρ w' = u').card % 2 = 1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨.gate j, hw_s, rfl⟩, ?_⟩
          have hflt : s.filter (fun w' ↦ wireRestrictToFree ρ hρ w' = u) = {.gate j} := by
            ext w'; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
            · rintro ⟨_, hw'⟩; cases w' with
              | const _ => simp [wireRestrictToFree, u] at hw'
              | input i =>
                exfalso; dsimp only [wireRestrictToFree] at hw'; cases hri : ρ i with
                | some _ => rw [hri] at hw'; simp [u] at hw'
                | none => rw [hri] at hw'; by_cases hi : i ∈ ρ.free <;> simp [hi, u] at hw'
              | gate _ => simpa [wireRestrictToFree, u] using hw'
            · rintro rfl; exact ⟨hw_s, rfl⟩
          rw [hflt, Finset.card_singleton]
        calc (Wire.gate j : Wire (Fin n) k.val).depthVal _ = u.depthVal _ := (hw (.gate j)).symm
          _ ≤ _ := Finset.le_sup hu_mem

lemma restrictToFree_altDepth_le {n m : ℕ} (ρ : PartialAssignment (Fin n))
    (hρ : #ρ.free = m) (C : AC0ParityCircuit n) :
    (restrictToFree ρ hρ C).altDepth ≤ C.altDepth := by
  rw [ModPCircuit.altDepth_def (restrictToFree ρ hρ C), ModPCircuit.altDepth_def C]
  change (wireRestrictToFree ρ hρ C.output).depthVal
      (fun j : Fin C.size ↦ (restrictToFree ρ hρ C).gateAltDepth j) ≤ _
  cases C.output with
  | const _ => simp [wireRestrictToFree]
  | input i =>
    dsimp only [wireRestrictToFree]
    cases ρ i with
    | some _ => simp
    | none => split_ifs <;> simp
  | gate j =>
    simp only [wireRestrictToFree, Wire.depthVal_gate]
    exact (restrictToFree_gateAltDepth ρ hρ C j).le

lemma majority_extendFreeL_of_isBalanced {n m : ℕ} {ρ : PartialAssignment (Fin n)}
    (hbal : IsBalanced ρ) (hρ : #ρ.free = m) (y : BitString m) :
    Cslib.majority n (ρ.fill (extendFreeL ρ hρ y)) = Cslib.majority m y := by
  classical
  rw [majority_fill_of_isBalanced hbal, hρ, Cslib.majority, Cslib.threshold_apply]
  congr 2; rw [Cslib.BitString.weight]
  refine Finset.card_bij (fun i hi ↦ (freeEquivL ρ hρ).symm ⟨i, ?_⟩) ?_ ?_ ?_
  · exact (mem_filter.mp hi).1
  · intro i hi; have hif := (mem_filter.mp hi).1; have hy := (mem_filter.mp hi).2
    simp only [extendFreeL, hif, ↓reduceDIte] at hy; exact mem_filter.mpr ⟨mem_univ _, hy⟩
  · intro i₁ _ i₂ _ h; exact congrArg Subtype.val ((freeEquivL ρ hρ).symm.injective h)
  · intro j hj; refine ⟨(freeEquivL ρ hρ j).1, mem_filter.mpr ⟨(freeEquivL ρ hρ j).2, ?_⟩, by simp⟩
    simp only [extendFreeL, (freeEquivL ρ hρ j).2, ↓reduceDIte]
    have hsym : (freeEquivL ρ hρ).symm ⟨(freeEquivL ρ hρ j).1, (freeEquivL ρ hρ j).2⟩ = j := by simp
    rw [hsym]; exact (mem_filter.mp hj).2

/-! ### Polynomial restriction, OR-composition, and depth-0/1 representations -/

lemma totalDegree_bind₁_le {σ τ R : Type*} [CommRing R]
    (f : σ → MvPolynomial τ R) (Q : MvPolynomial σ R) (h1 : ∀ i, (f i).totalDegree ≤ 1) :
    (MvPolynomial.bind₁ f Q).totalDegree ≤ Q.totalDegree := by
  have heq : MvPolynomial.bind₁ f Q =
      ∑ s ∈ Q.support, MvPolynomial.C (Q.coeff s) * ∏ i ∈ s.support, f i ^ s i := by
    conv_lhs => rw [Q.as_sum, map_sum]
    exact sum_congr rfl fun s _ ↦ MvPolynomial.bind₁_monomial f s (Q.coeff s)
  rw [heq]; refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (f i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * (f i).totalDegree := sum_le_sum fun i _ ↦ totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * 1 := sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (h1 i)
    _ = ∑ i ∈ s.support, s i := by simp
    _ ≤ Q.totalDegree := Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ e ↦ e) hs

lemma evalBitString_bind₁_extendFreeL {n m : ℕ}
    (ρ : PartialAssignment (Fin n)) (hρ : #ρ.free = m)
    (Q : MvPolynomial (Fin n) (ZMod 2)) (y : BitString m) :
    evalBitString (MvPolynomial.bind₁ (fun i : Fin n ↦
        if hi : i ∈ ρ.free then MvPolynomial.X ((freeEquivL ρ hρ).symm ⟨i, hi⟩) else 0) Q) y =
      evalBitString Q (extendFreeL ρ hρ y) := by
  induction Q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp only [map_add, evalBitString_add, ihp, ihq]
  | mul_X _ i ih =>
    simp only [map_mul, MvPolynomial.bind₁_X_right, evalBitString_mul, ih]
    congr 1; by_cases hi : i ∈ ρ.free <;> simp [hi, extendFreeL, evalBitString_X, bitVal]

lemma twoSidedProbDegree_restrict_le {n m : ℕ} (ρ : PartialAssignment (Fin n))
    (hρ : #ρ.free = m) {ε₀ ε₁ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (g : BooleanFunction n) :
    twoSidedProbDegree ε₀ ε₁ (fun y ↦ g (extendFreeL ρ hρ y)) ≤ twoSidedProbDegree ε₀ ε₁ g := by
  obtain ⟨P, hdeg, hP⟩ := exists_probPoly_twoSidedProbDegree hε₀ hε₁ g
  let f : Fin n → MvPolynomial (Fin m) (ZMod 2) := fun i ↦
    if hi : i ∈ ρ.free then MvPolynomial.X ((freeEquivL ρ hρ).symm ⟨i, hi⟩) else 0
  let P' : ProbPoly (ZMod 2) m := multilinearizeProbPoly (P.mapPoly (MvPolynomial.bind₁ f))
  refine twoSidedProbDegree_le_of_approximates (P := P') ?_ ?_
  · refine (degree_multilinearizeProbPoly_le _).trans (ProbPoly.degree_mapPoly_le P _ fun Q hQ ↦ ?_)
    exact (totalDegree_bind₁_le f Q fun i ↦ by
      dsimp only [f]; split_ifs; exacts [MvPolynomial.totalDegree_X_le _, by simp]).trans
      ((P.totalDegree_le_degree hQ).trans hdeg)
  · have herr : ∀ y : BitString m,
        P'.errorProb (fun z ↦ g (extendFreeL ρ hρ z)) y = P.errorProb g (extendFreeL ρ hρ y) := by
      intro y; dsimp only [P']; rw [errorProb_multilinearizeProbPoly]
      change (P.mapPoly (MvPolynomial.bind₁ f)).prob _ = P.prob _
      rw [ProbPoly.prob_mapPoly]; congr 1; ext Q; rw [evalBitString_bind₁_extendFreeL]
    exact ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ,
      fun y hy ↦ by rw [herr y]; exact hP.2.1 _ hy, fun y hy ↦ by rw [herr y]; exact hP.2.2 _ hy⟩

lemma evalBitString_rename_local {n m : ℕ} (σ : Fin m → Fin n)
    (Q : MvPolynomial (Fin m) (ZMod 2)) (x : BitString n) :
    evalBitString (MvPolynomial.rename σ Q) x = evalBitString Q (fun j ↦ x (σ j)) := by
  induction Q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp only [map_add, evalBitString_add, ihp, ihq]
  | mul_X _ _ ih => simp only [map_mul, MvPolynomial.rename_X, evalBitString_mul, evalBitString_X,
    ih]

lemma probPoly_or_det {n : ℕ} {f₁ f₂ : BooleanFunction n}
    {P₁ : ProbPoly (ZMod 2) n} {ε : ℝ} (hε : 0 ≤ ε)
    (hP₁ : ApproximatesTwoSided P₁ 0 ε f₁) {R₂ : MvPolynomial (Fin n) (ZMod 2)}
    (hR₂ : ∀ x : BitString n, evalBitString R₂ x = bitVal (ZMod 2) (f₂ x)) :
    ∃ P : ProbPoly (ZMod 2) n, P.degree ≤ P₁.degree + R₂.totalDegree ∧
      ApproximatesTwoSided P 0 ε (fun x ↦ f₁ x || f₂ x) := by
  classical
  let comb : MvPolynomial (Fin n) (ZMod 2) → MvPolynomial (Fin n) (ZMod 2) :=
    fun Q ↦ Q + R₂ - Q * R₂
  let P : ProbPoly (ZMod 2) n := multilinearizeProbPoly (P₁.mapPoly comb)
  refine ⟨P, (degree_multilinearizeProbPoly_le _).trans
      (ProbPoly.degree_mapPoly_le P₁ comb fun Q hQ ↦ ?_),
    fun R hR ↦ mem_restrictDegree_multilinearizeProbPoly _ hR, ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le ((P₁.totalDegree_le_degree hQ).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)))
      ((MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add_right (P₁.totalDegree_le_degree hQ) _)))
  · intro x _
    have hf1 : f₁ x = false := by cases h1 : f₁ x <;> simp_all
    have hf2 : f₂ x = false := by cases h2 : f₂ x <;> simp_all
    have herr : P.errorProb (fun y ↦ f₁ y || f₂ y) x = P₁.errorProb f₁ x := by
      dsimp only [P]; rw [errorProb_multilinearizeProbPoly]; change (P₁.mapPoly comb).prob _ =
        P₁.prob _
      rw [ProbPoly.prob_mapPoly]; congr 1; ext Q
      simp only [comb, evalBitString_sub, evalBitString_add, evalBitString_mul, hR₂ x, hf1, hf2,
        Bool.or_self, bitVal, Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero, sub_zero]
    rw [herr]; exact hP₁.2.1 x hf1
  · intro x _; by_cases hf2 : f₂ x = true
    · have herr : P.errorProb (fun y ↦ f₁ y || f₂ y) x = 0 := by
        dsimp only [P]; rw [errorProb_multilinearizeProbPoly]; change (P₁.mapPoly comb).prob _ = 0
        rw [ProbPoly.prob_mapPoly, ProbPoly.prob_eq_expect]; refine Finset.sum_eq_zero fun Q _ ↦ ?_
        have hev : evalBitString (comb Q) x = bitVal (ZMod 2) (f₁ x || f₂ x) := by
          simp only [comb, evalBitString_sub, evalBitString_add, evalBitString_mul, hR₂ x, hf2,
            Bool.or_true, bitVal, ↓reduceIte, mul_one]; ring
        simp only [hev, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
      rw [herr]; exact hε
    · have hf2f : f₂ x = false := Bool.eq_false_of_not_eq_true hf2
      have hf1t : f₁ x = true := by cases h1 : f₁ x <;> simp_all
      have herr : P.errorProb (fun y ↦ f₁ y || f₂ y) x = P₁.errorProb f₁ x := by
        dsimp only [P]; rw [errorProb_multilinearizeProbPoly]; change (P₁.mapPoly comb).prob _ =
          P₁.prob _
        rw [ProbPoly.prob_mapPoly]; congr 1; ext Q
        simp only [comb, evalBitString_sub, evalBitString_add, evalBitString_mul, hR₂ x, hf1t,
          hf2f, Bool.or_false, bitVal, Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero, sub_zero]
      rw [herr]; exact hP₁.2.2 x hf1t

private inductive LitConst (n : ℕ) where | const (b : Bool) | lit (l : Literal (Fin n))
  deriving DecidableEq

private def LitConst.eval {n : ℕ} : LitConst n → BitString n → Bool
  | .const b, _ => b | .lit l, x => Literal.eval x l

private def LitConst.neg {n : ℕ} : LitConst n → LitConst n
  | .const b => .const (!b) | .lit (i, b) => .lit (i, !b)

private lemma LitConst.eval_neg {n : ℕ} (lc : LitConst n) (x : BitString n) :
    lc.neg.eval x = !(lc.eval x) := by
  cases lc with
  | const _ => rfl
  | lit l =>
    rcases l with ⟨i, b⟩
    cases hxi : x i <;> cases b <;> simp [LitConst.neg, LitConst.eval, Literal.eval, hxi]

private noncomputable def LitConst.toPoly {n : ℕ} : LitConst n → MvPolynomial (Fin n) (ZMod 2)
  | .const b => MvPolynomial.C (bitVal (ZMod 2) b)
  | .lit (i, true) => MvPolynomial.X i | .lit (i, false) => 1 - MvPolynomial.X i

private lemma LitConst.totalDegree_toPoly_le {n : ℕ} (lc : LitConst n) : lc.toPoly.totalDegree ≤
    1 := by
  cases lc with
  | const _ => simp [LitConst.toPoly]
  | lit l =>
    rcases l with ⟨i, b⟩
    cases b with
    | false =>
      dsimp only [LitConst.toPoly]
      exact (totalDegree_one_sub_le _).trans (totalDegree_X_le i)
    | true =>
      dsimp only [LitConst.toPoly]
      exact totalDegree_X_le i

private lemma LitConst.evalBitString_toPoly {n : ℕ} (lc : LitConst n) (x : BitString n) :
    evalBitString lc.toPoly x = bitVal (ZMod 2) (lc.eval x) := by
  cases lc with
  | const b => simp [LitConst.toPoly, LitConst.eval]
  | lit l => rcases l with ⟨i, b⟩; cases hxi : x i <;> cases b <;>
      simp [LitConst.toPoly, LitConst.eval, Literal.eval, hxi, bitVal]

private def wireToLitConst {n : ℕ} (C : AC0ParityCircuit n) : Wire (Fin n) C.size → LitConst n
  | .const b => .const b | .input i => .lit (i, true)
  | .gate j => let res := stripComplGate C j; match res.1 with
    | .const b => .const (xor b res.2) | .input i => .lit (i, !res.2) | .gate _ => .const false

private lemma evalVal_eq_wireToLitConst {n : ℕ} (C : AC0ParityCircuit n)
    (w : Wire (Fin n) C.size) (hw : w.depthVal C.gateAltDepth = 0) (x : BitString n) :
    w.evalVal x (C.gateVal x) = (wireToLitConst C w).eval x := by
  cases w with
  | const _ => simp [wireToLitConst, LitConst.eval]
  | input _ => simp [wireToLitConst, LitConst.eval, Literal.eval]
  | gate j =>
    have hsp := stripComplGate_spec C j
    have hdp : (stripComplGate C j).1.depthVal C.gateAltDepth = 0 := hsp.2.1.trans hw
    rw [Wire.evalVal_gate, hsp.1 x]; dsimp only [wireToLitConst]
    cases hsc : (stripComplGate C j).1 with
    | const _ => simp [LitConst.eval]
    | input i =>
      simp only [Wire.evalVal_input, LitConst.eval, Literal.eval]
      cases x i <;> cases (stripComplGate C j).2 <;> decide
    | gate g =>
      rw [hsc, Wire.depthVal_gate, ModPCircuit.gateAltDepth_eq] at hdp
      have hnc := hsp.2.2 g hsc
      cases hg : C.gates g with
      | compl w' => exact absurd hg (hnc w')
      | inf _ | sup _ | modP _ => simp [hg] at hdp

lemma dnf_eval_eq_true_iff {V : Type*} (σ : V → Bool) (φ : DNF V) :
    DNF.eval σ φ = true ↔ ∃ t ∈ φ, Term.eval σ t = true := by
  induction φ with
  | nil => simp [DNF.eval_nil]
  | cons _ _ ih => rw [DNF.eval_cons, Bool.or_eq_true, ih]; simp

private def litConstToDNF {n : ℕ} : LitConst n → DNF (Fin n)
  | .const false => [] | .const true => [[]] | .lit l => [[l]]

private lemma litConstToDNF_eval {n : ℕ} (lc : LitConst n) (x : BitString n) :
    DNF.eval x (litConstToDNF lc) = lc.eval x := by
  cases lc with
  | const b => cases b <;> simp [litConstToDNF, LitConst.eval, DNF.eval_cons, DNF.eval_nil]
  | lit l => rcases l with ⟨i, b⟩; cases hxi : x i <;> cases b <;>
      simp [litConstToDNF, LitConst.eval, DNF.eval_cons, DNF.eval_nil, Term.eval_cons,
        Term.eval_nil,
        Literal.eval, hxi]

private lemma litConstToDNF_mem {n : ℕ} (lc : LitConst n) {t : Term (Fin n)}
    (ht : t ∈ litConstToDNF lc) : t.length ≤ 1 ∧ (t.map Prod.fst).Nodup := by
  cases lc with
  | const b => cases b with
    | false => simp [litConstToDNF] at ht
    | true => simp only [litConstToDNF, List.mem_singleton] at ht; subst ht; simp
  | lit _ => simp only [litConstToDNF, List.mem_singleton] at ht; subst ht; simp

private lemma litConstGateDNF_spec {n : ℕ} (C : AC0ParityCircuit n)
    (ws : Finset (Wire (Fin n) C.size)) (g : LitConst n → LitConst n) :
    (∀ t ∈ (ws.toList.map fun w ↦ litConstToDNF (g (wireToLitConst C w))).flatten,
      t.length ≤ 1 ∧ (t.map Prod.fst).Nodup) ∧
    (∀ x, (DNF.eval x (ws.toList.map fun w ↦ litConstToDNF (g (wireToLitConst C w))).flatten =
      true) ↔ (∃ w ∈ ws, (g (wireToLitConst C w)).eval x = true)) := by
  refine ⟨fun t ht ↦ ?_, fun x ↦ ?_⟩
  · simp only [List.mem_flatten, List.mem_map, Finset.mem_toList] at ht
    rcases ht with ⟨_, ⟨w, _, rfl⟩, htφ⟩; exact litConstToDNF_mem _ htφ
  · rw [dnf_eval_eq_true_iff]; simp only [List.mem_flatten, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨t, ⟨_, ⟨w, hw, rfl⟩, htφ⟩, hteval⟩
      exact ⟨w, hw, by rw [← litConstToDNF_eval]; exact (dnf_eval_eq_true_iff _ _).mpr ⟨t, htφ,
        hteval⟩⟩
    · rintro ⟨w, hw, hwev⟩; rw [← litConstToDNF_eval, dnf_eval_eq_true_iff] at hwev
      rcases hwev with ⟨t, htφ, hteval⟩
      exact ⟨t, ⟨litConstToDNF (g (wireToLitConst C w)), ⟨w, hw, rfl⟩, htφ⟩, hteval⟩

lemma orGateDNF_spec {n : ℕ} (C : AC0ParityCircuit n)
    (ws : Finset (Wire (Fin n) C.size)) (hws : ∀ w ∈ ws, w.depthVal C.gateAltDepth = 0) :
    ∃ F : DNF (Fin n), (∀ t ∈ F, t.length ≤ 1 ∧ (t.map Prod.fst).Nodup) ∧
      ∀ x, DNF.eval x F = ws.sup (fun w ↦ w.evalVal x (C.gateVal x)) := by
  have h := litConstGateDNF_spec C ws id; refine ⟨_, h.1, fun x ↦ ?_⟩
  have hx := h.2 x
  rw [Bool.eq_iff_iff, hx, finset_sup_bool_eq_true]
  exact exists_congr fun w ↦ and_congr_right fun hw ↦ by
    simp only [id_eq]; rw [evalVal_eq_wireToLitConst C w (hws w hw) x]

lemma andGateDNF_spec {n : ℕ} (C : AC0ParityCircuit n)
    (ws : Finset (Wire (Fin n) C.size)) (hws : ∀ w ∈ ws, w.depthVal C.gateAltDepth = 0) :
    ∃ F : DNF (Fin n), (∀ t ∈ F, t.length ≤ 1 ∧ (t.map Prod.fst).Nodup) ∧
      ∀ x, (!(DNF.eval x F)) = ws.inf (fun w ↦ w.evalVal x (C.gateVal x)) := by
  have h := litConstGateDNF_spec C ws LitConst.neg; refine ⟨_, h.1, fun x ↦ ?_⟩
  let F := (ws.toList.map fun w ↦ litConstToDNF (wireToLitConst C w).neg).flatten
  rw [Bool.eq_iff_iff]
  have hneg : (!(DNF.eval x F)) = true ↔ (DNF.eval x F = false) := by cases DNF.eval x F <;> simp
  change (!(DNF.eval x F)) = true ↔ _
  rw [hneg, Bool.eq_false_iff, ne_eq, h.2 x, finset_inf_bool_eq_true]
  simp only [LitConst.eval_neg, not_exists, not_and]
  exact forall₂_congr fun w hw ↦ by
    rw [evalVal_eq_wireToLitConst C w (hws w hw) x]; cases (wireToLitConst C w).eval x <;> simp

lemma parityGateToPoly_lt {n : ℕ} (C : AC0ParityCircuit n) (j : Fin C.size)
    (ws : Finset (Wire (Fin n) j.val))
    (hws : ∀ w ∈ ws, w.depthVal (fun i ↦ C.gateAltDepth ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) = 0) :
    ∃ Q : MvPolynomial (Fin n) (ZMod 2), Q.totalDegree ≤ 1 ∧
      ∀ x, evalBitString Q x = bitVal (ZMod 2)
        (decide ((ws.filter fun w ↦ w.evalVal x (fun i ↦ C.gateVal x
          ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) = true).card % 2 ≠ 0)) := by
  have hinj : Function.Injective (Wire.castLE j.isLt.le : Wire (Fin n) j.val →
    Wire (Fin n) C.size) :=
    fun a b hab ↦ by
      cases a <;> cases b <;>
        simp_all [Wire.castLE_const, Wire.castLE_input, Wire.castLE_gate]
  let ws' := ws.image (Wire.castLE j.isLt.le)
  have hws' : ∀ u ∈ ws', u.depthVal C.gateAltDepth = 0 := fun u hu ↦ by
    rcases mem_image.mp hu with ⟨w, hw, rfl⟩; rw [Wire.depthVal_castLE]; exact hws w hw
  refine ⟨∑ u ∈ ws', (wireToLitConst C u).toPoly,
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun u _ ↦
      (wireToLitConst C u).totalDegree_toPoly_le), fun x ↦ ?_⟩
  rw [evalBitString_sum]
  have hsum : ∑ u ∈ ws', evalBitString (wireToLitConst C u).toPoly x =
      ((ws'.filter fun u ↦ u.evalVal x (C.gateVal x) = true).card : ZMod 2) := by
    rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [LitConst.evalBitString_toPoly, ← evalVal_eq_wireToLitConst C u (hws' u hu) x]
    cases u.evalVal x (C.gateVal x) <;> simp [bitVal]
  have hcard : (ws'.filter fun u ↦ u.evalVal x (C.gateVal x) = true).card =
      (ws.filter fun w ↦ w.evalVal x (fun i ↦ C.gateVal x ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) =
        true).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    congr 2; ext w; simp only [Wire.evalVal_castLE]; rfl
  rw [hsum, hcard]
  set cnt := (ws.filter fun w ↦ w.evalVal x (fun i ↦ C.gateVal x
      ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) = true).card
  by_cases hmod : cnt % 2 = 0
  · simp [hmod, (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hmod), bitVal]
  · have hmod1 : cnt % 2 = 1 := by omega
    have hcast : (cnt : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hmod1]; rfl
    simp [hmod, hcast, bitVal]

/-! ### Decision tree to DNF and restriction helpers -/

private lemma term_eval_eq_true_iff {V : Type*} (σ : V → Bool) (t : Term V) :
    Term.eval σ t = true ↔ ∀ l ∈ t, Literal.eval σ l = true := by
  induction t with
  | nil => simp [Term.eval_nil]
  | cons _ _ ih => rw [Term.eval_cons, Bool.and_eq_true, ih]; simp

private def addLitToTerm {m : ℕ} (l : Literal (Fin m)) (t : Term (Fin m)) : DNF (Fin m) :=
  if l ∈ t then [t] else if (l.1, !l.2) ∈ t then [] else [l :: t]

private lemma addLitToTerm_mem {m : ℕ} (l : Literal (Fin m)) (t : Term (Fin m))
    {t' : Term (Fin m)} (ht' : t' ∈ addLitToTerm l t) (hnd : (t.map Prod.fst).Nodup) :
    t'.length ≤ t.length + 1 ∧ (t'.map Prod.fst).Nodup := by
  dsimp only [addLitToTerm] at ht'; split_ifs at ht' with h1 h2
  · simp only [List.mem_singleton] at ht'; subst ht'; exact ⟨Nat.le_succ _, hnd⟩
  · simp at ht'
  · simp only [List.mem_singleton] at ht'; subst ht'
    refine ⟨le_rfl, List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hnd⟩⟩
    rcases List.mem_map.mp hmem with ⟨⟨i, b⟩, hib, rfl⟩
    rcases l with ⟨li, lb⟩; dsimp only at hib h1 h2; cases b <;> cases lb <;> simp_all

private lemma addLitToTerm_eval {m : ℕ} (l : Literal (Fin m)) (t : Term (Fin m))
    (x : BitString m) : DNF.eval x (addLitToTerm l t) = (Literal.eval x l && Term.eval x t) := by
  dsimp only [addLitToTerm]; split_ifs with h1 h2
  · simp only [DNF.eval_cons, DNF.eval_nil, Bool.or_false]
    cases ht : Term.eval x t with
    | false => simp
    | true => simp [(term_eval_eq_true_iff x t).mp ht l h1]
  · simp only [DNF.eval_nil]
    cases ht : Term.eval x t with
    | false => simp
    | true =>
      have hl := (term_eval_eq_true_iff x t).mp ht _ h2
      rcases l with ⟨i, b⟩; cases hxi : x i <;> cases b <;> simp [Literal.eval, hxi] at hl ⊢
  · simp [DNF.eval_cons, DNF.eval_nil, Term.eval_cons]

private def prependLitDNF {m : ℕ} (l : Literal (Fin m)) (F : DNF (Fin m)) : DNF (Fin m) :=
  (F.map (addLitToTerm l)).flatten

private lemma prependLitDNF_mem {m : ℕ} (l : Literal (Fin m)) (F : DNF (Fin m)) {k : ℕ}
    (hF : ∀ t ∈ F, t.length ≤ k ∧ (t.map Prod.fst).Nodup) :
    ∀ t ∈ prependLitDNF l F, t.length ≤ k + 1 ∧ (t.map Prod.fst).Nodup := by
  intro t ht; simp only [prependLitDNF, List.mem_flatten, List.mem_map] at ht
  rcases ht with ⟨_, ⟨t₀, ht₀, rfl⟩, htφ⟩; obtain ⟨hlen, hnd⟩ := hF t₀ ht₀
  exact ⟨(addLitToTerm_mem l t₀ htφ hnd).1.trans (Nat.add_le_add_right hlen 1),
    (addLitToTerm_mem l t₀ htφ hnd).2⟩

private lemma prependLitDNF_eval {m : ℕ} (l : Literal (Fin m)) (F : DNF (Fin m))
    (x : BitString m) : DNF.eval x (prependLitDNF l F) = (Literal.eval x l && DNF.eval x F) := by
  induction F with
  | nil => simp [prependLitDNF, DNF.eval_nil]
  | cons _ _ ih =>
    simp only [prependLitDNF, List.map_cons, List.flatten_cons] at ih ⊢
    rw [DNF.eval_append, DNF.eval_cons, addLitToTerm_eval, ih, Bool.and_or_distrib_left]

/-- Convert a Boolean decision tree into an equivalent DNF formula of width at most its depth. -/
def decisionTreeToDNF {m : ℕ} : DecisionTree (Fin m) Bool → DNF (Fin m)
  | .leaf true => [[]] | .leaf false => []
  | .node i t₀ t₁ => prependLitDNF (i, false) (decisionTreeToDNF t₀) ++
      prependLitDNF (i, true) (decisionTreeToDNF t₁)

lemma decisionTreeToDNF_spec {m : ℕ} (tr : DecisionTree (Fin m) Bool) :
    (∀ t ∈ decisionTreeToDNF tr, t.length ≤ tr.depth ∧ (t.map Prod.fst).Nodup) ∧
    (∀ x, DNF.eval x (decisionTreeToDNF tr) = tr.eval x) := by
  induction tr with
  | leaf b =>
    cases b with
    | false => exact ⟨fun _ ht ↦ by simp [decisionTreeToDNF] at ht, fun _ ↦ rfl⟩
    | true =>
      exact ⟨fun _ ht ↦ by simp only [decisionTreeToDNF, List.mem_singleton] at ht; subst ht; simp,
        fun _ ↦ by simp [decisionTreeToDNF, DNF.eval_cons, DNF.eval_nil, Term.eval_nil]⟩
  | node i _ _ ih₀ ih₁ =>
    refine ⟨fun t ht ↦ ?_, fun x ↦ ?_⟩
    · simp only [decisionTreeToDNF, List.mem_append] at ht; rcases ht with h0 | h1
      · have h := prependLitDNF_mem (i, false) _ ih₀.1 t h0
        exact ⟨h.1.trans (by simp [DecisionTree.depth_node]), h.2⟩
      · have h := prependLitDNF_mem (i, true) _ ih₁.1 t h1
        exact ⟨h.1.trans (by simp [DecisionTree.depth_node]), h.2⟩
    · simp only [decisionTreeToDNF, DNF.eval_append, prependLitDNF_eval, ih₀.2, ih₁.2,
        DecisionTree.eval_node]; cases hxi : x i <;> simp [Literal.eval, hxi]

private noncomputable def restrictTreeToFree {n m : ℕ} (ρ : PartialAssignment (Fin n))
    (hρ : #ρ.free = m) : DecisionTree (Fin n) Bool → DecisionTree (Fin m) Bool
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    if hi : i ∈ ρ.free then
      .node ((freeEquivL ρ hρ).symm ⟨i,
        hi⟩) (restrictTreeToFree ρ hρ t₀) (restrictTreeToFree ρ hρ t₁)
    else match ρ i with | some true => restrictTreeToFree ρ hρ t₁ | _ => restrictTreeToFree ρ hρ t₀

private lemma restrictTreeToFree_depth_le {n m : ℕ} (ρ : PartialAssignment (Fin n))
    (hρ : #ρ.free = m) (tr : DecisionTree (Fin n) Bool) :
    (restrictTreeToFree ρ hρ tr).depth ≤ tr.depth := by
  induction tr with
  | leaf _ => simp [restrictTreeToFree]
  | node _ _ _ ih₀ ih₁ =>
    dsimp only [restrictTreeToFree]; split_ifs
    · simp only [DecisionTree.depth_node]; omega
    · cases ρ _ with
      | none => simp only [DecisionTree.depth_node]; omega
      | some b => cases b <;> simp only [DecisionTree.depth_node] <;> omega

private lemma restrictTreeToFree_eval {n m : ℕ} (ρ : PartialAssignment (Fin n))
    (hρ : #ρ.free = m) (tr : DecisionTree (Fin n) Bool) (y : BitString m) :
    (restrictTreeToFree ρ hρ tr).eval y = tr.eval (ρ.fill (extendFreeL ρ hρ y)) := by
  induction tr with
  | leaf _ => simp [restrictTreeToFree]
  | node i _ _ ih₀ ih₁ =>
    dsimp only [restrictTreeToFree]; by_cases hi : i ∈ ρ.free
    · simp only [hi, ↓reduceDIte, DecisionTree.eval_node, ih₀, ih₁]
      simp [PartialAssignment.fill, PartialAssignment.mem_free.mp hi, extendFreeL, hi]
    · simp only [hi, ↓reduceDIte]
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp fun h ↦ hi (PartialAssignment.mem_free.mpr h)
      rw [hb]; cases b <;> simp [PartialAssignment.fill, hb, DecisionTree.eval_node, ih₀, ih₁]

lemma complexity_comp_extendFreeL_le {n m : ℕ} (ρ : PartialAssignment (Fin n))
    (hρ : #ρ.free = m) (f : BooleanFunction n) :
    DecisionTree.complexity (fun y : BitString m ↦ f (ρ.fill (extendFreeL ρ hρ y))) ≤
      DecisionTree.complexity (fun x : BitString n ↦ f (ρ.fill x)) := by
  obtain ⟨tr, hcomp, hdep⟩ := DecisionTree.exists_computes_depth_eq_complexity
    (fun x : BitString n ↦ f (ρ.fill x))
  refine DecisionTree.complexity_le_iff.mpr ⟨restrictTreeToFree ρ hρ tr, fun y ↦ ?_,
    (restrictTreeToFree_depth_le ρ hρ tr).trans hdep.le⟩
  have htr := hcomp (ρ.fill (extendFreeL ρ hρ y)); dsimp only at htr
  have hidem : ρ.fill (ρ.fill (extendFreeL ρ hρ y)) = ρ.fill (extendFreeL ρ hρ y) := by
    ext i; cases hri : ρ i <;> simp [PartialAssignment.fill, hri]
  rw [restrictTreeToFree_eval, htr, hidem]

lemma evalBitString_bind₁_partial {n : ℕ} (ρ : PartialAssignment (Fin n))
    (Q : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    evalBitString (MvPolynomial.bind₁ (fun i : Fin n ↦
        match ρ i with | some b => MvPolynomial.C (bitVal (ZMod 2) b) | none => MvPolynomial.X i)
        Q) x = evalBitString Q (ρ.fill x) := by
  induction Q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp only [map_add, evalBitString_add, ihp, ihq]
  | mul_X _ i ih =>
    simp only [map_mul, MvPolynomial.bind₁_X_right, evalBitString_mul, ih]
    congr 1; cases hri : ρ i <;> simp [PartialAssignment.fill, hri, evalBitString_X]

/-- Restrict a probabilistic polynomial in `ZMod 2` by a partial assignment `ρ` and
multilinearize. -/
noncomputable def restrictProbPoly {n : ℕ} (ρ : PartialAssignment (Fin n))
    (P : ProbPoly (ZMod 2) n) : ProbPoly (ZMod 2) n :=
  multilinearizeProbPoly (P.mapPoly (MvPolynomial.bind₁ fun i : Fin n ↦
      match ρ i with | some b => MvPolynomial.C (bitVal (ZMod 2) b) | none => MvPolynomial.X i))

lemma degree_restrictProbPoly_le {n : ℕ} (ρ : PartialAssignment (Fin n))
    (P : ProbPoly (ZMod 2) n) : (restrictProbPoly ρ P).degree ≤ P.degree :=
  (degree_multilinearizeProbPoly_le _).trans (ProbPoly.degree_mapPoly_le P _ fun Q hQ ↦
    (totalDegree_bind₁_le _ Q fun i ↦ by
      cases ρ i with | some _ => simp | none => exact MvPolynomial.totalDegree_X_le i).trans
      (P.totalDegree_le_degree hQ))

lemma approximates_restrictProbPoly {n : ℕ} (ρ : PartialAssignment (Fin n))
    {P : ProbPoly (ZMod 2) n} {ε₀ ε₁ : ℝ} {f : BooleanFunction n}
    (hP : ApproximatesTwoSided P ε₀ ε₁ f) :
    ApproximatesTwoSided (restrictProbPoly ρ P) ε₀ ε₁ (fun x ↦ f (ρ.fill x)) := by
  have herr : ∀ x : BitString n,
      (restrictProbPoly ρ P).errorProb (fun z ↦ f (ρ.fill z)) x = P.errorProb f (ρ.fill x) := by
    intro x; dsimp only [restrictProbPoly]; rw [errorProb_multilinearizeProbPoly]
    change (P.mapPoly _).prob _ = P.prob _; rw [ProbPoly.prob_mapPoly]; congr 1; ext Q
    rw [evalBitString_bind₁_partial]
  exact ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ,
    fun x hx ↦ by rw [herr x]; exact hP.2.1 _ hx, fun x hx ↦ by rw [herr x]; exact hP.2.2 _ hx⟩

lemma balancedWithFreeProb_bUnion_le {n ℓ : ℕ} {α : Type*} (S : Finset α)
    (ev : α → PartialAssignment (Fin n) → Prop) :
    balancedWithFreeProb n ℓ (fun ρ ↦ ∃ a ∈ S, ev a ρ) ≤
      ∑ a ∈ S, balancedWithFreeProb n ℓ (ev a) := by
  classical
  simp_rw [balancedWithFreeProb_eq_card_div]; rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (balancedWithFree n ℓ).filter (fun ρ ↦ ∃ a ∈ S, ev a ρ) ⊆
      S.biUnion fun a ↦ (balancedWithFree n ℓ).filter (ev a) := fun ρ hρ ↦ by
    rcases mem_filter.mp hρ with ⟨hρb, a, haS, hev⟩
    exact mem_biUnion.mpr ⟨a, haS, mem_filter.mpr ⟨hρb, hev⟩⟩
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

lemma balancedWithFreeProb_weighted_lt {n ℓ₁ ℓ : ℕ} (hℓ : ℓ ≤ ℓ₁) (hℓ₁n : ℓ₁ ≤ n)
    (heven₁ : Even (n - ℓ₁)) (heven : Even (n - ℓ)) (good₁ : PartialAssignment (Fin n) → Prop)
    (ev : PartialAssignment (Fin n) → Prop) {b₁ b₂ : ℝ} (hb₂_pos : 0 < b₂)
    (h1 : balancedWithFreeProb n ℓ₁ (fun ρ₁ ↦ ¬ good₁ ρ₁) ≤ b₁)
    (h2 : ∀ ρ₁ ∈ balancedWithFree n ℓ₁, good₁ ρ₁ → ∀ h : #ρ₁.free = ℓ₁,
      balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBalL ρ₁ h ρ₂)) < b₂) :
    balancedWithFreeProb n ℓ ev < b₁ + b₂ := by
  classical
  have hB_pos : (0 : ℝ) < #(balancedWithFree n ℓ₁) := by
    rw [card_balancedWithFree hℓ₁n heven₁]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓ₁n) (Nat.choose_pos (Nat.div_le_self _ _))
  by_cases hex : ∃ ρ₁ ∈ balancedWithFree n ℓ₁, good₁ ρ₁
  · refine (balancedWithFreeProb_composeL_le hℓ hℓ₁n heven₁ heven ev).trans_lt ?_
    rw [div_lt_iff₀ hB_pos]
    let B := balancedWithFree n ℓ₁; let Bg := B.filter good₁; let Bb :=
      B.filter (fun ρ₁ ↦ ¬ good₁ ρ₁)
    have hsplit : ∑ ρ₁ ∈ B, (if h : #ρ₁.free = ℓ₁ then
          balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBalL ρ₁ h ρ₂)) else 0) =
        (∑ ρ₁ ∈ Bg, if h : #ρ₁.free = ℓ₁ then
          balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBalL ρ₁ h ρ₂)) else 0) +
        (∑ ρ₁ ∈ Bb, if h : #ρ₁.free = ℓ₁ then
          balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBalL ρ₁ h ρ₂)) else 0) :=
      (Finset.sum_filter_add_sum_filter_not B good₁ _).symm
    have hBg_ne : Bg.Nonempty := by
      rcases hex with ⟨ρ₁, hρ₁, hg⟩; exact ⟨ρ₁, mem_filter.mpr ⟨hρ₁, hg⟩⟩
    have hBg_lt : ∑ ρ₁ ∈ Bg, (if h : #ρ₁.free = ℓ₁ then
          balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBalL ρ₁ h ρ₂)) else 0) <
        (#Bg : ℝ) * b₂ := by
      calc ∑ ρ₁ ∈ Bg, _ < ∑ _ρ₁ ∈ Bg, b₂ := Finset.sum_lt_sum_of_nonempty hBg_ne fun ρ₁ hρ₁ ↦ by
            have hm := mem_filter.mp hρ₁
            have hfr := PartialAssignment.mem_withFree.mp (mem_balancedWithFree.mp hm.1).1
            simp only [hfr, ↓reduceDIte]; exact h2 ρ₁ hm.1 hm.2 hfr
        _ = (#Bg : ℝ) * b₂ := by simp
    have hBg_le : (#Bg : ℝ) * b₂ ≤ (#B : ℝ) * b₂ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hb₂_pos.le
    have hBb_le : ∑ ρ₁ ∈ Bb, (if h : #ρ₁.free = ℓ₁ then
          balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ ev (composeBalL ρ₁ h ρ₂)) else 0) ≤ (#Bb : ℝ) := by
      calc ∑ ρ₁ ∈ Bb, _ ≤ ∑ _ρ₁ ∈ Bb, (1 : ℝ) := Finset.sum_le_sum fun ρ₁ _ ↦ by
            split_ifs
            · rw [balancedWithFreeProb_eq_card_div]
              have hpos : (0 : ℝ) < #(balancedWithFree ℓ₁ ℓ) := by
                rw [card_balancedWithFree hℓ (by
                  rcases heven with ⟨k, hk⟩; rcases heven₁ with ⟨k₁, hk₁⟩; exact ⟨k -
                    k₁, by omega⟩)]
                exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓ)
                  (Nat.choose_pos (Nat.div_le_self _ _))
              exact (div_le_one hpos).mpr (Nat.cast_le.mpr (card_filter_le _ _))
            · norm_num
        _ = (#Bb : ℝ) := by simp
    have hb1_mul : (#Bb : ℝ) ≤ b₁ * (#B : ℝ) := by
      have h1' := h1; rw [balancedWithFreeProb_eq_card_div] at h1'
      exact (div_le_iff₀ hB_pos).mp h1'
    linarith
  · have hBb_eq : (balancedWithFree n ℓ₁).filter (fun ρ₁ ↦ ¬ good₁ ρ₁) = balancedWithFree n ℓ₁ := by
      ext ρ₁; simp only [mem_filter, and_iff_left_iff_imp]; intro hρ₁ hg; exact hex ⟨ρ₁, hρ₁, hg⟩
    have h1_eq : balancedWithFreeProb n ℓ₁ (fun ρ₁ ↦ ¬ good₁ ρ₁) = 1 := by
      rw [balancedWithFreeProb_eq_card_div, hBb_eq, div_self hB_pos.ne']
    have hle1 : balancedWithFreeProb n ℓ ev ≤ 1 := by
      rw [balancedWithFreeProb_eq_card_div]
      have hpos : (0 : ℝ) < #(balancedWithFree n ℓ) := by
        rw [card_balancedWithFree (hℓ.trans hℓ₁n) heven]
        exact_mod_cast Nat.mul_pos (Nat.choose_pos (hℓ.trans hℓ₁n))
          (Nat.choose_pos (Nat.div_le_self _ _))
      exact (div_le_one hpos).mpr (Nat.cast_le.mpr (card_filter_le _ _))
    linarith

lemma seven_tenths_pow_ceil_le {x : ℝ} (hx : 0 ≤ x) :
    (7 / 10 : ℝ) ^ Nat.ceil (2 * x) ≤ (1 / 2 : ℝ) ^ x := by
  have h1 : (7 / 10 : ℝ) ^ Nat.ceil (2 * x) ≤ (7 / 10 : ℝ) ^ (2 * x) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (Nat.le_ceil _)
  have h2 : (7 / 10 : ℝ) ^ (2 * x) = ((7 / 10 : ℝ) ^ (2 : ℝ)) ^ x := by
    rw [← Real.rpow_mul (by norm_num)]
  exact h1.trans (h2 ▸ Real.rpow_le_rpow (by norm_num) (by norm_num) hx)

lemma half_rpow_mul_logb {s a : ℝ} (hs : 0 < s) :
    (1 / 2 : ℝ) ^ (a * Real.logb 2 s) = s ^ (-a) := by
  rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
    show -(a * Real.logb 2 s) = Real.logb 2 s * (-a) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hs]

lemma nat_le_ceil_of_le {a : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ a) : k ≤ Nat.ceil a := by
  by_contra! hlt
  have hle : (Nat.ceil a : ℝ) ≤ (k : ℝ) - 1 := by
    have : (Nat.ceil a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    linarith
  linarith [Nat.le_ceil a]


end Papers.lipics_ccc_2019_23
