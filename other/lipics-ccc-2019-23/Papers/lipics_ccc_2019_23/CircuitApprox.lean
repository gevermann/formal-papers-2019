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

public import Papers.lipics_ccc_2019_23.OneSidedApprox
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Layer One-Sided Circuit Approximations and Corollary 15

Composes one-sided Razborov probabilistic polynomials over the top layers of an
$\mathsf{AC}^0[\oplus]$ circuit (`approx_circuit_top_layers`) and deduces Corollary 15 of
Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms.

## Main results

* `approx_circuit_top_layers`: given `(δ₀, δ₀)`-error degree-`≤ D₀` probabilistic polynomials for
  all gates at `gateAltDepth ≤ h₀`, produces a probabilistic polynomial for `C.eval` of degree at
  most `ℓ_top * ℓ_inner ^ (d - h₀ - 1) * D₀` with one-sided error on the top non-negation gate.
* `corollary15`: $\min\{\mathrm{pdeg}_{1/10, 1/s^c}(C), \mathrm{pdeg}_{1/s^c, 1/10}(C)\} \le
  C_0 (K c \log_2 s)^{d-1}$ for every depth-`d` (`d ≥ 1`), size-`s` (`s ≥ 2`)
  $\mathsf{AC}^0[\oplus]$ circuit and every `c ≥ 1`.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset MvPolynomial PaperLib.BooleanCube BooleanCircuit Computability.RazborovYaoKleene
open Cslib (BitString BooleanFunction)
open Cslib.BitString (bitVal)

private lemma fin_strong_rec {n : ℕ} (P : Fin n → Prop)
    (h : ∀ k : Fin n, (∀ j : Fin k.val, P ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) → P k) :
    ∀ k : Fin n, P k := fun k ↦
  (Nat.strongRecOn (motive := fun m ↦ ∀ hm : m < n, P ⟨m, hm⟩) k.val fun m ih hm ↦
    h ⟨m, hm⟩ fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hm)) k.isLt

private def stripComplGate {n : ℕ} (C : AC0ParityCircuit n) (k : Fin C.size) :
    Wire (Fin n) C.size × Bool :=
  match C.gates k with
  | .compl (.const b) => (.const b, true)
  | .compl (.input i) => (.input i, true)
  | .compl (.gate j) =>
    let res := stripComplGate C ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    (res.1, !res.2)
  | _ => (.gate k, false)
termination_by k.val

private def stripCompl {n : ℕ} (C : AC0ParityCircuit n) :
    Wire (Fin n) C.size → Wire (Fin n) C.size × Bool
  | .const b => (.const b, false)
  | .input i => (.input i, false)
  | .gate k => stripComplGate C k

private lemma stripComplGate_spec {n : ℕ} (C : AC0ParityCircuit n) (k : Fin C.size) :
    (∀ x, C.gateVal x k =
        xor ((stripComplGate C k).1.evalVal x (C.gateVal x)) (stripComplGate C k).2) ∧
      (stripComplGate C k).1.depthVal C.gateAltDepth = C.gateAltDepth k ∧
      (∀ k₀, (stripComplGate C k).1 = .gate k₀ → ∀ w', C.gates k₀ ≠ .compl w') := by
  refine fin_strong_rec (fun k ↦
    (∀ x, C.gateVal x k =
        xor ((stripComplGate C k).1.evalVal x (C.gateVal x)) (stripComplGate C k).2) ∧
      (stripComplGate C k).1.depthVal C.gateAltDepth = C.gateAltDepth k ∧
      (∀ k₀, (stripComplGate C k).1 = .gate k₀ → ∀ w', C.gates k₀ ≠ .compl w'))
    (fun k ih ↦ ?_) k
  rw [stripComplGate]
  cases hg : C.gates k with
  | compl w =>
    cases w with
    | const b =>
      refine ⟨fun x ↦ ?_, ?_, fun k₀ hk ↦ by simp at hk⟩
      · rw [ModPCircuit.gateVal_eq, hg, ModPGate.evalBool_compl]
        cases b <;> rfl
      · rw [ModPCircuit.gateAltDepth_eq, hg, ModPGate.altDepthVal_compl]; rfl
    | input i =>
      refine ⟨fun x ↦ ?_, ?_, fun k₀ hk ↦ by simp at hk⟩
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
  | inf s =>
    refine ⟨fun x ↦ by simp, rfl, fun k₀ hk w' hcmp ↦ ?_⟩
    simp only [Wire.gate.injEq] at hk; subst hk; rw [hg] at hcmp; cases hcmp
  | sup s =>
    refine ⟨fun x ↦ by simp, rfl, fun k₀ hk w' hcmp ↦ ?_⟩
    simp only [Wire.gate.injEq] at hk; subst hk; rw [hg] at hcmp; cases hcmp
  | modP s =>
    refine ⟨fun x ↦ by simp, rfl, fun k₀ hk w' hcmp ↦ ?_⟩
    simp only [Wire.gate.injEq] at hk; subst hk; rw [hg] at hcmp; cases hcmp

private lemma stripCompl_spec {n : ℕ} (C : AC0ParityCircuit n) (w : Wire (Fin n) C.size) :
    (∀ x, w.evalVal x (C.gateVal x) =
        xor ((stripCompl C w).1.evalVal x (C.gateVal x)) (stripCompl C w).2) ∧
      (stripCompl C w).1.depthVal C.gateAltDepth = w.depthVal C.gateAltDepth ∧
      (∀ k₀, (stripCompl C w).1 = .gate k₀ → ∀ w', C.gates k₀ ≠ .compl w') := by
  cases w with
  | const b => exact ⟨fun _ ↦ by simp [stripCompl], rfl, fun _ hk ↦ by simp [stripCompl] at hk⟩
  | input i => exact ⟨fun _ ↦ by simp [stripCompl], rfl, fun _ hk ↦ by simp [stripCompl] at hk⟩
  | gate k => simpa [stripCompl] using stripComplGate_spec C k

private abbrev GateInputs {n k : ℕ} : ModPGate 2 (Fin n) k → Type
  | .compl _ | .modP _ => Empty
  | .inf s | .sup s => s

private instance instDecidableEqGateInputs {n k : ℕ} :
    (g : ModPGate 2 (Fin n) k) → DecidableEq (GateInputs g)
  | .compl _ | .modP _ => inferInstanceAs (DecidableEq Empty)
  | .inf _ | .sup _ => Subtype.instDecidableEq

private noncomputable instance instFintypeGateInputs {n k : ℕ} :
    (g : ModPGate 2 (Fin n) k) → Fintype (GateInputs g)
  | .compl _ | .modP _ => inferInstanceAs (Fintype Empty)
  | .inf s | .sup s => Finset.Subtype.fintype s

private noncomputable def layerGateStep {n ℓ k : ℕ} (g : ModPGate 2 (Fin n) k)
    (wireP : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 2))
    (rk : Fin ℓ → GateInputs g → Bool) : MvPolynomial (Fin n) (ZMod 2) :=
  match g with
  | .compl w => 1 - wireP w
  | .sup s => razborovOrSub ℓ s wireP rk
  | .inf s => 1 - razborovOrSub ℓ s (fun w ↦ 1 - wireP w) rk
  | .modP s => ∑ w ∈ s, wireP w

private lemma totalDegree_layerGateStep_le {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (g : ModPGate 2 (Fin n) k) (wireP : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 2))
    (rk : Fin ℓ → GateInputs g → Bool) (prev : Fin k → ℕ) (h₀ D₀ : ℕ)
    (hgt : h₀ < g.altDepthVal prev)
    (hwire : ∀ w : Wire (Fin n) k, (wireP w).totalDegree ≤ ℓ ^ (w.depthVal prev - h₀) * D₀) :
    (layerGateStep g wireP rk).totalDegree ≤ ℓ ^ (g.altDepthVal prev - h₀) * D₀ := by
  cases g with
  | compl w =>
    simp only [layerGateStep, ModPGate.altDepthVal_compl] at hgt ⊢
    exact (totalDegree_one_sub_le _).trans (hwire w)
  | modP s =>
    simp only [layerGateStep, ModPGate.altDepthVal_modP]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun w hw ↦ ?_)
    exact (hwire w).trans (Nat.mul_le_mul_right D₀
      (Nat.pow_le_pow_right hℓ (Nat.sub_le_sub_right
        ((Finset.le_sup hw).trans (Nat.le_succ _)) h₀)))
  | sup s =>
    simp only [layerGateStep, ModPGate.altDepthVal_sup] at hgt ⊢
    have hsup : (s.sup fun w ↦ w.depthVal prev) + 1 - h₀ =
        ((s.sup fun w ↦ w.depthVal prev) - h₀) + 1 := by omega
    rw [hsup, pow_succ', mul_assoc]
    exact totalDegree_razborovOrSub_le s _ rk fun w hw ↦
      (hwire w).trans (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right hℓ
        (Nat.sub_le_sub_right (Finset.le_sup hw) h₀)))
  | inf s =>
    simp only [layerGateStep, ModPGate.altDepthVal_inf] at hgt ⊢
    have hsup : (s.sup fun w ↦ w.depthVal prev) + 1 - h₀ =
        ((s.sup fun w ↦ w.depthVal prev) - h₀) + 1 := by omega
    rw [hsup, pow_succ', mul_assoc]
    refine (totalDegree_one_sub_le _).trans (totalDegree_razborovOrSub_le s _ rk fun w hw ↦ ?_)
    exact (totalDegree_one_sub_le _).trans
      ((hwire w).trans (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right hℓ
        (Nat.sub_le_sub_right (Finset.le_sup hw) h₀))))

private lemma totalDegree_layerGateStep_top_le {n ℓ_inner ℓ_top k d h₀ D₀ : ℕ}
    (hℓt : 1 ≤ ℓ_top) (g : ModPGate 2 (Fin n) k)
    (wireP : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 2))
    (rk : Fin ℓ_top → GateInputs g → Bool) (prev : Fin k → ℕ)
    (hnot : ∀ w', g ≠ .compl w') (hle : g.altDepthVal prev ≤ d)
    (hwire : ∀ w : Wire (Fin n) k, w.depthVal prev ≤ d - 1 →
      (wireP w).totalDegree ≤ ℓ_inner ^ (d - h₀ - 1) * D₀) :
    (layerGateStep g wireP rk).totalDegree ≤ ℓ_top * ℓ_inner ^ (d - h₀ - 1) * D₀ := by
  cases g with
  | compl w => exact absurd rfl (hnot w)
  | modP s =>
    simp only [ModPGate.altDepthVal_modP] at hle
    have hwd : ∀ w ∈ s, w.depthVal prev ≤ d - 1 := fun w hw ↦ by
      have := Finset.le_sup (f := fun u : Wire (Fin n) k ↦ u.depthVal prev) hw; omega
    simp only [layerGateStep]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun w hw ↦ ?_)
    calc (wireP w).totalDegree ≤ ℓ_inner ^ (d - h₀ - 1) * D₀ := hwire w (hwd w hw)
      _ = 1 * (ℓ_inner ^ (d - h₀ - 1) * D₀) := (one_mul _).symm
      _ ≤ ℓ_top * (ℓ_inner ^ (d - h₀ - 1) * D₀) := Nat.mul_le_mul_right _ hℓt
      _ = ℓ_top * ℓ_inner ^ (d - h₀ - 1) * D₀ := (mul_assoc _ _ _).symm
  | sup s =>
    simp only [ModPGate.altDepthVal_sup] at hle
    have hwd : ∀ w ∈ s, w.depthVal prev ≤ d - 1 := fun w hw ↦ by
      have := Finset.le_sup (f := fun u : Wire (Fin n) k ↦ u.depthVal prev) hw; omega
    rw [layerGateStep, mul_assoc]
    exact totalDegree_razborovOrSub_le s _ rk fun w hw ↦ hwire w (hwd w hw)
  | inf s =>
    simp only [ModPGate.altDepthVal_inf] at hle
    have hwd : ∀ w ∈ s, w.depthVal prev ≤ d - 1 := fun w hw ↦ by
      have := Finset.le_sup (f := fun u : Wire (Fin n) k ↦ u.depthVal prev) hw; omega
    rw [layerGateStep, mul_assoc]
    exact (totalDegree_one_sub_le _).trans (totalDegree_razborovOrSub_le s _ rk fun w hw ↦
      (totalDegree_one_sub_le _).trans (hwire w (hwd w hw)))

private noncomputable def layerGatePoly {n : ℕ} (h₀ ℓ_inner ℓ_top : ℕ) (C : AC0ParityCircuit n)
    (k₀ : Fin C.size) (baseP : Fin C.size → ProbPoly (ZMod 2) n)
    (r : (k : Fin C.size) → (baseP k).dist.support ×
      (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) → GateInputs (C.gates k) → Bool))
    (k : Fin C.size) : MvPolynomial (Fin n) (ZMod 2) :=
  if C.gateAltDepth k ≤ h₀ then (r k).1.1
  else
    layerGateStep (C.gates k)
      (fun w ↦ match w with
        | .const b => MvPolynomial.C (bitVal (ZMod 2) b)
        | .input i => X i
        | .gate j =>
          layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
      (r k).2
termination_by k.val

private noncomputable def layerWirePoly {n : ℕ} (h₀ ℓ_inner ℓ_top : ℕ) (C : AC0ParityCircuit n)
    (k₀ : Fin C.size) (baseP : Fin C.size → ProbPoly (ZMod 2) n)
    (r : (k : Fin C.size) → (baseP k).dist.support ×
      (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) → GateInputs (C.gates k) → Bool))
    {k : ℕ} (hk : k ≤ C.size) : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 2)
  | .const b => MvPolynomial.C (bitVal (ZMod 2) b)
  | .input i => X i
  | .gate j => layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

private lemma layerGatePoly_eq {n : ℕ} (h₀ ℓ_inner ℓ_top : ℕ) (C : AC0ParityCircuit n)
    (k₀ : Fin C.size) (baseP : Fin C.size → ProbPoly (ZMod 2) n)
    (r : (k : Fin C.size) → (baseP k).dist.support ×
      (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) → GateInputs (C.gates k) → Bool))
    (k : Fin C.size) :
    layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r k =
      if C.gateAltDepth k ≤ h₀ then (r k).1.1
      else layerGateStep (C.gates k)
        (layerWirePoly h₀ ℓ_inner ℓ_top C k₀ baseP r (Nat.le_of_lt k.isLt)) (r k).2 := by
  rw [layerGatePoly]
  by_cases hle : C.gateAltDepth k ≤ h₀
  · simp only [hle, ↓reduceIte]
  · simp only [hle, ↓reduceIte]
    refine congrArg (fun f ↦ layerGateStep (C.gates k) f (r k).2) (funext fun w ↦ ?_)
    cases w <;> rfl

private lemma layerGatePoly_congr {n h₀ ℓ_inner ℓ_top : ℕ} (C : AC0ParityCircuit n)
    (k₀ : Fin C.size) (baseP : Fin C.size → ProbPoly (ZMod 2) n)
    {r₁ r₂ : (k : Fin C.size) → (baseP k).dist.support ×
      (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) → GateInputs (C.gates k) → Bool)}
    {m : ℕ} (h : ∀ j : Fin C.size, j.val < m → r₁ j = r₂ j)
    (k : Fin C.size) (hk : k.val < m) :
    layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r₁ k =
      layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r₂ k := by
  refine fin_strong_rec
    (fun k ↦ k.val < m →
      layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r₁ k =
        layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r₂ k)
    (fun k ih hk ↦ ?_) k hk
  rw [layerGatePoly_eq, layerGatePoly_eq, h k hk]
  by_cases hle : C.gateAltDepth k ≤ h₀
  · simp only [hle, ↓reduceIte]
  · simp only [hle, ↓reduceIte]
    refine congrArg (fun f ↦ layerGateStep (C.gates k) f (r₂ k).2) (funext fun w ↦ ?_)
    cases w with
    | const _ | input _ => rfl
    | gate j => exact ih j (Nat.lt_trans j.isLt hk)

private lemma totalDegree_layerGatePoly_lt {n h₀ ℓ_inner ℓ_top D₀ : ℕ}
    (hD₀ : 1 ≤ D₀) (hℓi : 1 ≤ ℓ_inner)
    (C : AC0ParityCircuit n) (k₀ : Fin C.size) (baseP : Fin C.size → ProbPoly (ZMod 2) n)
    (hbase_deg : ∀ k : Fin C.size, C.gateAltDepth k ≤ h₀ → (baseP k).degree ≤ D₀)
    (r : (k : Fin C.size) → (baseP k).dist.support ×
      (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) → GateInputs (C.gates k) → Bool))
    (k : Fin C.size) (hk : k.val < k₀.val) :
    (layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r k).totalDegree ≤
      ℓ_inner ^ (C.gateAltDepth k - h₀) * D₀ := by
  refine fin_strong_rec (fun k ↦ k.val < k₀.val →
    (layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r k).totalDegree ≤
      ℓ_inner ^ (C.gateAltDepth k - h₀) * D₀)
    (fun k ih hk ↦ ?_) k hk
  rw [layerGatePoly_eq]
  by_cases hle : C.gateAltDepth k ≤ h₀
  · simp only [hle, ↓reduceIte, Nat.sub_eq_zero_of_le hle, pow_zero, one_mul]
    exact ((baseP k).totalDegree_le_degree (r k).1.2).trans (hbase_deg k hle)
  · simp only [hle, ↓reduceIte]
    have hgt : h₀ < C.gateAltDepth k := Nat.lt_of_not_le hle
    have hℓk : 1 ≤ (if k.val < k₀.val then ℓ_inner else ℓ_top) := by simp [hk, hℓi]
    have hwire : ∀ w : Wire (Fin n) k.val,
        (layerWirePoly h₀ ℓ_inner ℓ_top C k₀ baseP r (Nat.le_of_lt k.isLt) w).totalDegree ≤
          (if k.val < k₀.val then ℓ_inner else ℓ_top) ^
            (w.depthVal (fun j ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) - h₀) *
            D₀ := fun w ↦ by
      simp only [hk, ↓reduceIte]
      cases w with
      | const b => simp [layerWirePoly]
      | input i =>
        simp only [layerWirePoly, Wire.depthVal_input, Nat.zero_sub, pow_zero, one_mul]
        exact (totalDegree_X_le i).trans hD₀
      | gate j => simpa [layerWirePoly] using ih j (Nat.lt_trans j.isLt hk)
    rw [ModPCircuit.gateAltDepth_eq] at hgt ⊢
    have hstep := totalDegree_layerGateStep_le hℓk (C.gates k)
      (layerWirePoly h₀ ℓ_inner ℓ_top C k₀ baseP r (Nat.le_of_lt k.isLt)) (r k).2
      (fun j ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) h₀ D₀ hgt hwire
    simpa [hk] using hstep

private lemma totalDegree_layerGatePoly_top {n h₀ d ℓ_inner ℓ_top D₀ : ℕ}
    (hD₀ : 1 ≤ D₀) (hℓi : 1 ≤ ℓ_inner) (hℓt : 1 ≤ ℓ_top)
    (C : AC0ParityCircuit n) (k₀ : Fin C.size) (baseP : Fin C.size → ProbPoly (ZMod 2) n)
    (hbase_deg : ∀ k : Fin C.size, C.gateAltDepth k ≤ h₀ → (baseP k).degree ≤ D₀)
    (hk₀_gt : h₀ < C.gateAltDepth k₀) (hk₀_le : C.gateAltDepth k₀ ≤ d)
    (hnot_compl : ∀ w', C.gates k₀ ≠ .compl w')
    (r : (k : Fin C.size) → (baseP k).dist.support ×
      (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) → GateInputs (C.gates k) → Bool)) :
    (layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r k₀).totalDegree ≤
      ℓ_top * ℓ_inner ^ (d - h₀ - 1) * D₀ := by
  rw [layerGatePoly_eq]
  simp only [hk₀_gt.not_ge, ↓reduceIte]
  have hwire : ∀ w : Wire (Fin n) k₀.val,
      w.depthVal (fun j ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩) ≤ d - 1 →
      (layerWirePoly h₀ ℓ_inner ℓ_top C k₀ baseP r (Nat.le_of_lt k₀.isLt) w).totalDegree ≤
        ℓ_inner ^ (d - h₀ - 1) * D₀ := fun w hwd ↦ by
    cases w with
    | const b => simp [layerWirePoly]
    | input i =>
      simp only [layerWirePoly]
      exact (totalDegree_X_le i).trans (hD₀.trans (by
        calc D₀ = 1 * D₀ := (one_mul D₀).symm
          _ ≤ ℓ_inner ^ (d - h₀ - 1) * D₀ :=
            Nat.mul_le_mul_right D₀ (Nat.one_le_pow _ _ hℓi)))
    | gate j =>
      have hdegj := totalDegree_layerGatePoly_lt hD₀ hℓi C k₀ baseP hbase_deg r
        ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩ j.isLt
      have hsub : C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩ - h₀ ≤ d - h₀ - 1 := by
        simp only [Wire.depthVal_gate] at hwd; omega
      exact hdegj.trans (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right hℓi hsub))
  rw [ModPCircuit.gateAltDepth_eq] at hk₀_le
  have hℓk₀ : 1 ≤ (if k₀.val < k₀.val then ℓ_inner else ℓ_top) := by simp [hℓt]
  have hstep := totalDegree_layerGateStep_top_le (ℓ_inner := ℓ_inner) hℓk₀ (C.gates k₀)
    (layerWirePoly h₀ ℓ_inner ℓ_top C k₀ baseP r (Nat.le_of_lt k₀.isLt)) (r k₀).2
    (fun j ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩) hnot_compl hk₀_le hwire
  simpa using hstep

private lemma layerGateStep_sup_err {n ℓ k : ℕ} (s : Finset (Wire (Fin n) k))
    (wire0 : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) (prev : Fin k → Bool)
    (hwire0 : ∀ w : Wire (Fin n) k, evalBitString (wire0 w) x =
      bitVal (ZMod 2) (w.evalVal x prev)) :
    (#(univ.filter (fun rk : Fin ℓ → s → Bool ↦
      evalBitString (razborovOrSub ℓ s wire0 rk) x ≠
        bitVal (ZMod 2) (s.sup (fun w ↦ w.evalVal x prev)))) : ℝ) /
      (Fintype.card (Fin ℓ → s → Bool) : ℝ) =
      if s.sup (fun w ↦ w.evalVal x prev) then (1 / 2 : ℝ) ^ ℓ else 0 := by
  by_cases hval : s.sup (fun w ↦ w.evalVal x prev) = false
  · rw [hval]
    have hemp : univ.filter (fun rk : Fin ℓ → s → Bool ↦
        evalBitString (razborovOrSub ℓ s wire0 rk) x ≠ bitVal (ZMod 2) false) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro rk hrk
      apply (mem_filter.mp hrk).2
      rw [evalBitString_razborovOrSub_false]
      · simp [bitVal]
      · intro w hw
        rw [hwire0 w]
        have hwf : w.evalVal x prev = false := by
          by_contra hwt
          have hs : s.sup (fun u ↦ u.evalVal x prev) = true :=
            (finset_sup_bool_eq_true s _).mpr ⟨w, hw, Bool.eq_true_of_not_eq_false hwt⟩
          rw [hs] at hval; exact Bool.false_ne_true hval.symm
        simp [hwf, bitVal]
    rw [hemp, card_empty, Nat.cast_zero, zero_div]; simp
  · have hval_t : s.sup (fun w ↦ w.evalVal x prev) = true := Bool.eq_true_of_not_eq_false hval
    rw [hval_t]
    rcases (finset_sup_bool_eq_true s _).mp hval_t with ⟨w₁, hw₁, hw₁_t⟩
    simpa [bitVal] using card_razborovOrSub_err_true ℓ s wire0 x
      (fun a ↦ a.1.evalVal x prev) (fun a ↦ hwire0 a.1) ⟨⟨w₁, hw₁⟩, hw₁_t⟩

private lemma layerGateStep_inf_err {n ℓ k : ℕ} (s : Finset (Wire (Fin n) k))
    (wire0 : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) (prev : Fin k → Bool)
    (hwire0 : ∀ w : Wire (Fin n) k, evalBitString (wire0 w) x =
      bitVal (ZMod 2) (w.evalVal x prev)) :
    (#(univ.filter (fun rk : Fin ℓ → s → Bool ↦
      evalBitString (1 - razborovOrSub ℓ s (fun w ↦ 1 - wire0 w) rk) x ≠
        bitVal (ZMod 2) (s.inf (fun w ↦ w.evalVal x prev)))) : ℝ) /
      (Fintype.card (Fin ℓ → s → Bool) : ℝ) =
      if s.inf (fun w ↦ w.evalVal x prev) then 0 else (1 / 2 : ℝ) ^ ℓ := by
  have hinf_eq : s.inf (fun w ↦ w.evalVal x prev) = !(s.sup (fun w ↦ !(w.evalVal x prev))) := by
    cases h : s.inf (fun w ↦ w.evalVal x prev)
    · symm; rw [Bool.not_eq_false', finset_sup_bool_eq_true]
      by_contra hall; push Not at hall
      have ht : s.inf (fun w ↦ w.evalVal x prev) = true :=
        (finset_inf_bool_eq_true s _).mpr fun w hw ↦ by
          by_contra hwf; exact hall w hw (by simp [Bool.eq_false_of_not_eq_true hwf])
      rw [ht] at h; exact Bool.false_ne_true h.symm
    · symm; rw [Bool.not_eq_true']
      by_contra hst
      rcases (finset_sup_bool_eq_true s _).mp (Bool.eq_true_of_not_eq_false hst) with ⟨w, hw, hwt⟩
      have := (finset_inf_bool_eq_true s _).mp h w hw
      simp [this] at hwt
  have hwire1 : ∀ w : Wire (Fin n) k,
      evalBitString (1 - wire0 w) x = bitVal (ZMod 2) (!(w.evalVal x prev)) := fun w ↦ by
    rw [evalBitString_sub, evalBitString_one, hwire0 w]
    cases w.evalVal x prev <;> simp [bitVal]
  by_cases hval : s.inf (fun w ↦ w.evalVal x prev) = true
  · rw [hval]
    have hemp : univ.filter (fun rk : Fin ℓ → s → Bool ↦
        evalBitString (1 - razborovOrSub ℓ s (fun w ↦ 1 - wire0 w) rk) x ≠
          bitVal (ZMod 2) true) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro rk hrk
      apply (mem_filter.mp hrk).2
      rw [evalBitString_sub, evalBitString_one, evalBitString_razborovOrSub_false]
      · simp [bitVal]
      · intro w hw
        have hwt := (finset_inf_bool_eq_true s _).mp hval w hw
        rw [hwire1 w, hwt]; simp [bitVal]
    rw [hemp, card_empty, Nat.cast_zero, zero_div]; simp
  · have hval_f : s.inf (fun w ↦ w.evalVal x prev) = false := Bool.eq_false_of_not_eq_true hval
    rw [hval_f]
    have hsup_t : s.sup (fun w ↦ !(w.evalVal x prev)) = true := by
      rw [hinf_eq] at hval_f
      cases h : s.sup (fun w ↦ !(w.evalVal x prev)) <;> simp_all
    rcases (finset_sup_bool_eq_true s _).mp hsup_t with ⟨w₁, hw₁, hw₁_t⟩
    have hcb := card_razborovOrSub_err_true ℓ s (fun w ↦ 1 - wire0 w) x
      (fun a ↦ !(a.1.evalVal x prev)) (fun a ↦ hwire1 a.1) ⟨⟨w₁, hw₁⟩, hw₁_t⟩
    have hfilt : univ.filter (fun rk : Fin ℓ → s → Bool ↦
        evalBitString (1 - razborovOrSub ℓ s (fun w ↦ 1 - wire0 w) rk) x ≠
          bitVal (ZMod 2) false) =
        univ.filter (fun rk : Fin ℓ → s → Bool ↦
          evalBitString (razborovOrSub ℓ s (fun w ↦ 1 - wire0 w) rk) x ≠ 1) := by
      ext rk
      simp only [mem_filter, mem_univ, true_and, evalBitString_sub, evalBitString_one, bitVal,
        Bool.false_eq_true, ↓reduceIte]
      rw [ne_eq, ne_eq, sub_eq_zero, eq_comm]
    rw [hfilt, hcb]; simp

private lemma layerGateStep_fib_bound {n k ℓ : ℕ} (g : ModPGate 2 (Fin n) k)
    (wire0 : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) (prev : Fin k → Bool)
    (hwire0 : ∀ w : Wire (Fin n) k, evalBitString (wire0 w) x =
      bitVal (ZMod 2) (w.evalVal x prev)) :
    (#(univ.filter (fun rk : Fin ℓ → GateInputs g → Bool ↦
      evalBitString (layerGateStep g wire0 rk) x ≠ bitVal (ZMod 2) (g.evalBool x prev))) : ℝ) /
      (Fintype.card (Fin ℓ → GateInputs g → Bool) : ℝ) =
      match g with
      | .sup _ => if g.evalBool x prev then (1 / 2 : ℝ) ^ ℓ else 0
      | .inf _ => if g.evalBool x prev then 0 else (1 / 2 : ℝ) ^ ℓ
      | _ => 0 := by
  cases g with
  | compl w =>
    have hemp : univ.filter (fun rk : Fin ℓ → GateInputs (ModPGate.compl (p := 2) w) → Bool ↦
        evalBitString (layerGateStep (.compl w) wire0 rk) x ≠
          bitVal (ZMod 2) ((ModPGate.compl (p := 2) w).evalBool x prev)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro rk hrk
      apply (mem_filter.mp hrk).2
      simp only [layerGateStep, ModPGate.evalBool_compl, evalBitString_sub, evalBitString_one,
        hwire0 w]
      cases w.evalVal x prev <;> simp [bitVal]
    rw [hemp, card_empty, Nat.cast_zero, zero_div]
  | modP s =>
    have hemp : univ.filter (fun rk : Fin ℓ → GateInputs (ModPGate.modP (p := 2) s) → Bool ↦
        evalBitString (layerGateStep (.modP s) wire0 rk) x ≠
          bitVal (ZMod 2) ((ModPGate.modP (p := 2) s).evalBool x prev)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro rk hrk
      apply (mem_filter.mp hrk).2
      simp only [layerGateStep, ModPGate.evalBool_modP, evalBitString_sum]
      have hsum_w : (∑ w ∈ s, evalBitString (wire0 w) x) =
          ((s.filter (fun w ↦ w.evalVal x prev = true)).card : ZMod 2) := by
        rw [← Finset.sum_boole]
        refine sum_congr rfl fun w _ ↦ ?_
        rw [hwire0 w]; cases w.evalVal x prev <;> simp [bitVal]
      rw [hsum_w]
      by_cases hmod : (s.filter (fun w ↦ w.evalVal x prev = true)).card % 2 = 0
      · have h0 : ((s.filter (fun w ↦ w.evalVal x prev = true)).card : ZMod 2) = 0 :=
          (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hmod)
        simp [hmod, h0, bitVal]
      · have h1 : ((s.filter (fun w ↦ w.evalVal x prev = true)).card : ZMod 2) = 1 :=
          zmod2_natCast_eq_one_of_mod_ne_zero hmod
        simp [hmod, h1, bitVal]
    rw [hemp, card_empty, Nat.cast_zero, zero_div]
  | sup s =>
    simpa [layerGateStep, ModPGate.evalBool_sup] using layerGateStep_sup_err s wire0 x prev hwire0
  | inf s =>
    simpa [layerGateStep, ModPGate.evalBool_inf] using layerGateStep_inf_err s wire0 x prev hwire0

/-- General multi-layer top composition theorem for `AC0ParityCircuit n`:
given `(δ₀, δ₀)`-error degree-`≤ D₀` probabilistic polynomials for all gates at `gateAltDepth ≤ h₀`,
composes the remaining `d - h₀` layers with inner error `(1/2)^ℓ_inner` and top-gate error
`(1/2)^ℓ_top` (one-sided on the top gate). Useful for both Corollary 15 (`h₀ = 0`) and Theorem 2
(`h₀ = 2`). -/
theorem approx_circuit_top_layers {n d h₀ D₀ : ℕ} (_hd : h₀ < d) (hD₀ : 1 ≤ D₀)
    (C : AC0ParityCircuit n) (hdepth : C.altDepth ≤ d)
    (baseP : Fin C.size → ProbPoly (ZMod 2) n) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hbase_deg : ∀ k : Fin C.size, C.gateAltDepth k ≤ h₀ → (baseP k).degree ≤ D₀)
    (hbase_app : ∀ k : Fin C.size, C.gateAltDepth k ≤ h₀ →
      ApproximatesTwoSided (baseP k) δ₀ δ₀ (fun x ↦ C.gateVal x k))
    {ℓ_inner ℓ_top : ℕ} (hℓi : 1 ≤ ℓ_inner) (hℓt : 1 ≤ ℓ_top) :
    ∃ P : ProbPoly (ZMod 2) n,
      P.degree ≤ ℓ_top * ℓ_inner ^ (d - h₀ - 1) * D₀ ∧
      (ApproximatesTwoSided P
          ((C.size : ℝ) * max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner))
          ((1 / 2 : ℝ) ^ ℓ_top + (C.size : ℝ) * max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner))
          C.eval ∨
        ApproximatesTwoSided P
          ((1 / 2 : ℝ) ^ ℓ_top + (C.size : ℝ) * max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner))
          ((C.size : ℝ) * max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner))
          C.eval) := by
  classical
  set errIn : ℝ := (C.size : ℝ) * max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner)
  set errTop : ℝ := (1 / 2 : ℝ) ^ ℓ_top + errIn
  have herrIn_nn : 0 ≤ errIn := mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left hδ₀)
  have herrTop_nn : 0 ≤ errTop := add_nonneg (by positivity) herrIn_nn
  have hdeg_le : D₀ ≤ ℓ_top * ℓ_inner ^ (d - h₀ - 1) * D₀ :=
    calc D₀ = 1 * 1 * D₀ := by ring
      _ ≤ ℓ_top * ℓ_inner ^ (d - h₀ - 1) * D₀ :=
        Nat.mul_le_mul_right D₀ (Nat.mul_le_mul hℓt (Nat.one_le_pow _ _ hℓi))
  rcases hsc : stripCompl C C.output with ⟨w₀, flip⟩
  have heval_eq : ∀ x, C.eval x = xor (w₀.evalVal x (C.gateVal x)) flip := fun x ↦ by
    rw [ModPCircuit.eval_def]
    simpa [hsc] using (stripCompl_spec C C.output).1 x
  have hw₀_depth : w₀.depthVal C.gateAltDepth = C.altDepth := by
    rw [ModPCircuit.altDepth_def]
    simpa [hsc] using (stripCompl_spec C C.output).2.1
  have hw₀_not_compl : ∀ k₀, w₀ = .gate k₀ → ∀ w', C.gates k₀ ≠ .compl w' := by
    simpa [hsc] using (stripCompl_spec C C.output).2.2
  have htrivial : ∀ Q : MvPolynomial (Fin n) (ZMod 2), Q.totalDegree ≤ D₀ →
      (∀ x, evalBitString Q x = bitVal (ZMod 2) (w₀.evalVal x (C.gateVal x))) →
      ∃ P : ProbPoly (ZMod 2) n, P.degree ≤ ℓ_top * ℓ_inner ^ (d - h₀ - 1) * D₀ ∧
        ApproximatesTwoSided P errIn errTop C.eval := by
    intro Q hQdeg hQeval
    let Q' := if flip then 1 - Q else Q
    let P := multilinearizeProbPoly (ProbPoly.pure Q')
    have hQ'eval : ∀ y, evalBitString Q' y = bitVal (ZMod 2) (C.eval y) := fun y ↦ by
      rw [heval_eq y]; dsimp only [Q']; split_ifs with hfl
      · rw [evalBitString_sub, evalBitString_one, hQeval y, hfl]
        cases w₀.evalVal y (C.gateVal y) <;> simp [bitVal]
      · have hfl' : flip = false := Bool.eq_false_of_not_eq_true hfl
        rw [hQeval y, hfl', Bool.xor_false]
    refine ⟨P, (degree_multilinearizeProbPoly_le _).trans ?_,
      fun R hR ↦ mem_restrictDegree_multilinearizeProbPoly _ hR,
      fun x _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure hQ'eval herrIn_nn x,
      fun x _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure hQ'eval herrTop_nn x⟩
    rw [ProbPoly.degree_pure]
    refine le_trans ?_ (hQdeg.trans hdeg_le)
    dsimp only [Q']; split_ifs
    · exact totalDegree_one_sub_le Q
    · exact le_rfl
  cases hw₀ : w₀ with
  | const b =>
    obtain ⟨P, hdP, haP⟩ := htrivial (MvPolynomial.C (bitVal (ZMod 2) b)) (by simp)
      (fun x ↦ by cases b <;> simp [hw₀, bitVal])
    exact ⟨P, hdP, Or.inl haP⟩
  | input i =>
    obtain ⟨P, hdP, haP⟩ := htrivial (X i) ((totalDegree_X_le i).trans hD₀)
      (fun x ↦ by simp [hw₀])
    exact ⟨P, hdP, Or.inl haP⟩
  | gate k₀ =>
    subst hw₀
    by_cases hk₀_base : C.gateAltDepth k₀ ≤ h₀
    · have hk₀_size : (1 : ℝ) ≤ (C.size : ℝ) := by
        exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le _) k₀.isLt)
      have hδ₀_le : δ₀ ≤ errIn := by
        calc δ₀ ≤ max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner) := le_max_left _ _
          _ = 1 * max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner) := (one_mul _).symm
          _ ≤ errIn := mul_le_mul_of_nonneg_right hk₀_size (le_max_of_le_left hδ₀)
      have hfn_eq : C.eval = fun x ↦ xor (C.gateVal x k₀) flip := funext fun x ↦ by
        simpa using heval_eq x
      cases hfl : flip with
      | false =>
        have heq : C.eval = fun x ↦ C.gateVal x k₀ := by simpa [hfl] using hfn_eq
        exact ⟨baseP k₀, (hbase_deg k₀ hk₀_base).trans hdeg_le,
          Or.inl (heq ▸ (hbase_app k₀ hk₀_base).mono hδ₀_le
            (hδ₀_le.trans (le_add_of_nonneg_left (by positivity))))⟩
      | true =>
        have heq : C.eval = fun x ↦ !(C.gateVal x k₀) := by simpa [hfl] using hfn_eq
        obtain ⟨Q, hQdeg, hQapp⟩ := approx_compl_gate (hbase_app k₀ hk₀_base)
        exact ⟨Q, (hQdeg.trans (hbase_deg k₀ hk₀_base)).trans hdeg_le,
          Or.inl (heq ▸ hQapp.mono hδ₀_le
            (hδ₀_le.trans (le_add_of_nonneg_left (by positivity))))⟩
    have hk₀_gt : h₀ < C.gateAltDepth k₀ := Nat.lt_of_not_le hk₀_base
    have hk₀_le : C.gateAltDepth k₀ ≤ d := by
      rw [Wire.depthVal_gate] at hw₀_depth
      exact hw₀_depth.le.trans hdepth
    let GC (k : Fin C.size) : Type := (baseP k).dist.support ×
      (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) → GateInputs (C.gates k) → Bool)
    let wGC (k : Fin C.size) (c : GC k) : ℝ :=
      (baseP k).dist c.1.1 *
        (1 / (Fintype.card (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
          GateInputs (C.gates k) → Bool) : ℝ))
    have hwGC_nn : ∀ k c, 0 ≤ wGC k c := fun k c ↦
      mul_nonneg ((baseP k).weight_nonneg c.1.1) (by positivity)
    have hwGC_sum : ∀ k, ∑ c : GC k, wGC k c = 1 := fun k ↦ by
      dsimp only [wGC]
      rw [Fintype.sum_prod_type]
      have hcard_ne : (Fintype.card (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
          GateInputs (C.gates k) → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hinner : ∀ q : (baseP k).dist.support,
          (∑ _r₂ : Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
              GateInputs (C.gates k) → Bool,
            (baseP k).dist q.1 * (1 / (Fintype.card
              (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
                GateInputs (C.gates k) → Bool) : ℝ))) = (baseP k).dist q.1 := fun q ↦ by
        rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hcard_ne]
      simp_rw [hinner]
      exact (sum_attach (baseP k).dist.support (baseP k).dist).trans (baseP k).sum_eq_one
    let R := (k : Fin C.size) → GC k
    let wR (r : R) : ℝ := ∏ k : Fin C.size, wGC k (r k)
    have hwR_nn : ∀ r, 0 ≤ wR r := fun r ↦ prod_nonneg fun k _ ↦ hwGC_nn k (r k)
    have hwR_sum : ∑ r : R, wR r = 1 := by
      dsimp only [wR]; rw [← Fintype.prod_sum (fun k (c : GC k) ↦ wGC k c)]
      exact prod_eq_one fun k _ ↦ hwGC_sum k
    let outPoly (r : R) : MvPolynomial (Fin n) (ZMod 2) :=
      if flip then 1 - layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r k₀
      else layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r k₀
    let P : ProbPoly (ZMod 2) n :=
      multilinearizeProbPoly (ProbPoly.ofFinDist wR hwR_nn hwR_sum outPoly)
    have hP_deg : P.degree ≤ ℓ_top * ℓ_inner ^ (d - h₀ - 1) * D₀ := by
      refine (degree_multilinearizeProbPoly_le _).trans (ProbPoly.degree_ofFinDist_le fun r _ ↦ ?_)
      have htop := totalDegree_layerGatePoly_top hD₀ hℓi hℓt C k₀ baseP hbase_deg hk₀_gt hk₀_le
        (hw₀_not_compl k₀ rfl) r
      dsimp only [outPoly]; split_ifs
      · exact (totalDegree_one_sub_le _).trans htop
      · exact htop
    have hgate_err : ∀ x : BitString n,
        (ProbPoly.ofFinDist wR hwR_nn hwR_sum outPoly).errorProb C.eval x ≤
          errIn +
            (match C.gates k₀ with
            | .sup _ => if C.gateVal x k₀ then (1 / 2 : ℝ) ^ ℓ_top else 0
            | .inf _ => if C.gateVal x k₀ then 0 else (1 / 2 : ℝ) ^ ℓ_top
            | _ => 0) := by
      intro x
      rw [errorProb_eq_prob, ProbPoly.prob_ofFinDist]
      let badOut : Finset R := univ.filter (fun r : R ↦
        evalBitString (layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r k₀) x ≠
          bitVal (ZMod 2) (C.gateVal x k₀))
      have hsub_out : univ.filter (fun r : R ↦
          evalBitString (outPoly r) x ≠ bitVal (ZMod 2) (C.eval x)) ⊆ badOut := by
        intro r hr
        simp only [mem_filter, mem_univ, true_and, badOut] at hr ⊢
        rw [heval_eq x, Wire.evalVal_gate] at hr
        dsimp only [outPoly] at hr; split_ifs at hr with hfl
        · rw [hfl, evalBitString_sub, evalBitString_one] at hr
          cases hkv : C.gateVal x k₀ <;>
            simp only [hkv, bitVal, Bool.true_xor, Bool.false_xor, ↓reduceIte,
              Bool.false_eq_true] at hr ⊢ <;>
            intro h0 <;> rw [h0] at hr <;> exact hr (by decide)
        · have hfl' : flip = false := Bool.eq_false_of_not_eq_true hfl
          simpa [hfl'] using hr
      let localBad (k : Fin C.size) : Finset R := univ.filter (fun r : R ↦
        (∀ j : Fin k.val, evalBitString (layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r
            ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) x =
          bitVal (ZMod 2) (C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) ∧
        evalBitString (layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r k) x ≠
          bitVal (ZMod 2) (C.gateVal x k))
      have hcov : badOut ⊆ (univ.filter (fun k : Fin C.size ↦ k.val ≤
        k₀.val)).biUnion localBad := by
        intro r hr
        have hr' : evalBitString (layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r k₀) x ≠
            bitVal (ZMod 2) (C.gateVal x k₀) := (mem_filter.mp hr).2
        have hex : ∃ m, ∃ hm : m < C.size,
            evalBitString (layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r ⟨m, hm⟩) x ≠
              bitVal (ZMod 2) (C.gateVal x ⟨m, hm⟩) := ⟨k₀.val, k₀.isLt, hr'⟩
        rcases Nat.find_spec hex with ⟨hm_lt, hm_ne⟩
        refine mem_biUnion.mpr ⟨⟨Nat.find hex, hm_lt⟩,
          mem_filter.mpr ⟨mem_univ _, Nat.find_le ⟨k₀.isLt, hr'⟩⟩,
          mem_filter.mpr ⟨mem_univ _, fun j ↦ ?_, hm_ne⟩⟩
        by_contra hne
        exact Nat.find_min hex j.isLt ⟨Nat.lt_trans j.isLt hm_lt, hne⟩
      have hloc_bound : ∀ k : Fin C.size, k.val ≤ k₀.val →
          ∑ r ∈ localBad k, wR r ≤
            if k.val < k₀.val then max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner)
            else
              match C.gates k₀ with
              | .sup _ => if C.gateVal x k₀ then (1 / 2 : ℝ) ^ ℓ_top else 0
              | .inf _ => if C.gateVal x k₀ then 0 else (1 / 2 : ℝ) ^ ℓ_top
              | _ => 0 := by
        intro k hk_le
        let Other := (j : {j : Fin C.size // j ≠ k}) → GC j
        let eR : R ≃ Other × GC k :=
          { toFun := fun r ↦ (fun j ↦ r j.1, r k)
            invFun := fun q j ↦ if h : j = k then h ▸ q.2 else q.1 ⟨j, h⟩
            left_inv := fun r ↦ funext fun j ↦ by
              by_cases h : j = k
              · subst h; simp
              · simp [h]
            right_inv := fun ⟨r', rk⟩ ↦ Prod.ext (funext fun j ↦ by simp [j.2]) (by simp) }
        have hwR_prod : ∀ r' : Other, ∀ rk : GC k,
            wR (eR.symm (r', rk)) =
              (∏ j : {j : Fin C.size // j ≠ k}, wGC j.1 (r' j)) * wGC k rk := fun r' rk ↦ by
          dsimp only [wR]
          rw [← Finset.mul_prod_erase univ _ (mem_univ k), mul_comm]
          congr 1
          · refine Finset.prod_bij (fun j hj ↦ ⟨j, (mem_erase.mp hj).1⟩)
              (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun j _ ↦ ⟨j.1, mem_erase.mpr ⟨j.2, mem_univ _⟩, rfl⟩)
              (fun j hj ↦ by simp [eR, (mem_erase.mp hj).1])
          · simp [eR]
        let badFib (r' : Other) : Finset (GC k) :=
          univ.filter (fun rk ↦ eR.symm (r', rk) ∈ localBad k)
        have hsum_eq : ∑ r ∈ localBad k, wR r =
            ∑ r' : Other, (∏ j : {j : Fin C.size // j ≠ k}, wGC j.1 (r' j)) *
              (∑ rk ∈ badFib r', wGC k rk) := by
          have h1 : ∑ r ∈ localBad k, wR r = ∑ r : R, if r ∈ localBad k then wR r else 0 := by
            rw [← sum_filter]; congr 1; ext r; simp
          rw [h1, Fintype.sum_equiv eR _
            (fun q ↦ if eR.symm q ∈ localBad k then wR (eR.symm q) else 0)
            (fun r ↦ by simp), Fintype.sum_prod_type]
          refine sum_congr rfl fun r' _ ↦ ?_
          rw [← sum_filter, show (univ.filter fun rk : GC k ↦ eR.symm (r', rk) ∈ localBad k) =
            badFib r' from rfl, Finset.mul_sum]
          exact sum_congr rfl fun rk _ ↦ hwR_prod r' rk
        have hother_sum : ∑ r' : Other, ∏ j : {j : Fin C.size // j ≠ k}, wGC j.1 (r' j) = 1 := by
          rw [← Fintype.prod_sum (fun (j : {j : Fin C.size // j ≠ k}) (c : GC j.1) ↦ wGC j.1 c)]
          exact prod_eq_one fun j _ ↦ hwGC_sum j.1
        have hother_nn : ∀ r' : Other, 0 ≤ ∏ j : {j : Fin C.size // j ≠ k}, wGC j.1 (r' j) :=
          fun r' ↦ prod_nonneg fun j _ ↦ hwGC_nn j.1 (r' j)
        have hfib_le : ∀ r' : Other, ∑ rk ∈ badFib r', wGC k rk ≤
            if k.val < k₀.val then max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner)
            else
              match C.gates k₀ with
              | .sup _ => if C.gateVal x k₀ then (1 / 2 : ℝ) ^ ℓ_top else 0
              | .inf _ => if C.gateVal x k₀ then 0 else (1 / 2 : ℝ) ^ ℓ_top
              | _ => 0 := by
          intro r'
          have hbound_nn : (0 : ℝ) ≤ (if k.val < k₀.val then max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner)
              else
                match C.gates k₀ with
                | .sup _ => if C.gateVal x k₀ then (1 / 2 : ℝ) ^ ℓ_top else 0
                | .inf _ => if C.gateVal x k₀ then 0 else (1 / 2 : ℝ) ^ ℓ_top
                | _ => 0) := by
            by_cases hlt : k.val < k₀.val
            · simp only [hlt, ↓reduceIte]; exact le_max_of_le_left hδ₀
            · simp only [hlt, ↓reduceIte]
              cases C.gates k₀ <;> first | exact le_rfl | (split_ifs <;> positivity)
          let q0 : (baseP k).dist.support :=
            ⟨(baseP k).support_nonempty.choose, (baseP k).support_nonempty.choose_spec⟩
          let r0 : R := eR.symm (r', (q0, fun _ _ ↦ false))
          have heq_lt : ∀ rk (j : Fin C.size), j.val < k.val → eR.symm (r', rk) j = r0 j := by
            intro rk j hjk
            have hne : j ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hjk
            simp [eR, r0, hne]
          by_cases hprev : ∀ j : Fin k.val,
              evalBitString (layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP r0
                ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) x =
                bitVal (ZMod 2) (C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
          · by_cases hk_base : C.gateAltDepth k ≤ h₀
            · have hkk₀ : k.val < k₀.val := by
                rcases lt_or_eq_of_le hk_le with hlt | heq
                · exact hlt
                · exfalso; have hkeq : k = k₀ := Fin.ext heq; subst hkeq; exact hk₀_base hk_base
              simp only [hkk₀, ↓reduceIte]
              have hsub_fib : badFib r' ⊆ univ.filter (fun rk : GC k ↦
                  evalBitString rk.1.1 x ≠ bitVal (ZMod 2) (C.gateVal x k)) := by
                intro rk hrk
                simp only [badFib, localBad, mem_filter, mem_univ, true_and] at hrk ⊢
                rw [layerGatePoly_eq] at hrk
                simp only [hk_base, ↓reduceIte] at hrk
                simpa [eR] using hrk.2
              calc ∑ rk ∈ badFib r', wGC k rk
                  ≤ ∑ rk ∈ univ.filter (fun rk : GC k ↦
                      evalBitString rk.1.1 x ≠ bitVal (ZMod 2) (C.gateVal x k)), wGC k rk :=
                    sum_le_sum_of_subset_of_nonneg hsub_fib fun rk _ _ ↦ hwGC_nn k rk
                _ = (baseP k).errorProb (fun y ↦ C.gateVal y k) x := by
                    dsimp only [wGC]; rw [sum_filter, Fintype.sum_prod_type]
                    have hsum_inner : ∀ q : (baseP k).dist.support,
                        (∑ _r₂ : Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
                            GateInputs (C.gates k) → Bool,
                          if evalBitString q.1 x ≠ bitVal (ZMod 2) (C.gateVal x k) then
                            (baseP k).dist q.1 * (1 / (Fintype.card
                              (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
                                GateInputs (C.gates k) → Bool) : ℝ))
                          else 0) =
                        if evalBitString q.1 x ≠ bitVal (ZMod 2) (C.gateVal x k) then
                          (baseP k).dist q.1 else 0 := fun q ↦ by
                      rw [sum_const, card_univ, nsmul_eq_mul]
                      split_ifs
                      · have hpos : (Fintype.card (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
                            GateInputs (C.gates k) → Bool) : ℝ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                        field_simp [hpos]
                      · ring
                    simp_rw [hsum_inner, errorProb_eq_prob, ProbPoly.prob_eq_expect,
                      expect_eq_sum, ← sum_attach (baseP k).dist.support]
                    exact sum_congr rfl fun q _ ↦ by split_ifs <;> ring
                _ ≤ δ₀ := by
                    cases hkv : C.gateVal x k
                    · exact (hbase_app k hk_base).2.1 x hkv
                    · exact (hbase_app k hk_base).2.2 x hkv
                _ ≤ max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner) := le_max_left _ _
            · let wire0 : Wire (Fin n) k.val → MvPolynomial (Fin n) (ZMod 2) :=
                layerWirePoly h₀ ℓ_inner ℓ_top C k₀ baseP r0 (Nat.le_of_lt k.isLt)
              have hwire0 : ∀ w : Wire (Fin n) k.val,
                  evalBitString (wire0 w) x = bitVal (ZMod 2) (w.evalVal x (fun j : Fin k.val ↦
                    C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) := fun w ↦ by
                cases w with
                | const b => cases b <;> simp [wire0, layerWirePoly, bitVal]
                | input i => simp [wire0, layerWirePoly]
                | gate j => simp only [wire0, layerWirePoly, Wire.evalVal_gate]; exact hprev j
              have hstep_r0 : ∀ rk : GC k,
                  layerGatePoly h₀ ℓ_inner ℓ_top C k₀ baseP (eR.symm (r', rk)) k =
                    layerGateStep (C.gates k) wire0 rk.2 := fun rk ↦ by
                rw [layerGatePoly_eq]
                simp only [hk_base, ↓reduceIte, eR, Equiv.coe_fn_symm_mk, ↓reduceDIte]
                refine congrArg (fun f ↦ layerGateStep (C.gates k) f rk.2) (funext fun w ↦ ?_)
                cases w with
                | const _ | input _ => rfl
                | gate j =>
                  simp only [wire0, layerWirePoly]
                  exact layerGatePoly_congr C k₀ baseP (heq_lt rk) _ j.isLt
              have hsub_fib : badFib r' ⊆ univ.filter (fun rk : GC k ↦
                  evalBitString (layerGateStep (C.gates k) wire0 rk.2) x ≠
                    bitVal (ZMod 2) ((C.gates k).evalBool x (fun j : Fin k.val ↦
                      C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩))) := by
                intro rk hrk
                have hbad := (mem_filter.mp (mem_filter.mp hrk).2).2.2
                rw [hstep_r0 rk, ModPCircuit.gateVal_eq] at hbad
                exact mem_filter.mpr ⟨mem_univ _, hbad⟩
              have hsum_fib : ∑ rk ∈ univ.filter (fun rk : GC k ↦
                  evalBitString (layerGateStep (C.gates k) wire0 rk.2) x ≠
                    bitVal (ZMod 2) ((C.gates k).evalBool x (fun j : Fin k.val ↦
                      C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩))), wGC k rk =
                  (#(univ.filter (fun rk2 : Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
                      GateInputs (C.gates k) → Bool ↦
                    evalBitString (layerGateStep (C.gates k) wire0 rk2) x ≠
                      bitVal (ZMod 2) ((C.gates k).evalBool x (fun j : Fin k.val ↦
                        C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)))) : ℝ) /
                    (Fintype.card (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
                      GateInputs (C.gates k) → Bool) : ℝ) := by
                dsimp only [wGC]
                rw [sum_filter, Fintype.sum_prod_type]
                have hite : ∀ (q : (baseP k).dist.support)
                    (rk2 : Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
                      GateInputs (C.gates k) → Bool),
                    (if evalBitString (layerGateStep (C.gates k) wire0 rk2) x ≠
                        bitVal (ZMod 2) ((C.gates k).evalBool x (fun j : Fin k.val ↦
                          C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) then
                      (baseP k).dist q.1 * (1 / (Fintype.card
                        (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
                          GateInputs (C.gates k) → Bool) : ℝ))
                    else 0) =
                    (baseP k).dist q.1 *
                      (if evalBitString (layerGateStep (C.gates k) wire0 rk2) x ≠
                          bitVal (ZMod 2) ((C.gates k).evalBool x (fun j : Fin k.val ↦
                            C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) then
                        1 / (Fintype.card
                          (Fin (if k.val < k₀.val then ℓ_inner else ℓ_top) →
                            GateInputs (C.gates k) → Bool) : ℝ)
                      else 0) := fun q rk2 ↦ by
                  by_cases hcond : evalBitString (layerGateStep (C.gates k) wire0 rk2) x ≠
                      bitVal (ZMod 2) ((C.gates k).evalBool x (fun j : Fin k.val ↦
                        C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) <;> simp [hcond]
                simp_rw [hite, ← Finset.mul_sum]
                have hsum_q : ∑ q : (baseP k).dist.support, (baseP k).dist q.1 = 1 :=
                  (sum_attach (baseP k).dist.support (baseP k).dist).trans (baseP k).sum_eq_one
                rw [← Finset.sum_mul, hsum_q, one_mul, ← sum_filter, sum_const, nsmul_eq_mul,
                  mul_one_div]
              have hstep_b := layerGateStep_fib_bound
                (ℓ := if k.val < k₀.val then ℓ_inner else ℓ_top)
                (C.gates k) wire0 x
                (fun j : Fin k.val ↦ C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) hwire0
              have hfib_le1 : ∑ rk ∈ badFib r', wGC k rk ≤
                  match C.gates k with
                  | .sup _ => if C.gateVal x k then
                      (1 / 2 : ℝ) ^ (if k.val < k₀.val then ℓ_inner else ℓ_top) else 0
                  | .inf _ => if C.gateVal x k then 0 else
                      (1 / 2 : ℝ) ^ (if k.val < k₀.val then ℓ_inner else ℓ_top)
                  | _ => 0 := by
                refine (sum_le_sum_of_subset_of_nonneg hsub_fib fun rk _ _ ↦
                  hwGC_nn k rk).trans ?_
                rw [hsum_fib, hstep_b, ← ModPCircuit.gateVal_eq]
                cases C.gates k <;> exact le_rfl
              rcases lt_or_eq_of_le hk_le with hlt | heq
              · simp only [hlt, ↓reduceIte]
                refine hfib_le1.trans ?_
                cases C.gates k <;> simp only [hlt, ↓reduceIte]
                · exact le_max_of_le_left hδ₀
                · split_ifs
                  · exact le_max_of_le_left hδ₀
                  · exact le_max_right _ _
                · split_ifs
                  · exact le_max_right _ _
                  · exact le_max_of_le_left hδ₀
                · exact le_max_of_le_left hδ₀
              · have hkeq : k = k₀ := Fin.ext heq
                subst hkeq; simp only [lt_self_iff_false, ↓reduceIte] at hfib_le1 ⊢
                exact hfib_le1
          · have hemp : badFib r' = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              intro rk hrk
              have hrk1 := (mem_filter.mp (mem_filter.mp hrk).2).2.1
              apply hprev; intro j; have h1j := hrk1 j
              rwa [layerGatePoly_congr C k₀ baseP (heq_lt rk)
                ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ j.isLt] at h1j
            rw [hemp, sum_empty]; exact hbound_nn
        calc ∑ r ∈ localBad k, wR r
            = ∑ r' : Other, (∏ j : {j : Fin C.size // j ≠ k}, wGC j.1 (r' j)) *
                (∑ rk ∈ badFib r', wGC k rk) := hsum_eq
          _ ≤ ∑ r' : Other, (∏ j : {j : Fin C.size // j ≠ k}, wGC j.1 (r' j)) * _ :=
              sum_le_sum fun r' _ ↦ mul_le_mul_of_nonneg_left (hfib_le r') (hother_nn r')
          _ = (∑ r' : Other, ∏ j : {j : Fin C.size // j ≠ k}, wGC j.1 (r' j)) * _ :=
              (sum_mul _ _ _).symm
          _ = _ := by rw [hother_sum, one_mul]
      have hbiUnion_le : ∀ s : Finset (Fin C.size),
          ∑ r ∈ s.biUnion localBad, wR r ≤ ∑ k ∈ s, ∑ r ∈ localBad k, wR r := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [biUnion_insert, sum_insert ha]
          have hu := sum_union_inter (s₁ := localBad a) (s₂ := t.biUnion localBad) (f := wR)
          have hnn : 0 ≤ ∑ r ∈ localBad a ∩ t.biUnion localBad, wR r :=
            sum_nonneg fun r _ ↦ hwR_nn r
          linarith
      calc ∑ r ∈ univ.filter (fun r : R ↦
            evalBitString (outPoly r) x ≠ bitVal (ZMod 2) (C.eval x)), wR r
          ≤ ∑ r ∈ badOut, wR r := sum_le_sum_of_subset_of_nonneg hsub_out fun r _ _ ↦ hwR_nn r
        _ ≤ ∑ r ∈ (univ.filter (fun k : Fin C.size ↦ k.val ≤ k₀.val)).biUnion localBad, wR r :=
            sum_le_sum_of_subset_of_nonneg hcov fun r _ _ ↦ hwR_nn r
        _ ≤ ∑ k ∈ univ.filter (fun k : Fin C.size ↦ k.val ≤ k₀.val), ∑ r ∈ localBad k, wR r :=
            hbiUnion_le _
        _ ≤ ∑ k ∈ univ.filter (fun k : Fin C.size ↦ k.val ≤ k₀.val),
              (if k.val < k₀.val then max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner)
              else
                match C.gates k₀ with
                | .sup _ => if C.gateVal x k₀ then (1 / 2 : ℝ) ^ ℓ_top else 0
                | .inf _ => if C.gateVal x k₀ then 0 else (1 / 2 : ℝ) ^ ℓ_top
                | _ => 0) := sum_le_sum fun k hk ↦ hloc_bound k (mem_filter.mp hk).2
        _ ≤ errIn +
              (match C.gates k₀ with
              | .sup _ => if C.gateVal x k₀ then (1 / 2 : ℝ) ^ ℓ_top else 0
              | .inf _ => if C.gateVal x k₀ then 0 else (1 / 2 : ℝ) ^ ℓ_top
              | _ => 0) := by
            rw [← add_sum_erase (s := univ.filter (fun k : Fin C.size ↦ k.val ≤ k₀.val)) _
              (mem_filter.mpr ⟨mem_univ k₀, le_rfl⟩)]
            simp only [lt_self_iff_false, ↓reduceIte]
            rw [add_comm]; refine add_le_add ?_ le_rfl
            have hle_in : ∀ k ∈ (univ.filter (fun k : Fin C.size ↦ k.val ≤ k₀.val)).erase k₀,
                (if k.val < k₀.val then max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner)
                else
                  match C.gates k₀ with
                  | .sup _ => if C.gateVal x k₀ then (1 / 2 : ℝ) ^ ℓ_top else 0
                  | .inf _ => if C.gateVal x k₀ then 0 else (1 / 2 : ℝ) ^ ℓ_top
                  | _ => 0) = max δ₀ ((1 / 2 : ℝ) ^ ℓ_inner) := fun k hk ↦ by
              have hne : k ≠ k₀ := (mem_erase.mp hk).1
              have hle : k.val ≤ k₀.val := (mem_filter.mp (mem_erase.mp hk).2).2
              have hlt : k.val < k₀.val := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
              simp [hlt]
            rw [sum_congr rfl hle_in, sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (le_max_of_le_left hδ₀)
            exact_mod_cast (card_le_univ _).trans (by simp)
    have hP_mlin : ∀ Q ∈ P.dist.support, Q ∈ restrictDegree (Fin n) (ZMod 2) 1 :=
      fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ
    cases hgk₀ : C.gates k₀ with
    | compl w' => exact absurd hgk₀ (hw₀_not_compl k₀ rfl w')
    | modP s =>
      refine ⟨P, hP_deg, Or.inl ⟨hP_mlin, fun x _ ↦ ?_, fun x _ ↦ ?_⟩⟩
      · rw [errorProb_multilinearizeProbPoly]; exact (hgate_err x).trans (by simp [hgk₀])
      · rw [errorProb_multilinearizeProbPoly]
        exact (hgate_err x).trans (by
          simp only [hgk₀, add_zero, errTop]
          linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ℓ_top by positivity])
    | sup s =>
      by_cases hfl : flip = false
      · refine ⟨P, hP_deg, Or.inl ⟨hP_mlin, fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
        · have hkv : C.gateVal x k₀ = false := by
            have := heval_eq x; rw [Wire.evalVal_gate, hfl, Bool.xor_false] at this
            rw [← this, hx]
          rw [errorProb_multilinearizeProbPoly]; exact (hgate_err x).trans (by simp [hgk₀, hkv])
        · have hkv : C.gateVal x k₀ = true := by
            have := heval_eq x; rw [Wire.evalVal_gate, hfl, Bool.xor_false] at this
            rw [← this, hx]
          rw [errorProb_multilinearizeProbPoly]
          exact (hgate_err x).trans (by simp [hgk₀, hkv, errTop, add_comm])
      · have hfl_t : flip = true := Bool.eq_true_of_not_eq_false hfl
        refine ⟨P, hP_deg, Or.inr ⟨hP_mlin, fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
        · have hkv : C.gateVal x k₀ = true := by
            have := heval_eq x; rw [Wire.evalVal_gate, hfl_t, Bool.xor_true] at this
            cases hk : C.gateVal x k₀ <;> simp_all
          rw [errorProb_multilinearizeProbPoly]
          exact (hgate_err x).trans (by simp [hgk₀, hkv, errTop, add_comm])
        · have hkv : C.gateVal x k₀ = false := by
            have := heval_eq x; rw [Wire.evalVal_gate, hfl_t, Bool.xor_true] at this
            cases hk : C.gateVal x k₀ <;> simp_all
          rw [errorProb_multilinearizeProbPoly]; exact (hgate_err x).trans (by simp [hgk₀, hkv])
    | inf s =>
      by_cases hfl : flip = false
      · refine ⟨P, hP_deg, Or.inr ⟨hP_mlin, fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
        · have hkv : C.gateVal x k₀ = false := by
            have := heval_eq x; rw [Wire.evalVal_gate, hfl, Bool.xor_false] at this
            rw [← this, hx]
          rw [errorProb_multilinearizeProbPoly]
          exact (hgate_err x).trans (by simp [hgk₀, hkv, errTop, add_comm])
        · have hkv : C.gateVal x k₀ = true := by
            have := heval_eq x; rw [Wire.evalVal_gate, hfl, Bool.xor_false] at this
            rw [← this, hx]
          rw [errorProb_multilinearizeProbPoly]; exact (hgate_err x).trans (by simp [hgk₀, hkv])
      · have hfl_t : flip = true := Bool.eq_true_of_not_eq_false hfl
        refine ⟨P, hP_deg, Or.inl ⟨hP_mlin, fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
        · have hkv : C.gateVal x k₀ = true := by
            have := heval_eq x; rw [Wire.evalVal_gate, hfl_t, Bool.xor_true] at this
            cases hk : C.gateVal x k₀ <;> simp_all
          rw [errorProb_multilinearizeProbPoly]; exact (hgate_err x).trans (by simp [hgk₀, hkv])
        · have hkv : C.gateVal x k₀ = false := by
            have := heval_eq x; rw [Wire.evalVal_gate, hfl_t, Bool.xor_true] at this
            cases hk : C.gateVal x k₀ <;> simp_all
          rw [errorProb_multilinearizeProbPoly]
          exact (hgate_err x).trans (by simp [hgk₀, hkv, errTop, add_comm])

/-- **Corollary 15.** There exist absolute constants `C₀, K > 0` such that for every depth-`d`
(`d ≥ 1`), size-`s` (`s ≥ 2`) `AC⁰[⊕]` circuit `C` and every `c ≥ 1`,
`min (pdeg_{1/10, 1/s^c}(C)) (pdeg_{1/s^c, 1/10}(C)) ≤ C₀ * (K * c * log₂ s)^(d - 1)`. -/
theorem corollary15 : ∃ (C₀ K : ℝ), 0 < C₀ ∧ 0 < K ∧
    ∀ {n d : ℕ} (_hd : 1 ≤ d) (C : AC0ParityCircuit n),
      C.altDepth ≤ d → 2 ≤ C.size → ∀ {c : ℝ}, 1 ≤ c →
        (min (twoSidedProbDegree (1 / 10) (1 / (C.size : ℝ) ^ c) C.eval)
          (twoSidedProbDegree (1 / (C.size : ℝ) ^ c) (1 / 10) C.eval) : ℝ) ≤
          C₀ * (K * c * Real.logb 2 (C.size : ℝ)) ^ (d - 1) := by
  refine ⟨5, 8, by norm_num, by norm_num, ?_⟩
  intro n d hd C hdepth hsize c hc
  set s : ℝ := (C.size : ℝ)
  have hs2 : 2 ≤ s := by dsimp only [s]; exact_mod_cast hsize
  have hs_pos : 0 < s := by linarith
  have hlogs : 1 ≤ Real.logb 2 s := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hs2
  let baseQ (k : Fin C.size) : MvPolynomial (Fin n) (ZMod 2) :=
    match (stripComplGate C k).1 with
    | .const b => MvPolynomial.C (bitVal (ZMod 2) (xor b (stripComplGate C k).2))
    | .input i => if (stripComplGate C k).2 then 1 - X i else X i
    | .gate _ => 0
  let baseP (k : Fin C.size) : ProbPoly (ZMod 2) n :=
    multilinearizeProbPoly (ProbPoly.pure (baseQ k))
  have hbase_deg : ∀ k : Fin C.size, C.gateAltDepth k ≤ 0 → (baseP k).degree ≤ 1 := fun k _ ↦ by
    refine (degree_multilinearizeProbPoly_le _).trans ?_
    rw [ProbPoly.degree_pure]; dsimp only [baseQ]
    cases (stripComplGate C k).1 with
    | const _ => simp
    | input i =>
      split_ifs
      · exact (totalDegree_one_sub_le _).trans (totalDegree_X_le i)
      · exact totalDegree_X_le i
    | gate _ => simp
  have hbase_app : ∀ k : Fin C.size, C.gateAltDepth k ≤ 0 →
      ApproximatesTwoSided (baseP k) 0 0 (fun x ↦ C.gateVal x k) := fun k hk0 ↦ by
    have hsp := stripComplGate_spec C k
    have hexact : ∀ x : BitString n,
        evalBitString (baseQ k) x = bitVal (ZMod 2) (C.gateVal x k) := by
      intro x; rw [hsp.1 x]; dsimp only [baseQ]
      cases hw : (stripComplGate C k).1 with
      | const b => simp [evalBitString_C]
      | input i =>
        simp only [Wire.evalVal_input]
        cases hxi : x i <;> cases (stripComplGate C k).2 <;> simp [hxi, bitVal]
      | gate k₁ =>
        exfalso
        have hdp := hsp.2.1; rw [hw, Wire.depthVal_gate] at hdp
        have hnc := hsp.2.2 k₁ hw
        rw [ModPCircuit.gateAltDepth_eq] at hdp
        cases hgk₁ : C.gates k₁ with
        | compl w' => exact hnc w' hgk₁
        | inf _ => rw [hgk₁, ModPGate.altDepthVal_inf] at hdp; omega
        | sup _ => rw [hgk₁, ModPGate.altDepthVal_sup] at hdp; omega
        | modP _ => rw [hgk₁, ModPGate.altDepthVal_modP] at hdp; omega
    exact ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ,
      fun x _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure hexact le_rfl x,
      fun x _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure hexact le_rfl x⟩
  set ℓ_in : ℕ := Nat.ceil (Real.logb 2 (20 * s ^ (c + 1)))
  have hsc_ge : 2 ≤ s ^ c := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hs2 (by norm_num)
      _ ≤ s ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hc
  have hsc1 : s ^ (c + 1) = s ^ c * s := by rw [Real.rpow_add hs_pos, Real.rpow_one]
  have h20_gt : 2 < 20 * s ^ (c + 1) := by rw [hsc1]; nlinarith
  have hlog_in_pos : 0 < Real.logb 2 (20 * s ^ (c + 1)) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hℓi : 1 ≤ ℓ_in := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; exact not_le.mpr hlog_in_pos (Nat.ceil_eq_zero.mp h0))
  have hhalf_le : (1 / 2 : ℝ) ^ ℓ_in ≤ 1 / (20 * s ^ (c + 1)) := by
    have h := half_pow_ceil_logb_le (show (0 : ℝ) < 1 / (20 * s ^ (c + 1)) by positivity)
    rwa [one_div_one_div] at h
  have herrIn_le : s * max 0 ((1 / 2 : ℝ) ^ ℓ_in) ≤ 1 / (20 * s ^ c) := by
    rw [max_eq_right (by positivity)]
    calc s * (1 / 2 : ℝ) ^ ℓ_in ≤ s * (1 / (20 * s ^ (c + 1))) :=
          mul_le_mul_of_nonneg_left hhalf_le hs_pos.le
      _ = 1 / (20 * s ^ c) := by rw [hsc1]; field_simp [hs_pos.ne']
  have herrIn_sc : s * max 0 ((1 / 2 : ℝ) ^ ℓ_in) ≤ 1 / s ^ c :=
    herrIn_le.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
  have herrTop_le : (1 / 2 : ℝ) ^ 5 + s * max 0 ((1 / 2 : ℝ) ^ ℓ_in) ≤ 1 / 10 := by
    have h1 : 1 / (20 * s ^ c) ≤ 1 / 40 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num at *
    linarith
  obtain ⟨P, hPdeg, hPapp⟩ := approx_circuit_top_layers (h₀ := 0) (D₀ := 1)
    (by omega) le_rfl C hdepth baseP le_rfl hbase_deg hbase_app hℓi (show 1 ≤ 5 by norm_num)
  have hmin_le : (min (twoSidedProbDegree (1 / 10) (1 / s ^ c) C.eval)
      (twoSidedProbDegree (1 / s ^ c) (1 / 10) C.eval) : ℝ) ≤ (5 * ℓ_in ^ (d - 1) : ℕ) := by
    have hdeg' : P.degree ≤ 5 * ℓ_in ^ (d - 1) := by simpa using hPdeg
    rcases hPapp with h1 | h2
    · exact_mod_cast (min_le_right _ _).trans
        (twoSidedProbDegree_le_of_approximates hdeg' (h1.mono herrIn_sc herrTop_le))
    · exact_mod_cast (min_le_left _ _).trans
        (twoSidedProbDegree_le_of_approximates hdeg' (h2.mono herrTop_le herrIn_sc))
  have hℓin_ub : (ℓ_in : ℝ) ≤ 8 * c * Real.logb 2 s := by
    have hlog_eq : Real.logb 2 (20 * s ^ (c + 1)) = Real.logb 2 20 + (c + 1) * Real.logb 2 s := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hs_pos]
    have hlog20 : Real.logb 2 20 ≤ 5 := by
      have h5 : (5 : ℝ) = Real.logb 2 32 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num,
          Real.logb_rpow (by norm_num) (by norm_num)]
      rw [h5]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    have hlt := Nat.ceil_lt_add_one hlog_in_pos.le
    have hclogs : 1 ≤ c * Real.logb 2 s := by nlinarith
    nlinarith
  calc (min (twoSidedProbDegree (1 / 10) (1 / s ^ c) C.eval)
        (twoSidedProbDegree (1 / s ^ c) (1 / 10) C.eval) : ℝ)
      ≤ (5 * ℓ_in ^ (d - 1) : ℕ) := hmin_le
    _ = 5 * (ℓ_in : ℝ) ^ (d - 1) := by push_cast; ring
    _ ≤ 5 * (8 * c * Real.logb 2 s) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓin_ub _) (by norm_num)

end Papers.lipics_ccc_2019_23
