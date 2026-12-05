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

public import Papers.lipics_ccc_2019_23.SwitchingHelpers
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2019_23.OneSidedApprox

/-!
# Section 3.2 (Part 2): Depth-2 `AC⁰[⊕]` Simplification under Balanced Restrictions (Lemma 24)

Formalizes Lemma 24 of Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms: a
depth-2 `AC⁰[⊕]` circuit of size at most `s` simplifies under a balanced random restriction
`R_{p,bal}^n` to a function of two-sided probabilistic degree at most `10 log₂ s` with error
`1 / s²`, except with probability `< 1 / (10 s)`.

## Main results

* `lemma24`: probabilistic-degree simplification for depth-2 `AC⁰[⊕]` circuits under `R_{p,bal}^n`.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset MvPolynomial PaperLib.BooleanCube BooleanCircuit Computability.RazborovYaoKleene
open Cslib (BitString BooleanFunction DecisionTree)
open Cslib.BitString (PartialAssignment bitVal)
open Cslib.Logic.PL

/-! ### Lemma 24: Simplification of depth-2 `AC⁰[⊕]` circuits under balanced random restrictions -/

private def goodFirstStep {n : ℕ} (C' : AC0ParityCircuit n) (t₁ : ℕ)
    (ρ₁ : PartialAssignment (Fin n)) : Prop :=
  ∀ j : Fin C'.size, C'.gateAltDepth j ≤ 1 → (∀ w', C'.gates j ≠ .compl w') →
    (∀ ws, C'.gates j ≠ .modP ws) → DecisionTree.complexity (fun x ↦ C'.gateVal (ρ₁.fill x) j) < t₁

private def isParWire {n : ℕ} (C' : AC0ParityCircuit n) (w : Wire (Fin n) C'.size) : Bool :=
  match (stripCompl C' w).1 with
  | .gate j => match C'.gates j with | .sup _ | .inf _ => false | _ => true
  | _ => true

private lemma finset_inf_eq_not_sup_not {α : Type*} (s : Finset α) (f : α → Bool) :
    s.inf f = !(s.sup fun a ↦ !(f a)) := by
  rw [Bool.eq_iff_iff]; cases hs : s.sup (fun a ↦ !(f a))
  · rw [Bool.not_false]; refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    rw [← top_eq_true, Finset.inf_eq_top_iff]; intro a ha
    have hle : (!(f a)) ≤ s.sup (fun a ↦ !(f a)) := Finset.le_sup (f := fun a ↦ !(f a)) ha
    rw [hs] at hle; revert hle; cases f a <;> decide
  · rw [Bool.not_true]; refine ⟨fun hinf ↦ ?_, fun h ↦ by cases h⟩
    rcases (finset_sup_bool_eq_true s _).mp hs with ⟨a, ha, hfa⟩
    have := (finset_inf_bool_eq_true s f).mp hinf a ha; simp [this] at hfa

private lemma evalBitString_bind₁_extendFreeL_fill {n m : ℕ}
    (ρ : PartialAssignment (Fin n)) (hρ : #ρ.free = m)
    (Q : MvPolynomial (Fin n) (ZMod 2)) (y : BitString m) :
    evalBitString (MvPolynomial.bind₁ (fun i : Fin n ↦ match ρ i with
        | some b => MvPolynomial.C (bitVal (ZMod 2) b)
        | none => if hi : i ∈ ρ.free then MvPolynomial.X ((freeEquivL ρ hρ).symm ⟨i, hi⟩) else 0) Q)
      y = evalBitString Q (ρ.fill (extendFreeL ρ hρ y)) := by
  induction Q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp only [map_add, evalBitString_add, ihp, ihq]
  | mul_X _ i ih =>
    simp only [map_mul, MvPolynomial.bind₁_X_right, evalBitString_mul, ih]
    congr 1; cases hri : ρ i with
    | some b => simp [PartialAssignment.fill, hri, evalBitString_C]
    | none =>
      have hi : i ∈ ρ.free := PartialAssignment.mem_free.mpr hri
      simp [hi, PartialAssignment.fill, hri, extendFreeL_of_mem ρ hρ y hi, evalBitString_X]

private lemma depth_zero_wires_of_le_one {n : ℕ} (C' : AC0ParityCircuit n) (j : Fin C'.size)
    (ws : Finset (Wire (Fin n) j.val))
    (hjd : ws.sup (fun u ↦ u.depthVal fun i ↦ C'.gateAltDepth ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) +
      1 ≤ 1) :
    ∀ w ∈ ws, w.depthVal (fun i ↦ C'.gateAltDepth ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) = 0 := by
  intro w hw; have := Finset.le_sup (f := fun u : Wire (Fin n) j.val ↦
    u.depthVal (fun i ↦ C'.gateAltDepth ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩)) hw; omega

private lemma depth_le_one_wires_of_le_two {n : ℕ} (C' : AC0ParityCircuit n) (k₀ : Fin C'.size)
    (ws : Finset (Wire (Fin n) k₀.val))
    (hjd : ws.sup (fun u ↦ u.depthVal fun j ↦ C'.gateAltDepth ⟨j.val,
      Nat.lt_trans j.isLt k₀.isLt⟩) + 1 ≤ 2) :
    ∀ w ∈ ws, (w.castLE k₀.isLt.le).depthVal C'.gateAltDepth ≤ 1 := by
  intro w hw; have hle := Finset.le_sup (f := fun u : Wire (Fin n) k₀.val ↦
    u.depthVal (fun j ↦ C'.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) hw
  rw [Wire.depthVal_castLE]
  change w.depthVal (fun j ↦ C'.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩) ≤ 1; omega

private lemma orGateDNF_lt {n : ℕ} (C : AC0ParityCircuit n) (j : Fin C.size)
    (ws : Finset (Wire (Fin n) j.val))
    (hws : ∀ w ∈ ws, w.depthVal (fun i ↦ C.gateAltDepth ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) = 0) :
    ∃ F : DNF (Fin n), (∀ t ∈ F, t.length ≤ 1 ∧ (t.map Prod.fst).Nodup) ∧
      ∀ x, DNF.eval x F = ws.sup fun w ↦ w.evalVal x (fun i ↦ C.gateVal x
        ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) := by
  obtain ⟨F, hF1, hF2⟩ := orGateDNF_spec C (ws.image (Wire.castLE j.isLt.le)) fun u hu ↦ by
    rcases mem_image.mp hu with ⟨w, hw, rfl⟩; rw [Wire.depthVal_castLE]; exact hws w hw
  refine ⟨F, hF1, fun x ↦ ?_⟩; rw [hF2 x, Finset.sup_image]
  congr 1; funext w; simp only [Function.comp_def, Wire.evalVal_castLE]; rfl

private lemma andGateDNF_lt {n : ℕ} (C : AC0ParityCircuit n) (j : Fin C.size)
    (ws : Finset (Wire (Fin n) j.val))
    (hws : ∀ w ∈ ws, w.depthVal (fun i ↦ C.gateAltDepth ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) = 0) :
    ∃ F : DNF (Fin n), (∀ t ∈ F, t.length ≤ 1 ∧ (t.map Prod.fst).Nodup) ∧
      ∀ x, (!(DNF.eval x F)) = ws.inf fun w ↦ w.evalVal x (fun i ↦ C.gateVal x
        ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) := by
  obtain ⟨F, hF1, hF2⟩ := andGateDNF_spec C (ws.image (Wire.castLE j.isLt.le)) fun u hu ↦ by
    rcases mem_image.mp hu with ⟨w, hw, rfl⟩; rw [Wire.depthVal_castLE]; exact hws w hw
  refine ⟨F, hF1, fun x ↦ ?_⟩; have hx := hF2 x; rw [hx, Finset.inf_image]
  congr 1; funext w; simp only [Function.comp_def, Wire.evalVal_castLE]; rfl

private lemma lemma24_step1 {n s ℓ₁ t₁ : ℕ} (hn : 2 ^ 60 ≤ n) (hns : n ^ 2 ≤ s)
    (C' : AC0ParityCircuit n) (hC'sz : C'.size ≤ s) (hℓ₁_le : (ℓ₁ : ℝ) ≤ (n : ℝ) / 10)
    (heven₁ : Even (n - ℓ₁)) (ht₁ : t₁ = Nat.ceil (4.6 * Real.logb 2 (s : ℝ))) :
    balancedWithFreeProb n ℓ₁ (fun ρ₁ ↦ ¬ goodFirstStep C' t₁ ρ₁) ≤ 1 / (20 * (s : ℝ)) := by
  classical
  have hn1 : 1 ≤ n := by have : 2 ^ 60 ≤ n := hn; omega
  have hs_ge : (2 : ℝ) ^ (120 : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast le_trans (by calc (2 : ℕ) ^ 120 = (2 ^ 60) ^ 2 := by norm_num
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2) hns
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge
  let G : Finset (Fin C'.size) := univ.filter fun j ↦
    C'.gateAltDepth j ≤ 1 ∧ (∀ w', C'.gates j ≠ .compl w') ∧ (∀ ws, C'.gates j ≠ .modP ws)
  have hsub : balancedWithFreeProb n ℓ₁ (fun ρ₁ ↦ ¬ goodFirstStep C' t₁ ρ₁) ≤
      balancedWithFreeProb n ℓ₁ (fun ρ₁ ↦ ∃ j ∈ G,
        t₁ ≤ DecisionTree.complexity (fun x ↦ C'.gateVal (ρ₁.fill x) j)) :=
    balancedWithFreeProb_mono fun ρ₁ _ hnot ↦ by
      simp only [goodFirstStep, not_forall, not_lt] at hnot
      rcases hnot with ⟨j, hj1, hjc, hjm, hcomp⟩
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj1, hjc, hjm⟩, hcomp⟩
  have hp₁_nn : 0 ≤ (ℓ₁ : ℝ) / (n : ℝ) := by positivity
  have hp₁_le : (ℓ₁ : ℝ) / (n : ℝ) ≤ 1 / 10 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]; linarith
  have hfl_p₁ : Nat.floor (((ℓ₁ : ℝ) / (n : ℝ)) * (n : ℝ)) = ℓ₁ := by
    rw [div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Nat.floor_natCast]
  have hterm : ∀ j ∈ G, balancedWithFreeProb n ℓ₁ (fun ρ₁ ↦
        t₁ ≤ DecisionTree.complexity (fun x ↦ C'.gateVal (ρ₁.fill x) j)) ≤
      2 * Real.sqrt (n : ℝ) * (7 / 10 : ℝ) ^ t₁ := fun j hj ↦ by
    rcases mem_filter.mp hj with ⟨_, hj1, hjc, hjm⟩
    have hrun : ∀ (F : DNF (Fin n)), (∀ t ∈ F, t.length ≤ 1) → (∀ t ∈ F, (t.map Prod.fst).Nodup) →
        (∀ ρ₁ : PartialAssignment (Fin n),
          DecisionTree.complexity (fun x ↦ C'.gateVal (ρ₁.fill x) j) =
          DecisionTree.complexity (fun x ↦ DNF.eval (ρ₁.fill x) F)) →
        balancedWithFreeProb n ℓ₁ (fun ρ₁ ↦ t₁ ≤
          DecisionTree.complexity (fun x ↦ C'.gateVal (ρ₁.fill x) j)) ≤
          2 * Real.sqrt (n : ℝ) * (7 / 10 : ℝ) ^ t₁ := fun F hlen hnd hcmp ↦ by
      have hcor := corollary23_dnf (t :=
        t₁) hn1 le_rfl hlen hnd hp₁_nn (by linarith) (by rwa [hfl_p₁])
      rw [hfl_p₁] at hcor
      have hcor' : balancedWithFreeProb n ℓ₁ (fun ρ₁ ↦ t₁ ≤ DecisionTree.complexity
          (fun x ↦ C'.gateVal (ρ₁.fill x) j)) ≤ 2 * Real.sqrt (n : ℝ) *
          (7 * ((ℓ₁ : ℝ) / (n : ℝ)) * (1 : ℕ)) ^ t₁ := by simpa [hcmp] using hcor
      refine hcor'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ t₁)
        (by positivity))
      simp only [Nat.cast_one, mul_one]; linarith
    cases hgj : C'.gates j with
    | compl w' => exact absurd hgj (hjc w')
    | modP ws => exact absurd hgj (hjm ws)
    | sup ws =>
      rw [ModPCircuit.gateAltDepth_eq, hgj, ModPGate.altDepthVal_sup] at hj1
      obtain ⟨F, hF1, hF2⟩ := orGateDNF_lt C' j ws (depth_zero_wires_of_le_one C' j ws hj1)
      exact hrun F (fun t ht ↦ (hF1 t ht).1) (fun t ht ↦ (hF1 t ht).2) fun ρ₁ ↦ by
        congr 1; ext x; rw [hF2 (ρ₁.fill x), ModPCircuit.gateVal_eq, hgj, ModPGate.evalBool_sup]
    | inf ws =>
      rw [ModPCircuit.gateAltDepth_eq, hgj, ModPGate.altDepthVal_inf] at hj1
      obtain ⟨F, hF1, hF2⟩ := andGateDNF_lt C' j ws (depth_zero_wires_of_le_one C' j ws hj1)
      exact hrun F (fun t ht ↦ (hF1 t ht).1) (fun t ht ↦ (hF1 t ht).2) fun ρ₁ ↦ by
        have heq : (fun x ↦ C'.gateVal (ρ₁.fill x) j) = fun x ↦ !(DNF.eval (ρ₁.fill x) F) := by
          ext x; rw [ModPCircuit.gateVal_eq, hgj, ModPGate.evalBool_inf, ← hF2 (ρ₁.fill x)]
        rw [heq, complexity_not]
  have hpow : (7 / 10 : ℝ) ^ t₁ ≤ (s : ℝ) ^ (-2.3 : ℝ) := by
    have hlogs_nn : 0 ≤ Real.logb 2 (s : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
    rw [ht₁, show (4.6 : ℝ) * Real.logb 2 (s : ℝ) = 2 * (2.3 * Real.logb 2 (s : ℝ)) by ring]
    exact (seven_tenths_pow_ceil_le (by positivity)).trans (le_of_eq (half_rpow_mul_logb hs_pos))
  have hsqrt : Real.sqrt (n : ℝ) ≤ (s : ℝ) ^ (0.25 : ℝ) := by
    have h4 : (Real.sqrt (n : ℝ)) ^ 4 ≤ ((s : ℝ) ^ (0.25 : ℝ)) ^ 4 := by
      have hns_r : (n : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hns
      calc (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        _ ≤ (s : ℝ) := hns_r
        _ = ((s : ℝ) ^ (0.25 : ℝ)) ^ 4 := by rw [← Real.rpow_mul_natCast hs_pos.le 0.25 4]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have hsum_le : balancedWithFreeProb n ℓ₁ (fun ρ₁ ↦ ¬ goodFirstStep C' t₁ ρ₁) ≤
      (s : ℝ) * (2 * (s : ℝ) ^ (0.25 : ℝ) * (s : ℝ) ^ (-2.3 : ℝ)) := by
    refine hsub.trans ((balancedWithFreeProb_bUnion_le G _).trans ?_)
    calc ∑ j ∈ G, balancedWithFreeProb n ℓ₁ _ ≤
      ∑ _j ∈ G, 2 * Real.sqrt (n : ℝ) * (7 / 10 : ℝ) ^ t₁ :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ _j ∈ G, 2 * (s : ℝ) ^ (0.25 : ℝ) * (s : ℝ) ^ (-2.3 : ℝ) := Finset.sum_le_sum fun _ _ ↦
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hpow
            (pow_nonneg (by norm_num) _) (by positivity)
      _ = (#G : ℝ) * (2 * (s : ℝ) ^ (0.25 : ℝ) * (s : ℝ) ^ (-2.3 : ℝ)) := by simp
      _ ≤ (s : ℝ) * (2 * (s : ℝ) ^ (0.25 : ℝ) * (s : ℝ) ^ (-2.3 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by norm_num)
            (Real.rpow_nonneg hs_pos.le _)) (Real.rpow_nonneg hs_pos.le _))
          exact_mod_cast (card_le_univ _).trans (by simpa using hC'sz)
  have hs05 : (40 : ℝ) ≤ (s : ℝ) ^ (0.05 : ℝ) := by
    have h64 : (40 : ℝ) ≤ ((2 : ℝ) ^ (120 : ℝ)) ^ (0.05 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    exact h64.trans (Real.rpow_le_rpow (by positivity) hs_ge (by norm_num))
  have hcomb : (s : ℝ) * (2 * (s : ℝ) ^ (0.25 : ℝ) * (s : ℝ) ^ (-2.3 : ℝ)) =
    2 * (s : ℝ) ^ (-1.05 : ℝ) := by
    calc (s : ℝ) * (2 * (s : ℝ) ^ (0.25 : ℝ) * (s : ℝ) ^ (-2.3 : ℝ))
        = 2 * ((s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ (0.25 : ℝ) * (s : ℝ) ^ (-2.3 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 2 * (s : ℝ) ^ (-1.05 : ℝ) := by
        rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]; congr 2; norm_num
  have hfin : 2 * (s : ℝ) ^ (-1.05 : ℝ) ≤ 1 / (20 * (s : ℝ)) := by
    have hmul : (s : ℝ) ^ (-1.05 : ℝ) * (s : ℝ) ^ (0.05 : ℝ) = (s : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hs_pos]; congr 1; norm_num
    have h1 : (s : ℝ) ^ (-1.05 : ℝ) * 40 ≤ (s : ℝ) ^ (-1 : ℝ) :=
      (mul_le_mul_of_nonneg_left hs05 (Real.rpow_nonneg hs_pos.le _)).trans hmul.le
    rw [Real.rpow_neg_one] at h1; rw [le_div_iff₀ (by positivity)]
    calc 2 * (s : ℝ) ^ (-1.05 : ℝ) * (20 * (s : ℝ))
        = (s : ℝ) ^ (-1.05 : ℝ) * 40 * (s : ℝ) := by ring
      _ ≤ (s : ℝ)⁻¹ * (s : ℝ) := mul_le_mul_of_nonneg_right h1 hs_pos.le
      _ = 1 := inv_mul_cancel₀ hs_pos.ne'
  exact hsum_le.trans (hcomb ▸ hfin)

private lemma poly_of_depth_le_one_wire {n ℓ₁ k : ℕ} (hk : 1 ≤ k)
    (C' : AC0ParityCircuit n) (w : Wire (Fin n) C'.size) (hw : w.depthVal C'.gateAltDepth ≤ 1)
    (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁)
    (hgood : ∀ j : Fin C'.size, C'.gateAltDepth j ≤ 1 → (∀ w', C'.gates j ≠ .compl w') →
      (∀ ws, C'.gates j ≠ .modP ws) →
        DecisionTree.complexity (fun x ↦ C'.gateVal (ρ₁.fill x) j) ≤ k) :
    ∃ Qw : MvPolynomial (Fin ℓ₁) (ZMod 2), Qw.totalDegree ≤ k ∧ ∀ y : BitString ℓ₁,
      evalBitString Qw y = bitVal (ZMod 2) (w.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
        (C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)))) := by
  have hspec := stripCompl_spec C' w
  have hdep : (stripCompl C' w).1.depthVal C'.gateAltDepth ≤ 1 := by rw [hspec.2.1]; exact hw
  have hbase : ∃ Q₀ : MvPolynomial (Fin ℓ₁) (ZMod 2), Q₀.totalDegree ≤ k ∧ ∀ y : BitString ℓ₁,
      evalBitString Q₀ y = bitVal (ZMod 2) ((stripCompl C' w).1.evalVal
        (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) (C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)))) := by
    cases hsc : (stripCompl C' w).1 with
    | const b => exact ⟨MvPolynomial.C (bitVal (ZMod 2) b), by simp, fun _ ↦ by simp⟩
    | input i =>
      let Q : MvPolynomial (Fin ℓ₁) (ZMod 2) :=
        match ρ₁ i with
        | some b => MvPolynomial.C (bitVal (ZMod 2) b)
        | none =>
          if hi : i ∈ ρ₁.free then MvPolynomial.X ((freeEquivL ρ₁ hρ₁).symm ⟨i, hi⟩) else 0
      refine ⟨Q, ?_, fun y ↦ ?_⟩
      · dsimp only [Q]
        cases ρ₁ i with
        | some _ => simp
        | none => split_ifs <;> simp [hk]
      · dsimp only [Q]
        cases hri : ρ₁ i with
        | some b => simp [PartialAssignment.fill, hri]
        | none =>
          have hi : i ∈ ρ₁.free := PartialAssignment.mem_free.mpr hri
          simp [hi, PartialAssignment.fill, hri, extendFreeL_of_mem ρ₁ hρ₁ y hi]
    | gate j =>
      have hnc := hspec.2.2 j hsc; rw [hsc, Wire.depthVal_gate] at hdep
      cases hgj : C'.gates j with
      | compl w' => exact absurd hgj (hnc w')
      | modP ws =>
        rw [ModPCircuit.gateAltDepth_eq, hgj, ModPGate.altDepthVal_modP] at hdep
        obtain ⟨Qpar, hQpdeg, hQpev⟩ := parityGateToPoly_lt C' j ws
          (depth_zero_wires_of_le_one C' j ws hdep)
        let f : Fin n → MvPolynomial (Fin ℓ₁) (ZMod 2) := fun i ↦ match ρ₁ i with
          | some b => MvPolynomial.C (bitVal (ZMod 2) b)
          | none => if hi : i ∈ ρ₁.free then MvPolynomial.X ((freeEquivL ρ₁ hρ₁).symm ⟨i,
            hi⟩) else 0
        refine ⟨MvPolynomial.bind₁ f Qpar, (totalDegree_bind₁_le f Qpar fun i ↦ ?_).trans
            (hQpdeg.trans hk), fun y ↦ ?_⟩
        · dsimp only [f]; cases ρ₁ i with | some _ => simp | none => dsimp only; split_ifs <;> simp
        · rw [evalBitString_bind₁_extendFreeL_fill ρ₁ hρ₁, hQpev, Wire.evalVal_gate,
            ModPCircuit.gateVal_eq, hgj, ModPGate.evalBool_modP]
      | sup _ | inf _ =>
        have hcomp : DecisionTree.complexity
            (fun y : BitString ℓ₁ ↦ C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) j) ≤ k :=
          (complexity_comp_extendFreeL_le ρ₁ hρ₁ (fun x ↦ C'.gateVal x j)).trans
            (hgood j hdep hnc (fun ws h ↦ by rw [hgj] at h; cases h))
        obtain ⟨Q, _, hQdeg, hQev⟩ := exists_multilinear_poly_of_complexity_le hcomp
        exact ⟨Q, hQdeg, fun y ↦ by simpa using hQev y⟩
  obtain ⟨Q₀, hQ₀deg, hQ₀ev⟩ := hbase
  refine ⟨if (stripCompl C' w).2 then 1 - Q₀ else Q₀,
    by split_ifs; exacts [(totalDegree_one_sub_le Q₀).trans hQ₀deg, hQ₀deg], fun y ↦ ?_⟩
  rw [hspec.1 (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))]; by_cases hfl : (stripCompl C' w).2 = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfl h), evalBitString_sub, evalBitString_one, hQ₀ev y,
    hfl]
    cases (stripCompl C' w).1.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
      (C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))) <;> simp [bitVal]
  · have hfl' := Bool.eq_false_of_not_eq_true hfl
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfl), hQ₀ev y, hfl', Bool.xor_false]

private lemma evalBitString_bind₁_composeBalL {n ℓ₁ : ℕ} (ρ₁ : PartialAssignment (Fin n))
    (hρ₁ : #ρ₁.free = ℓ₁) (ρ₂ : PartialAssignment (Fin ℓ₁))
    (Q : MvPolynomial (Fin ℓ₁) (ZMod 2)) (x : BitString n) :
    evalBitString (MvPolynomial.bind₁ (fun j : Fin ℓ₁ ↦ match ρ₂ j with
      | some b => MvPolynomial.C (bitVal (ZMod 2) b)
      | none => MvPolynomial.X (freeEquivL ρ₁ hρ₁ j).1) Q) x =
      evalBitString Q (ρ₂.fill fun j ↦ x (freeEquivL ρ₁ hρ₁ j).1) := by
  induction Q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp only [map_add, evalBitString_add, ihp, ihq]
  | mul_X _ j ih =>
    simp only [map_mul, MvPolynomial.bind₁_X_right, evalBitString_mul, ih]
    congr 1; cases h2j : ρ₂ j <;> simp [PartialAssignment.fill, h2j, evalBitString_X,
      evalBitString_C]

private lemma logb_ge_120_of_ge_pow120 {s : ℕ} (hs_ge : (2 : ℝ) ^ (120 : ℝ) ≤ (s : ℝ)) :
    (0 : ℝ) < (s : ℝ) ∧ (120 : ℝ) ≤ Real.logb 2 (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge
  have hlogs_ge : (120 : ℝ) ≤ Real.logb 2 (s : ℝ) := by
    have h120 : (120 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (120 : ℝ)) :=
      (Real.logb_rpow (by norm_num) (by norm_num)).symm
    rw [h120]; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hs_ge
  exact ⟨hs_pos, hlogs_ge⟩

private lemma lemma24_step2_modP {n s ℓ₁ t₁ : ℕ} (hs_ge : (2 : ℝ) ^ (120 : ℝ) ≤ (s : ℝ))
    (C' : AC0ParityCircuit n) (k₀ : Fin C'.size) (ws : Finset (Wire (Fin n) k₀.val))
    (hk₀_gate : C'.gates k₀ = .modP ws)
    (hws_dep : ∀ w ∈ ws, (w.castLE k₀.isLt.le).depthVal C'.gateAltDepth ≤ 1)
    (ht₁ : t₁ = Nat.ceil (4.6 * Real.logb 2 (s : ℝ)))
    (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁) (hgood : goodFirstStep C' t₁ ρ₁)
    (flip : Bool) (hC'ev : ∀ x, C'.eval x = xor (C'.gateVal x k₀) flip)
    (ρ₂ : PartialAssignment (Fin ℓ₁)) :
    (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
      (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) : ℝ) ≤ 10 * Real.logb 2 (s : ℝ) := by
  have hlogs_ge : (120 : ℝ) ≤ Real.logb 2 (s : ℝ) := (logb_ge_120_of_ge_pow120 hs_ge).2
  have ht₁_ge : 552 ≤ t₁ := by
    rw [ht₁]; exact nat_le_ceil_of_le (show (552 : ℝ) ≤ 4.6 * Real.logb 2 (s : ℝ) by linarith)
  have hgood' : ∀ j : Fin C'.size, C'.gateAltDepth j ≤ 1 → (∀ w', C'.gates j ≠ .compl w') →
      (∀ ws', C'.gates j ≠ .modP ws') →
      DecisionTree.complexity (fun x ↦ C'.gateVal (ρ₁.fill x) j) ≤ t₁ - 1 :=
    fun j h1 h2 h3 ↦ Nat.le_sub_one_of_lt (hgood j h1 h2 h3)
  have hw_poly : ∀ w ∈ ws, ∃ Qw : MvPolynomial (Fin ℓ₁) (ZMod 2), Qw.totalDegree ≤ t₁ - 1 ∧
      ∀ y : BitString ℓ₁, evalBitString Qw y = bitVal (ZMod 2)
        (w.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) (fun j ↦
          C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) :=
    fun w hw ↦ by
      obtain ⟨Qw, hdeg, hev⟩ := poly_of_depth_le_one_wire (by omega : 1 ≤ t₁ - 1) C'
        (w.castLE k₀.isLt.le) (hws_dep w hw) ρ₁ hρ₁ hgood'
      exact ⟨Qw, hdeg, fun y ↦ by rw [hev y, Wire.evalVal_castLE]; rfl⟩
  choose Qw hQw_deg hQw_ev using fun (w : ws) ↦ hw_poly w.1 w.2
  let Qsum : MvPolynomial (Fin ℓ₁) (ZMod 2) := ∑ w : ws, Qw w
  let Q₀ : MvPolynomial (Fin ℓ₁) (ZMod 2) := if flip then 1 - Qsum else Qsum
  have hQ₀_deg : Q₀.totalDegree ≤ t₁ - 1 := by
    have hsum_deg := (totalDegree_finsetSum (univ : Finset ws) Qw).trans
      (Finset.sup_le fun w _ ↦ hQw_deg w)
    dsimp only [Q₀]; split_ifs; exacts [(totalDegree_one_sub_le Qsum).trans hsum_deg, hsum_deg]
  have hQ₀_ev : ∀ y : BitString ℓ₁,
      evalBitString Q₀ y = bitVal (ZMod 2) (C'.eval (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))) := fun y ↦ by
    have hsum_ev : evalBitString Qsum y =
        bitVal (ZMod 2) (C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) k₀) := by
      rw [ModPCircuit.gateVal_eq, hk₀_gate, ModPGate.evalBool_modP]; dsimp only [Qsum]
      rw [evalBitString_sum]
      have hsum_z2 : (∑ w : ws, evalBitString (Qw w) y) =
          ((ws.filter fun w ↦ w.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) (fun j ↦
            C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩) =
            true).card : ZMod 2) := by
        rw [← Finset.sum_boole, ← Finset.sum_coe_sort ws]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hQw_ev w y]
        cases w.1.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) (fun j ↦
          C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩) <;>
          simp [bitVal]
      rw [hsum_z2]; by_cases hmod : (ws.filter fun w ↦ w.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
          (fun j ↦ C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) ⟨j.val,
            Nat.lt_trans j.isLt k₀.isLt⟩) = true).card % 2 = 0
      · simp [hmod, (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hmod), bitVal]
      · simp [hmod, zmod2_natCast_eq_one_of_mod_ne_zero hmod, bitVal]
    rw [hC'ev]; by_cases hfl : flip = true
    · dsimp only [Q₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfl h), evalBitString_sub,
        evalBitString_one, hsum_ev, hfl]
      cases C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) k₀ <;> simp [bitVal]
    · have hfl' := Bool.eq_false_of_not_eq_true hfl
      dsimp only [Q₀]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfl), hsum_ev, hfl',
        Bool.xor_false]
  let g : Fin ℓ₁ → MvPolynomial (Fin n) (ZMod 2) := fun j ↦ match ρ₂ j with
    | some b => MvPolynomial.C (bitVal (ZMod 2) b) | none => MvPolynomial.X (freeEquivL ρ₁ hρ₁ j).1
  let R := MvPolynomial.bind₁ g Q₀; let P := multilinearizeProbPoly (ProbPoly.pure R)
  have hPdeg : P.degree ≤ t₁ - 1 := by
    refine (degree_multilinearizeProbPoly_le _).trans ?_; rw [ProbPoly.degree_pure]
    refine (totalDegree_bind₁_le g Q₀ fun j ↦ ?_).trans hQ₀_deg; dsimp only [g]
    cases ρ₂ j with | some _ => simp | none => exact MvPolynomial.totalDegree_X_le _
  have hPev : ∀ x : BitString n,
      evalBitString R x = bitVal (ZMod 2) (C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) := fun x ↦ by
    rw [composeBalL_fill, ← hQ₀_ev]; exact evalBitString_bind₁_composeBalL ρ₁ hρ₁ ρ₂ Q₀ x
  have hPapp : ApproximatesTwoSided P (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
      (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) :=
    ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ,
      fun x _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure hPev (by positivity) x,
      fun x _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure hPev (by positivity) x⟩
  have ht₁_lt : ((t₁ - 1 : ℕ) : ℝ) < 4.6 * Real.logb 2 (s : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 4.6 * Real.logb 2 (s : ℝ) by positivity)
    rw [← ht₁] at hceil; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hdeg_r : (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
      (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) : ℝ) ≤ ((t₁ - 1 : ℕ) : ℝ) := by
    exact_mod_cast twoSidedProbDegree_le_of_approximates hPdeg hPapp
  linarith

private lemma lemma24_step2_par_approx {n s : ℕ} (hs_pos : 0 < (s : ℝ))
    (C' : AC0ParityCircuit n) (k₀ : Fin C'.size) (ws_par : Finset (Wire (Fin n) k₀.val))
    (negTop : Bool) (hws : ∀ w ∈ ws_par, (w.castLE k₀.isLt.le).depthVal C'.gateAltDepth ≤ 1)
    (hpar : ∀ w ∈ ws_par, isParWire C' (w.castLE k₀.isLt.le) = true) :
    ∃ P_par : ProbPoly (ZMod 2) n, P_par.degree ≤ Nat.ceil (Real.logb 2 ((s : ℝ) ^ 2)) ∧
      ApproximatesTwoSided P_par 0 (1 / (s : ℝ) ^ 2) (fun x ↦ ws_par.sup fun w ↦
        xor (w.evalVal x (fun j ↦ C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) negTop) := by
  classical
  have hpar_poly : ∀ w ∈ ws_par, ∃ Lw : MvPolynomial (Fin n) (ZMod 2), Lw.totalDegree ≤ 1 ∧
      ∀ x : BitString n, evalBitString Lw x = bitVal (ZMod 2)
        (xor (w.evalVal x (fun j ↦ C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) negTop) := by
    intro w hw; have hpar_w := hpar w hw; have hspec := stripCompl_spec C' (w.castLE k₀.isLt.le)
    have hdep : (stripCompl C' (w.castLE k₀.isLt.le)).1.depthVal C'.gateAltDepth ≤ 1 := by
      rw [hspec.2.1]; exact hws w hw
    have hbase : ∃ L₀ : MvPolynomial (Fin n) (ZMod 2), L₀.totalDegree ≤ 1 ∧
        ∀ x : BitString n, evalBitString L₀ x = bitVal (ZMod 2)
          ((stripCompl C' (w.castLE k₀.isLt.le)).1.evalVal x (C'.gateVal x)) := by
      cases hsc : (stripCompl C' (w.castLE k₀.isLt.le)).1 with
      | const b => exact ⟨MvPolynomial.C (bitVal (ZMod 2) b), by simp, fun _ ↦ by simp⟩
      | input i => exact ⟨MvPolynomial.X i, MvPolynomial.totalDegree_X_le i, fun _ ↦ by simp⟩
      | gate j =>
        have hnc := hspec.2.2 j hsc; rw [hsc, Wire.depthVal_gate] at hdep
        dsimp only [isParWire] at hpar_w; rw [hsc] at hpar_w; dsimp only at hpar_w
        cases hgj : C'.gates j with
        | compl w' => exact absurd hgj (hnc w')
        | sup _ => rw [hgj] at hpar_w; cases hpar_w
        | inf _ => rw [hgj] at hpar_w; cases hpar_w
        | modP ws' =>
          rw [ModPCircuit.gateAltDepth_eq, hgj, ModPGate.altDepthVal_modP] at hdep
          obtain ⟨Qpar, hQpdeg, hQpev⟩ := parityGateToPoly_lt C' j ws'
            (depth_zero_wires_of_le_one C' j ws' hdep)
          exact ⟨Qpar, hQpdeg, fun x ↦ by
            rw [hQpev x, ← ModPGate.evalBool_modP, ← hgj, ← ModPCircuit.gateVal_eq]; rfl⟩
    obtain ⟨L₀, hL₀deg, hL₀ev⟩ := hbase
    let flAll := xor (stripCompl C' (w.castLE k₀.isLt.le)).2 negTop
    refine ⟨if flAll then 1 - L₀ else L₀,
      by split_ifs; exacts [(totalDegree_one_sub_le L₀).trans hL₀deg, hL₀deg], fun x ↦ ?_⟩
    have hw_eq : w.evalVal x (fun j ↦ C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩) =
        (w.castLE k₀.isLt.le).evalVal x (C'.gateVal x) := by rw [Wire.evalVal_castLE]; rfl
    rw [hw_eq, hspec.1 x, Bool.xor_assoc]; by_cases hfl : flAll = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfl h), evalBitString_sub, evalBitString_one, hL₀ev x]
      change 1 - bitVal (ZMod 2) _ = bitVal (ZMod 2) (xor _ flAll); rw [hfl]
      cases (stripCompl C' (w.castLE k₀.isLt.le)).1.evalVal x (C'.gateVal x) <;> simp [bitVal]
    · have hfl' := Bool.eq_false_of_not_eq_true hfl
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfl), hL₀ev x]
      change bitVal (ZMod 2) _ = bitVal (ZMod 2) (xor _ flAll); rw [hfl', Bool.xor_false]
  choose Lw hLw_deg hLw_ev using fun (w : ws_par) ↦ hpar_poly w.1 w.2
  let e := Fintype.equivFin ws_par
  let P_base (i : Fin (Fintype.card ws_par)) : ProbPoly (ZMod 2) n :=
    multilinearizeProbPoly (ProbPoly.pure (Lw (e.symm i)))
  have hε_pos : (0 : ℝ) < 1 / (s : ℝ) ^ 2 := by positivity
  obtain ⟨P_par, hP_par_deg, hP_par_app⟩ := approx_or_gate (Pg := P_base) (D := 1) (δ := 0) hε_pos
    (fun i ↦ (degree_multilinearizeProbPoly_le _).trans
      (by rw [ProbPoly.degree_pure]; exact hLw_deg _))
    (fun i ↦ ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ,
      fun x _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure (hLw_ev (e.symm i)) le_rfl x,
      fun x _ ↦ by
        rw [errorProb_multilinearizeProbPoly]
        exact ProbPoly.approximates_pure (hLw_ev (e.symm i)) le_rfl x⟩)
  have hP_par_eq : (fun x : BitString n ↦ orFun (Fintype.card ws_par) fun i ↦
      xor ((e.symm i).1.evalVal x (fun j ↦ C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩))
        negTop) = fun x ↦ ws_par.sup fun w ↦
      xor (w.evalVal x (fun j ↦ C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) negTop := by
    ext x; rw [Bool.eq_iff_iff, orFun_eq_true_iff, finset_sup_bool_eq_true]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(e.symm i).1, (e.symm i).2, hi⟩,
      fun ⟨w, hw, hwv⟩ ↦ ⟨e ⟨w, hw⟩, by simpa using hwv⟩⟩
  rw [hP_par_eq, mul_zero, zero_add] at hP_par_app
  exact ⟨P_par, by simpa using hP_par_deg, hP_par_app⟩

private lemma lemma24_step2_dnf_build {n ℓ₁ k : ℕ} (C' : AC0ParityCircuit n) (k₀ : Fin C'.size)
    (ws_dnf : Finset (Wire (Fin n) k₀.val)) (negTop : Bool)
    (hws : ∀ w ∈ ws_dnf, (w.castLE k₀.isLt.le).depthVal C'.gateAltDepth ≤ 1)
    (hnpar : ∀ w ∈ ws_dnf, isParWire C' (w.castLE k₀.isLt.le) = false)
    (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁)
    (hgood' : ∀ j : Fin C'.size, C'.gateAltDepth j ≤ 1 → (∀ w', C'.gates j ≠ .compl w') →
      (∀ ws', C'.gates j ≠ .modP ws') →
        DecisionTree.complexity (fun x ↦ C'.gateVal (ρ₁.fill x) j) ≤ k) :
    ∃ F : DNF (Fin ℓ₁), (∀ t ∈ F, t.length ≤ k ∧ (t.map Prod.fst).Nodup) ∧
      ∀ y : BitString ℓ₁, DNF.eval y F = ws_dnf.sup fun w ↦
        xor (w.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
          (fun j ↦ C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
            ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) negTop := by
  classical
  have hdnf_tree : ∀ w ∈ ws_dnf, ∃ Fw : DNF (Fin ℓ₁),
      (∀ t ∈ Fw, t.length ≤ k ∧ (t.map Prod.fst).Nodup) ∧
      ∀ y : BitString ℓ₁, DNF.eval y Fw = xor (w.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
        (fun j ↦ C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
          ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) negTop := by
    intro w hw; have hnot_par := hnpar w hw; have hspec := stripCompl_spec C' (w.castLE k₀.isLt.le)
    have hdep : (stripCompl C' (w.castLE k₀.isLt.le)).1.depthVal C'.gateAltDepth ≤ 1 := by
      rw [hspec.2.1]; exact hws w hw
    cases hsc : (stripCompl C' (w.castLE k₀.isLt.le)).1 with
    | const _ => dsimp only [isParWire] at hnot_par; rw [hsc] at hnot_par; cases hnot_par
    | input _ => dsimp only [isParWire] at hnot_par; rw [hsc] at hnot_par; cases hnot_par
    | gate j =>
      have hnc := hspec.2.2 j hsc; rw [hsc, Wire.depthVal_gate] at hdep
      have hnot_mod : ∀ ws', C'.gates j ≠ .modP ws' := fun ws' h ↦ by
        dsimp only [isParWire] at hnot_par; rw [hsc] at hnot_par; dsimp only at hnot_par
        rw [h] at hnot_par; cases hnot_par
      have hcomp_ℓ₁ := (complexity_comp_extendFreeL_le ρ₁ hρ₁ (fun x ↦ C'.gateVal x j)).trans
        (hgood' j hdep hnc hnot_mod)
      have hcomp_fl : DecisionTree.complexity (fun y : BitString ℓ₁ ↦ xor (w.evalVal
          (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) (fun i ↦ C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
            ⟨i.val, Nat.lt_trans i.isLt k₀.isLt⟩)) negTop) ≤ k := by
        have hfn : (fun y : BitString ℓ₁ ↦ xor (w.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
            (fun i ↦ C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
              ⟨i.val, Nat.lt_trans i.isLt k₀.isLt⟩)) negTop) = fun y ↦ xor
            (C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) j)
            (xor (stripCompl C' (w.castLE k₀.isLt.le)).2 negTop) := by
          ext y
          have hw_eq : w.evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) (fun i ↦ C'.gateVal
              (ρ₁.fill (extendFreeL ρ₁ hρ₁ y)) ⟨i.val, Nat.lt_trans i.isLt k₀.isLt⟩) =
              (w.castLE k₀.isLt.le).evalVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))
                (C'.gateVal (ρ₁.fill (extendFreeL ρ₁ hρ₁ y))) := by rw [Wire.evalVal_castLE]; rfl
          rw [hw_eq, hspec.1 _, hsc, Wire.evalVal_gate, Bool.xor_assoc]
        rw [hfn]; cases xor (stripCompl C' (w.castLE k₀.isLt.le)).2 negTop
        · simpa using hcomp_ℓ₁
        · simpa [complexity_not] using hcomp_ℓ₁
      obtain ⟨tr, htr_comp, htr_dep⟩ := DecisionTree.complexity_le_iff.mp hcomp_fl
      have htr_spec := decisionTreeToDNF_spec tr
      exact ⟨decisionTreeToDNF tr, fun t ht ↦ ⟨(htr_spec.1 t ht).1.trans htr_dep,
        (htr_spec.1 t ht).2⟩,
        fun y ↦ by rw [htr_spec.2 y, htr_comp y]⟩
  choose Fw hFw_mem hFw_ev using fun (w : ws_dnf) ↦ hdnf_tree w.1 w.2
  refine ⟨(ws_dnf.attach.toList.map Fw).flatten, fun t ht ↦ ?_, fun y ↦ ?_⟩
  · simp only [List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_attach,
      true_and, Subtype.exists] at ht
    rcases ht with ⟨_, ⟨w, hw, rfl⟩, htw⟩; exact hFw_mem ⟨w, hw⟩ t htw
  · rw [Bool.eq_iff_iff, dnf_eval_eq_true_iff, finset_sup_bool_eq_true]
    simp only [List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_attach,
      true_and, Subtype.exists]
    exact ⟨fun ⟨t, ⟨_, ⟨w, hw, rfl⟩, htw⟩, htev⟩ ↦
        ⟨w, hw, by rw [← hFw_ev ⟨w, hw⟩ y, dnf_eval_eq_true_iff]; exact ⟨t, htw, htev⟩⟩,
      fun ⟨w, hw, hwv⟩ ↦ by
        rw [← hFw_ev ⟨w, hw⟩ y, dnf_eval_eq_true_iff] at hwv
        rcases hwv with ⟨t, htw, htev⟩; exact ⟨t, ⟨Fw ⟨w, hw⟩, ⟨w, hw, rfl⟩, htw⟩, htev⟩⟩

private lemma lemma24_step2_sup_inf {n s ℓ₁ ℓ t₁ t₂ : ℕ} (hs_ge : (2 : ℝ) ^ (120 : ℝ) ≤ (s : ℝ))
    (hns : n ^ 2 ≤ s) (hℓ₁_pos : 1 ≤ ℓ₁) (hℓ₁n : ℓ₁ ≤ n) (_hℓ : ℓ ≤ ℓ₁) (heven₂ : Even (ℓ₁ - ℓ))
    (hp₂ : (ℓ : ℝ) / (ℓ₁ : ℝ) ≤ 1 / (10 * ((t₁ - 1 : ℕ) : ℝ)))
    (C' : AC0ParityCircuit n) (k₀ : Fin C'.size) (ws : Finset (Wire (Fin n) k₀.val))
    (negTop flip' : Bool)
    (hws_dep : ∀ w ∈ ws, (w.castLE k₀.isLt.le).depthVal C'.gateAltDepth ≤ 1)
    (hC'ev : ∀ x, C'.eval x = xor (ws.sup fun w ↦ xor (w.evalVal x (fun j ↦ C'.gateVal x ⟨j.val,
        Nat.lt_trans j.isLt k₀.isLt⟩)) negTop) flip')
    (ht₁ : t₁ = Nat.ceil (4.6 * Real.logb 2 (s : ℝ)))
    (ht₂ : t₂ = Nat.ceil (5 * Real.logb 2 (s : ℝ)))
    (ρ₁ : PartialAssignment (Fin n)) (hρ₁ : #ρ₁.free = ℓ₁) (hgood : goodFirstStep C' t₁ ρ₁) :
    balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ 10 * Real.logb 2 (s : ℝ) < (twoSidedProbDegree
      (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
      (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) : ℝ)) < 1 / (20 * (s : ℝ)) := by
  classical
  obtain ⟨hs_pos, hlogs_ge⟩ := logb_ge_120_of_ge_pow120 hs_ge
  have ht₁_ge : 552 ≤ t₁ := by
    rw [ht₁]; exact nat_le_ceil_of_le (show (552 : ℝ) ≤ 4.6 * Real.logb 2 (s : ℝ) by linarith)
  have ht₂_ge : 600 ≤ t₂ := by
    rw [ht₂]; exact nat_le_ceil_of_le (show (600 : ℝ) ≤ 5 * Real.logb 2 (s : ℝ) by linarith)
  have hk_ge1 : 1 ≤ t₁ - 1 := by omega
  let ws_par := ws.filter fun w ↦ isParWire C' (w.castLE k₀.isLt.le)
  let ws_dnf := ws.filter fun w ↦ !(isParWire C' (w.castLE k₀.isLt.le))
  let g_par : BooleanFunction n := fun x ↦ ws_par.sup fun w ↦ xor (w.evalVal x (fun j ↦
    C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) negTop
  let g_dnf : BooleanFunction n := fun x ↦ ws_dnf.sup fun w ↦ xor (w.evalVal x (fun j ↦
    C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) negTop
  have hsplit_sup : ∀ x : BitString n, (ws.sup fun w ↦ xor (w.evalVal x (fun j ↦
      C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) negTop) = (g_par x || g_dnf x) :=
        fun x ↦ by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, finset_sup_bool_eq_true, finset_sup_bool_eq_true,
      finset_sup_bool_eq_true]
    constructor
    · rintro ⟨w, hw, hwv⟩
      by_cases hp : isParWire C' (w.castLE k₀.isLt.le) = true
      · left; exact ⟨w, mem_filter.mpr ⟨hw, hp⟩, hwv⟩
      · right; exact ⟨w, mem_filter.mpr ⟨hw, by simp [Bool.eq_false_of_not_eq_true hp]⟩, hwv⟩
    · rintro (⟨w, hw, hwv⟩ | ⟨w, hw, hwv⟩) <;> exact ⟨w, (mem_filter.mp hw).1, hwv⟩
  obtain ⟨P_par, hP_par_deg, hP_par_app⟩ := lemma24_step2_par_approx hs_pos C' k₀ ws_par negTop
    (fun w hw ↦ hws_dep w (mem_filter.mp hw).1) (fun w hw ↦ (mem_filter.mp hw).2)
  obtain ⟨F, hF_mem, hF_ev⟩ := lemma24_step2_dnf_build C' k₀ ws_dnf negTop
    (fun w hw ↦ hws_dep w (mem_filter.mp hw).1)
    (fun w hw ↦ by have := (mem_filter.mp hw).2; simpa using this) ρ₁ hρ₁
    (fun j h1 h2 h3 ↦ Nat.le_sub_one_of_lt (hgood j h1 h2 h3))
  have hfl_p₂ : Nat.floor (((ℓ : ℝ) / (ℓ₁ : ℝ)) * (ℓ₁ : ℝ)) = ℓ := by
    rw [div_mul_cancel₀ _ (by positivity : (ℓ₁ : ℝ) ≠ 0), Nat.floor_natCast]
  have hcor23 := corollary23_dnf hℓ₁_pos hk_ge1 (F := F) (t := t₂)
    (fun t ht ↦ (hF_mem t ht).1) (fun t ht ↦ (hF_mem t ht).2) (by positivity) hp₂ (by rwa [hfl_p₂])
  rw [hfl_p₂] at hcor23
  have hε_pos : (0 : ℝ) < 1 / (s : ℝ) ^ 2 := by positivity
  have hbad_sub : balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ 10 * Real.logb 2 (s : ℝ) <
      (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) : ℝ)) ≤
      balancedWithFreeProb ℓ₁ ℓ
        (fun ρ₂ ↦ t₂ ≤ DecisionTree.complexity fun y ↦ DNF.eval (ρ₂.fill y) F) := by
    refine balancedWithFreeProb_mono fun ρ₂ _ hgt ↦ ?_; by_contra! hlt
    obtain ⟨R₂₀, _, hR₂₀_deg, hR₂₀_ev⟩ :=
      exists_multilinear_poly_of_complexity_le (Nat.le_sub_one_of_lt hlt)
    let R₂ : MvPolynomial (Fin n) (ZMod 2) :=
      MvPolynomial.rename (fun j ↦ (freeEquivL ρ₁ hρ₁ j).1) R₂₀
    let ρ := composeBalL ρ₁ hρ₁ ρ₂
    have hR₂_ev : ∀ x : BitString n, evalBitString R₂ x = bitVal (ZMod 2) (g_dnf (ρ.fill x)) :=
      fun x ↦ by
      dsimp only [g_dnf]
      rw [composeBalL_fill, ← hF_ev, ← hR₂₀_ev]
      exact evalBitString_rename_local (fun j ↦ (freeEquivL ρ₁ hρ₁ j).1) R₂₀ x
    obtain ⟨P, hP_deg, hP_app⟩ :=
      probPoly_or_det hε_pos.le (approximates_restrictProbPoly ρ hP_par_app) hR₂_ev
    have hC'_comb : (fun x : BitString n ↦ g_par (ρ.fill x) || g_dnf (ρ.fill x)) =
        fun x ↦ xor (C'.eval (ρ.fill x)) flip' := by
      ext x; rw [← hsplit_sup (ρ.fill x), hC'ev (ρ.fill x)]
      generalize ws.sup (fun w ↦ xor (w.evalVal (ρ.fill x) (fun j ↦ C'.gateVal (ρ.fill x)
        ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) negTop) = b
      cases b <;> cases flip' <;> rfl
    have hdeg_raw : twoSidedProbDegree 0 (1 / (s : ℝ) ^ 2)
      (fun x ↦ xor (C'.eval (ρ.fill x)) flip') ≤
        Nat.ceil (Real.logb 2 ((s : ℝ) ^ 2)) + (t₂ - 1) :=
      twoSidedProbDegree_le_of_approximates (hP_deg.trans (Nat.add_le_add
        ((degree_restrictProbPoly_le ρ P_par).trans hP_par_deg)
        ((MvPolynomial.totalDegree_rename_le _ R₂₀).trans hR₂₀_deg)))
        (by
          have hP_app' : ApproximatesTwoSided P 0 (1 / (s : ℝ) ^ 2)
              (fun x ↦ g_par (ρ.fill x) || g_dnf (ρ.fill x)) := hP_app
          rwa [hC'_comb] at hP_app')
    have hdeg_flip : twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun x ↦ C'.eval (ρ.fill x)) ≤ Nat.ceil (Real.logb 2 ((s : ℝ) ^ 2)) + (t₂ - 1) := by
      have hanti := twoSidedProbDegree_antitone le_rfl hε_pos.le hε_pos.le le_rfl
        (fun x ↦ xor (C'.eval (ρ.fill x)) flip')
      cases flip'
      · simpa using hanti.trans hdeg_raw
      · have hnot : (fun x ↦ xor (C'.eval (ρ.fill x)) true) = (fun x ↦ !(C'.eval (ρ.fill x))) := by
          ext x; cases C'.eval (ρ.fill x) <;> rfl
        rw [hnot, twoSidedProbDegree_not hε_pos.le hε_pos.le] at hanti; exact hanti.trans hdeg_raw
    have hceil1 : (Nat.ceil (Real.logb 2 ((s : ℝ) ^ 2)) : ℝ) < 2 * Real.logb 2 (s : ℝ) + 1 := by
      rw [show Real.logb 2 ((s : ℝ) ^ 2) = 2 * Real.logb 2 (s : ℝ) by
        rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hs_pos]; push_cast; ring]
      exact Nat.ceil_lt_add_one (by positivity)
    have hceil2 : ((t₂ - 1 : ℕ) : ℝ) < 5 * Real.logb 2 (s : ℝ) := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ 5 * Real.logb 2 (s : ℝ) by positivity)
      rw [← ht₂] at h; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have hdeg_real : (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun x ↦ C'.eval (ρ.fill x)) : ℝ) ≤
        (Nat.ceil (Real.logb 2 ((s : ℝ) ^ 2)) : ℝ) + ((t₂ - 1 : ℕ) : ℝ) := by
          exact_mod_cast hdeg_flip
    linarith
  have hbase_le : 7 * ((ℓ : ℝ) / (ℓ₁ : ℝ)) * ((t₁ - 1 : ℕ) : ℝ) ≤ 7 / 10 := by
    have hk_pos : (0 : ℝ) < ((t₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hk_ge1
    calc 7 * ((ℓ : ℝ) / (ℓ₁ : ℝ)) * ((t₁ - 1 : ℕ) : ℝ)
        ≤ 7 * (1 / (10 * ((t₁ - 1 : ℕ) : ℝ))) * ((t₁ - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₂ (by norm_num)) hk_pos.le
      _ = 7 / 10 := by field_simp [hk_pos.ne']
  have hpow : (7 / 10 : ℝ) ^ t₂ ≤ (s : ℝ) ^ (-2.5 : ℝ) := by
    rw [ht₂, show (5 : ℝ) * Real.logb 2 (s : ℝ) = 2 * (2.5 * Real.logb 2 (s : ℝ)) by ring]
    exact (seven_tenths_pow_ceil_le (by positivity)).trans (le_of_eq (half_rpow_mul_logb hs_pos))
  have hsqrt : Real.sqrt (ℓ₁ : ℝ) ≤ (s : ℝ) ^ (0.25 : ℝ) := by
    have h4 : (Real.sqrt (ℓ₁ : ℝ)) ^ 4 ≤ ((s : ℝ) ^ (0.25 : ℝ)) ^ 4 := by
      have hℓ₁_r : (ℓ₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓ₁n
      have hns_r : (n : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hns
      calc (Real.sqrt (ℓ₁ : ℝ)) ^ 4 = ((Real.sqrt (ℓ₁ : ℝ)) ^ 2) ^ 2 := by ring
        _ = (ℓ₁ : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg ℓ₁)]
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ₁_r 2
        _ ≤ (s : ℝ) := hns_r
        _ = ((s : ℝ) ^ (0.25 : ℝ)) ^ 4 := by rw [← Real.rpow_mul_natCast hs_pos.le 0.25 4]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have hprod_lt : 2 * Real.sqrt (ℓ₁ : ℝ) * (7 * ((ℓ : ℝ) / (ℓ₁ : ℝ)) * ((t₁ - 1 : ℕ) : ℝ)) ^ t₂ <
      1 / (20 * (s : ℝ)) := by
    have h1 : 2 * Real.sqrt (ℓ₁ : ℝ) * (7 * ((ℓ : ℝ) / (ℓ₁ : ℝ)) * ((t₁ - 1 : ℕ) : ℝ)) ^ t₂ ≤
        2 * (s : ℝ) ^ (0.25 : ℝ) * (s : ℝ) ^ (-2.5 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
        ((pow_le_pow_left₀ (by positivity) hbase_le t₂).trans hpow) (by positivity) (by positivity)
    have h2 : 2 * (s : ℝ) ^ (0.25 : ℝ) * (s : ℝ) ^ (-2.5 : ℝ) = 2 * (s : ℝ) ^ (-2.25 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hs_pos]; congr 2; norm_num
    have hs125 : (40 : ℝ) < (s : ℝ) ^ (1.25 : ℝ) := by
      have hgt : (40 : ℝ) < ((2 : ℝ) ^ (120 : ℝ)) ^ (1.25 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      exact hgt.trans_le (Real.rpow_le_rpow (by positivity) hs_ge (by norm_num))
    have hmul : (s : ℝ) ^ (-2.25 : ℝ) * (s : ℝ) ^ (1.25 : ℝ) = (s : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hs_pos]; congr 1; norm_num
    have hlt1 : (s : ℝ) ^ (-2.25 : ℝ) * 40 < (s : ℝ) ^ (-1 : ℝ) :=
      (mul_lt_mul_of_pos_left hs125 (Real.rpow_pos_of_pos hs_pos _)).trans_le hmul.le
    rw [Real.rpow_neg_one] at hlt1
    have hlt2 : 2 * (s : ℝ) ^ (-2.25 : ℝ) < 1 / (20 * (s : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      calc 2 * (s : ℝ) ^ (-2.25 : ℝ) * (20 * (s : ℝ))
          = (s : ℝ) ^ (-2.25 : ℝ) * 40 * (s : ℝ) := by ring
        _ < (s : ℝ)⁻¹ * (s : ℝ) := mul_lt_mul_of_pos_right hlt1 hs_pos
        _ = 1 := inv_mul_cancel₀ hs_pos.ne'
    exact h1.trans_lt (h2 ▸ hlt2)
  exact (hbad_sub.trans hcor23).trans_lt hprod_lt

/-- **Lemma 24.** There exists `N₀ : ℕ` such that for all `n ≥ N₀`, `s ≥ n^2`, any depth-2
`AC⁰[⊕]` circuit `C'` on `n` variables of size at most `s`, and any `0 ≤ p ≤ 1 / (500 * log₂ s)`
with `Even (n - ⌊p n⌋)`,
`Pr_{ρ ~ R_{p,bal}^n}[pdeg_{1/s², 1/s²}(C'|_ρ) > 10 log₂ s] < 1 / (10 s)`. -/
theorem lemma24 : ∃ N₀ : ℕ, ∀ {n s : ℕ}, N₀ ≤ n → n ^ 2 ≤ s →
    ∀ C' : AC0ParityCircuit n, C'.altDepth ≤ 2 → C'.size ≤ s →
    ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 / (500 * Real.logb 2 (s : ℝ)) → Even (n - Nat.floor (p * (n : ℝ))) →
    balancedWithFreeProb n (Nat.floor (p * (n : ℝ))) (fun ρ ↦ 10 * Real.logb 2 (s : ℝ) <
      (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun x ↦ C'.eval (ρ.fill x)) : ℝ)) < 1 / (10 * (s : ℝ)) := by
  refine ⟨2 ^ 60, ?_⟩; intro n s hn hns C' hdepth hC'sz p hp0 hp heven
  have hs_ge : (2 : ℝ) ^ (120 : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast le_trans (by calc (2 : ℕ) ^ 120 = (2 ^ 60) ^ 2 := by norm_num
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2) hns
  have hlogs_ge : (120 : ℝ) ≤ Real.logb 2 (s : ℝ) := (logb_ge_120_of_ge_pow120 hs_ge).2
  set ℓ : ℕ := Nat.floor (p * (n : ℝ))
  let h₁ : ℕ := Nat.ceil ((9 : ℝ) / 20 * (n : ℝ)); let ℓ₁ : ℕ := n - 2 * h₁
  have hn_r : (2 : ℝ) ^ 60 ≤ (n : ℝ) := by exact_mod_cast hn
  have hh₁_lo : (9 : ℝ) / 20 * (n : ℝ) ≤ (h₁ : ℝ) := Nat.le_ceil _
  have hh₁_hi : (h₁ : ℝ) < (9 : ℝ) / 20 * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2h₁_le : 2 * h₁ ≤ n := by exact_mod_cast (show 2 * (h₁ : ℝ) ≤ (n : ℝ) by linarith)
  have heven₁ : Even (n - ℓ₁) := ⟨h₁, by omega⟩
  have hℓ₁_le_tenth : (ℓ₁ : ℝ) ≤ (n : ℝ) / 10 := by
    rw [show (ℓ₁ : ℝ) = (n : ℝ) - 2 * (h₁ : ℝ) by exact_mod_cast (show ℓ₁ = n - 2 * h₁ from rfl)]
    linarith
  have hℓ₁n : ℓ₁ ≤ n := Nat.sub_le _ _
  have hℓ₁_lo : (99 : ℝ) / 1000 * (n : ℝ) ≤ (ℓ₁ : ℝ) := by
    rw [show (ℓ₁ : ℝ) = (n : ℝ) - 2 * (h₁ : ℝ) by exact_mod_cast (show ℓ₁ = n - 2 * h₁ from rfl)]
    linarith
  have hℓ₁_pos : 1 ≤ ℓ₁ := by exact_mod_cast (show (1 : ℝ) ≤ (ℓ₁ : ℝ) by linarith)
  have hℓ_le_pn : (ℓ : ℝ) ≤ p * (n : ℝ) := Nat.floor_le (by positivity)
  have hℓ_le_ℓ₁ : ℓ ≤ ℓ₁ := by
    have hp_small : p ≤ 1 / (500 * 120) :=
      hp.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    exact_mod_cast (show (ℓ : ℝ) ≤ (ℓ₁ : ℝ) by nlinarith)
  have heven₂ : Even (ℓ₁ - ℓ) := by
    rcases heven with ⟨k, hk⟩; rcases heven₁ with ⟨k₁, hk₁⟩; exact ⟨k - k₁, by omega⟩
  set t₁ : ℕ := Nat.ceil (4.6 * Real.logb 2 (s : ℝ))
  have ht₁_ge : 552 ≤ t₁ := by
    rw [show t₁ = _ from rfl]; exact nat_le_ceil_of_le (show (552 : ℝ) ≤
      4.6 * Real.logb 2 (s : ℝ) by linarith)
  have ht₁_lt : ((t₁ - 1 : ℕ) : ℝ) < 4.6 * Real.logb 2 (s : ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4.6 * Real.logb 2 (s : ℝ) by positivity)
    rw [show Nat.ceil (4.6 * Real.logb 2 (s : ℝ)) = t₁ from rfl] at h
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hk_pos : (0 : ℝ) < ((t₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t₁ - 1)
  have hp₂_le : (ℓ : ℝ) / (ℓ₁ : ℝ) ≤ 1 / (10 * ((t₁ - 1 : ℕ) : ℝ)) := by
    have hℓ₁_pos_r : (0 : ℝ) < (ℓ₁ : ℝ) := by exact_mod_cast hℓ₁_pos
    rw [div_le_div_iff₀ hℓ₁_pos_r (by positivity)]
    have hpn_le : p * (n : ℝ) ≤ (n : ℝ) / (500 * Real.logb 2 (s : ℝ)) := by
      calc p * (n : ℝ) ≤ (1 / (500 * Real.logb 2 (s : ℝ))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
        _ = (n : ℝ) / (500 * Real.logb 2 (s : ℝ)) := by ring
    have h1 : (ℓ : ℝ) * (10 * ((t₁ - 1 : ℕ) : ℝ)) ≤
        ((n : ℝ) / (500 * Real.logb 2 (s : ℝ))) * (10 * (4.6 * Real.logb 2 (s : ℝ))) :=
      mul_le_mul (hℓ_le_pn.trans hpn_le) (mul_le_mul_of_nonneg_left ht₁_lt.le (by norm_num))
        (by positivity) (by positivity)
    have hlogs_ne : Real.logb 2 (s : ℝ) ≠ 0 := by linarith
    have h2 : ((n : ℝ) / (500 * Real.logb 2 (s : ℝ))) * (10 * (4.6 * Real.logb 2 (s : ℝ))) =
        (92 : ℝ) / 1000 * (n : ℝ) := by field_simp [hlogs_ne]; ring
    linarith
  have hstep1 := lemma24_step1 hn hns C' hC'sz hℓ₁_le_tenth heven₁ rfl
  rw [show (1 / (10 * (s : ℝ)) : ℝ) = 1 / (20 * (s : ℝ)) + 1 / (20 * (s : ℝ)) by ring]
  refine balancedWithFreeProb_weighted_lt hℓ_le_ℓ₁ hℓ₁n heven₁ heven (goodFirstStep C' t₁) _
    (by positivity) hstep1 ?_
  intro ρ₁ _ hgood hρ₁; rcases hsc : stripCompl C' C'.output with ⟨w₀, flip⟩
  have hev_sc : ∀ x, C'.eval x = xor (w₀.evalVal x (C'.gateVal x)) flip := fun x ↦ by
    rw [ModPCircuit.eval_def]; simpa [hsc] using (stripCompl_spec C' C'.output).1 x
  have hw₀_dep : w₀.depthVal C'.gateAltDepth ≤ 2 := by
    have h1 := (stripCompl_spec C' C'.output).2.1
    rw [hsc, ← ModPCircuit.altDepth_def] at h1; rw [h1]; exact hdepth
  have hw₀_nc : ∀ k₀, w₀ = .gate k₀ → ∀ w', C'.gates k₀ ≠ .compl w' := fun k₀ hk₀ ↦
    (stripCompl_spec C' C'.output).2.2 k₀ (by rw [hsc, hk₀])
  have hconst_case : (∀ ρ₂ : PartialAssignment (Fin ℓ₁), (twoSidedProbDegree (1 / (s : ℝ) ^ 2)
        (1 / (s : ℝ) ^ 2) (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) : ℝ) ≤
        10 * Real.logb 2 (s : ℝ)) →
      balancedWithFreeProb ℓ₁ ℓ (fun ρ₂ ↦ 10 * Real.logb 2 (s : ℝ) < (twoSidedProbDegree
        (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) : ℝ)) < 1 / (20 * (s : ℝ)) :=
          fun hle ↦ by
    have hemp : (balancedWithFree ℓ₁ ℓ).filter (fun ρ₂ ↦ 10 * Real.logb 2 (s : ℝ) <
        (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
          (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) : ℝ)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro ρ₂ hρ₂; exact not_le.mpr (mem_filter.mp hρ₂).2 (hle ρ₂)
    rw [balancedWithFreeProb_eq_card_div, hemp, card_empty, Nat.cast_zero, zero_div]; positivity
  cases hw₀ : w₀ with
  | const b =>
    refine hconst_case fun ρ₂ ↦ ?_
    let L : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.C (bitVal (ZMod 2) (xor b flip))
    have hev : ∀ x, evalBitString L x =
      bitVal (ZMod 2) (C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) :=
      fun x ↦ by simp [L, hev_sc, hw₀]
    have hP : ApproximatesTwoSided (multilinearizeProbPoly (ProbPoly.pure L)) (1 / (s : ℝ) ^ 2)
        (1 / (s : ℝ) ^ 2) (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) :=
      ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ,
        fun x _ ↦ by
          rw [errorProb_multilinearizeProbPoly]
          exact ProbPoly.approximates_pure hev (by positivity) x,
        fun x _ ↦ by
          rw [errorProb_multilinearizeProbPoly]
          exact ProbPoly.approximates_pure hev (by positivity) x⟩
    have hd : (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun x ↦ C'.eval ((composeBalL ρ₁ hρ₁ ρ₂).fill x)) : ℝ) ≤ 1 := by
      exact_mod_cast twoSidedProbDegree_le_of_approximates
        ((degree_multilinearizeProbPoly_le _).trans (by rw [ProbPoly.degree_pure]; simp [L])) hP
    linarith
  | input i =>
    refine hconst_case fun ρ₂ ↦ ?_; let ρ := composeBalL ρ₁ hρ₁ ρ₂
    let L : MvPolynomial (Fin n) (ZMod 2) := match ρ i with
      | some b => MvPolynomial.C (bitVal (ZMod 2) (xor b flip))
      | none => if flip then 1 - MvPolynomial.X i else MvPolynomial.X i
    have hdeg : (multilinearizeProbPoly (ProbPoly.pure L)).degree ≤ 1 := by
      refine (degree_multilinearizeProbPoly_le _).trans ?_
      rw [ProbPoly.degree_pure]; dsimp only [L]
      cases ρ i with
      | some _ => simp
      | none =>
        split_ifs
        · exact (totalDegree_one_sub_le _).trans (totalDegree_X_le i)
        · exact totalDegree_X_le i
    have hev : ∀ x, evalBitString L x = bitVal (ZMod 2) (C'.eval (ρ.fill x)) := fun x ↦ by
      rw [hev_sc, hw₀, Wire.evalVal_input]; dsimp only [L]; cases hri : ρ i with
      | some b => simp [PartialAssignment.fill, hri]
      | none =>
        simp only [PartialAssignment.fill, hri, Option.getD_none]; split_ifs with hfl
        · rw [evalBitString_sub, evalBitString_one, evalBitString_X,
          hfl]; cases x i <;> simp [bitVal]
        · simp [Bool.eq_false_of_not_eq_true hfl]
    have hP : ApproximatesTwoSided (multilinearizeProbPoly (ProbPoly.pure L)) (1 / (s : ℝ) ^ 2)
        (1 / (s : ℝ) ^ 2) (fun x ↦ C'.eval (ρ.fill x)) :=
      ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ,
        fun x _ ↦ by
          rw [errorProb_multilinearizeProbPoly]
          exact ProbPoly.approximates_pure hev (by positivity) x,
        fun x _ ↦ by
          rw [errorProb_multilinearizeProbPoly]
          exact ProbPoly.approximates_pure hev (by positivity) x⟩
    have hd : (twoSidedProbDegree (1 / (s : ℝ) ^ 2) (1 / (s : ℝ) ^ 2)
        (fun x ↦ C'.eval (ρ.fill x)) : ℝ) ≤ 1 := by
      exact_mod_cast twoSidedProbDegree_le_of_approximates hdeg hP
    linarith
  | gate k₀ =>
    rw [hw₀, Wire.depthVal_gate] at hw₀_dep
    have hC'ev : ∀ x, C'.eval x = xor (C'.gateVal x k₀) flip :=
      fun x ↦ by simpa [hw₀] using hev_sc x
    cases hgk₀ : C'.gates k₀ with
    | compl w' => exact absurd hgk₀ (hw₀_nc k₀ hw₀ w')
    | modP ws =>
      rw [ModPCircuit.gateAltDepth_eq, hgk₀, ModPGate.altDepthVal_modP] at hw₀_dep
      exact hconst_case fun ρ₂ ↦ lemma24_step2_modP hs_ge C' k₀ ws hgk₀
        (depth_le_one_wires_of_le_two C' k₀ ws hw₀_dep) rfl ρ₁ hρ₁ hgood flip hC'ev ρ₂
    | sup ws =>
      rw [ModPCircuit.gateAltDepth_eq, hgk₀, ModPGate.altDepthVal_sup] at hw₀_dep
      have hC'sup : ∀ x, C'.eval x = xor (ws.sup fun w ↦ xor (w.evalVal x
          (fun j ↦ C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) false) flip := fun x ↦ by
        rw [hC'ev x, ModPCircuit.gateVal_eq, hgk₀,
          ModPGate.evalBool_sup]; simp only [Bool.xor_false]
      exact lemma24_step2_sup_inf hs_ge hns hℓ₁_pos hℓ₁n hℓ_le_ℓ₁ heven₂ hp₂_le C' k₀ ws false flip
        (depth_le_one_wires_of_le_two C' k₀ ws hw₀_dep) hC'sup rfl rfl ρ₁ hρ₁ hgood
    | inf ws =>
      rw [ModPCircuit.gateAltDepth_eq, hgk₀, ModPGate.altDepthVal_inf] at hw₀_dep
      have hC'inf : ∀ x, C'.eval x = xor (ws.sup fun w ↦ xor (w.evalVal x
          (fun j ↦ C'.gateVal x ⟨j.val, Nat.lt_trans j.isLt k₀.isLt⟩)) true) (!flip) := fun x ↦ by
        rw [hC'ev x, ModPCircuit.gateVal_eq, hgk₀, ModPGate.evalBool_inf, finset_inf_eq_not_sup_not]
        simp only [Bool.xor_true]
        cases ws.sup fun a ↦ !(Wire.evalVal x (fun j ↦ C'.gateVal x ⟨j.val, _⟩) a) <;>
          cases flip <;> rfl
      exact lemma24_step2_sup_inf hs_ge hns hℓ₁_pos hℓ₁n hℓ_le_ℓ₁ heven₂ hp₂_le C' k₀ ws true
        (!flip) (depth_le_one_wires_of_le_two C' k₀ ws hw₀_dep) hC'inf rfl rfl ρ₁ hρ₁ hgood

/-! ### Theorem 2 and Theorem 21: Depth-d and Depth-3 Lower Bounds for Majority -/

end Papers.lipics_ccc_2019_23
