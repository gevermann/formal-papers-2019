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
import Papers.lipics_ccc_2019_23.CircuitCombinators
import PaperLib.Computability.ProbabilisticPolynomial.SymmInterpolation
import PaperLib.Computability.Circuit.SmolenskyLowerBound
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-4 Bucketing and Divisible-Length Construction (Section 2.3)

Helper circuits, brute-force depth-2 DNF, weight-interval symmetric polynomial circuits, random
balanced permutation bucketing, and the divisible-length construction `lemma10_divisible` for
Oliveira–Santhanam–Srinivasan (CCC 2019) under standard Lean axioms.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset BooleanCircuit Computability.RazborovYaoKleene
open Cslib (BitString BooleanFunction)
open Cslib.BitString (weight)

/-! ### Circuit combinator helpers and brute-force depth-2 DNF -/

private def bucketWire {m n k l : ℕ} (f : Fin m → Fin n) (neg : Bool)
    (hl : (if neg then m else 0) + k ≤ l) : Wire (Fin m) k → Wire (Fin n) l
  | .const b => .const b
  | .input i => if h : neg then .gate ⟨i.val, by simp [h] at hl; omega⟩ else .input (f i)
  | .gate j => .gate ⟨(if neg then m else 0) + j.val, by omega⟩

private lemma bucketWire_inj {m n k l : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (neg : Bool) (hl : (if neg then m else 0) + k ≤ l) :
    Function.Injective (bucketWire f neg hl) := by
  intro w₁ w₂ h
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hl
    cases w₁ <;> cases w₂ <;> simp only [bucketWire, Bool.false_eq_true, ↓reduceDIte,
      Wire.const.injEq, Wire.input.injEq, Wire.gate.injEq, Fin.mk.injEq, reduceCtorEq] at h
    all_goals first
      | exact congrArg Wire.const h
      | exact congrArg Wire.input (hf h)
      | exact congrArg Wire.gate (Fin.ext (by omega))
  · simp only [↓reduceIte] at hl
    cases w₁ <;> cases w₂ <;> simp only [bucketWire, ↓reduceDIte, ↓reduceIte,
      Wire.const.injEq, Wire.gate.injEq, Fin.mk.injEq, reduceCtorEq] at h
    all_goals first
      | exact congrArg Wire.const h
      | exact congrArg Wire.input (Fin.ext h)
      | exact congrArg Wire.gate (Fin.ext (by omega))
      | omega

private def bucketGate {m n k l : ℕ} (f : Fin m → Fin n) (neg : Bool)
    (hl : (if neg then m else 0) + k ≤ l) : ModPGate 2 (Fin m) k → ModPGate 2 (Fin n) l
  | .compl w => .compl (bucketWire f neg hl w)
  | .inf ws => .inf (ws.image (bucketWire f neg hl))
  | .sup ws => .sup (ws.image (bucketWire f neg hl))
  | .modP ws => .modP (ws.image (bucketWire f neg hl))

private def bucketSubstCircuit {m n : ℕ} (f : Fin m → Fin n) (neg : Bool)
    (C : AC0ParityCircuit m) : AC0ParityCircuit n where
  size := (if neg then m else 0) + C.size
  gates k :=
    if hk : k.val < (if neg then m else 0) then
      .compl (.input (f ⟨k.val, by split_ifs at hk <;> omega⟩))
    else
      let d := if neg then m else 0
      let j : Fin C.size := ⟨k.val - d, by dsimp [d]; omega⟩
      bucketGate f neg (show d + j.val ≤ k.val by dsimp [d, j]; omega) (C.gates j)
  output := bucketWire f neg le_rfl C.output

private lemma bucketSubstCircuit_gates_ge {m n : ℕ} (f : Fin m → Fin n) (neg : Bool)
    (C : AC0ParityCircuit m) (k : Fin C.size)
    (hk : (if neg then m else 0) + k.val < (bucketSubstCircuit f neg C).size) :
    (bucketSubstCircuit f neg C).gates ⟨(if neg then m else 0) + k.val, hk⟩ =
      bucketGate f neg le_rfl (C.gates k) := by
  dsimp only [bucketSubstCircuit] at hk ⊢
  rw [dite_eq_right (by omega)]
  have hsub : ∀ (j : Fin C.size) (h : (if neg then m else 0) + j.val ≤
        (if neg then m else 0) + k.val), j = k →
      bucketGate f neg h (C.gates j) = bucketGate f neg le_rfl (C.gates k) := by
    rintro j h rfl; rfl
  exact hsub _ _ (by ext; exact Nat.add_sub_cancel_left _ k.val)

private lemma bucketSubstCircuit_hasAndOutput {m n : ℕ} (f : Fin m → Fin n) (neg : Bool)
    {C : AC0ParityCircuit m} (h : HasAndOutput C) :
    HasAndOutput (bucketSubstCircuit f neg C) := by
  rcases h with ⟨k, hk, s, hs⟩
  have hk' : (if neg then m else 0) + k.val < (bucketSubstCircuit f neg C).size :=
    Nat.add_lt_add_left k.isLt _
  refine ⟨⟨(if neg then m else 0) + k.val, hk'⟩,
    by simp [bucketSubstCircuit, hk, bucketWire], ?_⟩
  rw [bucketSubstCircuit_gates_ge, hs]; exact ⟨_, rfl⟩

private lemma bucketSubstCircuit_eval {m n : ℕ} {f : Fin m → Fin n}
    (hf : Function.Injective f) (neg : Bool) (C : AC0ParityCircuit m) (x : BitString n) :
    (bucketSubstCircuit f neg C).eval x =
      C.eval (fun i ↦ if neg then !(x (f i)) else x (f i)) := by
  let d := if neg then m else 0
  let y : BitString m := fun i ↦ if neg then !(x (f i)) else x (f i)
  have hd_lt : ∀ {a : ℕ}, a < d → a < m := fun ha ↦ by dsimp [d] at ha; split_ifs at ha <;> omega
  have hlo : ∀ k : Fin d, (bucketSubstCircuit f neg C).gateVal x
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right d C.size)⟩ =
      !(x (f ⟨k.val, hd_lt k.isLt⟩)) := fun k ↦ by
    rw [ModPCircuit.gateVal_eq]; simp [bucketSubstCircuit, d, k.isLt]
  have hbw : ∀ {k l : ℕ} (hl : d + k ≤ l) (prev : Fin l → Bool)
      (_h1 : ∀ j : Fin d, prev ⟨j.val, by omega⟩ = !(x (f ⟨j.val, hd_lt j.isLt⟩)))
      (prev' : Fin k → Bool) (_h2 : ∀ j : Fin k, prev ⟨d + j.val, by omega⟩ = prev' j)
      (w : Wire (Fin m) k), (bucketWire f neg hl w).evalVal x prev = w.evalVal y prev' := by
    intro k l hl prev h1 prev' h2 w; cases w with
    | const b => simp [bucketWire]
    | input i =>
      cases neg
      · simp [bucketWire, y]
      · simp only [bucketWire, ↓reduceDIte, Wire.evalVal_gate, Wire.evalVal_input, y, ↓reduceIte]
        exact h1 ⟨i.val, by simp [d]⟩
    | gate j => simpa [bucketWire] using h2 j
  have hhi : ∀ k : Fin C.size,
      (bucketSubstCircuit f neg C).gateVal x ⟨d + k.val, Nat.add_lt_add_left k.isLt d⟩ =
        C.gateVal y k := fun k ↦
    (Nat.strongRecOn (motive := fun t ↦ ∀ ht : t < C.size,
      (bucketSubstCircuit f neg C).gateVal x ⟨d + t, Nat.add_lt_add_left ht d⟩ =
        C.gateVal y ⟨t, ht⟩) k.val fun t ih ht ↦ by
      rw [ModPCircuit.gateVal_eq, ModPCircuit.gateVal_eq,
        show (bucketSubstCircuit f neg C).gates ⟨d + t, Nat.add_lt_add_left ht d⟩ =
          bucketGate f neg le_rfl (C.gates ⟨t, ht⟩) from
          bucketSubstCircuit_gates_ge f neg C ⟨t, ht⟩ _]
      have hw : ∀ w : Wire (Fin m) t,
          (bucketWire f neg le_rfl w).evalVal x
            (fun j : Fin (d + t) ↦ (bucketSubstCircuit f neg C).gateVal x
              ⟨j.val, Nat.lt_trans j.isLt (Nat.add_lt_add_left ht d)⟩) =
          w.evalVal y (fun j : Fin t ↦ C.gateVal y ⟨j.val, Nat.lt_trans j.isLt ht⟩) :=
        fun w ↦ hbw (k := t) le_rfl _ (fun j ↦ hlo j) _
          (fun j : Fin t ↦ ih j.val j.isLt (Nat.lt_trans j.isLt ht)) w
      cases C.gates ⟨t, ht⟩ with
      | compl w => simp [bucketGate, hw w]
      | inf ws => simp only [bucketGate, ModPGate.evalBool_inf, Finset.inf_image]
                  congr 1; funext w; exact hw w
      | sup ws => simp only [bucketGate, ModPGate.evalBool_sup, Finset.sup_image]
                  congr 1; funext w; exact hw w
      | modP ws =>
        simp only [bucketGate, ModPGate.evalBool_modP]; congr 2
        rw [Finset.filter_image, Finset.card_image_of_injective _ (bucketWire_inj hf neg le_rfl)]
        congr 2; ext w; simp [hw w]) k.isLt
  rw [ModPCircuit.eval_def, ModPCircuit.eval_def]
  exact hbw le_rfl _ (fun j ↦ hlo j) _ (fun j ↦ hhi j) C.output

private lemma bucketSubstCircuit_altDepth_le {m n : ℕ} (f : Fin m → Fin n) (neg : Bool)
    (C : AC0ParityCircuit m) : (bucketSubstCircuit f neg C).altDepth ≤ C.altDepth := by
  let d := if neg then m else 0
  have hlo : ∀ k : Fin d, (bucketSubstCircuit f neg C).gateAltDepth
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right d C.size)⟩ = 0 := fun k ↦ by
    rw [ModPCircuit.gateAltDepth_eq]; simp [bucketSubstCircuit, d, k.isLt]
  have hbw : ∀ {k l : ℕ} (hl : d + k ≤ l) (prev : Fin l → ℕ)
      (_h1 : ∀ j : Fin d, prev ⟨j.val, by omega⟩ = 0) (prev' : Fin k → ℕ)
      (_h2 : ∀ j : Fin k, prev ⟨d + j.val, by omega⟩ ≤ prev' j) (w : Wire (Fin m) k),
      (bucketWire f neg hl w).depthVal prev ≤ w.depthVal prev' := by
    intro k l hl prev h1 prev' h2 w; cases w with
    | const b => simp [bucketWire]
    | input i =>
      cases neg
      · simp [bucketWire]
      · simp only [bucketWire, ↓reduceDIte, Wire.depthVal_gate, Wire.depthVal_input]
        exact (h1 ⟨i.val, by simp [d]⟩).le
    | gate j => simpa [bucketWire] using h2 j
  have hhi : ∀ k : Fin C.size,
      (bucketSubstCircuit f neg C).gateAltDepth ⟨d + k.val, Nat.add_lt_add_left k.isLt d⟩ ≤
        C.gateAltDepth k := fun k ↦
    (Nat.strongRecOn (motive := fun t ↦ ∀ ht : t < C.size,
      (bucketSubstCircuit f neg C).gateAltDepth ⟨d + t, Nat.add_lt_add_left ht d⟩ ≤
        C.gateAltDepth ⟨t, ht⟩) k.val fun t ih ht ↦ by
      rw [ModPCircuit.gateAltDepth_eq, ModPCircuit.gateAltDepth_eq,
        show (bucketSubstCircuit f neg C).gates ⟨d + t, Nat.add_lt_add_left ht d⟩ =
          bucketGate f neg le_rfl (C.gates ⟨t, ht⟩) from
          bucketSubstCircuit_gates_ge f neg C ⟨t, ht⟩ _]
      have hw : ∀ w : Wire (Fin m) t,
          (bucketWire f neg le_rfl w).depthVal
            (fun j : Fin (d + t) ↦ (bucketSubstCircuit f neg C).gateAltDepth
              ⟨j.val, Nat.lt_trans j.isLt (Nat.add_lt_add_left ht d)⟩) ≤
          w.depthVal (fun j : Fin t ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt ht⟩) :=
        fun w ↦ hbw (k := t) le_rfl _ (fun j ↦ hlo j) _
          (fun j : Fin t ↦ ih j.val j.isLt (Nat.lt_trans j.isLt ht)) w
      cases C.gates ⟨t, ht⟩ with
      | compl w => simp only [bucketGate, ModPGate.altDepthVal_compl]; exact hw w
      | inf ws => simp only [bucketGate, ModPGate.altDepthVal_inf, Finset.sup_image]
                  exact Nat.add_le_add_right
                    (Finset.sup_le fun w h ↦ (hw w).trans (Finset.le_sup h)) 1
      | sup ws => simp only [bucketGate, ModPGate.altDepthVal_sup, Finset.sup_image]
                  exact Nat.add_le_add_right
                    (Finset.sup_le fun w h ↦ (hw w).trans (Finset.le_sup h)) 1
      | modP ws => simp only [bucketGate, ModPGate.altDepthVal_modP, Finset.sup_image]
                   exact Nat.add_le_add_right
                     (Finset.sup_le fun w h ↦ (hw w).trans (Finset.le_sup h)) 1)
      k.isLt
  rw [ModPCircuit.altDepth_def, ModPCircuit.altDepth_def]
  exact hbw le_rfl _ (fun j ↦ hlo j) _ (fun j ↦ hhi j) C.output

private def cubeCircuit {n : ℕ} (a : BitString n) : AC0ParityCircuit n where
  size := n + 1
  gates k :=
    if hk : k.val < n then .compl (.input ⟨k.val, hk⟩)
    else .inf (univ.image fun i : Fin n ↦
      if a i then .input i else .gate ⟨i.val, by omega⟩)
  output := .gate ⟨n, Nat.lt_succ_self n⟩

private lemma cubeCircuit_altDepth_le {n : ℕ} (a : BitString n) : (cubeCircuit a).altDepth ≤ 1 := by
  have hlt : ∀ k : Fin (cubeCircuit a).size, k.val < n → (cubeCircuit a).gateAltDepth k = 0 := by
    intro k hk; rw [ModPCircuit.gateAltDepth_eq]; simp [cubeCircuit, hk]
  rw [ModPCircuit.altDepth_def]
  have hout : (cubeCircuit a).output = .gate ⟨n, Nat.lt_succ_self n⟩ := rfl
  rw [hout, Wire.depthVal_gate, ModPCircuit.gateAltDepth_eq]
  have hgn : (cubeCircuit a).gates ⟨n, Nat.lt_succ_self n⟩ =
      .inf (univ.image fun i : Fin n ↦
        if a i then (Wire.input i : Wire (Fin n) n) else .gate i) := by simp [cubeCircuit]
  rw [hgn, ModPGate.altDepthVal_inf]
  refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  split_ifs
  · simp
  · simpa [Wire.depthVal_gate] using (hlt ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt).le

private lemma cubeCircuit_eval {n : ℕ} (a x : BitString n) :
    (cubeCircuit a).eval x = true ↔ x = a := by
  have hlt : ∀ k : Fin (cubeCircuit a).size, (hk : k.val < n) →
      (cubeCircuit a).gateVal x k = !(x ⟨k.val, hk⟩) := by
    intro k hk; rw [ModPCircuit.gateVal_eq]; simp [cubeCircuit, hk]
  rw [ModPCircuit.eval_def]
  have hout : (cubeCircuit a).output = .gate ⟨n, Nat.lt_succ_self n⟩ := rfl
  rw [hout, Wire.evalVal_gate, ModPCircuit.gateVal_eq]
  have hgn : (cubeCircuit a).gates ⟨n, Nat.lt_succ_self n⟩ =
      .inf (univ.image fun i : Fin n ↦
        if a i then (Wire.input i : Wire (Fin n) n) else .gate i) := by simp [cubeCircuit]
  rw [hgn, ModPGate.evalBool_inf, Finset.inf_image, Function.comp_def, ← top_eq_true,
    Finset.inf_eq_top_iff]
  simp only [mem_univ, forall_true_left, top_eq_true]
  constructor
  · intro h; ext i; have hi := h i
    cases hai : a i <;> simp only [hai, Bool.false_eq_true, ↓reduceIte] at hi
    · simp only [Wire.evalVal_gate] at hi
      rw [hlt ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt] at hi
      simp only [Bool.not_eq_true'] at hi; exact hi
    · simpa [Wire.evalVal_input] using hi
  · rintro rfl i
    cases hxi : x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [Wire.evalVal_gate]
      rw [hlt ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt]; simp [hxi]
    · simpa [Wire.evalVal_input] using hxi

/-- Brute-force depth-2 DNF circuit computing an arbitrary Boolean function `f : BooleanFunction n`.
-/
noncomputable def dnfCircuit {n : ℕ} (f : BooleanFunction n) : AC0ParityCircuit n :=
  let S := univ.filter fun a : BitString n ↦ f a = true
  bigOrCircuit (fun idx : Fin S.card ↦ cubeCircuit ((S.equivFin).symm idx).1)

/-- Alternating depth of `dnfCircuit f` is at most `2`. -/
lemma dnfCircuit_altDepth_le {n : ℕ} (f : BooleanFunction n) :
    (dnfCircuit f).altDepth ≤ 2 :=
  (bigOrCircuit_altDepth_le _).trans
    (Nat.add_le_add_right (Finset.sup_le fun _ _ ↦ cubeCircuit_altDepth_le _) 1)

/-- `dnfCircuit f` has an OR output gate. -/
lemma dnfCircuit_hasOrOutput {n : ℕ} (f : BooleanFunction n) :
    HasOrOutput (dnfCircuit f) :=
  bigOrCircuit_hasOrOutput _

/-- Size of `dnfCircuit f` is at most `2 ^ n * (n + 1) + 1`. -/
lemma dnfCircuit_size_le {n : ℕ} (f : BooleanFunction n) :
    (dnfCircuit f).size ≤ 2 ^ n * (n + 1) + 1 := by
  rw [dnfCircuit, bigOrCircuit_size]
  simp only [cubeCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcard : (univ.filter fun a : BitString n ↦ f a = true).card ≤ 2 ^ n :=
    (Finset.card_filter_le _ _).trans_eq (by simp [BitString])
  nlinarith

/-- Correctness of `dnfCircuit f`: `(dnfCircuit f).eval x = f x` for all `x`. -/
lemma dnfCircuit_eval {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    (dnfCircuit f).eval x = f x := by
  rw [dnfCircuit, Bool.eq_iff_iff, bigOrCircuit_eval, decide_eq_true_eq]
  constructor
  · rintro ⟨idx, hidx⟩
    rw [cubeCircuit_eval] at hidx; subst hidx
    exact (mem_filter.mp ((univ.filter fun a : BitString n ↦ f a = true).equivFin.symm idx).2).2
  · intro hx
    refine ⟨(univ.filter fun a : BitString n ↦ f a = true).equivFin
      ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩, ?_⟩
    rw [cubeCircuit_eval]; simp

/-! ### Weight-interval symmetric polynomial circuit `P^(i)` -/

private lemma card_subsets_card_le {m d : ℕ} :
    (univ.powerset.filter fun S : Finset (Fin m) ↦ S.card ≤ d).card ≤ (m + 1) ^ d := by
  let g : (Fin d → Option (Fin m)) → Finset (Fin m) := fun f ↦
    univ.biUnion fun i ↦ match f i with | none => ∅ | some a => {a}
  have hsub : univ.powerset.filter (fun S : Finset (Fin m) ↦ S.card ≤ d) ⊆ univ.image g := by
    intro S hS; have hcard : S.card ≤ d := (mem_filter.mp hS).2
    let f : Fin d → Option (Fin m) := fun i ↦
      if h : i.val < S.card then some (S.equivFin.symm ⟨i.val, h⟩).1 else none
    refine mem_image.mpr ⟨f, mem_univ f, ?_⟩
    ext a; simp only [g, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; dsimp [f] at hi; split_ifs at hi with h
      · rw [mem_singleton] at hi; rw [hi]; exact (S.equivFin.symm ⟨i.val, h⟩).2
      · simp at hi
    · intro ha; let idx := S.equivFin ⟨a, ha⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hcard⟩, ?_⟩; simp [f, idx]
  calc (univ.powerset.filter fun S : Finset (Fin m) ↦ S.card ≤ d).card
      ≤ (univ.image g).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin d → Option (Fin m))).card := Finset.card_image_le
    _ = (m + 1) ^ d := by simp

private def monomialAndCircuit {m : ℕ} (S : Finset (Fin m)) : AC0ParityCircuit m where
  size := 1
  gates _ := .inf (S.image Wire.input)
  output := .gate ⟨0, Nat.zero_lt_one⟩

private lemma monomialAndCircuit_altDepth {m : ℕ} (S : Finset (Fin m)) :
    (monomialAndCircuit S).altDepth = 1 := by
  rw [ModPCircuit.altDepth_def]; unfold monomialAndCircuit
  simp only [Wire.depthVal_gate]; rw [ModPCircuit.gateAltDepth_eq]; simp

private lemma monomialAndCircuit_eval {m : ℕ} (S : Finset (Fin m)) (y : BitString m) :
    (monomialAndCircuit S).eval y = true ↔ ∀ i ∈ S, y i = true := by
  rw [ModPCircuit.eval_def]; unfold monomialAndCircuit
  simp only [Wire.evalVal_gate]; rw [ModPCircuit.gateVal_eq]
  simp only [ModPGate.evalBool_inf, Finset.inf_image, Function.comp_def, Wire.evalVal_input]
  rw [← top_eq_true, Finset.inf_eq_top_iff]

private noncomputable def exactMiddlePolySparse (m s : ℕ) : Finset (Fin m) →₀ ZMod 2 :=
  Computability.sparseWeightInterval (ZMod 2) (Fin m) ((m / 2 : ℤ) - (s : ℤ) - 1) (2 * s + 1)
    (fun z ↦ if z = (m / 2 : ℤ) then 1 else 0)

private noncomputable def exactMiddlePolyCircuit (m s : ℕ) : AC0ParityCircuit m :=
  let sp := exactMiddlePolySparse m s
  bigAndCircuit (fun _ : Fin 1 ↦
    bigXorCircuit (fun idx : Fin sp.support.card ↦
      monomialAndCircuit ((sp.support.equivFin).symm idx).1))

private lemma exactMiddlePolyCircuit_altDepth_le (m s : ℕ) :
    (exactMiddlePolyCircuit m s).altDepth ≤ 3 :=
  (bigAndCircuit_altDepth_le _).trans (Nat.add_le_add_right (Finset.sup_le fun _ _ ↦
    (bigXorCircuit_altDepth_le _).trans
      (Nat.add_le_add_right (Finset.sup_le fun _ _ ↦ (monomialAndCircuit_altDepth _).le) 1)) 1)

private lemma exactMiddlePolyCircuit_size_le (m s : ℕ) :
    (exactMiddlePolyCircuit m s).size ≤ (m + 1) ^ (2 * s) + 2 := by
  rw [exactMiddlePolyCircuit, bigAndCircuit_size]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, bigXorCircuit_size,
    monomialAndCircuit, smul_eq_mul, mul_one]
  have hsub : (exactMiddlePolySparse m s).support ⊆
      univ.powerset.filter (fun S : Finset (Fin m) ↦ S.card ≤ 2 * s) := fun S hS ↦ by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), ?_⟩
    have hle := Computability.card_mem_support_sparseWeightInterval_le
      (R := ZMod 2) (ι := Fin m) ((m / 2 : ℤ) - (s : ℤ) - 1) (2 * s + 1)
      (fun z ↦ if z = (m / 2 : ℤ) then 1 else 0) S hS
    omega
  have hcard := (Finset.card_le_card hsub).trans card_subsets_card_le; omega

private lemma exactMiddlePolyCircuit_eval {m s : ℕ} {y : BitString m}
    (hlo : (m / 2 : ℤ) - (s : ℤ) ≤ (weight y : ℤ))
    (hhi : (weight y : ℤ) ≤ (m / 2 : ℤ) + (s : ℤ)) :
    (exactMiddlePolyCircuit m s).eval y = true ↔ weight y = m / 2 := by
  let sp := exactMiddlePolySparse m s
  have heval_and : (exactMiddlePolyCircuit m s).eval y = true ↔
      (bigXorCircuit (fun idx : Fin sp.support.card ↦
        monomialAndCircuit ((sp.support.equivFin).symm idx).1)).eval y = true := by
    rw [exactMiddlePolyCircuit, bigAndCircuit_eval, decide_eq_true_eq]
    exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  rw [heval_and, bigXorCircuit_eval, decide_eq_true_eq]
  have hcard_eq : (univ.filter fun idx : Fin sp.support.card ↦
      (monomialAndCircuit ((sp.support.equivFin).symm idx).1).eval y = true).card =
      (sp.support.filter fun S ↦ ∀ i ∈ S, y i = true).card := by
    refine Finset.card_bij (fun idx _ ↦ ((sp.support.equivFin).symm idx).1) ?_ ?_ ?_
    · intro idx hidx; rw [mem_filter] at hidx ⊢
      exact ⟨((sp.support.equivFin).symm idx).2, (monomialAndCircuit_eval _ y).mp hidx.2⟩
    · intro i₁ _ i₂ _ h; exact (sp.support.equivFin).symm.injective (Subtype.ext h)
    · intro S hS; rw [mem_filter] at hS
      exact ⟨sp.support.equivFin ⟨S, hS.1⟩, mem_filter.mpr ⟨mem_univ _,
        (monomialAndCircuit_eval _ y).mpr (by simpa using hS.2)⟩, by simp⟩
  rw [hcard_eq]
  have hcube : Computability.evalCube (Computability.sparseToMvPoly sp) y =
      ((sp.support.filter fun S ↦ ∀ i ∈ S, y i = true).card : ZMod 2) := by
    rw [Computability.evalCube_sparseToMvPoly, Finsupp.sum, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    split_ifs with h1
    · have hne := Finsupp.mem_support_iff.mp hS
      generalize hz : sp S = z; fin_cases z
      · exact absurd hz hne
      · rfl
    · rfl
  have hw_eq : BooleanCircuit.hammingWeight y = weight y := by
    rw [BooleanCircuit.hammingWeight_def, weight]
  have hcube_val : Computability.evalCube (Computability.sparseToMvPoly sp) y =
      if (weight y : ℤ) = (m / 2 : ℤ) then (1 : ZMod 2) else 0 := by
    dsimp [sp, exactMiddlePolySparse]
    rw [Computability.sparseToMvPoly_sparseWeightInterval]
    have hlo' : ((m / 2 : ℤ) - (s : ℤ) - 1) + 1 ≤ (BooleanCircuit.hammingWeight y : ℤ) := by
      rw [hw_eq]; omega
    have hhi' : (BooleanCircuit.hammingWeight y : ℤ) ≤
        ((m / 2 : ℤ) - (s : ℤ) - 1) + (2 * s + 1 : ℕ) := by rw [hw_eq]; push_cast; omega
    rw [Computability.evalCube_weightIntervalPoly (ZMod 2) _ _ _ hlo' hhi', hw_eq]
  rw [hcube] at hcube_val
  have hmod_iff : ∀ k : ℕ, k % 2 ≠ 0 ↔ (k : ZMod 2) = 1 := fun k ↦ by
    have h2 : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff k (k % 2) 2).mpr (Nat.mod_modEq k 2).symm
    rw [h2]; rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  rw [hmod_iff, hcube_val]
  split_ifs with heq
  · have : weight y = m / 2 := by exact_mod_cast heq
    simp [this]
  · have : weight y ≠ m / 2 := fun h ↦ heq (by exact_mod_cast h)
    simp [this]

/-! ### Random balanced bucketing via uniform permutations -/

private noncomputable def bucketVec {r m : ℕ} (π : Equiv.Perm (Fin (r * m)))
    (a : BitString (r * m)) (i : Fin r) : BitString m :=
  fun j ↦ a (π (finProdFinEquiv (i, j)))

private lemma sum_weight_bucketVec {r m : ℕ} (π : Equiv.Perm (Fin (r * m)))
    (a : BitString (r * m)) : ∑ i : Fin r, weight (bucketVec π a i) = weight a := by
  have hpi : (∑ i : Fin r, weight (bucketVec π a i)) =
      (univ.filter fun p : Fin r × Fin m ↦ a (π (finProdFinEquiv p)) = true).card := by
    have hpart : (univ.filter fun p : Fin r × Fin m ↦ a (π (finProdFinEquiv p)) = true) =
        univ.biUnion fun i : Fin r ↦
          (univ.filter fun j : Fin m ↦ a (π (finProdFinEquiv (i, j))) = true).image
            (fun j ↦ (i, j)) := by ext ⟨i, j⟩; simp
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), weight]; rfl
    · intro i₁ _ i₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨a₁, b₁⟩ h1 h2
      simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq] at h1 h2
      obtain ⟨_, _, rfl, _⟩ := h1; obtain ⟨_, _, h12, _⟩ := h2; exact hne h12.symm
  rw [hpi, weight]
  refine Finset.card_bij (fun p _ ↦ π (finProdFinEquiv p))
    (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ finProdFinEquiv.injective (π.injective h)) ?_
  intro k hk
  refine ⟨finProdFinEquiv.symm (π.symm k), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact (mem_filter.mp hk).2
  · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma weight_compl_bitString {m : ℕ} (y : BitString m) :
    weight (fun j ↦ !(y j)) = m - weight y := by
  have hdisj : Disjoint (univ.filter fun j : Fin m ↦ !(y j) = true)
      (univ.filter fun j : Fin m ↦ y j = true) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; simp [h2] at h1
  have hunion : (univ.filter fun j : Fin m ↦ !(y j) = true) ∪
      (univ.filter fun j : Fin m ↦ y j = true) = univ := by ext j; simp
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_univ, Fintype.card_fin] at hcard
  have h1 : weight (fun j ↦ !(y j)) = (univ.filter fun j : Fin m ↦ !(y j) = true).card := rfl
  have h2 : weight y = (univ.filter fun j : Fin m ↦ y j = true).card := rfl
  omega

private lemma perm_balanced_buckets_prob {r m : ℕ} (hm_even : Even m)
    {a : BitString (r * m)} (ha : weight a = (r * m) / 2) :
    ((univ.filter fun π : Equiv.Perm (Fin (r * m)) ↦
        ∀ i : Fin r, weight (bucketVec π a i) = m / 2).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin (r * m))) : ℝ) =
      ((m.choose (m / 2) : ℝ) ^ r) / ((r * m).choose ((r * m) / 2) : ℝ) := by
  classical
  let n := r * m
  have hn_half : n / 2 = r * (m / 2) := by
    dsimp only [n]; obtain ⟨mh, rfl⟩ := hm_even
    rw [show r * (mh + mh) = 2 * (r * mh) by ring, show mh + mh = 2 * mh by ring,
      Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
  let preimageOnes (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    univ.filter fun idx : Fin n ↦ a (π idx) = true
  have hcard_pre : ∀ π : Equiv.Perm (Fin n), (preimageOnes π).card = n / 2 := fun π ↦ by
    rw [← ha, weight]
    refine Finset.card_bij (fun idx _ ↦ π idx)
      (fun idx hidx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hidx).2⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun k hk ↦ ⟨π.symm k, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hk).2⟩,
        by simp⟩)
  let fib (U : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun π ↦ preimageOnes π = U
  have hfib_eq : ∀ U₁ U₂ : Finset (Fin n), U₁.card = n / 2 → U₂.card = n / 2 →
      (fib U₁).card = (fib U₂).card := by
    intro U₁ U₂ hU₁ hU₂
    have hcc : ∀ U : Finset (Fin n), Fintype.card ↥((U : Set (Fin n))ᶜ) = n - U.card := fun U ↦ by
      change Fintype.card {x : Fin n // x ∉ U} = n - U.card
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    let e₁ : (U₁ : Set (Fin n)) ≃ (U₂ : Set (Fin n)) := Fintype.equivOfCardEq (by simp [hU₁, hU₂])
    let e₂ : ↥((U₁ : Set (Fin n))ᶜ) ≃ ↥((U₂ : Set (Fin n))ᶜ) :=
      Fintype.equivOfCardEq (by rw [hcc, hcc, hU₁, hU₂])
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.Set.sumCompl (U₁ : Set (Fin n))).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (U₂ : Set (Fin n))))
    have hσ_mem : ∀ idx : Fin n, σ idx ∈ U₂ ↔ idx ∈ U₁ := fun idx ↦ by
      dsimp [σ]; by_cases hidx : idx ∈ (U₁ : Set (Fin n))
      · have hs : (Equiv.Set.sumCompl (U₁ : Set (Fin n))).symm idx = Sum.inl ⟨idx, hidx⟩ := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [hs, Equiv.sumCongr_apply, Sum.map_inl]
        change ((e₁ ⟨idx, hidx⟩ : ↥(U₂ : Set (Fin n))).1 ∈ U₂) ↔ idx ∈ U₁
        exact ⟨fun _ ↦ hidx, fun _ ↦ (e₁ ⟨idx, hidx⟩).2⟩
      · have hs : (Equiv.Set.sumCompl (U₁ : Set (Fin n))).symm idx = Sum.inr ⟨idx, hidx⟩ := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [hs, Equiv.sumCongr_apply, Sum.map_inr]
        change ((e₂ ⟨idx, hidx⟩ : ↥((U₂ : Set (Fin n))ᶜ)).1 ∈ U₂) ↔ idx ∈ U₁
        exact ⟨fun h ↦ absurd h (e₂ ⟨idx, hidx⟩).2, fun h ↦ absurd h hidx⟩
    refine Finset.card_bij (fun π _ ↦ π * σ.symm) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro π hπ; rw [mem_filter] at hπ ⊢; refine ⟨mem_univ _, ?_⟩
      ext idx; dsimp only [preimageOnes]; rw [mem_filter]
      simp only [mem_univ, true_and, Equiv.Perm.mul_apply]
      have heq1 : a (π (σ.symm idx)) = true ↔ σ.symm idx ∈ U₁ := by
        have := Finset.ext_iff.mp hπ.2 (σ.symm idx); simpa [preimageOnes] using this
      rw [heq1, ← hσ_mem (σ.symm idx), Equiv.apply_symm_apply]
    · intro π' hπ'; rw [mem_filter] at hπ'
      refine ⟨π' * σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext x; simp⟩
      ext idx; dsimp only [preimageOnes]; rw [mem_filter]
      simp only [mem_univ, true_and, Equiv.Perm.mul_apply]
      have heq2 : a (π' (σ idx)) = true ↔ σ idx ∈ U₂ := by
        have := Finset.ext_iff.mp hπ'.2 (σ idx); simpa [preimageOnes] using this
      rw [heq2, hσ_mem]
  let U₀ : Finset (Fin n) := preimageOnes 1
  have hU₀_card : U₀.card = n / 2 := hcard_pre 1
  have hc_pos : 0 < (fib U₀).card := Finset.card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let GoodU : Finset (Finset (Fin n)) :=
    (univ.powersetCard (n / 2)).filter fun U ↦
      ∀ i : Fin r, (univ.filter fun j : Fin m ↦ finProdFinEquiv (i, j) ∈ U).card = m / 2
  have hdisj_fib : ∀ U₁ ∈ univ.powersetCard (n / 2), ∀ U₂ ∈ univ.powersetCard (n / 2),
      U₁ ≠ U₂ → Disjoint (fib U₁) (fib U₂) := by
    intro U₁ _ U₂ _ hne; rw [Finset.disjoint_filter]; intro π _ h1 h2; exact hne (h1.symm.trans h2)
  have htotal_card : Fintype.card (Equiv.Perm (Fin n)) = n.choose (n / 2) * (fib U₀).card := by
    have hpart : (univ : Finset (Equiv.Perm (Fin n))) =
      (univ.powersetCard (n / 2)).biUnion fib := by
      ext π; simp only [mem_univ, mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_filter,
        fib, true_iff]; exact ⟨preimageOnes π, hcard_pre π, rfl⟩
    rw [← card_univ, hpart, Finset.card_biUnion (fun U₁ h1 U₂ h2 hne ↦ hdisj_fib U₁ h1 U₂ h2 hne)]
    rw [Finset.sum_congr rfl (fun U hU ↦ hfib_eq U U₀ (mem_powersetCard.mp hU).2 hU₀_card),
      Finset.sum_const, Finset.card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have hgood_card : (univ.filter fun π : Equiv.Perm (Fin n) ↦
      ∀ i : Fin r, weight (bucketVec π a i) = m / 2).card = GoodU.card * (fib U₀).card := by
    have hbw : ∀ π i, weight (bucketVec π a i) =
        (univ.filter fun j : Fin m ↦ finProdFinEquiv (i, j) ∈ preimageOnes π).card := fun π i ↦ by
      rw [weight]
      refine Finset.card_bij (fun j _ ↦ j)
        (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, by simpa [bucketVec,
          preimageOnes] using (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ h)
        (fun j hj ↦ ⟨j, mem_filter.mpr ⟨mem_univ _, by simpa [bucketVec,
          preimageOnes] using (mem_filter.mp hj).2⟩, rfl⟩)
    have hpart : (univ.filter fun π : Equiv.Perm (Fin n) ↦
        ∀ i : Fin r, weight (bucketVec π a i) = m / 2) = GoodU.biUnion fib := by
      ext π; simp only [mem_filter, mem_univ, true_and, mem_biUnion, GoodU, mem_powersetCard,
        subset_univ, fib]
      exact ⟨fun h ↦ ⟨preimageOnes π, ⟨hcard_pre π, fun i ↦ (hbw π i).symm.trans (h i)⟩, rfl⟩,
        fun ⟨U, ⟨_, hU⟩, hEq⟩ i ↦ by rw [hbw, hEq]; exact hU i⟩
    rw [hpart, Finset.card_biUnion (fun U₁ h1 U₂ h2 hne ↦
      hdisj_fib U₁ (mem_filter.mp h1).1 U₂ (mem_filter.mp h2).1 hne)]
    rw [Finset.sum_congr rfl (fun U hU ↦
        hfib_eq U U₀ (mem_powersetCard.mp (mem_filter.mp hU).1).2 hU₀_card),
      Finset.sum_const, smul_eq_mul]
  have hGoodU_card : GoodU.card = m.choose (m / 2) ^ r := by
    let P := Fintype.piFinset (fun _ : Fin r ↦ (univ : Finset (Fin m)).powersetCard (m / 2))
    rw [← show P.card = m.choose (m / 2) ^ r by
      simp [P, Fintype.card_piFinset, Finset.card_powersetCard]]
    symm
    refine Finset.card_bij
      (fun f _ ↦ univ.biUnion fun i : Fin r ↦ (f i).image fun j : Fin m ↦ finProdFinEquiv (i, j))
      ?_ ?_ ?_
    · intro f hf; rw [Fintype.mem_piFinset] at hf
      have hdisj : ∀ i₁ ∈ (univ : Finset (Fin r)), ∀ i₂ ∈ (univ : Finset (Fin r)), i₁ ≠ i₂ →
          Disjoint ((f i₁).image fun j : Fin m ↦ finProdFinEquiv (i₁, j))
            ((f i₂).image fun j : Fin m ↦ finProdFinEquiv (i₂, j)) := by
        intro i₁ _ i₂ _ hne; rw [Finset.disjoint_left]; intro k hk₁ hk₂
        obtain ⟨j₁, _, rfl⟩ := mem_image.mp hk₁; obtain ⟨j₂, _, heq⟩ := mem_image.mp hk₂
        exact hne (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
      have hcard_U : (univ.biUnion fun i : Fin r ↦
          (f i).image fun j : Fin m ↦ finProdFinEquiv (i, j)).card = n / 2 := by
        rw [Finset.card_biUnion hdisj]
        have hterm : ∀ i : Fin r,
            ((f i).image fun j : Fin m ↦ finProdFinEquiv (i, j)).card = m / 2 := fun i ↦ by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
            congrArg Prod.snd (finProdFinEquiv.injective h))]
          exact (mem_powersetCard.mp (hf i)).2
        rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_const, card_univ,
          Fintype.card_fin, smul_eq_mul, hn_half]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard_U⟩, fun i ↦ ?_⟩
      have hflt : (univ.filter fun j : Fin m ↦ finProdFinEquiv (i, j) ∈
          univ.biUnion fun i' : Fin r ↦
            (f i').image fun j' : Fin m ↦ finProdFinEquiv (i', j')) = f i := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
        exact ⟨fun ⟨i', j', hj', heq⟩ ↦ by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective heq); exact hj',
          fun hj ↦ ⟨i, j, hj, rfl⟩⟩
      rw [hflt]; exact (mem_powersetCard.mp (hf i)).2
    · intro f₁ _ f₂ _ heq; ext i j
      have hmem : finProdFinEquiv (i, j) ∈ (univ.biUnion fun i' : Fin r ↦
          (f₁ i').image fun j' : Fin m ↦ finProdFinEquiv (i', j')) ↔
          finProdFinEquiv (i, j) ∈ (univ.biUnion fun i' : Fin r ↦
          (f₂ i').image fun j' : Fin m ↦ finProdFinEquiv (i', j')) := by rw [heq]
      simp only [mem_biUnion, mem_univ, true_and, mem_image] at hmem
      constructor
      · intro h; obtain ⟨i', j', hj', heq'⟩ := hmem.mp ⟨i, j, h, rfl⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective heq'); exact hj'
      · intro h; obtain ⟨i', j', hj', heq'⟩ := hmem.mpr ⟨i, j, h, rfl⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective heq'); exact hj'
    · intro U hU
      refine ⟨fun i ↦ univ.filter fun j : Fin m ↦ finProdFinEquiv (i, j) ∈ U,
        Fintype.mem_piFinset.mpr fun i ↦ mem_powersetCard.mpr
          ⟨subset_univ _, (mem_filter.mp hU).2 i⟩, ?_⟩
      ext k; simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_filter]
      exact ⟨fun ⟨_, _, hj, h⟩ ↦ h ▸ hj, fun hk ↦ by
        obtain ⟨⟨i, j⟩, hij⟩ := finProdFinEquiv.surjective k; exact ⟨i, j, by rwa [hij], hij⟩⟩
  rw [hgood_card, htotal_card, hGoodU_card]; dsimp only [n]; push_cast
  field_simp [(by positivity : ((fib U₀).card : ℝ) ≠ 0)]

/-! ### Constructing `C'_{n,r,s}` and covering `C_{n,r,s}` for `n = r * m` -/

/-- Hypothesis interface matching the output of Lemma 11 (Amano's formula). -/
abbrev AmanoHyp (M₀ : ℕ) (C₀ K₁₁ : ℝ) : Prop :=
  ∀ (m' : ℕ), M₀ ≤ m' → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / (C₀ * Real.logb 2 (m' : ℝ)) →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (F : Ω → AC0ParityCircuit m'),
      (∀ ω : Ω, (F ω).altDepth ≤ 3 ∧ HasAndOutput (F ω) ∧
        ((F ω).size : ℝ) ≤ Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m' : ℝ) / δ))) ∧
      (∀ a : BitString m', (weight a : ℝ) ≤ (m' : ℝ) * (1 / 2 - δ) →
        (∀ ω : Ω, (F ω).eval a = false) ∧
        ((univ.filter fun ω : Ω ↦ (F ω).eval a = true).card : ℝ) / (Fintype.card Ω : ℝ) = 0) ∧
      (∀ a : BitString m', (m' : ℝ) / 2 ≤ (weight a : ℝ) →
        (3 / 4 : ℝ) ≤
          ((univ.filter fun ω : Ω ↦ (F ω).eval a = true).card : ℝ) / (Fintype.card Ω : ℝ))

/-- Divisible-length (`n = r * m`) depth-4 `AC⁰[⊕]` circuit with an OR output gate computing
`exactWeightFun (r * m) ((r * m) / 2)` from Amano's family at length `m`. -/
lemma lemma10_divisible {M₀ r m s : ℕ} (hr : 1 ≤ r) (hm_M0 : M₀ ≤ m) (hm : 16 ≤ m)
    (hm_even : Even m) (hs : 1 ≤ s) (hn16 : 16 ≤ r * m)
    {C₀ K₁₁ : ℝ} (hδ_ub : (s : ℝ) / (m : ℝ) ≤ 1 / (C₀ * Real.logb 2 (m : ℝ)))
    (hAmano : AmanoHyp M₀ C₀ K₁₁) :
    ∃ C : AC0ParityCircuit (r * m),
      C.altDepth ≤ 4 ∧
      HasOrOutput C ∧
      (C.size : ℝ) ≤
        ((r * m : ℕ) : ℝ) ^ (r + 1) *
          ((r : ℝ) * (2 * Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / ((s : ℝ) / (m : ℝ)))) +
            (m : ℝ) + ((m : ℝ) + 1) ^ (2 * s) + 2) + 1) + 1 ∧
      ∀ x : BitString (r * m), C.eval x = exactWeightFun (r * m) ((r * m) / 2) x := by
  classical
  let n := r * m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  let δ : ℝ := (s : ℝ) / (m : ℝ)
  have hδ_pos : 0 < δ := div_pos hs_pos hm_pos
  obtain ⟨Ω₁, _, hΩ₁_ne, F, hF_supp, hF_low, hF_high⟩ := hAmano m hm_M0 δ hδ_pos hδ_ub
  let Ω' := Equiv.Perm (Fin n) × (Fin r → Ω₁ × Ω₁)
  let P_m := exactMiddlePolyCircuit m s
  let bucketMap (π : Equiv.Perm (Fin n)) (i : Fin r) : Fin m → Fin n :=
    fun j ↦ π (finProdFinEquiv (i, j))
  have hbm_inj : ∀ π i, Function.Injective (bucketMap π i) := fun π i j₁ j₂ h ↦
    (Prod.mk.inj (finProdFinEquiv.injective (π.injective h))).2
  let piece (ω' : Ω') (p : Fin r × Fin 3) : AC0ParityCircuit n :=
    if p.2 = 0 then bucketSubstCircuit (bucketMap ω'.1 p.1) false (F (ω'.2 p.1).1)
    else if p.2 = 1 then bucketSubstCircuit (bucketMap ω'.1 p.1) true (F (ω'.2 p.1).2)
    else bucketSubstCircuit (bucketMap ω'.1 p.1) false P_m
  have hpiece_and : ∀ ω' p, HasAndOutput (piece ω' p) := fun ω' ⟨i, j⟩ ↦ by
    dsimp [piece]; fin_cases j
    · exact bucketSubstCircuit_hasAndOutput _ _ (hF_supp _).2.1
    · exact bucketSubstCircuit_hasAndOutput _ _ (hF_supp _).2.1
    · exact bucketSubstCircuit_hasAndOutput _ _ (bigAndCircuit_hasAndOutput _)
  have hpiece_depth : ∀ ω' p, (piece ω' p).altDepth ≤ 3 := fun ω' ⟨i, j⟩ ↦ by
    dsimp [piece]; fin_cases j
    · exact (bucketSubstCircuit_altDepth_le _ _ _).trans (hF_supp _).1
    · exact (bucketSubstCircuit_altDepth_le _ _ _).trans (hF_supp _).1
    · exact (bucketSubstCircuit_altDepth_le _ _ _).trans (exactMiddlePolyCircuit_altDepth_le m s)
  let C' (ω' : Ω') : AC0ParityCircuit n :=
    bigAndCollapse (fun idx : Fin (r * 3) ↦ piece ω' (finProdFinEquiv.symm idx))
      (fun idx ↦ hpiece_and ω' (finProdFinEquiv.symm idx))
  have hC'_depth : ∀ ω', (C' ω').altDepth ≤ 3 := fun ω' ↦ by
    refine (bigAndCollapse_altDepth_le _ _).trans ?_
    have hsup : (univ.sup fun idx : Fin (r * 3) ↦
        (piece ω' (finProdFinEquiv.symm idx)).altDepth) ≤ 3 :=
      Finset.sup_le fun idx _ ↦ hpiece_depth ω' _
    omega
  let B : ℝ :=
    (r : ℝ) * (2 * Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / δ)) +
      (m : ℝ) + ((m : ℝ) + 1) ^ (2 * s) + 2) + 1
  have hC'_size : ∀ ω', ((C' ω').size : ℝ) ≤ B := fun ω' ↦ by
    dsimp only [C']; rw [bigAndCollapse_size]
    have hsum : (∑ idx : Fin (r * 3), ((piece ω' (finProdFinEquiv.symm idx)).size : ℝ)) =
        ∑ i : Fin r, (((piece ω' (i, 0)).size : ℝ) + ((piece ω' (i, 1)).size : ℝ) +
          ((piece ω' (i, 2)).size : ℝ)) := by
      rw [Equiv.sum_comp finProdFinEquiv.symm (g := fun p ↦ ((piece ω' p).size : ℝ)),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.sum_univ_three]
    have hle_i : ∀ i : Fin r,
        ((piece ω' (i, 0)).size : ℝ) + ((piece ω' (i, 1)).size : ℝ) +
          ((piece ω' (i, 2)).size : ℝ) ≤
          2 * Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / δ)) +
            (m : ℝ) + ((m : ℝ) + 1) ^ (2 * s) + 2 := fun i ↦ by
      have h0 : ((piece ω' (i, 0)).size : ℝ) ≤
          Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / δ)) := by
        simpa [piece, bucketSubstCircuit] using (hF_supp (ω'.2 i).1).2.2
      have h1 : ((piece ω' (i, 1)).size : ℝ) ≤
          Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / δ)) + (m : ℝ) := by
        have hsz : (piece ω' (i, 1)).size = m + (F (ω'.2 i).2).size := by
          simp [piece, bucketSubstCircuit]
        rw [hsz]; push_cast; linarith [(hF_supp (ω'.2 i).2).2.2]
      have h2 : ((piece ω' (i, 2)).size : ℝ) ≤ ((m : ℝ) + 1) ^ (2 * s) + 2 := by
        have hsz : (piece ω' (i, 2)).size = P_m.size := by simp [piece, bucketSubstCircuit]
        rw [hsz]; exact_mod_cast exactMiddlePolyCircuit_size_le m s
      linarith
    push_cast; rw [hsum]
    have hsum_le : (∑ i : Fin r, (((piece ω' (i, 0)).size : ℝ) + ((piece ω' (i, 1)).size : ℝ) +
        ((piece ω' (i, 2)).size : ℝ))) ≤
        (r : ℝ) * (2 * Real.exp (K₁₁ * Real.sqrt (Real.logb 2 (m : ℝ) / δ)) +
          (m : ℝ) + ((m : ℝ) + 1) ^ (2 * s) + 2) :=
      (Finset.sum_le_sum fun i _ ↦ hle_i i).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    dsimp [B]; linarith
  have hC'_eval_iff : ∀ (ω' : Ω') (a : BitString n),
      (C' ω').eval a = true ↔
        ∀ i : Fin r,
          (F (ω'.2 i).1).eval (bucketVec ω'.1 a i) = true ∧
          (F (ω'.2 i).2).eval (fun j ↦ !(bucketVec ω'.1 a i j)) = true ∧
          P_m.eval (bucketVec ω'.1 a i) = true := by
    intro ω' a; dsimp only [C']; rw [bigAndCollapse_eval, decide_eq_true_eq]
    have hev : ∀ (i : Fin r),
        ((piece ω' (i, 0)).eval a = true ↔ (F (ω'.2 i).1).eval (bucketVec ω'.1 a i) = true) ∧
        ((piece ω' (i, 1)).eval a = true ↔
          (F (ω'.2 i).2).eval (fun j ↦ !(bucketVec ω'.1 a i j)) = true) ∧
        ((piece ω' (i, 2)).eval a = true ↔ P_m.eval (bucketVec ω'.1 a i) = true) := fun i ↦ by
      refine ⟨?_, ?_, ?_⟩
      · simp only [piece, ↓reduceIte, bucketSubstCircuit_eval (hbm_inj ω'.1 i)]; rfl
      · simp only [piece, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
          bucketSubstCircuit_eval (hbm_inj ω'.1 i)]; rfl
      · simp only [piece, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
          ↓reduceIte, bucketSubstCircuit_eval (hbm_inj ω'.1 i)]; rfl
    constructor
    · intro h i
      exact ⟨(hev i).1.mp (by simpa using h (finProdFinEquiv (i, 0))),
        (hev i).2.1.mp (by simpa using h (finProdFinEquiv (i, 1))),
        (hev i).2.2.mp (by simpa using h (finProdFinEquiv (i, 2)))⟩
    · intro h idx
      rcases hpair : finProdFinEquiv.symm idx with ⟨i, j⟩
      fin_cases j
      · exact (hev i).1.mpr (h i).1
      · exact (hev i).2.1.mpr (h i).2.1
      · exact (hev i).2.2.mpr (h i).2.2
  have hC'_sound_ne : ∀ (ω' : Ω') (a : BitString n), weight a ≠ n / 2 →
      (C' ω').eval a = false := by
    intro ω' a hne; by_contra htrue
    have hall := (hC'_eval_iff ω' a).mp (Bool.eq_true_of_not_eq_false htrue)
    have hbw : ∀ i : Fin r, weight (bucketVec ω'.1 a i) = m / 2 := fun i ↦ by
      let y := bucketVec ω'.1 a i; obtain ⟨hyF, hyG, hyP⟩ := hall i
      have hm_half : (m : ℝ) * (1 / 2 - δ) = (m : ℝ) / 2 - (s : ℝ) := by
        dsimp [δ]; field_simp [hm_pos.ne']
      have hm_even_r : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
        obtain ⟨mh, rfl⟩ := hm_even
        rw [show mh + mh = 2 * mh by ring, Nat.mul_div_right _ (by omega)]; push_cast; ring
      have h1 : ¬ ((weight y : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)) := fun hlow ↦ by
        have := (hF_low y hlow).1 (ω'.2 i).1; rw [this] at hyF; cases hyF
      have h2 : ¬ ((weight (fun j ↦ !(y j)) : ℝ) ≤ (m : ℝ) * (1 / 2 - δ)) := fun hlow ↦ by
        have := (hF_low _ hlow).1 (ω'.2 i).2; rw [this] at hyG; cases hyG
      have _hm_z : (m / 2 : ℤ) = ((m / 2 : ℕ) : ℤ) := by obtain ⟨mh, rfl⟩ := hm_even; omega
      have hlo : (m / 2 : ℤ) - (s : ℤ) ≤ (weight y : ℤ) := by
        have hlt_r : (m : ℝ) / 2 - (s : ℝ) < (weight y : ℝ) := by linarith
        rw [← hm_even_r] at hlt_r
        have hlt_z : ((m / 2 : ℕ) : ℤ) - (s : ℤ) < (weight y : ℤ) := by exact_mod_cast hlt_r
        omega
      have hhi : (weight y : ℤ) ≤ (m / 2 : ℤ) + (s : ℤ) := by
        have hgt : (m : ℝ) / 2 - (s : ℝ) < (weight (fun j ↦ !(y j)) : ℝ) := by linarith
        rw [weight_compl_bitString] at hgt
        have hm_cast : ((m - weight y : ℕ) : ℝ) = (m : ℝ) - (weight y : ℝ) := by
          exact_mod_cast Nat.cast_sub ((Finset.card_filter_le _ _).trans_eq (by simp))
        rw [hm_cast] at hgt
        have hlt_r : (weight y : ℝ) < (m : ℝ) / 2 + (s : ℝ) := by linarith
        rw [← hm_even_r] at hlt_r
        have hlt_z : (weight y : ℤ) < ((m / 2 : ℕ) : ℤ) + (s : ℤ) := by exact_mod_cast hlt_r
        omega
      exact (exactMiddlePolyCircuit_eval hlo hhi).mp hyP
    have hsum_eq : ∑ i : Fin r, weight (bucketVec ω'.1 a i) = r * (m / 2) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hbw i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [sum_weight_bucketVec] at hsum_eq
    have hn_half : n / 2 = r * (m / 2) := by
      obtain ⟨mh, rfl⟩ := hm_even
      rw [show n = 2 * (r * mh) by dsimp [n]; ring, show mh + mh = 2 * mh by ring,
        Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    exact hne (hsum_eq.trans hn_half.symm)
  let p : ℝ := ((n : ℝ) ^ r)⁻¹
  have hp_pos : 0 < p := by positivity
  have hC'_acc_prob : ∀ a : BitString n, weight a = n / 2 →
      p ≤ ((univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card : ℝ) /
        (Fintype.card Ω' : ℝ) := by
    intro a ha
    let GoodPerms := univ.filter fun π : Equiv.Perm (Fin n) ↦
      ∀ i : Fin r, weight (bucketVec π a i) = m / 2
    have hfor_pi : ∀ π ∈ GoodPerms,
        ((1 / 2 : ℝ) ^ r) * (Fintype.card (Fin r → Ω₁ × Ω₁) : ℝ) ≤
          ((univ.filter fun pairs : Fin r → Ω₁ × Ω₁ ↦
            (C' (π, pairs)).eval a = true).card : ℝ) := by
      intro π hπ
      have hbal : ∀ i : Fin r, weight (bucketVec π a i) = m / 2 := (mem_filter.mp hπ).2
      have hfilt_pairs : (univ.filter fun pairs : Fin r → Ω₁ × Ω₁ ↦
          (C' (π, pairs)).eval a = true) =
          Fintype.piFinset (fun i : Fin r ↦
            (univ.filter fun ω₁ : Ω₁ ↦ (F ω₁).eval (bucketVec π a i) = true) ×ˢ
            (univ.filter fun ω₂ : Ω₁ ↦
              (F ω₂).eval (fun j ↦ !(bucketVec π a i j)) = true)) := by
        ext pairs; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_product]
        rw [hC'_eval_iff]
        exact ⟨fun h i ↦ ⟨(h i).1, (h i).2.1⟩, fun h i ↦ ⟨(h i).1, (h i).2,
          (exactMiddlePolyCircuit_eval
            (by dsimp only; rw [hbal i]; omega) (by dsimp only; rw [hbal i]; omega)).mpr (hbal i)⟩⟩
      rw [hfilt_pairs, Fintype.card_piFinset]; push_cast
      have hprod_ge : ∏ _i : Fin r, ((1 / 2 : ℝ) * (Fintype.card (Ω₁ × Ω₁) : ℝ)) ≤
          ∏ i : Fin r, (((univ.filter fun ω₁ : Ω₁ ↦
              (F ω₁).eval (bucketVec π a i) = true).card : ℝ) *
            ((univ.filter fun ω₂ : Ω₁ ↦
              (F ω₂).eval (fun j ↦ !(bucketVec π a i j)) = true).card : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        have hwi := hbal i
        have hm_even_r : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
          obtain ⟨mh, rfl⟩ := hm_even
          rw [show mh + mh = 2 * mh by ring, Nat.mul_div_right _ (by omega)]; push_cast; ring
        have hhigh1 := hF_high (bucketVec π a i) (by rw [hwi, hm_even_r])
        have hhigh2 := hF_high (fun j ↦ !(bucketVec π a i j)) (by
          rw [weight_compl_bitString, hwi, show m - m / 2 = m / 2 by
            obtain ⟨mh, rfl⟩ := hm_even; omega, hm_even_r])
        have hΩ₁_pos : (0 : ℝ) < (Fintype.card Ω₁ : ℝ) := by positivity
        rw [le_div_iff₀ hΩ₁_pos] at hhigh1 hhigh2
        rw [Fintype.card_prod]; push_cast
        have hmul := mul_le_mul hhigh1 hhigh2 (by positivity) (by positivity)
        nlinarith [show (0 : ℝ) ≤ (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₁ : ℝ) by positivity]
      simp only [Finset.card_product, Nat.cast_mul, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at hprod_ge ⊢
      have hcard_fn : (Fintype.card (Fin r → Ω₁ × Ω₁) : ℝ) =
          (Fintype.card (Ω₁ × Ω₁) : ℝ) ^ r := by
        rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
      rw [hcard_fn, ← mul_pow]; exact hprod_ge
    have hsub_card : GoodPerms.sum (fun π ↦
        (univ.filter fun pairs : Fin r → Ω₁ × Ω₁ ↦ (C' (π, pairs)).eval a = true).card) ≤
        (univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card := by
      have hsigma : (univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card =
          ∑ π : Equiv.Perm (Fin n),
            (univ.filter fun pairs : Fin r → Ω₁ × Ω₁ ↦ (C' (π, pairs)).eval a = true).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun ω' _ ↦ ⟨ω'.1, ω'.2⟩)
          (fun ⟨π, pairs⟩ hω' ↦ mem_sigma.mpr ⟨mem_univ π,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω').2⟩⟩)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
          (fun ⟨π, pairs⟩ hm' ↦ ⟨(π, pairs),
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hm').2).2⟩, rfl⟩)
      rw [hsigma]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hsum_ge : (GoodPerms.card : ℝ) * ((1 / 2 : ℝ) ^ r) *
        (Fintype.card (Fin r → Ω₁ × Ω₁) : ℝ) ≤
        ((univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card : ℝ) := by
      have h1 := Finset.sum_le_sum hfor_pi
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (GoodPerms.sum (fun π ↦ ((univ.filter fun pairs : Fin r → Ω₁ × Ω₁ ↦
            (C' (π, pairs)).eval a = true).card : ℝ))) ≤
          ((univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card : ℝ) := by
            exact_mod_cast hsub_card
      linarith [show (GoodPerms.card : ℝ) * ((1 / 2 : ℝ) ^ r *
          (Fintype.card (Fin r → Ω₁ × Ω₁) : ℝ)) =
        (GoodPerms.card : ℝ) * ((1 / 2 : ℝ) ^ r) * (Fintype.card (Fin r → Ω₁ × Ω₁) : ℝ) by ring]
    have hperm_prob : (1 / (2 * Real.sqrt (m : ℝ)) ^ r) ≤
        (GoodPerms.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      rw [perm_balanced_buckets_prob hm_even ha]
      have hpow_lb : ((2 : ℝ) ^ m) ^ r / (2 * Real.sqrt (m : ℝ)) ^ r ≤
          (m.choose (m / 2) : ℝ) ^ r := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity)
          (PaperLib.BooleanCube.choose_half_ge_two_pow_div (by omega)) r
      have hpow_eq : ((2 : ℝ) ^ m) ^ r = (2 : ℝ) ^ n := by rw [← pow_mul, mul_comm m r]
      have hchoose_ub : (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n := by
        have hle := Finset.single_le_sum (f := fun k ↦ n.choose k) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n 2)))
        rw [Nat.sum_range_choose n] at hle; exact_mod_cast hle
      have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
      calc 1 / (2 * Real.sqrt (m : ℝ)) ^ r
          = (2 : ℝ) ^ n / (2 * Real.sqrt (m : ℝ)) ^ r / (2 : ℝ) ^ n := by field_simp
        _ ≤ (m.choose (m / 2) : ℝ) ^ r / (2 : ℝ) ^ n := by
            rw [← hpow_eq]; exact div_le_div_of_nonneg_right hpow_lb (by positivity)
        _ ≤ (m.choose (m / 2) : ℝ) ^ r / (n.choose (n / 2) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hch_pos hchoose_ub
    have h4sqrt_le_n : 4 * Real.sqrt (m : ℝ) ≤ (n : ℝ) := by
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hr
      have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have hsq : (4 * Real.sqrt (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]; nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hprob_ge_p : p ≤ (1 / 2 : ℝ) ^ r * (1 / (2 * Real.sqrt (m : ℝ)) ^ r) := by
      rw [show (1 / 2 : ℝ) ^ r * (1 / (2 * Real.sqrt (m : ℝ)) ^ r) =
          ((4 * Real.sqrt (m : ℝ)) ^ r)⁻¹ by
        rw [one_div, one_div, inv_pow, ← mul_inv, ← mul_pow]; congr 1; ring]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h4sqrt_le_n r)
    have hΩ'_card : (Fintype.card Ω' : ℝ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (Fintype.card (Fin r → Ω₁ × Ω₁) : ℝ) := by
      rw [Fintype.card_prod]; push_cast; rfl
    calc p ≤ (1 / 2 : ℝ) ^ r * (1 / (2 * Real.sqrt (m : ℝ)) ^ r) := hprob_ge_p
      _ ≤ (1 / 2 : ℝ) ^ r * ((GoodPerms.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) :=
            mul_le_mul_of_nonneg_left hperm_prob (by positivity)
      _ = ((GoodPerms.card : ℝ) * (1 / 2 : ℝ) ^ r * (Fintype.card (Fin r → Ω₁ × Ω₁) : ℝ)) /
            ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              (Fintype.card (Fin r → Ω₁ × Ω₁) : ℝ)) := by
            field_simp [(by positivity : (Fintype.card (Fin r → Ω₁ × Ω₁) : ℝ) ≠ 0),
              (by positivity : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0)]
      _ ≤ ((univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card : ℝ) /
            (Fintype.card Ω' : ℝ) := by
            rw [hΩ'_card]; exact div_le_div_of_nonneg_right hsum_ge (by positivity)
  let t : ℕ := n ^ (r + 1)
  let Ω_cov := Fin t → Ω'
  let C_cov (ωs : Ω_cov) : AC0ParityCircuit n := bigOrCircuit (fun k : Fin t ↦ C' (ωs k))
  have hbad_exists : ∃ ωs : Ω_cov, ∀ a : BitString n, weight a = n / 2 →
      (C_cov ωs).eval a = true := by
    let Bad := univ.filter fun ωs : Ω_cov ↦
      ∃ a : BitString n, weight a = n / 2 ∧ (C_cov ωs).eval a = false
    have hBad_lt : (Bad.card : ℝ) < (Fintype.card Ω_cov : ℝ) := by
      have hunion : Bad ⊆ (univ.filter fun a : BitString n ↦ weight a = n / 2).biUnion
          (fun a ↦ univ.filter fun ωs : Ω_cov ↦ (C_cov ωs).eval a = false) := by
        intro ωs hωs; obtain ⟨a, ha, hfalse⟩ := (mem_filter.mp hωs).2
        exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, mem_filter.mpr ⟨mem_univ _,
          hfalse⟩⟩
      have hcard_le : (Bad.card : ℝ) ≤
          ∑ a ∈ univ.filter (fun a : BitString n ↦ weight a = n / 2),
            ((univ.filter fun ωs : Ω_cov ↦ (C_cov ωs).eval a = false).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hunion).trans Finset.card_biUnion_le
      have hterm : ∀ a ∈ univ.filter (fun a : BitString n ↦ weight a = n / 2),
          ((univ.filter fun ωs : Ω_cov ↦ (C_cov ωs).eval a = false).card : ℝ) /
            (Fintype.card Ω_cov : ℝ) ≤ Real.exp (- (n : ℝ)) := by
        intro a ha; have hwa : weight a = n / 2 := (mem_filter.mp ha).2
        have hfilt_cov : (univ.filter fun ωs : Ω_cov ↦ (C_cov ωs).eval a = false) =
            Fintype.piFinset (fun _ : Fin t ↦ univ.filter fun ω' : Ω' ↦ (C' ω').eval a =
              false) := by
          ext ωs; rw [mem_filter, Fintype.mem_piFinset]
          simp only [mem_univ, true_and, mem_filter, C_cov, ← Bool.not_eq_true, bigOrCircuit_eval,
            decide_eq_true_eq]
          push Not; simp only [Bool.not_eq_true]
        rw [hfilt_cov, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fun, Fintype.card_fin]; push_cast; rw [← div_pow]
        have hcompl : (univ.filter fun ω' : Ω' ↦ (C' ω').eval a = false).card =
            Fintype.card Ω' - (univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card := by
          have hdisj : Disjoint (univ.filter fun ω' : Ω' ↦ (C' ω').eval a = false)
              (univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true) := by
            rw [Finset.disjoint_filter]; intro ω' _ h1 h2; rw [h1] at h2; cases h2
          have hun : (univ.filter fun ω' : Ω' ↦ (C' ω').eval a = false) ∪
              (univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true) = univ := by ext ω'; simp
          have := Finset.card_union_of_disjoint hdisj; rw [hun, card_univ] at this; omega
        have hle_Ω' : (univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card ≤
            Fintype.card Ω' := (Finset.card_filter_le _ _).trans_eq card_univ
        rw [hcompl, Nat.cast_sub hle_Ω', sub_div, div_self (by positivity)]
        have hp_le : 1 - ((univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card : ℝ) /
            (Fintype.card Ω' : ℝ) ≤ 1 - p := by linarith [hC'_acc_prob a hwa]
        have hnn : 0 ≤ 1 - ((univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card : ℝ) /
            (Fintype.card Ω' : ℝ) := by
          have : ((univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card : ℝ) ≤
              (Fintype.card Ω' : ℝ) := by exact_mod_cast hle_Ω'
          rw [sub_nonneg, div_le_one (by positivity)]; exact this
        have hexp_pt : (1 - p) ^ t ≤ Real.exp (- p * (t : ℝ)) := by
          have hle1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
          calc (1 - p) ^ t ≤ (Real.exp (-p)) ^ t := pow_le_pow_left₀ (le_trans hnn hp_le) hle1 t
            _ = Real.exp ((t : ℝ) * (-p)) := (Real.exp_nat_mul (-p) t).symm
            _ = Real.exp (-p * (t : ℝ)) := by ring_nf
        have hpt_eq : p * (t : ℝ) = (n : ℝ) := by
          dsimp only [p, t]; rw [pow_succ']; push_cast
          field_simp [(by positivity : (n : ℝ) ^ r ≠ 0)]
        calc (1 - ((univ.filter fun ω' : Ω' ↦ (C' ω').eval a = true).card : ℝ) /
                (Fintype.card Ω' : ℝ)) ^ t
            ≤ (1 - p) ^ t := pow_le_pow_left₀ hnn hp_le t
          _ ≤ Real.exp (-p * (t : ℝ)) := hexp_pt
          _ = Real.exp (-(n : ℝ)) := by rw [← hpt_eq]; ring_nf
      have hdiv_lt : (Bad.card : ℝ) / (Fintype.card Ω_cov : ℝ) < 1 := by
        have hΩ_cov_pos : (0 : ℝ) < (Fintype.card Ω_cov : ℝ) := by positivity
        have hsum_div : (Bad.card : ℝ) / (Fintype.card Ω_cov : ℝ) ≤
            (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
          calc (Bad.card : ℝ) / (Fintype.card Ω_cov : ℝ)
              ≤ (∑ a ∈ univ.filter (fun a : BitString n ↦ weight a = n / 2),
                  ((univ.filter fun ωs : Ω_cov ↦ (C_cov ωs).eval a = false).card : ℝ)) /
                  (Fintype.card Ω_cov : ℝ) :=
                div_le_div_of_nonneg_right hcard_le hΩ_cov_pos.le
            _ = ∑ a ∈ univ.filter (fun a : BitString n ↦ weight a = n / 2),
                  ((univ.filter fun ωs : Ω_cov ↦ (C_cov ωs).eval a = false).card : ℝ) /
                    (Fintype.card Ω_cov : ℝ) := Finset.sum_div _ _ _
            _ ≤ ∑ _a ∈ univ.filter (fun a : BitString n ↦ weight a = n / 2),
                  Real.exp (-(n : ℝ)) := Finset.sum_le_sum hterm
            _ ≤ (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                exact_mod_cast (Finset.card_filter_le (univ : Finset (BitString n)) _).trans_eq
                  (by simp [BitString])
        have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          norm_num at this; linarith
        have h2n_lt_en : (2 : ℝ) ^ n < Real.exp (n : ℝ) := by
          calc (2 : ℝ) ^ n < (Real.exp 1) ^ n := pow_lt_pow_left₀ h2_lt_e (by norm_num) (by omega)
            _ = Real.exp ((n : ℝ) * 1) := (Real.exp_nat_mul 1 n).symm
            _ = Real.exp (n : ℝ) := by ring_nf
        have hprod_lt : (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) < 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]; exact h2n_lt_en
        exact hsum_div.trans_lt hprod_lt
      exact (div_lt_one (by positivity)).mp hdiv_lt
    by_contra hno; push Not at hno
    have hBad_eq : Bad = univ := by
      ext ωs; simp only [Bad, mem_filter, mem_univ, true_and, iff_true]
      obtain ⟨a, ha, hne⟩ := hno ωs; exact ⟨a, ha, Bool.eq_false_of_not_eq_true hne⟩
    rw [hBad_eq, card_univ] at hBad_lt; exact lt_irrefl _ hBad_lt
  obtain ⟨ωs, hωs_acc⟩ := hbad_exists
  refine ⟨C_cov ωs, ?_, bigOrCircuit_hasOrOutput _, ?_, ?_⟩
  · refine (bigOrCircuit_altDepth_le _).trans ?_
    have hsup : (univ.sup fun k : Fin t ↦ (C' (ωs k)).altDepth) ≤ 3 :=
      Finset.sup_le fun k _ ↦ hC'_depth (ωs k)
    omega
  · dsimp only [C_cov]; rw [bigOrCircuit_size]; push_cast
    have hsum : (∑ k : Fin t, ((C' (ωs k)).size : ℝ)) ≤ (t : ℝ) * B :=
      (Finset.sum_le_sum fun k _ ↦ hC'_size (ωs k)).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have ht_eq : (t : ℝ) = (n : ℝ) ^ (r + 1) := by dsimp [t]; push_cast; rfl
    rw [ht_eq] at hsum; dsimp only [B, n, δ] at hsum; push_cast at hsum; linarith
  · intro x
    dsimp only [C_cov]
    rw [Bool.eq_iff_iff, exactWeightFun_eq_true_iff, bigOrCircuit_eval, decide_eq_true_eq]
    exact ⟨fun ⟨k, hk⟩ ↦ by_contra (fun hne ↦ by
        have hf := hC'_sound_ne (ωs k) x hne; rw [hf] at hk; cases hk),
      fun hx ↦ by simpa [C_cov, bigOrCircuit_eval] using hωs_acc x hx⟩

end Papers.lipics_ccc_2019_23
