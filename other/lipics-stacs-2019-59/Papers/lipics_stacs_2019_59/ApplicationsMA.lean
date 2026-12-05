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

public import Papers.lipics_stacs_2019_59.Amplification
public import Papers.lipics_stacs_2019_59.Models

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-complexity foundations for Section 5.1 (`MA ∩ coMA` and Lemma 13)

This module proves:

1. **Decision-tree path helpers** (`pathTerm`, `pathCoords`) and **bitstring/Fin encodings**
   (`bitsToNat`, `natToBits`, `bitsFinEquiv`, `liftDTToProto`, `maCC_composeInd_le`).
2. **Lemma 13** (`lemma13_monochromatic_lower_bound`): if `f` has no satisfiable monochromatic
   conjunction of width `< k`, then `CautiousBPP^{NP[1]dt}(f) ≥ min(k, BPP^{dt}(f))`.
3. **Section 5.1 (`MA ∩ coMA`)**: defines `maSepFn ℓ` on `2 * ℓ * ℓ` bits, proves `MA^{dt}` and
   `coMA^{dt}` upper bounds (`≤ d + 1` when `ℓ = 2 ^ d`), proves that `maSepFn ℓ` has no
   monochromatic conjunction of width `≤ ℓ / 2` and satisfies `BPP^{dt}(maSepFn ℓ) ≥ ℓ / 2`, and
   deduces `CautiousBPP^{NP[1]dt}(maSepFn ℓ) ≥ ℓ / 2`.
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Finset

/-! ### Path conjunctions and decision-tree query sets -/

section TreePaths

/-- The conjunction of literals queried by decision tree `t` when evaluated on input `z`. -/
@[expose] public def pathTerm {n : ℕ} {β : Type*} :
    DecisionTree (Fin n) β → (Fin n → Bool) → Term n
  | .leaf _, _ => []
  | .node i t₀ t₁, z =>
      (i, z i) :: if z i then pathTerm t₁ z else pathTerm t₀ z

public theorem pathTerm_length_le {n : ℕ} {β : Type*}
    (t : DecisionTree (Fin n) β) (z : Fin n → Bool) :
    (pathTerm t z).length ≤ t.depth := by
  induction t with
  | leaf _ => simp [pathTerm, DecisionTree.depth]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pathTerm, List.length_cons, DecisionTree.depth]
    cases z i <;> simp <;> omega

public theorem pathTerm_eval_self {n : ℕ} {β : Type*}
    (t : DecisionTree (Fin n) β) (z : Fin n → Bool) :
    Term.eval (pathTerm t z) z = true := by
  induction t with
  | leaf _ => simp [pathTerm, Term.eval_eq]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pathTerm, Term.eval_eq_true_iff, List.mem_cons, forall_eq_or_imp, true_and]
    cases z i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (Term.eval_eq_true_iff _ _).mp ih₀
    · exact (Term.eval_eq_true_iff _ _).mp ih₁

public theorem eval_eq_of_pathTerm {n : ℕ} {β : Type*}
    (t : DecisionTree (Fin n) β) (z z' : Fin n → Bool)
    (h : Term.eval (pathTerm t z) z' = true) :
    t.eval z' = t.eval z := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pathTerm, Term.eval_eq_true_iff, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨hi, hrest⟩ := h
    simp only [DecisionTree.eval_node, hi]
    cases hz : z i
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      exact ih₀ ((Term.eval_eq_true_iff _ _).mpr hrest)
    · simp only [hz, ↓reduceIte] at hrest ⊢
      exact ih₁ ((Term.eval_eq_true_iff _ _).mpr hrest)

/-- The set of coordinates queried by decision tree `t` along input `z`. -/
@[expose] public def pathCoords {n : ℕ} {β : Type*} (t : DecisionTree (Fin n) β)
    (z : Fin n → Bool) : Finset (Fin n) :=
  ((pathTerm t z).map Prod.fst).toFinset

public theorem pathCoords_card_le {n : ℕ} {β : Type*}
    (t : DecisionTree (Fin n) β) (z : Fin n → Bool) :
    (pathCoords t z).card ≤ t.depth := by
  calc (pathCoords t z).card
      ≤ ((pathTerm t z).map Prod.fst).length := List.toFinset_card_le _
    _ = (pathTerm t z).length := List.length_map _
    _ ≤ t.depth := pathTerm_length_le t z

public theorem eval_eq_of_agree_pathCoords {n : ℕ} {β : Type*}
    (t : DecisionTree (Fin n) β) (z z' : Fin n → Bool)
    (h : ∀ i ∈ pathCoords t z, z' i = z i) :
    t.eval z' = t.eval z := by
  refine eval_eq_of_pathTerm t z z' ((Term.eval_eq_true_iff _ _).mpr fun p hp => ?_)
  have hz : z p.1 = p.2 := (Term.eval_eq_true_iff _ _).mp (pathTerm_eval_self t z) p hp
  have hmem : p.1 ∈ pathCoords t z :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [h p.1 hmem, hz]

end TreePaths

/-! ### Lemma 13: Monochromatic-conjunction lower bound -/

section Lemma13

/-- A satisfiable conjunction `t` is `b`-monochromatic for `f` if it accepts at least one input
and rejects all `(!b)`-inputs of `f` (Section 5.1). -/
@[expose] public def IsMonochromaticTerm {n : ℕ} (f : PartialBoolFun (Fin n → Bool))
    (b : Bool) (t : Term n) : Prop :=
  (∃ z, Term.eval t z = true) ∧ ∀ z, f z = some (!b) → Term.eval t z = false

/-- Drop DNF queries from a `CautiousLeafDT` tree, mapping `.query _ flip` to `flip`. -/
private def cautiousTreeToBPP {n : ℕ} :
    DecisionTree (Fin n) (CautiousLeafDT n) → DecisionTree (Fin n) Bool
  | .leaf (.direct b) => .leaf b
  | .leaf (.query _ flip) => .leaf flip
  | .node i t₀ t₁ => .node i (cautiousTreeToBPP t₀) (cautiousTreeToBPP t₁)

private theorem cautiousTreeToBPP_depth {n : ℕ} (t : DecisionTree (Fin n) (CautiousLeafDT n)) :
    (cautiousTreeToBPP t).depth = t.depth := by
  induction t with
  | leaf lf => cases lf <;> rfl
  | node _ _ _ ih₀ ih₁ => simp [cautiousTreeToBPP, DecisionTree.depth, ih₀, ih₁]

private theorem cautiousTreeToBPP_eval {n : ℕ} (t : DecisionTree (Fin n) (CautiousLeafDT n))
    (z : Fin n → Bool) :
    (cautiousTreeToBPP t).eval z =
      match t.eval z with
      | .direct b => b
      | .query _ flip => flip := by
  induction t with
  | leaf lf => cases lf <;> rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [cautiousTreeToBPP, DecisionTree.eval_node]
    cases z i <;> [exact ih₀; exact ih₁]

/-- **Lemma 13**: If `f` has no satisfiable monochromatic conjunction of width `< k`, then
`CautiousBPP^{NP[1]dt}(f) ≥ min(k, BPP^{dt}(f))`. -/
public theorem lemma13_monochromatic_lower_bound {n k : ℕ}
    (f : PartialBoolFun (Fin n → Bool))
    (hmono : ∀ (b : Bool) (t : Term n), t.length < k → ¬ IsMonochromaticTerm f b t) :
    min (k : ℕ∞) (bppDT f) ≤ cautiousBPPNP1DT f := by
  rw [cautiousBPPNP1DT_eq, cautiousBPPNP1DTWith_eq]
  refine le_iInf fun ⟨T, hT⟩ => ?_
  by_cases hcost : k ≤ T.cost
  · exact (min_le_left _ _).trans (by exact_mod_cast hcost)
  · push Not at hcost
    have hDfalse : ∀ (s : Fin T.r → Bool) (z : Fin n → Bool) (D : DNF n) (flip : Bool),
        (T.trees s).eval z = .query D flip → DNF.eval D z = false := by
      intro s z D flip hleaf
      by_contra hne
      have hDt : DNF.eval D z = true := Bool.eq_true_of_not_eq_false hne
      obtain ⟨term, htermD, htermz⟩ := (DNF.eval_eq_true_iff D z).mp hDt
      let C : Term n := pathTerm (T.trees s) z ++ term
      have hClen : C.length < k := by
        have h1 : (pathTerm (T.trees s) z).length ≤ T.maxDepth :=
          (pathTerm_length_le _ _).trans
            (Finset.le_sup (f := fun s' => (T.trees s').depth) (mem_univ s))
        have h2 : term.length ≤ T.maxWidth := by
          have h2a : term.length ≤ DNF.width D := DNF.length_le_width htermD
          have h2b : DNF.width D ≤ treeLeafMax CautiousLeafDT.width (T.trees s) := by
            have := le_treeLeafMax_eval CautiousLeafDT.width (T.trees s) z
            simpa [hleaf, CautiousLeafDT.width_direct, CautiousLeafDT.width_query] using this
          have h2c : treeLeafMax CautiousLeafDT.width (T.trees s) ≤ T.maxWidth :=
            Finset.le_sup (f := fun s' => treeLeafMax CautiousLeafDT.width (T.trees s'))
              (mem_univ s)
          omega
        have : C.length = (pathTerm (T.trees s) z).length + term.length := List.length_append
        rw [CautiousBPPNP1DT.cost_eq] at hcost
        omega
      have hCz : Term.eval C z = true := by
        rw [Term.eval_eq_true_iff]
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact (Term.eval_eq_true_iff _ _).mp (pathTerm_eval_self _ _) p h1
        · exact (Term.eval_eq_true_iff _ _).mp htermz p h2
      have hCmono : IsMonochromaticTerm f (!flip) C := by
        refine ⟨⟨z, hCz⟩, fun z' hfz' => ?_⟩
        rw [Bool.not_not] at hfz'
        by_contra hCne
        have hCz' : Term.eval C z' = true := Bool.eq_true_of_not_eq_false hCne
        have hpath' : Term.eval (pathTerm (T.trees s) z) z' = true :=
          (Term.eval_eq_true_iff _ _).mpr fun p hp =>
            (Term.eval_eq_true_iff _ _).mp hCz' p (List.mem_append_left _ hp)
        have hterm' : Term.eval term z' = true :=
          (Term.eval_eq_true_iff _ _).mpr fun p hp =>
            (Term.eval_eq_true_iff _ _).mp hCz' p (List.mem_append_right _ hp)
        have heval' : (T.trees s).eval z' = .query D flip :=
          (eval_eq_of_pathTerm _ _ _ hpath').trans hleaf
        have hDz' : DNF.eval D z' = true :=
          (DNF.eval_eq_true_iff D z').mpr ⟨term, htermD, hterm'⟩
        have hcaut := (hT z' flip hfz').1 s (by simp [heval', CautiousLeafDT.isQuery_query])
        simp [CautiousBPPNP1DT.evalBranch_eq, heval', CautiousLeafDT.eval_query, hDz'] at hcaut
      exact hmono (!flip) C hClen hCmono
    let T' : BPPDT n := ⟨T.r, fun s => cautiousTreeToBPP (T.trees s)⟩
    have hT'solves : T'.Solves (3 / 4) f := by
      intro z b hfz
      have heq : ∀ s, (T'.trees s).eval z = T.evalBranch s z := fun s => by
        simp only [T', CautiousBPPNP1DT.evalBranch_eq]
        rw [cautiousTreeToBPP_eval]
        cases hl : (T.trees s).eval z with
        | direct b' => rfl
        | query D flip =>
          have hDf := hDfalse s z D flip hl
          simp [CautiousLeafDT.eval_query, hDf]
      simpa [heq] using (hT z b hfz).2
    have hT'cost : T'.cost ≤ T.cost := by
      have hd : T'.cost ≤ T.maxDepth := by
        refine Finset.sup_le fun s _ => ?_
        rw [show (T'.trees s).depth = (T.trees s).depth from cautiousTreeToBPP_depth _]
        exact Finset.le_sup (f := fun s' => (T.trees s').depth) (mem_univ s)
      exact hd.trans (Nat.le_add_right _ _)
    exact (min_le_right _ _).trans ((bppDT_le_cost hT'solves).trans (by exact_mod_cast hT'cost))

end Lemma13

/-! ### Bitstring/Fin encodings and lifting `MADT` to `MACC` -/

section BitEncodings

/-- Convert a bitstring `w : Fin d → Bool` to a natural number `< 2 ^ d`. -/
@[expose] public def bitsToNat : ∀ {d : ℕ}, (Fin d → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, w => (if w 0 then 1 else 0) + 2 * bitsToNat (fun i => w i.succ)

public theorem bitsToNat_lt {d : ℕ} (w : Fin d → Bool) : bitsToNat w < 2 ^ d := by
  induction d with
  | zero => simp [bitsToNat]
  | succ d ih =>
    simp only [bitsToNat, pow_succ']
    have := ih (fun i => w i.succ)
    cases w 0 <;> simp <;> omega

/-- Convert `a < 2 ^ d` to its `d`-bit binary representation. -/
@[expose] public def natToBits : ∀ (d : ℕ), ℕ → (Fin d → Bool)
  | 0, _ => Fin.elim0
  | d + 1, a => Fin.cons (a % 2 == 1) (natToBits d (a / 2))

public theorem bitsToNat_natToBits {d a : ℕ} (ha : a < 2 ^ d) :
    bitsToNat (natToBits d a) = a := by
  induction d generalizing a with
  | zero => simp at ha; simp [bitsToNat, ha]
  | succ d ih =>
    simp only [bitsToNat, natToBits, Fin.cons_zero, Fin.cons_succ]
    have hlt : a / 2 < 2 ^ d := by rw [pow_succ'] at ha; omega
    rw [ih hlt]
    by_cases h : a % 2 = 1 <;> simp [h] <;> omega

public theorem bitsToNat_injective {d : ℕ} : Function.Injective (@bitsToNat d) := by
  induction d with
  | zero => intro x y _; exact funext fun i => i.elim0
  | succ d ih =>
    intro x y h
    simp only [bitsToNat] at h
    have h0 : x 0 = y 0 := by cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy] at h ⊢ <;> omega
    have htail : bitsToNat (fun i => x i.succ) = bitsToNat (fun i => y i.succ) := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy] at h ⊢ <;> omega
    have hs := ih htail
    ext i
    refine Fin.cases h0 (fun j => congrFun hs j) i

/-- Bijection between `Fin d → Bool` and `Fin (2 ^ d)`. -/
@[expose] public def bitsFinEquiv (d : ℕ) : (Fin d → Bool) ≃ Fin (2 ^ d) where
  toFun w := ⟨bitsToNat w, bitsToNat_lt w⟩
  invFun a := natToBits d a.1
  left_inv w := bitsToNat_injective (bitsToNat_natToBits (bitsToNat_lt w))
  right_inv a := Fin.ext (bitsToNat_natToBits a.2)

/-- Simulate a single index-gadget query `ind x y i` by having Alice send `x i` (`d` bits) and
Bob send `y i (x i)` (`1` bit), then continuing with `k (ind x y i)`. -/
private def queryIndProtoAux {n m : ℕ} {β : Type*} (i : Fin n)
    (k : Bool → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β) :
    ℕ → ℕ → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β
  | 0, acc =>
      .bob (fun y => if h : acc < m then y i ⟨acc, h⟩ else false) (k false) (k true)
  | d + 1, acc =>
      .alice (fun x => ((x i).1 / 2 ^ d) % 2 == 1)
        (queryIndProtoAux i k d (2 * acc))
        (queryIndProtoAux i k d (2 * acc + 1))

private theorem queryIndProtoAux_depth {n m : ℕ} {β : Type*} (i : Fin n)
    (k : Bool → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β) (d acc : ℕ) :
    (queryIndProtoAux i k d acc).depth = d + 1 + max (k false).depth (k true).depth := by
  induction d generalizing acc with
  | zero => simp [queryIndProtoAux]; omega
  | succ d ih =>
    simp only [queryIndProtoAux, Protocol.depth, ih]
    omega

private theorem queryIndProtoAux_run {n m : ℕ} {β : Type*} (i : Fin n)
    (k : Bool → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β)
    (d acc : ℕ) (x : Fin n → Fin m) (y : Fin n → Fin m → Bool)
    (hacc : (x i).1 / 2 ^ d = acc) :
    (queryIndProtoAux i k d acc).run x y = (k (ind x y i)).run x y := by
  induction d generalizing acc with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hacc
    subst hacc
    simp only [queryIndProtoAux, Protocol.run_bob, (x i).2, ↓reduceDIte, ind]
    cases y i (x i) <;> rfl
  | succ d ih =>
    simp only [queryIndProtoAux, Protocol.run_alice]
    have hdiv : (x i).1 / 2 ^ d = 2 * ((x i).1 / 2 ^ (d + 1)) + ((x i).1 / 2 ^ d) % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.div_add_mod ((x i).1 / 2 ^ d) 2
      omega
    rw [hacc] at hdiv
    by_cases hmod : ((x i).1 / 2 ^ d) % 2 = 1
    · have hbeq : (((x i).1 / 2 ^ d) % 2 == 1) = true := by simp [hmod]
      rw [hbeq]; exact ih (2 * acc + 1) (by omega)
    · have hmod0 : ((x i).1 / 2 ^ d) % 2 = 0 := by omega
      have hbeq : (((x i).1 / 2 ^ d) % 2 == 1) = false := by simp [hmod0]
      rw [hbeq]; exact ih (2 * acc) (by omega)

/-- Lift a deterministic decision tree on `Fin n` to a communication protocol on `IND_m^n`. -/
public def liftDTToProto {n m : ℕ} {β : Type*} :
    DecisionTree (Fin n) β → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β
  | .leaf b => .output b
  | .node i t₀ t₁ =>
      queryIndProtoAux i (fun b => if b then liftDTToProto t₁ else liftDTToProto t₀)
        (Nat.clog 2 m) 0

public theorem liftDTToProto_run {n m : ℕ} {β : Type*} (t : DecisionTree (Fin n) β)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (liftDTToProto t).run x y = t.eval (ind x y) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [liftDTToProto, DecisionTree.eval_node]
    have hlt : (x i).1 < 2 ^ Nat.clog 2 m :=
      lt_of_lt_of_le (x i).2 (Nat.le_pow_clog (by norm_num) m)
    have hdiv0 : (x i).1 / 2 ^ Nat.clog 2 m = 0 := Nat.div_eq_of_lt hlt
    rw [queryIndProtoAux_run i _ (Nat.clog 2 m) 0 x y hdiv0]
    cases ind x y i <;> [exact ih₀; exact ih₁]

public theorem liftDTToProto_depth_le {n m : ℕ} {β : Type*} (t : DecisionTree (Fin n) β) :
    (liftDTToProto (m := m) t).depth ≤ (Nat.clog 2 m + 1) * t.depth := by
  induction t with
  | leaf _ => simp [liftDTToProto, DecisionTree.depth]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [liftDTToProto, queryIndProtoAux_depth, DecisionTree.depth,
      Bool.false_eq_true, ↓reduceIte]
    have hmax : max (liftDTToProto (m := m) t₀).depth (liftDTToProto (m := m) t₁).depth ≤
        (Nat.clog 2 m + 1) * max t₀.depth t₁.depth :=
      max_le (ih₀.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
        (ih₁.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
    have hmul : (Nat.clog 2 m + 1) * (max t₀.depth t₁.depth + 1) =
        (Nat.clog 2 m + 1) * max t₀.depth t₁.depth + (Nat.clog 2 m + 1) := by ring
    omega

/-- Lifting an `MA^{dt}` decision tree to an `MA^{cc}` protocol on `f ∘ IND_m^n`. -/
public theorem maCC_composeInd_le {n m : ℕ} (f : PartialBoolFun (Fin n → Bool))
    (T : MADT n) (hT : T.Solves f) :
    maCC (composeInd (m := m) f) ≤ ((Nat.clog 2 m + 1) * T.cost : ℕ) := by
  let P : MACC (Fin n → Fin m) (Fin n → Fin m → Bool) :=
    ⟨T.k, T.r, fun w s => liftDTToProto (T.trees w s)⟩
  have hP : P.Solves (composeInd (m := m) f) := by
    refine ⟨fun x y hxy => ?_, fun x y hxy w => ?_⟩
    · obtain ⟨w, hw⟩ := hT.1 (ind x y) hxy
      exact ⟨w, fun s => by simpa [P, liftDTToProto_run] using hw s⟩
    · simpa [P, liftDTToProto_run] using hT.2 (ind x y) hxy w
  refine (maCC_le_cost hP).trans ?_
  have hcost : P.cost ≤ (Nat.clog 2 m + 1) * T.cost := by
    rw [MACC.cost_eq, MADT.cost_eq]
    have hsup : (univ.sup fun w => univ.sup fun s => (P.protos w s).depth) ≤
        (Nat.clog 2 m + 1) * (univ.sup fun w => univ.sup fun s => (T.trees w s).depth) := by
      refine Finset.sup_le fun w _ => Finset.sup_le fun s _ => ?_
      refine (liftDTToProto_depth_le (T.trees w s)).trans (Nat.mul_le_mul_left _ ?_)
      exact (Finset.le_sup (f := fun s' => (T.trees w s').depth) (mem_univ s)).trans
        (Finset.le_sup (f := fun w' => univ.sup fun s' => (T.trees w' s').depth) (mem_univ w))
    have hk : T.k ≤ (Nat.clog 2 m + 1) * T.k := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_add]
    exact Nat.add_le_add hk hsup
  exact_mod_cast hcost

end BitEncodings

/-! ### Section 5.1: `MA ∩ coMA` separation function `maSepFn` -/

section MASeparation

/-- Map `(side, row, col)` into `Fin (2 * ℓ * ℓ)`. -/
@[expose] public def maCoord (ℓ : ℕ) (side : Fin 2) (r c : Fin ℓ) : Fin (2 * ℓ * ℓ) :=
  ⟨side.1 * (ℓ * ℓ) + r.1 * ℓ + c.1, by
    have hs : side.1 ≤ 1 := by omega
    have hr : r.1 + 1 ≤ ℓ := r.2
    have hc : c.1 < ℓ := c.2
    nlinarith⟩

private theorem maCoord_inj {ℓ : ℕ} {s₁ s₂ : Fin 2} {r₁ r₂ c₁ c₂ : Fin ℓ}
    (h : maCoord ℓ s₁ r₁ c₁ = maCoord ℓ s₂ r₂ c₂) :
    s₁ = s₂ ∧ r₁ = r₂ ∧ c₁ = c₂ := by
  have hv : s₁.1 * (ℓ * ℓ) + r₁.1 * ℓ + c₁.1 = s₂.1 * (ℓ * ℓ) + r₂.1 * ℓ + c₂.1 :=
    congrArg Fin.val h
  have hs : s₁.1 = s₂.1 := by
    have h1 : r₁.1 * ℓ + c₁.1 < ℓ * ℓ := by nlinarith [r₁.2, c₁.2]
    have h2 : r₂.1 * ℓ + c₂.1 < ℓ * ℓ := by nlinarith [r₂.2, c₂.2]
    have hs1 : s₁.1 ≤ 1 := by omega
    have hs2 : s₂.1 ≤ 1 := by omega
    nlinarith
  have hrc : r₁.1 * ℓ + c₁.1 = r₂.1 * ℓ + c₂.1 := by nlinarith
  have hr : r₁.1 = r₂.1 := by nlinarith [c₁.2, c₂.2]
  have hc : c₁.1 = c₂.1 := by nlinarith
  exact ⟨Fin.ext hs, Fin.ext hr, Fin.ext hc⟩

/-- Entry `(r, c)` on side `side` (`0` for matrix `A`, `1` for matrix `B`). -/
@[expose] public def maEntry {ℓ : ℕ} (z : Fin (2 * ℓ * ℓ) → Bool)
    (side : Fin 2) (r c : Fin ℓ) : Bool :=
  z (maCoord ℓ side r c)

/-- Number of `1`s in row `r` of matrix `side` (`0` = `A`, `1` = `B`). -/
@[expose] public def maRowWeight {ℓ : ℕ} (z : Fin (2 * ℓ * ℓ) → Bool)
    (side : Fin 2) (r : Fin ℓ) : ℕ :=
  (univ.filter fun c : Fin ℓ => maEntry z side r c = true).card

/-- The Section 5.1 partial function `f : {0, 1}^{2ℓ²} → {0, 1}` separating `MA ∩ coMA` from
`CautiousBPP^{NP[1]}`: `f(A, B) = 1` iff `A` has an all-1 row and every row of `B` has at most
`ℓ / 2` ones; `f(A, B) = 0` iff `B` has an all-1 row and every row of `A` has at most `ℓ / 2`
ones. -/
@[expose] public def maSepFn (ℓ : ℕ) : PartialBoolFun (Fin (2 * ℓ * ℓ) → Bool) := fun z =>
  if (∃ r : Fin ℓ, maRowWeight z 0 r = ℓ) ∧ (∀ r : Fin ℓ, 2 * maRowWeight z 1 r ≤ ℓ) then
    some true
  else if (∃ r : Fin ℓ, maRowWeight z 1 r = ℓ) ∧ (∀ r : Fin ℓ, 2 * maRowWeight z 0 r ≤ ℓ) then
    some false
  else none

/-- Upper bound: for `ℓ = 2 ^ d` (`d ≥ 1`), `MA^{dt}(maSepFn ℓ) ≤ d + 1`. -/
public theorem maDT_maSepFn_le {d : ℕ} (_hd : 1 ≤ d) :
    maDT (maSepFn (2 ^ d)) ≤ ((d + 1 : ℕ) : ℕ∞) := by
  let ℓ := 2 ^ d
  let e := bitsFinEquiv d
  let T : MADT (2 * ℓ * ℓ) :=
    ⟨d, d, fun w s => .node (maCoord ℓ 0 (e w) (e s)) (.leaf false) (.leaf true)⟩
  have hTsolves : T.Solves (maSepFn ℓ) := by
    refine ⟨fun z hz => ?_, fun z hz w => ?_⟩
    · simp only [maSepFn] at hz
      split_ifs at hz with h1 h0
      · obtain ⟨r, hr⟩ := h1.1
        refine ⟨e.symm r, fun s => ?_⟩
        have hall : ∀ c : Fin ℓ, maEntry z 0 r c = true := by
          have hcard : (univ.filter fun c : Fin ℓ => maEntry z 0 r c = true) = univ :=
            eq_univ_of_card _ (by simpa [maRowWeight] using hr)
          intro c
          have hmem : c ∈ univ.filter fun c : Fin ℓ => maEntry z 0 r c = true := by
            rw [hcard]; exact mem_univ c
          exact (mem_filter.mp hmem).2
        simp only [T, DecisionTree.eval_node, e.apply_symm_apply]
        have h := hall (e s)
        dsimp only [maEntry] at h
        rw [h]; rfl
      · cases hz
    · simp only [maSepFn] at hz
      split_ifs at hz with h1 h0
      · cases hz
      · have hle : 2 * maRowWeight z 0 (e w) ≤ ℓ := h0.2 (e w)
        have hfalse_card :
            (univ.filter fun s : Fin d → Bool => (T.trees w s).eval z = false).card =
              ℓ - maRowWeight z 0 (e w) := by
          have heval : ∀ s : Fin d → Bool,
              ((T.trees w s).eval z = false) ↔ maEntry z 0 (e w) (e s) = false := fun s => by
            simp only [T, DecisionTree.eval_node, maEntry]
            cases z (maCoord ℓ 0 (e w) (e s)) <;> simp
          have hbij : (univ.filter fun s : Fin d → Bool => (T.trees w s).eval z = false).card =
              (univ.filter fun c : Fin ℓ => maEntry z 0 (e w) c = false).card := by
            refine Finset.card_bij (fun s _ => e s)
              (fun s hs => mem_filter.mpr ⟨mem_univ _, (heval s).mp (mem_filter.mp hs).2⟩)
              (fun s₁ _ s₂ _ h => e.injective h)
              (fun c hc => ⟨e.symm c, mem_filter.mpr ⟨mem_univ _,
                (heval _).mpr (by simpa using (mem_filter.mp hc).2)⟩, e.apply_symm_apply c⟩)
          rw [hbij]
          have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ)))
            (fun c => maEntry z 0 (e w) c = true)
          have hnot : (univ.filter fun c : Fin ℓ => ¬ (maEntry z 0 (e w) c = true)) =
              univ.filter fun c : Fin ℓ => maEntry z 0 (e w) c = false := by
            ext c; simp
          rw [hnot, card_univ, Fintype.card_fin] at hsum
          unfold maRowWeight; omega
        rw [hfalse_card]
        have hnat : ℓ ≤ 2 * (ℓ - maRowWeight z 0 (e w)) := by omega
        have hR : (ℓ : ℝ) ≤ 2 * ((ℓ - maRowWeight z 0 (e w) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [T, ℓ] using hR
  refine (maDT_le_cost hTsolves).trans ?_
  have hcost : T.cost ≤ d + 1 := by
    rw [MADT.cost_eq]
    have hsup : (univ.sup fun w => univ.sup fun s => (T.trees w s).depth) ≤ 1 :=
      Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => by simp [T, DecisionTree.depth]
    have hk : T.k = d := rfl
    omega
  exact_mod_cast hcost

/-- Upper bound: for `ℓ = 2 ^ d` (`d ≥ 1`), `coMA^{dt}(maSepFn ℓ) ≤ d + 1`. -/
public theorem maDT_compl_maSepFn_le {d : ℕ} (_hd : 1 ≤ d) :
    maDT (complPartial (maSepFn (2 ^ d))) ≤ ((d + 1 : ℕ) : ℕ∞) := by
  let ℓ := 2 ^ d
  let e := bitsFinEquiv d
  let T : MADT (2 * ℓ * ℓ) :=
    ⟨d, d, fun w s => .node (maCoord ℓ 1 (e w) (e s)) (.leaf false) (.leaf true)⟩
  have hTsolves : T.Solves (complPartial (maSepFn ℓ)) := by
    refine ⟨fun z hz => ?_, fun z hz w => ?_⟩
    · simp only [complPartial_apply, maSepFn] at hz
      split_ifs at hz with h1 h0
      · cases hz
      · obtain ⟨r, hr⟩ := h0.1
        refine ⟨e.symm r, fun s => ?_⟩
        have hall : ∀ c : Fin ℓ, maEntry z 1 r c = true := by
          have hcard : (univ.filter fun c : Fin ℓ => maEntry z 1 r c = true) = univ :=
            eq_univ_of_card _ (by simpa [maRowWeight] using hr)
          intro c
          have hmem : c ∈ univ.filter fun c : Fin ℓ => maEntry z 1 r c = true := by
            rw [hcard]; exact mem_univ c
          exact (mem_filter.mp hmem).2
        simp only [T, DecisionTree.eval_node, e.apply_symm_apply]
        have h := hall (e s)
        dsimp only [maEntry] at h
        rw [h]; rfl
      · cases hz
    · simp only [complPartial_apply, maSepFn] at hz
      split_ifs at hz with h1 h0
      · have hle : 2 * maRowWeight z 1 (e w) ≤ ℓ := h1.2 (e w)
        have hfalse_card :
            (univ.filter fun s : Fin d → Bool => (T.trees w s).eval z = false).card =
              ℓ - maRowWeight z 1 (e w) := by
          have heval : ∀ s : Fin d → Bool,
              ((T.trees w s).eval z = false) ↔ maEntry z 1 (e w) (e s) = false := fun s => by
            simp only [T, DecisionTree.eval_node, maEntry]
            cases z (maCoord ℓ 1 (e w) (e s)) <;> simp
          have hbij : (univ.filter fun s : Fin d → Bool => (T.trees w s).eval z = false).card =
              (univ.filter fun c : Fin ℓ => maEntry z 1 (e w) c = false).card := by
            refine Finset.card_bij (fun s _ => e s)
              (fun s hs => mem_filter.mpr ⟨mem_univ _, (heval s).mp (mem_filter.mp hs).2⟩)
              (fun s₁ _ s₂ _ h => e.injective h)
              (fun c hc => ⟨e.symm c, mem_filter.mpr ⟨mem_univ _,
                (heval _).mpr (by simpa using (mem_filter.mp hc).2)⟩, e.apply_symm_apply c⟩)
          rw [hbij]
          have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ)))
            (fun c => maEntry z 1 (e w) c = true)
          have hnot : (univ.filter fun c : Fin ℓ => ¬ (maEntry z 1 (e w) c = true)) =
              univ.filter fun c : Fin ℓ => maEntry z 1 (e w) c = false := by
            ext c; simp
          rw [hnot, card_univ, Fintype.card_fin] at hsum
          unfold maRowWeight; omega
        rw [hfalse_card]
        have hnat : ℓ ≤ 2 * (ℓ - maRowWeight z 1 (e w)) := by omega
        have hR : (ℓ : ℝ) ≤ 2 * ((ℓ - maRowWeight z 1 (e w) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [T, ℓ] using hR
      · cases hz
      · cases hz
  refine (maDT_le_cost hTsolves).trans ?_
  have hcost : T.cost ≤ d + 1 := by
    rw [MADT.cost_eq]
    have hsup : (univ.sup fun w => univ.sup fun s => (T.trees w s).depth) ≤ 1 :=
      Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => by simp [T, DecisionTree.depth]
    have hk : T.k = d := rfl
    omega
  exact_mod_cast hcost

/-- Section 5.1 claim (1): `maSepFn ℓ` has no satisfiable monochromatic conjunction of width
`≤ ℓ / 2` (for `ℓ ≥ 1`). -/
public theorem maSepFn_no_monochromatic_term {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (b : Bool) (t : Term (2 * ℓ * ℓ)) (ht : t.length ≤ ℓ / 2) :
    ¬ IsMonochromaticTerm (maSepFn ℓ) b t := by
  rintro ⟨⟨z₀, hz₀⟩, hrej⟩
  let S : Finset (Fin (2 * ℓ * ℓ)) := (t.map Prod.fst).toFinset
  have hScard : S.card ≤ ℓ / 2 :=
    (List.toFinset_card_le _).trans ((List.length_map _).le.trans ht)
  let side : Fin 2 := if !b then 0 else 1
  let otherSide : Fin 2 := if !b then 1 else 0
  have hside_ne : side ≠ otherSide := by cases b <;> decide
  have hex_row : ∃ r : Fin ℓ, ∀ c : Fin ℓ, maCoord ℓ side r c ∉ S := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective fun r : Fin ℓ => maCoord ℓ side r (hall r).choose := by
      intro r₁ r₂ h
      exact (maCoord_inj h).2.1
    have hsub : (univ.image fun r : Fin ℓ => maCoord ℓ side r (hall r).choose) ⊆ S := by
      intro x hx; obtain ⟨r, _, rfl⟩ := mem_image.mp hx; exact (hall r).choose_spec
    have hcard : ℓ ≤ S.card := by
      calc ℓ = (univ : Finset (Fin ℓ)).card := by simp
        _ = (univ.image fun r : Fin ℓ => maCoord ℓ side r (hall r).choose).card :=
          (card_image_of_injective _ hinj).symm
        _ ≤ S.card := card_le_card hsub
    omega
  obtain ⟨rStar, hrStar⟩ := hex_row
  let z : Fin (2 * ℓ * ℓ) → Bool := fun p =>
    if ∃ c : Fin ℓ, p = maCoord ℓ side rStar c then true
    else if p ∈ S then z₀ p else false
  have htz : Term.eval t z = true := by
    rw [Term.eval_eq_true_iff]
    intro p hp
    have hpS : p.1 ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hnot : ¬ ∃ c : Fin ℓ, p.1 = maCoord ℓ side rStar c := fun ⟨c, hc⟩ =>
      hrStar c (hc ▸ hpS)
    simp only [z, hnot, ↓reduceIte, hpS]
    exact (Term.eval_eq_true_iff t z₀).mp hz₀ p hp
  have hrow1 : maRowWeight z side rStar = ℓ := by
    have hall : ∀ c : Fin ℓ, maEntry z side rStar c = true := fun c => by
      simp only [maEntry, z]
      have : ∃ c' : Fin ℓ, maCoord ℓ side rStar c = maCoord ℓ side rStar c' := ⟨c, rfl⟩
      simp [this]
    simp [maRowWeight, hall]
  have hother : ∀ r : Fin ℓ, 2 * maRowWeight z otherSide r ≤ ℓ := by
    intro r
    have hsub : (univ.filter fun c : Fin ℓ => maEntry z otherSide r c = true).image
        (fun c => maCoord ℓ otherSide r c) ⊆ S := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      have hval := (mem_filter.mp hc).2
      simp only [maEntry, z] at hval
      have hnot : ¬ ∃ c' : Fin ℓ, maCoord ℓ otherSide r c = maCoord ℓ side rStar c' :=
        fun ⟨c', hc'⟩ => hside_ne (maCoord_inj hc').1.symm
      simp only [hnot, ↓reduceIte] at hval
      by_contra hnS
      simp [hnS] at hval
    have hinj : Function.Injective (fun c : Fin ℓ => maCoord ℓ otherSide r c) := fun _ _ h =>
      (maCoord_inj h).2.2
    have hcard : maRowWeight z otherSide r ≤ S.card := by
      unfold maRowWeight
      rw [← card_image_of_injective _ hinj]
      exact card_le_card hsub
    omega
  have hfz : maSepFn ℓ z = some (!b) := by
    cases b with
    | false =>
      have h1 : (∃ r, maRowWeight z 0 r = ℓ) ∧ ∀ r, 2 * maRowWeight z 1 r ≤ ℓ :=
        ⟨⟨rStar, hrow1⟩, hother⟩
      simp [maSepFn, h1]
    | true =>
      have hother0 : ∀ r : Fin ℓ, 2 * maRowWeight z 0 r ≤ ℓ := hother
      have hnot1 : ¬ ((∃ r, maRowWeight z 0 r = ℓ) ∧ ∀ r, 2 * maRowWeight z 1 r ≤ ℓ) := by
        rintro ⟨⟨r, hr⟩, _⟩
        have := hother0 r; omega
      have h0 : (∃ r, maRowWeight z 1 r = ℓ) ∧ ∀ r, 2 * maRowWeight z 0 r ≤ ℓ :=
        ⟨⟨rStar, hrow1⟩, hother0⟩
      simp [maSepFn, hnot1, h0]
  have hfalse := hrej z hfz
  rw [htz] at hfalse
  cases hfalse

/-- Single-row all-1 input for the `BPP^{dt}` lower bound on `maSepFn ℓ`. -/
private def maRowInput (ℓ : ℕ) (side : Fin 2) (r : Fin ℓ) : Fin (2 * ℓ * ℓ) → Bool :=
  fun p => decide (∃ c : Fin ℓ, p = maCoord ℓ side r c)

private theorem maSepFn_maRowInput {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (side : Fin 2) (r : Fin ℓ) :
    maSepFn ℓ (maRowInput ℓ side r) = some (side == 0) := by
  have hown : maRowWeight (maRowInput ℓ side r) side r = ℓ := by
    have hall : ∀ c : Fin ℓ, maEntry (maRowInput ℓ side r) side r c = true := fun c => by
      simp [maEntry, maRowInput]
    simp [maRowWeight, hall]
  have hzero : ∀ (s' : Fin 2) (r' : Fin ℓ), s' ≠ side →
      maRowWeight (maRowInput ℓ side r) s' r' = 0 := by
    intro s' r' hs'
    rw [maRowWeight, card_eq_zero, filter_eq_empty_iff]
    intro c _
    simp only [maEntry, maRowInput, decide_eq_true_eq, not_exists]
    intro c' hc'
    exact hs' (maCoord_inj hc').1
  have hs01 : side = 0 ∨ side = 1 := by omega
  rcases hs01 with rfl | rfl
  · have h1 : (∃ r₀, maRowWeight (maRowInput ℓ 0 r) 0 r₀ = ℓ) ∧
        ∀ r₀, 2 * maRowWeight (maRowInput ℓ 0 r) 1 r₀ ≤ ℓ :=
      ⟨⟨r, hown⟩, fun r₀ => by rw [hzero 1 r₀ (by decide)]; omega⟩
    simp [maSepFn, h1]
  · have hnot1 : ¬ ((∃ r₀, maRowWeight (maRowInput ℓ 1 r) 0 r₀ = ℓ) ∧
        ∀ r₀, 2 * maRowWeight (maRowInput ℓ 1 r) 1 r₀ ≤ ℓ) := by
      rintro ⟨⟨r₀, hr₀⟩, _⟩
      rw [hzero 0 r₀ (by decide)] at hr₀; omega
    have h0 : (∃ r₀, maRowWeight (maRowInput ℓ 1 r) 1 r₀ = ℓ) ∧
        ∀ r₀, 2 * maRowWeight (maRowInput ℓ 1 r) 0 r₀ ≤ ℓ :=
      ⟨⟨r, hown⟩, fun r₀ => by rw [hzero 0 r₀ (by decide)]; omega⟩
    simp [maSepFn, hnot1, h0]

/-- Section 5.1 claim (2): `BPP^{dt}(maSepFn ℓ) ≥ ℓ / 2` (for `ℓ ≥ 1`). -/
public theorem bppDT_maSepFn_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((ℓ / 2 : ℕ) : ℕ∞) ≤ bppDT (maSepFn ℓ) := by
  rw [bppDT_eq]
  refine le_iInf fun ⟨T, hT⟩ => ?_
  let good : (Fin T.r → Bool) → Fin 2 × Fin ℓ → Bool := fun s p =>
    (T.trees s).eval (maRowInput ℓ p.1 p.2) == (p.1 == 0)
  have hlow : (3 / 4 : ℝ) * (2 * ℓ : ℝ) * (2 : ℝ) ^ T.r ≤
      ∑ p : Fin 2 × Fin ℓ, ((univ.filter fun s => good s p = true).card : ℝ) := by
    have h1 : ∀ p : Fin 2 × Fin ℓ,
        (3 / 4 : ℝ) * (2 : ℝ) ^ T.r ≤ ((univ.filter fun s => good s p = true).card : ℝ) := by
      intro ⟨side, r⟩
      simpa [good] using hT (maRowInput ℓ side r) (side == 0) (maSepFn_maRowInput hℓ side r)
    calc (3 / 4 : ℝ) * (2 * ℓ : ℝ) * (2 : ℝ) ^ T.r
        = ∑ _p : Fin 2 × Fin ℓ, (3 / 4 : ℝ) * (2 : ℝ) ^ T.r := by
            rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
      _ ≤ ∑ p : Fin 2 × Fin ℓ, ((univ.filter fun s => good s p = true).card : ℝ) :=
            sum_le_sum fun p _ => h1 p
  have hup_s : ∀ s : Fin T.r → Bool,
      ((univ.filter fun p : Fin 2 × Fin ℓ => good s p = true).card : ℝ) ≤
        (ℓ : ℝ) + (T.cost : ℝ) := by
    intro s
    let tr := T.trees s
    let z0 : Fin (2 * ℓ * ℓ) → Bool := fun _ => false
    let ans := tr.eval z0
    let S := pathCoords tr z0
    have hScard : S.card ≤ T.cost :=
      (pathCoords_card_le tr z0).trans
        (Finset.le_sup (f := fun s' => (T.trees s').depth) (mem_univ s))
    let badSide : Fin 2 := if ans then 1 else 0
    have hbad_ans : (badSide == 0) = !ans := by
      dsimp only [badSide]; generalize ans = a; cases a <;> decide
    let touched := univ.filter fun r : Fin ℓ => ∃ c : Fin ℓ, maCoord ℓ badSide r c ∈ S
    have htouch_le : touched.card ≤ S.card := by
      have hchoose : ∀ r ∈ touched, ∃ c : Fin ℓ, maCoord ℓ badSide r c ∈ S :=
        fun r hr => (mem_filter.mp hr).2
      let f : Fin ℓ → Fin (2 * ℓ * ℓ) := fun r =>
        if h : ∃ c : Fin ℓ, maCoord ℓ badSide r c ∈ S then maCoord ℓ badSide r h.choose
        else maCoord ℓ badSide r ⟨0, hℓ⟩
      have hinj : Set.InjOn f (touched : Set (Fin ℓ)) := by
        intro r₁ hr₁ r₂ hr₂ h
        have h1 := hchoose r₁ hr₁; have h2 := hchoose r₂ hr₂
        simp only [f, h1, h2, ↓reduceDIte] at h
        exact (maCoord_inj h).2.1
      have himg : touched.image f ⊆ S := by
        intro x hx; obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
        have h1 := hchoose r hr
        simp only [f, h1, ↓reduceDIte]
        exact h1.choose_spec
      calc touched.card = (touched.image f).card := (card_image_of_injOn hinj).symm
        _ ≤ S.card := card_le_card himg
    have herr : ∀ r : Fin ℓ, r ∉ touched → good s (badSide, r) = false := by
      intro r hr
      have hnone : ∀ c : Fin ℓ, maCoord ℓ badSide r c ∉ S := by
        intro c hc; exact hr (mem_filter.mpr ⟨mem_univ _, c, hc⟩)
      have hag : ∀ i ∈ S, maRowInput ℓ badSide r i = z0 i := by
        intro i hi
        simp only [maRowInput, z0, decide_eq_false_iff_not, not_exists]
        intro c hc; exact hnone c (hc ▸ hi)
      have hev : tr.eval (maRowInput ℓ badSide r) = ans :=
        eval_eq_of_agree_pathCoords tr z0 (maRowInput ℓ badSide r) hag
      simp only [good, tr, hev, hbad_ans]
      cases ans <;> rfl
    have hbad_cnt : (univ.filter fun p : Fin 2 × Fin ℓ => good s p = false).card ≥
        ℓ - touched.card := by
      let U := (univ.filter fun r : Fin ℓ => r ∉ touched).image (fun r => (badSide, r))
      have hUsub : U ⊆ univ.filter fun p : Fin 2 × Fin ℓ => good s p = false := by
        intro p hp
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨mem_univ _, herr r (mem_filter.mp hr).2⟩
      have hUcard : U.card = ℓ - touched.card := by
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ))) (· ∈ touched)
        have hfilt : (univ.filter fun r : Fin ℓ => r ∈ touched) = touched := by ext r; simp
        rw [hfilt, card_univ, Fintype.card_fin] at hsum
        omega
      rw [← hUcard]; exact card_le_card hUsub
    have hsum_gb : (univ.filter fun p : Fin 2 × Fin ℓ => good s p = true).card +
        (univ.filter fun p : Fin 2 × Fin ℓ => good s p = false).card = 2 * ℓ := by
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin 2 × Fin ℓ)))
        (fun p => good s p = true)
      have hnot : (univ.filter fun p : Fin 2 × Fin ℓ => ¬ (good s p = true)) =
          univ.filter fun p : Fin 2 × Fin ℓ => good s p = false := by ext p; simp
      rw [hnot, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
      exact hsum
    have hnat : (univ.filter fun p : Fin 2 × Fin ℓ => good s p = true).card ≤ ℓ + T.cost := by
      omega
    exact_mod_cast hnat
  have hswap : (∑ p : Fin 2 × Fin ℓ, ((univ.filter fun s => good s p = true).card : ℝ)) =
      ∑ s : Fin T.r → Bool, ((univ.filter fun p : Fin 2 × Fin ℓ => good s p = true).card : ℝ) := by
    have h1 : ∀ p : Fin 2 × Fin ℓ,
        ((univ.filter fun s => good s p = true).card : ℝ) =
          ∑ s : Fin T.r → Bool, if good s p = true then (1 : ℝ) else 0 := fun p => by
      simp [sum_boole]
    have h2 : ∀ s : Fin T.r → Bool,
        ((univ.filter fun p : Fin 2 × Fin ℓ => good s p = true).card : ℝ) =
          ∑ p : Fin 2 × Fin ℓ, if good s p = true then (1 : ℝ) else 0 := fun s => by
      simp [sum_boole]
    simp_rw [h1, h2]; exact sum_comm
  have hup : ∑ s : Fin T.r → Bool,
      ((univ.filter fun p : Fin 2 × Fin ℓ => good s p = true).card : ℝ) ≤
      ((ℓ : ℝ) + (T.cost : ℝ)) * (2 : ℝ) ^ T.r := by
    calc _ ≤ ∑ _s : Fin T.r → Bool, ((ℓ : ℝ) + (T.cost : ℝ)) := sum_le_sum fun s _ => hup_s s
      _ = ((ℓ : ℝ) + (T.cost : ℝ)) * (2 : ℝ) ^ T.r := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  have hpow : (0 : ℝ) < (2 : ℝ) ^ T.r := by positivity
  have hcomb : (3 / 4 : ℝ) * (2 * ℓ : ℝ) ≤ (ℓ : ℝ) + (T.cost : ℝ) := by
    nlinarith [hlow, hswap, hup, hpow]
  have hnat : ℓ / 2 ≤ T.cost := by
    have hR : (ℓ : ℝ) ≤ 2 * (T.cost : ℝ) := by linarith
    have hN : ℓ ≤ 2 * T.cost := by exact_mod_cast hR
    omega
  exact_mod_cast hnat

/-- Section 5.1 query lower bound: `CautiousBPP^{NP[1]dt}(maSepFn ℓ) ≥ ℓ / 2` for `ℓ ≥ 1`. -/
public theorem cautiousBPPNP1DT_maSepFn_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((ℓ / 2 : ℕ) : ℕ∞) ≤ cautiousBPPNP1DT (maSepFn ℓ) := by
  have h1 := lemma13_monochromatic_lower_bound (k := ℓ / 2 + 1) (maSepFn ℓ)
    (fun b t ht => maSepFn_no_monochromatic_term hℓ b t (by omega))
  have h2 := bppDT_maSepFn_ge hℓ
  have hmin : ((ℓ / 2 : ℕ) : ℕ∞) ≤ min ((ℓ / 2 + 1 : ℕ) : ℕ∞) (bppDT (maSepFn ℓ)) :=
    le_min (by exact_mod_cast (Nat.le_succ (ℓ / 2))) h2
  exact hmin.trans h1

end MASeparation

end Papers.lipics_stacs_2019_59
