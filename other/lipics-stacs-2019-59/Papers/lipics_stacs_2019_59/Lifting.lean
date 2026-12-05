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


public import Papers.lipics_stacs_2019_59.ApplicationsMA
public import Papers.lipics_stacs_2019_59.LiftingLemma11
public import Papers.lipics_stacs_2019_59.Simulation
public import Papers.lipics_stacs_2019_59.Theorem1QueryCC

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `ZPP^{NP[1]}` and `CautiousBPP^{NP[1]}` Lifting Theorem (Theorem 2)

This module combines Lemma 10 (`Simulation`) and Lemma 11 (`LiftingLemma11`) to prove:
- `cautiousBPPNP1CC_composeInd_le` (Theorem 2(ii), upper bound),
- `cautiousBPPNP1DT_le_cautiousBPPNP1CC_composeInd` (Theorem 2(ii), lower bound),
- `theorem2_cautious` (Theorem 2(ii)), and `theorem2_zpp` (Theorem 2(i)).
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Probability Finset BigOperators

/-! ### Upper bound: lifting `CautiousBPP^{NP[1]}` decision trees to communication protocols -/

section UpperBound

/-- Lift a width-`w` DNF on `Fin n` to a `RectUnion` on `IND_m^n` with
`k = w * (Nat.clog 2 n + 1 + Nat.clog 2 m)` bits. -/
private noncomputable def liftDNFToRectUnion {n m : ℕ} (D : DNF n) :
    RectUnion (Fin n → Fin m) (Fin n → Fin m → Bool) :=
  let w := DNF.width D
  if _hw : w = 0 then
    { k := 0
      alice := fun _ => if D = [] then ∅ else Set.univ
      bob := fun _ => if D = [] then ∅ else Set.univ }
  else
    let bn := Nat.clog 2 n
    let bm := Nat.clog 2 m
    let slot := bn + 1 + bm
    let decI : (Fin (w * slot) → Bool) → Fin w → ℕ := fun W r =>
      bitsToNat fun j : Fin bn => W ⟨r.1 * slot + j.1, by
        have h1 : (r.1 + 1) * slot ≤ w * slot := Nat.mul_le_mul_right slot r.2
        have h2 : r.1 * slot + j.1 < (r.1 + 1) * slot := by
          rw [Nat.add_mul, one_mul]; omega
        omega⟩
    let decB : (Fin (w * slot) → Bool) → Fin w → Bool := fun W r =>
      W ⟨r.1 * slot + bn, by
        have h1 : (r.1 + 1) * slot ≤ w * slot := Nat.mul_le_mul_right slot r.2
        have h2 : r.1 * slot + bn < (r.1 + 1) * slot := by
          rw [Nat.add_mul, one_mul]; omega
        omega⟩
    let decA : (Fin (w * slot) → Bool) → Fin w → ℕ := fun W r =>
      bitsToNat fun j : Fin bm => W ⟨r.1 * slot + bn + 1 + j.1, by
        have h1 : (r.1 + 1) * slot ≤ w * slot := Nat.mul_le_mul_right slot r.2
        have h2 : r.1 * slot + bn + 1 + j.1 < (r.1 + 1) * slot := by
          rw [Nat.add_mul, one_mul]; omega
        omega⟩
    { k := w * slot
      alice := fun W =>
        { x | ∃ hvalid : ∀ r : Fin w, decI W r < n ∧ decA W r < m,
              (∃ t ∈ D, ∀ p ∈ t, ∃ r : Fin w, (⟨decI W r, (hvalid r).1⟩, decB W r) = p) ∧
              ∀ r : Fin w, x ⟨decI W r, (hvalid r).1⟩ = ⟨decA W r, (hvalid r).2⟩ }
      bob := fun W =>
        { y | ∃ hvalid : ∀ r : Fin w, decI W r < n ∧ decA W r < m,
              ∀ r : Fin w, y ⟨decI W r, (hvalid r).1⟩ ⟨decA W r, (hvalid r).2⟩ = decB W r } }

private theorem liftDNFToRectUnion_k {n m : ℕ} (D : DNF n) :
    (liftDNFToRectUnion (m := m) D).k =
      DNF.width D * (Nat.clog 2 n + 1 + Nat.clog 2 m) := by
  unfold liftDNFToRectUnion
  dsimp only
  by_cases hw : DNF.width D = 0
  · simp [hw]
  · simp [hw]

private theorem liftDNFToRectUnion_eval {n m : ℕ} (hn : 1 ≤ n) (D : DNF n)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (liftDNFToRectUnion (m := m) D).eval x y = DNF.eval D (ind x y) := by
  classical
  unfold liftDNFToRectUnion
  dsimp only
  by_cases hw : DNF.width D = 0
  · simp only [hw, ↓reduceDIte]
    cases D with
    | nil => simp [RectUnion.eval_eq, DNF.eval_eq]
    | cons t rest =>
      have ht0 : t.length = 0 := by
        have hle : t.length ≤ DNF.width (t :: rest) := DNF.length_le_width (List.mem_cons_self ..)
        omega
      have htnil : t = [] := List.eq_nil_of_length_eq_zero ht0
      simp [RectUnion.eval_eq, DNF.eval_eq, htnil, Term.eval_eq]
  · simp only [hw, ↓reduceDIte]
    set w := DNF.width D
    set bn := Nat.clog 2 n
    set bm := Nat.clog 2 m
    set slot := bn + 1 + bm
    have hslot_pos : 0 < slot := by omega
    have hslot_lt : ∀ (r : Fin w) (k : ℕ), k < slot → r.1 * slot + k < w * slot := fun r k hk => by
      have h1 : (r.1 + 1) * slot ≤ w * slot := Nat.mul_le_mul_right slot r.2
      rw [Nat.add_mul, one_mul] at h1; omega
    apply Bool.eq_iff_iff.mpr
    simp only [RectUnion.eval_eq, decide_eq_true_eq, DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨W, ⟨hvalid, ⟨t, htD, hcov⟩, hx⟩, ⟨_, hy⟩⟩
      refine ⟨t, htD, (Term.eval_eq_true_iff t (ind x y)).mpr fun p hp => ?_⟩
      obtain ⟨r, hr⟩ := hcov p hp
      have hp1 : p.1 = ⟨bitsToNat fun j : Fin bn => W ⟨r.1 * slot + j.1, _⟩, (hvalid r).1⟩ :=
        (Prod.mk.inj hr).1.symm
      have hp2 : p.2 = W ⟨r.1 * slot + bn, _⟩ := (Prod.mk.inj hr).2.symm
      rw [hp1, hp2]
      dsimp only [ind]
      rw [hx r, hy r]
    · rintro ⟨t, htD, hteval⟩
      have hteval' := (Term.eval_eq_true_iff t (ind x y)).mp hteval
      have htlen : t.length ≤ w := DNF.length_le_width htD
      let defaultLit : Fin n × Bool := t.headD (⟨0, hn⟩, ind x y ⟨0, hn⟩)
      have hdef_ok : ind x y defaultLit.1 = defaultLit.2 := by
        dsimp only [defaultLit]
        cases t with
        | nil => rfl
        | cons p rest => exact hteval' p (List.mem_cons_self ..)
      let litAt : Fin w → Fin n × Bool := fun r =>
        if h : r.1 < t.length then t[r.1]'h else defaultLit
      have hlit_ok : ∀ r : Fin w, ind x y (litAt r).1 = (litAt r).2 := fun r => by
        dsimp only [litAt]
        split_ifs with h
        · exact hteval' (t[r.1]'h) (List.getElem_mem h)
        · exact hdef_ok
      let W : Fin (w * slot) → Bool := fun idx =>
        let r := idx.1 / slot
        let rem := idx.1 % slot
        let rFin : Fin w := ⟨r, Nat.div_lt_of_lt_mul (mul_comm w slot ▸ idx.2)⟩
        if h1 : rem < bn then
          natToBits bn (litAt rFin).1.1 ⟨rem, h1⟩
        else if h2 : rem = bn then
          (litAt rFin).2
        else
          natToBits bm (x (litAt rFin).1).1 ⟨rem - bn - 1, by
            have hlt : rem < slot := Nat.mod_lt idx.1 hslot_pos
            omega⟩
      have hI : ∀ r : Fin w,
          bitsToNat (fun j : Fin bn => W ⟨r.1 * slot + j.1, hslot_lt r j.1 (by omega)⟩) =
            (litAt r).1.1 := fun r => by
        have hfn : (fun j : Fin bn => W ⟨r.1 * slot + j.1, hslot_lt r j.1 (by omega)⟩) =
            natToBits bn (litAt r).1.1 := by
          funext j
          have hdiv : (r.1 * slot + j.1) / slot = r.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hslot_pos, Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : (r.1 * slot + j.1) % slot = j.1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hrFin : (⟨(r.1 * slot + j.1) / slot,
              Nat.div_lt_of_lt_mul (mul_comm w slot ▸ hslot_lt r j.1 (by omega))⟩ : Fin w) = r :=
            Fin.ext hdiv
          dsimp only [W]
          simp only [hmod, j.2, ↓reduceDIte]
          exact congrArg (fun rf : Fin w => natToBits bn (litAt rf).1.1 j) hrFin
        rw [hfn, bitsToNat_natToBits]
        exact lt_of_lt_of_le (litAt r).1.2 (Nat.le_pow_clog (by norm_num) n)
      have hB : ∀ r : Fin w, W ⟨r.1 * slot + bn, hslot_lt r bn (by omega)⟩ = (litAt r).2 :=
        fun r => by
        have hdiv : (r.1 * slot + bn) / slot = r.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hslot_pos, Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : (r.1 * slot + bn) % slot = bn := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hrFin : (⟨(r.1 * slot + bn) / slot,
            Nat.div_lt_of_lt_mul (mul_comm w slot ▸ hslot_lt r bn (by omega))⟩ : Fin w) = r :=
          Fin.ext hdiv
        dsimp only [W]
        simp only [hmod, lt_self_iff_false, ↓reduceDIte]
        exact congrArg (fun rf : Fin w => (litAt rf).2) hrFin
      have hA : ∀ r : Fin w,
          bitsToNat (fun j : Fin bm => W ⟨r.1 * slot + bn + 1 + j.1, by
            have := hslot_lt r (bn + 1 + j.1) (by omega); omega⟩) =
            (x (litAt r).1).1 := fun r => by
        have hfn : (fun j : Fin bm => W ⟨r.1 * slot + bn + 1 + j.1, by
              have := hslot_lt r (bn + 1 + j.1) (by omega); omega⟩) =
            natToBits bm (x (litAt r).1).1 := by
          funext j
          have hadd : r.1 * slot + bn + 1 + j.1 = r.1 * slot + (bn + 1 + j.1) := by omega
          have hdiv : (r.1 * slot + bn + 1 + j.1) / slot = r.1 := by
            rw [hadd, Nat.mul_comm, Nat.mul_add_div hslot_pos,
              Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : (r.1 * slot + bn + 1 + j.1) % slot = bn + 1 + j.1 := by
            rw [hadd, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hltA : r.1 * slot + bn + 1 + j.1 < w * slot := by
            have := hslot_lt r (bn + 1 + j.1) (by omega); omega
          have hrFin : (⟨(r.1 * slot + bn + 1 + j.1) / slot,
              Nat.div_lt_of_lt_mul (mul_comm w slot ▸ hltA)⟩ : Fin w) = r := Fin.ext hdiv
          have hnl : ¬ (bn + 1 + j.1 < bn) := by omega
          have hne : bn + 1 + j.1 ≠ bn := by omega
          have hjFin : (⟨bn + 1 + j.1 - bn - 1, by omega⟩ : Fin bm) = j :=
            Fin.ext (by dsimp; omega)
          dsimp only [W]
          simp only [hmod, hnl, hne, ↓reduceDIte]
          rw [hrFin, hjFin]
        rw [hfn, bitsToNat_natToBits]
        exact lt_of_lt_of_le (x (litAt r).1).2 (Nat.le_pow_clog (by norm_num) m)
      have hvalid : ∀ r : Fin w,
          bitsToNat (fun j : Fin bn => W ⟨r.1 * slot + j.1, _⟩) < n ∧
          bitsToNat (fun j : Fin bm => W ⟨r.1 * slot + bn + 1 + j.1, _⟩) < m := fun r =>
        ⟨by rw [hI r]; exact (litAt r).1.2, by rw [hA r]; exact (x (litAt r).1).2⟩
      refine ⟨W, ⟨hvalid, ⟨t, htD, fun p hp => ?_⟩, fun r => ?_⟩, ⟨hvalid, fun r => ?_⟩⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        refine ⟨⟨k, lt_of_lt_of_le hk htlen⟩, ?_⟩
        refine Prod.ext (Fin.ext ?_) ?_
        · simpa [litAt, hk] using hI ⟨k, lt_of_lt_of_le hk htlen⟩
        · simpa [litAt, hk] using hB ⟨k, lt_of_lt_of_le hk htlen⟩
      · refine Fin.ext ?_
        have h1 : (⟨bitsToNat fun j : Fin bn => W ⟨r.1 * slot + j.1, _⟩, (hvalid r).1⟩ : Fin n) =
            (litAt r).1 := Fin.ext (hI r)
        rw [h1]
        exact (hA r).symm
      · have h1 : (⟨bitsToNat fun j : Fin bn => W ⟨r.1 * slot + j.1, _⟩, (hvalid r).1⟩ : Fin n) =
            (litAt r).1 := Fin.ext (hI r)
        have h2 : (⟨bitsToNat fun j : Fin bm => W ⟨r.1 * slot + bn + 1 + j.1, _⟩,
            (hvalid r).2⟩ : Fin m) = x (litAt r).1 := Fin.ext (hA r)
        rw [h1, h2, hB r]
        exact hlit_ok r

/-- Lift a `CautiousLeafDT` to a `CautiousLeafCC` over `IND_m^n`. -/
private noncomputable def liftCautiousLeaf {n m : ℕ} :
    CautiousLeafDT n → CautiousLeafCC (Fin n → Fin m) (Fin n → Fin m → Bool)
  | .direct b => .direct b
  | .query D flip => .query (liftDNFToRectUnion (m := m) D) flip

/-- Protocol gadget querying `ind x y i` via `d` bits from Alice and `1` bit from Bob. -/
private def queryIndCC {n m : ℕ} {β : Type*} (i : Fin n)
    (k : Bool → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β) :
    ℕ → ℕ → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β
  | 0, acc =>
      .bob (fun y => if h : acc < m then y i ⟨acc, h⟩ else false) (k false) (k true)
  | d + 1, acc =>
      .alice (fun x => ((x i).1 / 2 ^ d) % 2 == 1)
        (queryIndCC i k d (2 * acc))
        (queryIndCC i k d (2 * acc + 1))

private theorem queryIndCC_depth {n m : ℕ} {β : Type*} (i : Fin n)
    (k : Bool → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β) (d acc : ℕ) :
    (queryIndCC i k d acc).depth = d + 1 + max (k false).depth (k true).depth := by
  induction d generalizing acc with
  | zero => simp [queryIndCC]; omega
  | succ d ih => simp only [queryIndCC, Protocol.depth, ih]; omega

private theorem queryIndCC_leafMax {n m : ℕ} {β : Type*} (g : β → ℕ) (i : Fin n)
    (k : Bool → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β) (d acc : ℕ) :
    protoLeafMax g (queryIndCC i k d acc) =
      max (protoLeafMax g (k false)) (protoLeafMax g (k true)) := by
  induction d generalizing acc with
  | zero => rfl
  | succ d ih => simp [queryIndCC, protoLeafMax_alice, ih]

private theorem queryIndCC_run {n m : ℕ} {β : Type*} (i : Fin n)
    (k : Bool → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) β)
    (d acc : ℕ) (x : Fin n → Fin m) (y : Fin n → Fin m → Bool)
    (hacc : (x i).1 / 2 ^ d = acc) :
    (queryIndCC i k d acc).run x y = (k (ind x y i)).run x y := by
  induction d generalizing acc with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hacc
    subst hacc
    simp only [queryIndCC, Protocol.run_bob, (x i).2, ↓reduceDIte, ind]
    cases y i (x i) <;> rfl
  | succ d ih =>
    simp only [queryIndCC, Protocol.run_alice]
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

/-- Lift a `CautiousLeafDT` decision tree to a `CautiousLeafCC` protocol on `IND_m^n`. -/
private noncomputable def liftCautiousTree {n m : ℕ} :
    DecisionTree (Fin n) (CautiousLeafDT n) →
      Protocol (Fin n → Fin m) (Fin n → Fin m → Bool)
        (CautiousLeafCC (Fin n → Fin m) (Fin n → Fin m → Bool))
  | .leaf lf => .output (liftCautiousLeaf (m := m) lf)
  | .node i t₀ t₁ =>
      queryIndCC i
        (fun b => if b then liftCautiousTree t₁ else liftCautiousTree t₀)
        (Nat.clog 2 m) 0

private theorem liftCautiousTree_run {n m : ℕ}
    (t : DecisionTree (Fin n) (CautiousLeafDT n))
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (liftCautiousTree (m := m) t).run x y = liftCautiousLeaf (m := m) (t.eval (ind x y)) := by
  induction t with
  | leaf lf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [liftCautiousTree, DecisionTree.eval_node]
    have hlt : (x i).1 < 2 ^ Nat.clog 2 m :=
      lt_of_lt_of_le (x i).2 (Nat.le_pow_clog (by norm_num) m)
    rw [queryIndCC_run i _ (Nat.clog 2 m) 0 x y (Nat.div_eq_of_lt hlt)]
    cases ind x y i <;> [exact ih₀; exact ih₁]

private theorem liftCautiousTree_depth_le {n m : ℕ}
    (t : DecisionTree (Fin n) (CautiousLeafDT n)) :
    (liftCautiousTree (m := m) t).depth ≤ (Nat.clog 2 m + 1) * t.depth := by
  induction t with
  | leaf _ => simp [liftCautiousTree]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [liftCautiousTree, queryIndCC_depth, DecisionTree.depth]
    have hmax : max (liftCautiousTree (m := m) t₀).depth (liftCautiousTree (m := m) t₁).depth ≤
        (Nat.clog 2 m + 1) * max t₀.depth t₁.depth := by
      rw [max_le_iff]
      exact ⟨ih₀.trans (Nat.mul_le_mul_left _ (le_max_left _ _)),
        ih₁.trans (Nat.mul_le_mul_left _ (le_max_right _ _))⟩
    calc Nat.clog 2 m + 1 +
          max (liftCautiousTree (m := m) t₀).depth (liftCautiousTree (m := m) t₁).depth
        ≤ Nat.clog 2 m + 1 + (Nat.clog 2 m + 1) * max t₀.depth t₁.depth :=
          Nat.add_le_add_left hmax _
      _ = (Nat.clog 2 m + 1) * (max t₀.depth t₁.depth + 1) := by ring

private theorem liftCautiousTree_leafMax_le {n m : ℕ}
    (t : DecisionTree (Fin n) (CautiousLeafDT n)) :
    protoLeafMax CautiousLeafCC.paramK (liftCautiousTree (m := m) t) ≤
      (Nat.clog 2 n + 1 + Nat.clog 2 m) * treeLeafMax CautiousLeafDT.width t := by
  induction t with
  | leaf lf =>
    cases lf with
    | direct _ => simp [liftCautiousTree, liftCautiousLeaf, protoLeafMax_output,
      CautiousLeafCC.paramK_direct]
    | query D flip =>
      simp only [liftCautiousTree, liftCautiousLeaf, protoLeafMax_output,
        CautiousLeafCC.paramK_query,
        treeLeafMax_leaf, CautiousLeafDT.width_query, liftDNFToRectUnion_k]
      rw [Nat.mul_comm]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [liftCautiousTree, queryIndCC_leafMax, treeLeafMax_node]
    rw [max_le_iff]
    exact ⟨ih₀.trans (Nat.mul_le_mul_left _ (le_max_left _ _)),
      ih₁.trans (Nat.mul_le_mul_left _ (le_max_right _ _))⟩

/-- **Upper bound of Theorem 2(ii)**: For `2 ≤ n` and `m = n ^ 30`,
`CautiousBPP^{NP[1]cc}(f ∘ IND_m^n) ≤ 33 * (⌊log₂ n⌋ + 1) * CautiousBPP^{NP[1]dt}(f)`. -/
public theorem cautiousBPPNP1CC_composeInd_le {n m : ℕ} (hn : 2 ≤ n) (hm : m = n ^ 30)
    (f : PartialBoolFun (Fin n → Bool)) :
    cautiousBPPNP1CC (composeInd (m := m) f) ≤
      ((33 * (Nat.log 2 n + 1) : ℕ) : ℕ∞) * cautiousBPPNP1DT f := by
  have hn1 : 1 ≤ n := by omega
  have hclogn : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hclogm : Nat.clog 2 m ≤ 30 * (Nat.log 2 n + 1) := by
    rw [hm, Nat.clog_le_iff_le_pow (by norm_num)]
    calc n ^ 30 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 30 :=
          Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) n).le 30
      _ = 2 ^ ((Nat.log 2 n + 1) * 30) := (pow_mul 2 _ 30).symm
      _ = 2 ^ (30 * (Nat.log 2 n + 1)) := by rw [Nat.mul_comm]
  have hfac1 : Nat.clog 2 m + 1 ≤ 33 * (Nat.log 2 n + 1) := by omega
  have hfac2 : Nat.clog 2 n + 1 + Nat.clog 2 m ≤ 33 * (Nat.log 2 n + 1) := by omega
  by_cases hne : Nonempty { T : CautiousBPPNP1DT n // T.Solves (3 / 4) f }
  · have : Nonempty { T : CautiousBPPNP1DT n // T.Solves (3 / 4) f } := hne
    rw [cautiousBPPNP1DT_eq, cautiousBPPNP1DTWith_eq, ENat.mul_iInf]
    refine le_iInf fun ⟨T, hT⟩ => ?_
    let P : CautiousBPPNP1CC (Fin n → Fin m) (Fin n → Fin m → Bool) :=
      ⟨T.r, fun s => liftCautiousTree (m := m) (T.trees s)⟩
    have hPsolves : P.Solves (3 / 4) (composeInd (m := m) f) := by
      intro x y b hF
      have hf : f (ind x y) = some b := by simpa [composeInd_apply] using hF
      obtain ⟨hcaut, hprob⟩ := hT (ind x y) b hf
      have hev : ∀ s, P.evalBranch s x y = T.evalBranch s (ind x y) := fun s => by
        simp only [CautiousBPPNP1CC.evalBranch_eq, CautiousBPPNP1DT.evalBranch_eq, P,
          liftCautiousTree_run]
        cases (T.trees s).eval (ind x y) with
        | direct b' => rfl
        | query D flip =>
          simp [liftCautiousLeaf, CautiousLeafCC.eval_query, CautiousLeafDT.eval_query,
            liftDNFToRectUnion_eval hn1]
      refine ⟨fun s hq => ?_, by simpa [P, hev] using hprob⟩
      rw [hev s]
      refine hcaut s ?_
      simp only [P, liftCautiousTree_run] at hq
      cases hl : (T.trees s).eval (ind x y) with
      | direct _ => simp [hl, liftCautiousLeaf, CautiousLeafCC.isQuery_direct] at hq
      | query _ _ => rfl
    refine (cautiousBPPNP1CC_le_cost hPsolves).trans ?_
    have hcost : P.cost ≤ 33 * (Nat.log 2 n + 1) * T.cost := by
      have hd : P.maxDepth ≤ 33 * (Nat.log 2 n + 1) * T.maxDepth := by
        refine Finset.sup_le fun s _ => ?_
        calc (liftCautiousTree (m := m) (T.trees s)).depth
            ≤ (Nat.clog 2 m + 1) * (T.trees s).depth := liftCautiousTree_depth_le _
          _ ≤ (33 * (Nat.log 2 n + 1)) * T.maxDepth :=
              Nat.mul_le_mul hfac1 (le_sup (f := fun s' => (T.trees s').depth) (mem_univ s))
      have hk : P.maxK ≤ 33 * (Nat.log 2 n + 1) * T.maxWidth := by
        refine Finset.sup_le fun s _ => ?_
        calc protoLeafMax CautiousLeafCC.paramK (liftCautiousTree (m := m) (T.trees s))
            ≤ (Nat.clog 2 n + 1 + Nat.clog 2 m) * treeLeafMax CautiousLeafDT.width (T.trees s) :=
              liftCautiousTree_leafMax_le _
          _ ≤ (33 * (Nat.log 2 n + 1)) * T.maxWidth :=
              Nat.mul_le_mul hfac2
                (le_sup (f := fun s' => treeLeafMax CautiousLeafDT.width (T.trees s')) (mem_univ s))
      rw [CautiousBPPNP1CC.cost_eq, CautiousBPPNP1DT.cost_eq]
      rw [Nat.mul_add]
      exact Nat.add_le_add hd hk
    exact_mod_cast hcost
  · have : IsEmpty { T : CautiousBPPNP1DT n // T.Solves (3 / 4) f } := not_nonempty_iff.mp hne
    have htop : cautiousBPPNP1DT f = ⊤ := by
      rw [cautiousBPPNP1DT_eq, cautiousBPPNP1DTWith_eq, iInf_of_empty]
    rw [htop, ENat.mul_top (by positivity)]
    exact le_top

end UpperBound

/-! ### Lower bound: simulating `CautiousBPP^{NP[1]}` communication protocols by decision trees -/

section LowerBound

/-- Deterministic decision tree querying coordinates `0, ..., k - 1` and outputting
`.direct ((f acc).getD false)`. -/
private def fullQueryTree {n : ℕ} (f : PartialBoolFun (Fin n → Bool)) :
    ∀ (k : ℕ), k ≤ n → (Fin n → Bool) → DecisionTree (Fin n) (CautiousLeafDT n)
  | 0, _, acc => .leaf (.direct ((f acc).getD false))
  | k + 1, hk, acc =>
      .node ⟨k, hk⟩
        (fullQueryTree f k (by omega) (Function.update acc ⟨k, hk⟩ false))
        (fullQueryTree f k (by omega) (Function.update acc ⟨k, hk⟩ true))

private theorem fullQueryTree_depth {n : ℕ} (f : PartialBoolFun (Fin n → Bool))
    (k : ℕ) (hk : k ≤ n) (acc : Fin n → Bool) :
    (fullQueryTree f k hk acc).depth ≤ k := by
  induction k generalizing acc with
  | zero => simp [fullQueryTree]
  | succ k ih =>
    simp only [fullQueryTree, DecisionTree.depth]
    have h0 := ih (by omega) (Function.update acc ⟨k, hk⟩ false)
    have h1 := ih (by omega) (Function.update acc ⟨k, hk⟩ true)
    omega

private theorem fullQueryTree_width {n : ℕ} (f : PartialBoolFun (Fin n → Bool))
    (k : ℕ) (hk : k ≤ n) (acc : Fin n → Bool) :
    treeLeafMax CautiousLeafDT.width (fullQueryTree f k hk acc) = 0 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    simp [fullQueryTree, treeLeafMax_node, ih]

private theorem fullQueryTree_eval {n : ℕ} (f : PartialBoolFun (Fin n → Bool))
    (k : ℕ) (hk : k ≤ n) (acc z : Fin n → Bool)
    (hag : ∀ i : Fin n, k ≤ i.1 → acc i = z i) :
    (fullQueryTree f k hk acc).eval z = .direct ((f z).getD false) := by
  induction k generalizing acc with
  | zero =>
    have heq : acc = z := funext fun i => hag i (Nat.zero_le _)
    rw [heq]; rfl
  | succ k ih =>
    simp only [fullQueryTree, DecisionTree.eval_node]
    cases hz : z ⟨k, hk⟩
    · refine ih (by omega) _ fun i hi => ?_
      by_cases hki : i = ⟨k, hk⟩
      · subst hki; simp [hz]
      · rw [Function.update_of_ne hki]; exact hag i (by
          have : i.1 ≠ k := fun h => hki (Fin.ext h)
          omega)
    · refine ih (by omega) _ fun i hi => ?_
      by_cases hki : i = ⟨k, hk⟩
      · subst hki; simp [hz]
      · rw [Function.update_of_ne hki]; exact hag i (by
          have : i.1 ≠ k := fun h => hki (Fin.ext h)
          omega)

private theorem uniform_map_proj {r R : ℕ} (hr : r ≤ R) :
    (PMF.uniformOfFintype (Fin R → Bool)).map
      (fun u (i : Fin r) => u ⟨i.1, lt_of_lt_of_le i.2 hr⟩) =
    PMF.uniformOfFintype (Fin r → Bool) := by
  classical
  let proj : (Fin R → Bool) → (Fin r → Bool) := fun u i => u ⟨i.1, lt_of_lt_of_le i.2 hr⟩
  ext v
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  have hfib : (univ.filter fun u : Fin R → Bool => proj u = v).card = 2 ^ (R - r) := by
    have hbij : (univ.filter fun u : Fin R → Bool => proj u = v).card =
        (univ : Finset (Fin (R - r) → Bool)).card := by
      refine Finset.card_bij
        (fun u _ (j : Fin (R - r)) => u ⟨r + j.1, by omega⟩)
        (fun _ _ => mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ h => funext fun i => by
          by_cases hi : i.1 < r
          · have h1 := congrFun (mem_filter.mp hu₁).2 ⟨i.1, hi⟩
            have h2 := congrFun (mem_filter.mp hu₂).2 ⟨i.1, hi⟩
            exact h1.trans h2.symm
          · have h3 := congrFun h ⟨i.1 - r, by omega⟩
            have heq : (⟨r + (i.1 - r), by omega⟩ : Fin R) = i := Fin.ext (by dsimp; omega)
            simpa [heq] using h3)
        (fun g _ => ⟨fun i => if h : i.1 < r then v ⟨i.1, h⟩ else g ⟨i.1 - r, by omega⟩,
          mem_filter.mpr ⟨mem_univ _, funext fun j => by simp [proj, j.2]⟩,
          funext fun j => by
            have hnl : ¬ (r + j.1 < r) := by omega
            simp [hnl]⟩)
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  trans (∑ u : Fin R → Bool,
    if proj u = v then ((Fintype.card (Fin R → Bool) : ENNReal))⁻¹ else 0)
  · refine sum_congr rfl fun u _ => ?_
    split_ifs with h1 h2 h3
    · exact PMF.uniformOfFintype_apply u
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, hfib]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : (2 : ENNReal) ^ R = (2 : ENNReal) ^ (R - r) * (2 : ENNReal) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hne1 : ((2 : ENNReal) ^ (R - r)) ≠ 0 := by positivity
  have hne2 : ((2 : ENNReal) ^ (R - r)) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hpow,
    ENNReal.mul_inv (Or.inl hne1) (Or.inl hne2), ← mul_assoc,
    ENNReal.mul_inv_cancel hne1 hne2, one_mul]

private theorem treeLeafMax_map_le {ι β γ : Type*} (g : γ → ℕ) (h : β → γ)
    (t : DecisionTree ι β) (M : ℕ) (hM : ∀ b, leafMem b t → g (h b) ≤ M) :
    treeLeafMax g (t.map h) ≤ M := by
  induction t with
  | leaf b => exact hM b rfl
  | node _ t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.map, treeLeafMax_node, max_le_iff]
    exact ⟨ih₀ fun b hb => hM b (Or.inl hb), ih₁ fun b hb => hM b (Or.inr hb)⟩

private theorem depth_map_eq {ι β γ : Type*} (h : β → γ) (t : DecisionTree ι β) :
    (t.map h).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [DecisionTree.map, DecisionTree.depth, ih₀, ih₁]

private theorem isRhoStructured_univ {n m : ℕ} (hm1 : 1 ≤ m) :
    IsRhoStructured (fun _ : Fin n => (none : Option Bool))
      (univ : Finset (Fin n → Fin m)) (univ : Finset (Fin n → Fin m → Bool)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hρ0_free : freePos (fun _ : Fin n => (none : Option Bool)) = univ := by
    ext i; simp [freePos_eq]
  have hρ0_fix : fixPos (fun _ : Fin n => (none : Option Bool)) = ∅ := by
    ext i; simp [fixPos_eq]
  refine ⟨univ_nonempty, univ_nonempty, ?_, ?_, fun _ _ _ _ _ _ h => by cases h⟩
  · rw [hρ0_free]
    intro I _ _ a
    have hcard_ag : (agreeOn (univ : Finset (Fin n → Fin m)) I a).card = m ^ (n - I.card) := by
      have hbij : (agreeOn (univ : Finset (Fin n → Fin m)) I a).card =
          Fintype.card (↑Iᶜ → Fin m) := by
        rw [← card_univ]
        refine Finset.card_bij (fun x _ j => x j.1) (fun _ _ => mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ h => funext fun i => by
            by_cases hi : i ∈ I
            · rw [(mem_filter.mp hx₁).2 i hi, (mem_filter.mp hx₂).2 i hi]
            · exact congrFun h ⟨i, mem_compl.mpr hi⟩)
          (fun g _ => ⟨fun i => if hi : i ∈ I then a i else g ⟨i, mem_compl.mpr hi⟩,
            mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi]⟩,
            funext fun ⟨i, hi⟩ => by have hni : i ∉ I := mem_compl.mp hi; simp [hni]⟩)
      rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_compl, Fintype.card_fin]
    rw [hcard_ag, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hI_le : I.card ≤ n := (card_le_univ I).trans_eq (Fintype.card_fin n)
    have h1 : ((m ^ (n - I.card) : ℕ) : ℝ) * ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card ≤
        ((m ^ (n - I.card) : ℕ) : ℝ) * (m : ℝ) ^ I.card := by
      gcongr
      have : (m : ℝ) ^ (9 / 10 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
      simpa using this
    have h2 : ((m ^ (n - I.card) : ℕ) : ℝ) * (m : ℝ) ^ I.card = ((m ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hI_le]
    linarith
  · intro _ _ _ _ i hi; rw [hρ0_fix] at hi; exact absurd hi (notMem_empty i)

/-- **Lower bound of Theorem 2(ii)**: For `1024 ≤ n` and `m = n ^ 30`,
`⌊log₂ n⌋ * CautiousBPP^{NP[1]dt}(f) ≤ 500 * CautiousBPP^{NP[1]cc}(f ∘ IND_m^n)`. -/
public theorem cautiousBPPNP1DT_le_cautiousBPPNP1CC_composeInd {n m : ℕ}
    (hn : 1024 ≤ n) (hm : m = n ^ 30) (f : PartialBoolFun (Fin n → Bool)) :
    ((Nat.log 2 n : ℕ) : ℕ∞) * cautiousBPPNP1DT f ≤
      (500 : ℕ∞) * cautiousBPPNP1CC (composeInd (m := m) f) := by
  classical
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow 30 n (by omega)
  have hlogn_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hlogn_ge10 : (10 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) := by
      norm_num; exact_mod_cast hn
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    exact_mod_cast h2
  have hnatlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    exact h2
  by_cases hne : Nonempty
      { P : CautiousBPPNP1CC (Fin n → Fin m) (Fin n → Fin m → Bool) //
          P.Solves (3 / 4) (composeInd (m := m) f) }
  · have : Nonempty
        { P : CautiousBPPNP1CC (Fin n → Fin m) (Fin n → Fin m → Bool) //
            P.Solves (3 / 4) (composeInd (m := m) f) } := hne
    rw [cautiousBPPNP1CC_eq, cautiousBPPNP1CCWith_eq, ENat.mul_iInf]
    refine le_iInf fun ⟨P, hP⟩ => ?_
    by_cases hcost0 : P.cost = 0
    · -- Case 1: `P.cost = 0` (`maxDepth = 0`, `maxK = 0`).
      have hd0 : P.maxDepth = 0 := by rw [CautiousBPPNP1CC.cost_eq] at hcost0; omega
      have hk0 : P.maxK = 0 := by rw [CautiousBPPNP1CC.cost_eq] at hcost0; omega
      have hproto_out : ∀ s, ∃ lf, P.protos s = .output lf := fun s => by
        have hds : (P.protos s).depth = 0 :=
          Nat.eq_zero_of_le_zero ((le_sup (f := fun s' => (P.protos s').depth) (mem_univ s)).trans
            (le_of_eq hd0))
        cases hp : P.protos s with
        | output lf => exact ⟨lf, rfl⟩
        | alice _ _ _ => simp [hp] at hds
        | bob _ _ _ => simp [hp] at hds
      have hYD0 : deficiency (univ : Finset (Fin n → Fin m → Bool)) ≤
          (n : ℝ) ^ (5 / 2 : ℝ) := by
        rw [deficiency_eq]; rw [card_univ, sub_self]; positivity
      let convLeafOf : CautiousLeafCC (Fin n → Fin m) (Fin n → Fin m → Bool) → CautiousLeafDT n
        | .direct b => .direct b
        | .query U flip =>
          if hsol : ∀ x ∈ (univ : Finset (Fin n → Fin m)),
              ∀ y ∈ (univ : Finset (Fin n → Fin m → Bool)),
              ∀ b, f (ind x y) = some b → xor (U.eval x y) flip = b then
            .query (lemma11_dnf_of_rect_cover hn hm (isRhoStructured_univ hm1) hYD0 U f flip
              hsol).choose flip
          else .direct false
      let T : CautiousBPPNP1DT n := ⟨P.r, fun s => .leaf (convLeafOf (hproto_out s).choose)⟩
      have hTsolves : T.Solves (3 / 4) f := by
        have hsurj : ∀ z : Fin n → Bool, ∃ (x : Fin n → Fin m) (y : Fin n → Fin m → Bool),
            ind x y = z := fun z =>
          ⟨fun _ => ⟨0, by omega⟩, fun i _ => z i, funext fun i => rfl⟩
        intro z b hfz
        obtain ⟨x₀, y₀, hxy₀⟩ := hsurj z
        obtain ⟨hcaut, hprob⟩ := hP x₀ y₀ b (by simpa [composeInd_apply, hxy₀] using hfz)
        have hbranch : ∀ s, T.evalBranch s z = P.evalBranch s x₀ y₀ ∧
            (((T.trees s).eval z).isQuery = true → T.evalBranch s z = b) := fun s => by
          simp only [T, CautiousBPPNP1DT.evalBranch_eq, CautiousBPPNP1CC.evalBranch_eq,
            DecisionTree.eval]
          set lf := (hproto_out s).choose
          have hp : P.protos s = .output lf := (hproto_out s).choose_spec
          have hrun : (P.protos s).run x₀ y₀ = lf := by rw [hp]; rfl
          rw [hrun]
          cases hlf : lf with
          | direct b' =>
            simp [convLeafOf, CautiousLeafDT.eval_direct, CautiousLeafCC.eval_direct,
              CautiousLeafDT.isQuery_direct]
          | query U flip =>
            have hsol : ∀ x ∈ (univ : Finset (Fin n → Fin m)),
                ∀ y ∈ (univ : Finset (Fin n → Fin m → Bool)),
                ∀ b', f (ind x y) = some b' → xor (U.eval x y) flip = b' :=
                  fun x _ y _ b' hfb' => by
              have h1 := (hP x y b' (by simpa [composeInd_apply] using hfb')).1 s
                (by simp [hp, hlf, CautiousLeafCC.isQuery_query])
              simpa [CautiousBPPNP1CC.evalBranch_eq, hp, hlf, Protocol.run,
                CautiousLeafCC.eval_direct, CautiousLeafCC.eval_query]
                using h1
            dsimp only [convLeafOf]
            rw [dite_eq_left hsol]
            simp only [CautiousLeafDT.eval_query, CautiousLeafDT.isQuery_query]
            have hDspec := (lemma11_dnf_of_rect_cover hn hm (isRhoStructured_univ hm1) hYD0 U f flip
              hsol).choose_spec.2
            have hz0 : ConsistentWith z (fun _ : Fin n => (none : Option Bool)) :=
              fun _ _ h => by cases h
            have hDb : xor (DNF.eval _ z) flip = b := hDspec z b hz0 hfz
            have hPb : P.evalBranch s x₀ y₀ = b :=
              hcaut s (by simp [hp, hlf, CautiousLeafCC.isQuery_query])
            simp only [CautiousBPPNP1CC.evalBranch_eq, hp, hlf, Protocol.run] at hPb
            exact ⟨hDb.trans hPb.symm, fun _ => hDb⟩
        refine ⟨fun s hq => (hbranch s).2 hq, ?_⟩
        have hfilt : (univ.filter fun s => T.evalBranch s z = b) =
            univ.filter fun s => P.evalBranch s x₀ y₀ = b := by
          ext s; simp [(hbranch s).1]
        rw [hfilt]; exact hprob
      have hTcost : T.cost = 0 := by
        have hdT : T.maxDepth = 0 := by
          apply Nat.eq_zero_of_le_zero
          exact Finset.sup_le fun s _ => by simp [T, DecisionTree.depth]
        have hwT : T.maxWidth = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun s _ => ?_
          simp only [T, treeLeafMax_leaf]
          set lf := (hproto_out s).choose
          have hp : P.protos s = .output lf := (hproto_out s).choose_spec
          cases hlf : lf with
          | direct _ => simp [convLeafOf, CautiousLeafDT.width_direct]
          | query U flip =>
            dsimp only [convLeafOf]
            split_ifs with hsol
            · simp only [CautiousLeafDT.width_query]
              have hwU := (lemma11_dnf_of_rect_cover hn hm (isRhoStructured_univ hm1) hYD0 U f flip
                hsol).choose_spec.1
              have hUk0 : U.k = 0 := by
                have h1 : protoLeafMax CautiousLeafCC.paramK (P.protos s) ≤ 0 :=
                  (le_sup (f := fun s' => protoLeafMax CautiousLeafCC.paramK (P.protos s'))
                    (mem_univ s)).trans (le_of_eq hk0)
                simpa [hp, hlf, protoLeafMax_output, protoLeafMax_alice, protoLeafMax_bob,
                  CautiousLeafCC.paramK_direct, CautiousLeafCC.paramK_query] using h1
              have hpd0 : projDeficiency (freePos (fun _ : Fin n => (none : Option Bool)))
                  (univ : Finset (Fin n → Fin m)) = 0 := by
                have hfr : freePos (fun _ : Fin n => (none : Option Bool)) = univ := by
                  ext i; simp [freePos_eq]
                rw [projDeficiency_eq]
                rw [hfr, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                  Nat.cast_pow, Real.logb_pow, sub_self]
              have hUk0R : (U.k : ℝ) = 0 := by exact_mod_cast hUk0
              by_contra hpos
              have hw1 : (1 : ℝ) ≤ ((lemma11_dnf_of_rect_cover hn hm (isRhoStructured_univ hm1)
                  hYD0 U f flip hsol).choose.width : ℝ) := by
                exact_mod_cast Nat.lt_of_not_ge hpos
              nlinarith
            · simp [CautiousLeafDT.width_direct]
        rw [CautiousBPPNP1DT.cost_eq]; omega
      have hle := cautiousBPPNP1DT_le_cost hTsolves
      rw [hTcost] at hle
      have h0 : cautiousBPPNP1DT f = 0 := le_antisymm hle bot_le
      rw [h0, mul_zero]; exact bot_le
    · -- Case `P.cost ≥ 1`.
      by_cases hbig : (n : ℝ) * Real.logb 2 m < 16 * (P.maxDepth : ℝ)
      · -- Case 2: `16 * P.maxDepth > n * log₂ m`. Use the trivial full-query tree of cost `n`.
        let T : CautiousBPPNP1DT n := ⟨0, fun _ => fullQueryTree f n le_rfl (fun _ => false)⟩
        have hTsolves : T.Solves (3 / 4) f := by
          intro z b hfz
          have hev : (fullQueryTree f n le_rfl (fun _ => false)).eval z = .direct b := by
            rw [fullQueryTree_eval f n le_rfl _ z (fun i hi => absurd hi (not_le.mpr i.2)), hfz]
            rfl
          refine ⟨fun _ hq => by simp [T, hev, CautiousLeafDT.isQuery_direct] at hq, ?_⟩
          have hcard : (univ.filter fun s : Fin 0 → Bool => T.evalBranch s z = b).card = 1 := by
            have : (univ.filter fun s : Fin 0 → Bool => T.evalBranch s z = b) = univ := by
              ext s; simp [T, CautiousBPPNP1DT.evalBranch_eq, hev, CautiousLeafDT.eval_direct]
            rw [this, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
          rw [hcard]; dsimp only [T]; norm_num
        have hTcost : T.cost ≤ n := by
          have hd : T.maxDepth ≤ n :=
            Finset.sup_le fun _ _ => fullQueryTree_depth f n le_rfl _
          have hw : T.maxWidth = 0 := by
            apply Nat.eq_zero_of_le_zero
            exact Finset.sup_le fun _ _ => by simp [T, fullQueryTree_width]
          rw [CautiousBPPNP1DT.cost_eq]; omega
        have hlogm : Real.logb 2 m = 30 * Real.logb 2 n := by
          rw [hm, Nat.cast_pow, Real.logb_pow]; norm_num
        rw [hlogm] at hbig
        have hR : (Nat.log 2 n : ℝ) * (T.cost : ℝ) ≤ 500 * (P.cost : ℝ) := by
          have hTR : (T.cost : ℝ) ≤ n := by exact_mod_cast hTcost
          have hPd : (P.maxDepth : ℝ) ≤ P.cost := by
            exact_mod_cast (Nat.le_add_right P.maxDepth P.maxK)
          have h1 : (Nat.log 2 n : ℝ) * (T.cost : ℝ) ≤ Real.logb 2 n * (n : ℝ) :=
            mul_le_mul hnatlog_le hTR (by positivity) hlogn_pos.le
          linarith
        have hnat : Nat.log 2 n * T.cost ≤ 500 * P.cost := by exact_mod_cast hR
        calc ((Nat.log 2 n : ℕ) : ℕ∞) * cautiousBPPNP1DT f
            ≤ ((Nat.log 2 n : ℕ) : ℕ∞) * (T.cost : ℕ∞) := by
              gcongr; exact cautiousBPPNP1DT_le_cost hTsolves
          _ = ((Nat.log 2 n * T.cost : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ ((500 * P.cost : ℕ) : ℕ∞) := by exact_mod_cast hnat
          _ = (500 : ℕ∞) * (P.cost : ℕ∞) := by push_cast; rfl
      · -- Case 3: `1 ≤ P.cost` and `16 * P.maxDepth ≤ n * log₂ m`.
        push Not at hbig
        have hPcost1 : 1 ≤ P.cost := Nat.one_le_iff_ne_zero.mpr hcost0
        have h34 : (3 / 4 : ℝ) = 1 / 2 + 1 / 4 := by norm_num
        rw [h34] at hP
        obtain ⟨P2, _, hP2d, hP2k, hP2solves⟩ :=
          cautiousBPPNP1CC_amplify (ε := 1 / 4) (by norm_num) (by norm_num) P hP 8 (by norm_num)
        have hsim_all : ∀ s' : Fin P2.r → Bool,
            ∃ (pBar : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit)
              (rSim : ℕ)
              (Tsim : (Fin rSim → Bool) → DecisionTree (Fin n) (Option (ProtoTranscript pBar)))
              (ρOf : ProtoTranscript pBar → PartialAssignment n),
              IsRefinement pBar (P2.protos s') ∧
              (∀ u, ((Tsim u).depth : ℝ) * (3 * Real.logb 2 n) ≤
                4 * ((P2.protos s').depth : ℝ) + 14) ∧
              (∀ z : Fin n → Bool,
                ∃ hne : ((univ ×ˢ univ).filter fun p : (Fin n → Fin m) × (Fin n → Fin m → Bool) =>
                    ind p.1 p.2 = z).Nonempty,
                  IsTVClose (1 / 32 : ℝ)
                    ((PMF.uniformOfFintype (Fin rSim → Bool)).map fun u => (Tsim u).eval z)
                    ((PMF.uniformOfFinset _ hne).map
                      fun p => some (protoTranscriptOf pBar p.1 p.2))) ∧
              (∀ (u : Fin rSim → Bool) (t : ProtoTranscript pBar),
                leafMem (some t) (Tsim u) →
                  IsRhoStructured (ρOf t) (protoLeafRect pBar t.1).1 (protoLeafRect pBar t.1).2 ∧
                  deficiency (protoLeafRect pBar t.1).2 ≤ (n : ℝ) ^ (5 / 2 : ℝ) ∧
                  projDeficiency (freePos (ρOf t)) (protoLeafRect pBar t.1).1 ≤
                    4 * ((P2.protos s').depth : ℝ) + 14) ∧
              (∀ (z : Fin n → Bool) (u : Fin rSim → Bool) (t : ProtoTranscript pBar),
                (Tsim u).eval z = some t → ConsistentWith z (ρOf t)) := fun s' => by
          have hdep : ((P2.protos s').depth : ℝ) ≤ (n : ℝ) * Real.logb 2 m := by
            have h1 : (P2.protos s').depth ≤ 16 * P.maxDepth :=
              (le_sup (f := fun s0 => (P2.protos s0).depth) (mem_univ s')).trans hP2d
            have h1R : ((P2.protos s').depth : ℝ) ≤ 16 * (P.maxDepth : ℝ) := by exact_mod_cast h1
            linarith
          exact lemma10_simulation hn hm (P2.protos s') hdep
        let pBar := fun s' => (hsim_all s').choose
        let rSim := fun s' => (hsim_all s').choose_spec.choose
        let Tsim := fun s' => (hsim_all s').choose_spec.choose_spec.choose
        let ρOf := fun s' => (hsim_all s').choose_spec.choose_spec.choose_spec.choose
        have hRef : ∀ s', IsRefinement (pBar s') (P2.protos s') :=
          fun s' => (hsim_all s').choose_spec.choose_spec.choose_spec.choose_spec.1
        have hDep : ∀ s' u, ((Tsim s' u).depth : ℝ) * (3 * Real.logb 2 n) ≤
            4 * ((P2.protos s').depth : ℝ) + 14 :=
          fun s' => (hsim_all s').choose_spec.choose_spec.choose_spec.choose_spec.2.1
        have hTV : ∀ s' z,
            ∃ hne : ((univ ×ˢ univ).filter fun p : (Fin n → Fin m) × (Fin n → Fin m → Bool) =>
                ind p.1 p.2 = z).Nonempty,
              IsTVClose (1 / 32 : ℝ)
                ((PMF.uniformOfFintype (Fin (rSim s') → Bool)).map fun u => (Tsim s' u).eval z)
                ((PMF.uniformOfFinset _ hne).map
                  fun p => some (protoTranscriptOf (pBar s') p.1 p.2)) :=
          fun s' => (hsim_all s').choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
        have hLeaf : ∀ s' u t, leafMem (some t) (Tsim s' u) →
            IsRhoStructured (ρOf s' t) (protoLeafRect (pBar s') t.1).1
              (protoLeafRect (pBar s') t.1).2 ∧
            deficiency (protoLeafRect (pBar s') t.1).2 ≤ (n : ℝ) ^ (5 / 2 : ℝ) ∧
            projDeficiency (freePos (ρOf s' t)) (protoLeafRect (pBar s') t.1).1 ≤
              4 * ((P2.protos s').depth : ℝ) + 14 :=
          fun s' => (hsim_all s').choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
        have hCons : ∀ s' z u t, (Tsim s' u).eval z = some t → ConsistentWith z (ρOf s' t) :=
          fun s' => (hsim_all s').choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
        -- Constant protocol leaf value on each transcript rectangle of `pBar s'`.
        have hleaf_const : ∀ s' (t : ProtoTranscript (pBar s')),
            ∀ x₁ y₁ x₂ y₂,
              x₁ ∈ (protoLeafRect (pBar s') t.1).1 → y₁ ∈ (protoLeafRect (pBar s') t.1).2 →
              x₂ ∈ (protoLeafRect (pBar s') t.1).1 → y₂ ∈ (protoLeafRect (pBar s') t.1).2 →
              (P2.protos s').run x₁ y₁ = (P2.protos s').run x₂ y₂ :=
              fun s' t x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ => by
          obtain ⟨t', ht', hsubX, hsubY⟩ := hRef s' t.1 t.2
          have htr1 : protoTrace (P2.protos s') x₁ y₁ = t' :=
            (mem_protoLeafRect_iff (P2.protos s') ht' x₁ y₁).mp ⟨hsubX hx₁, hsubY hy₁⟩
          have htr2 : protoTrace (P2.protos s') x₂ y₂ = t' :=
            (mem_protoLeafRect_iff (P2.protos s') ht' x₂ y₂).mp ⟨hsubX hx₂, hsubY hy₂⟩
          have ho1 := protoLeafOut_protoTrace (P2.protos s') x₁ y₁
          have ho2 := protoLeafOut_protoTrace (P2.protos s') x₂ y₂
          rw [htr1] at ho1; rw [htr2] at ho2
          exact Option.some.inj (ho1.symm.trans ho2)
        -- Construct the `CautiousLeafDT` label for each leaf of `Tsim s'`.
        have hlabel_spec : ∀ s' (o : Option (ProtoTranscript (pBar s'))),
            ∃ lf : CautiousLeafDT n,
              (∀ t, o = some t → (∃ u₀, leafMem (some t) (Tsim s' u₀)) →
                (lf.width : ℝ) * (3 * Real.logb 2 n) ≤
                  4 * ((P2.protos s').depth : ℝ) + (P2.maxK : ℝ) + 15 ∧
                (∀ z b, ConsistentWith z (ρOf s' t) → f z = some b →
                  (lf.isQuery = true → lf.eval z = b) ∧
                  ((∃ x ∈ (protoLeafRect (pBar s') t.1).1,
                    ∃ y ∈ (protoLeafRect (pBar s') t.1).2,
                    ind x y = z ∧ P2.evalBranch s' x y = b) → lf.eval z = b))) ∧
              (o = none → lf = .direct false) ∧
              (∀ t, o = some t → ¬ (∃ u₀, leafMem (some t) (Tsim s' u₀)) → lf = .direct false) := by
          intro s' o
          cases o with
          | none =>
            refine ⟨.direct false, (fun _ h => by cases h), (fun _ => rfl),
              (fun _ h => by cases h)⟩
          | some t =>
            by_cases hreach : ∃ u₀, leafMem (some t) (Tsim s' u₀)
            · obtain ⟨u₀, hu₀⟩ := hreach
              obtain ⟨hstruct_t, hYD_t, hpd_t⟩ := hLeaf s' u₀ t hu₀
              obtain ⟨x₀, hx₀⟩ := hstruct_t.1
              obtain ⟨y₀, hy₀⟩ := hstruct_t.2.1
              cases hlfP : (P2.protos s').run x₀ y₀ with
              | direct b₀ =>
                refine ⟨.direct b₀, ?_, (fun h => by cases h),
                  (fun t' ht' hnr => by
                    injection ht' with ht''; subst ht''; exact absurd ⟨u₀, hu₀⟩ hnr)⟩
                intro t' ht' _
                injection ht' with ht''; subst ht''
                refine ⟨by simp only [CautiousLeafDT.width_direct, Nat.cast_zero,
                  zero_mul]; positivity,
                  fun z b _ _ => ⟨fun hq => by simp [CautiousLeafDT.isQuery_direct] at hq, ?_⟩⟩
                rintro ⟨x, hx, y, hy, _, hP2b⟩
                have hrun : (P2.protos s').run x y = .direct b₀ :=
                  (hleaf_const s' t x y x₀ y₀ hx hy hx₀ hy₀).trans hlfP
                simpa [CautiousBPPNP1CC.evalBranch_eq, hrun, CautiousLeafCC.eval_direct,
                  CautiousLeafCC.eval_query,
                  CautiousLeafDT.eval_direct, CautiousLeafDT.eval_query] using hP2b
              | query U flip =>
                have hsolU : ∀ x ∈ (protoLeafRect (pBar s') t.1).1,
                    ∀ y ∈ (protoLeafRect (pBar s') t.1).2,
                    ∀ b, f (ind x y) = some b → xor (U.eval x y) flip = b :=
                      fun x hx y hy b hfb => by
                  have hrun : (P2.protos s').run x y = .query U flip :=
                    (hleaf_const s' t x y x₀ y₀ hx hy hx₀ hy₀).trans hlfP
                  have hc := (hP2solves x y b (by simpa [composeInd_apply] using hfb)).1 s'
                    (by simp [hrun, CautiousLeafCC.isQuery_query])
                  simpa [CautiousBPPNP1CC.evalBranch_eq, hrun, CautiousLeafCC.eval_direct,
                    CautiousLeafCC.eval_query] using hc
                obtain ⟨D, hDw, hDeval⟩ :=
                  lemma11_dnf_of_rect_cover hn hm hstruct_t hYD_t U f flip hsolU
                have hUk : U.k ≤ P2.maxK := by
                  have h1 : U.k ≤ protoLeafMax CautiousLeafCC.paramK (P2.protos s') := by
                    have := le_protoLeafMax_run CautiousLeafCC.paramK (P2.protos s') x₀ y₀
                    simpa [hlfP, CautiousLeafCC.paramK_direct,
                      CautiousLeafCC.paramK_query] using this
                  exact h1.trans (le_sup (f := fun s0 =>
                    protoLeafMax CautiousLeafCC.paramK (P2.protos s0)) (mem_univ s'))
                have hUkR : (U.k : ℝ) ≤ (P2.maxK : ℝ) := by exact_mod_cast hUk
                refine ⟨.query D flip, ?_, (fun h => by cases h),
                  (fun t' ht' hnr => by
                    injection ht' with ht''; subst ht''; exact absurd ⟨u₀, hu₀⟩ hnr)⟩
                intro t' ht' _
                injection ht' with ht''; subst ht''
                refine ⟨by simp only [CautiousLeafDT.width_query]; linarith, fun z b hzρ hfz =>
                  ⟨fun _ => hDeval z b hzρ hfz, fun _ => hDeval z b hzρ hfz⟩⟩
            · refine ⟨.direct false,
                (fun t' ht' hr => by injection ht' with ht''; subst ht''; exact absurd hr hreach),
                (fun h => by cases h), (fun _ _ _ => rfl)⟩
        let label := fun s' o => (hlabel_spec s' o).choose
        let R : ℕ := univ.sup rSim
        let splitEquiv : (Fin (P2.r + R) → Bool) ≃ (Fin P2.r → Bool) × (Fin R → Bool) :=
          { toFun := fun v => (fun i => v (Fin.castAdd R i), fun j => v (Fin.natAdd P2.r j))
            invFun := fun p i =>
              if h : i.1 < P2.r then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - P2.r, by omega⟩
            left_inv := fun v => funext fun i => by
              by_cases h : i.1 < P2.r
              · simp [h, Fin.castAdd]
              · have heq : Fin.natAdd P2.r ⟨i.1 - P2.r, by omega⟩ = i := Fin.ext (by simp; omega)
                simp [h, heq]
            right_inv := fun ⟨a, b⟩ => Prod.ext
              (funext fun i => by simp [Fin.castAdd])
              (funext fun j => by
                have hnl : ¬ (P2.r + j.1 < P2.r) := by omega
                simp [Fin.natAdd, hnl]) }
        let projR : ∀ s', (Fin R → Bool) → (Fin (rSim s') → Bool) := fun s' u i =>
          u ⟨i.1, lt_of_lt_of_le i.2 (le_sup (f := rSim) (mem_univ s'))⟩
        let T : CautiousBPPNP1DT n :=
          ⟨P2.r + R, fun v =>
            let p := splitEquiv v
            (Tsim p.1 (projR p.1 p.2)).map (label p.1)⟩
        have hTsolves : T.Solves (3 / 4) f := by
          intro z b hfz
          refine ⟨fun v hq => ?_, ?_⟩
          · -- Cautiousness on branch `v`.
            set s' := (splitEquiv v).1
            set u := projR s' (splitEquiv v).2
            have hev_t : (T.trees v).eval z = label s' ((Tsim s' u).eval z) := by
              dsimp only [T, s', u]
              exact DecisionTree.eval_map (label (splitEquiv v).1)
                (Tsim (splitEquiv v).1 (projR (splitEquiv v).1 (splitEquiv v).2)) z
            cases ho : (Tsim s' u).eval z with
            | none =>
              have hdir : label s' none = .direct false := (hlabel_spec s' none).choose_spec.2.1 rfl
              rw [hev_t, ho, hdir] at hq
              simp [CautiousLeafDT.isQuery_direct] at hq
            | some t =>
              have hmem : leafMem (some t) (Tsim s' u) := ho ▸ leafMem_eval (Tsim s' u) z
              have hcons_z : ConsistentWith z (ρOf s' t) := hCons s' z u t ho
              have hspec := ((hlabel_spec s' (some t)).choose_spec.1 t rfl ⟨u, hmem⟩).2
                z b hcons_z hfz
              rw [hev_t, ho] at hq
              rw [CautiousBPPNP1DT.evalBranch_eq]
              rw [hev_t, ho]
              exact hspec.1 hq
          · -- Success probability `≥ 3 / 4` via TV averaging over `s'`.
            have hslice_ne : ((univ ×ˢ univ).filter
                fun p : (Fin n → Fin m) × (Fin n → Fin m → Bool) =>
                ind p.1 p.2 = z).Nonempty :=
              ⟨(fun _ => ⟨0, by omega⟩, fun i _ => z i), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
            set Gz : Finset ((Fin n → Fin m) × (Fin n → Fin m → Bool)) :=
              (univ ×ˢ univ).filter fun p => ind p.1 p.2 = z
            have hGz_pos : (0 : ℝ) < Gz.card := by exact_mod_cast hslice_ne.card_pos
            -- Per-`s'` lower bound from TV closeness `≤ 1/32`.
            have hper_s' : ∀ s' : Fin P2.r → Bool,
                ((Gz.filter fun p => P2.evalBranch s' p.1 p.2 = b).card : ℝ) / (Gz.card : ℝ) -
                  1 / 32 ≤
                ((univ.filter fun u : Fin R → Bool =>
                  T.evalBranch (splitEquiv.symm (s', u)) z = b).card : ℝ) / (2 : ℝ) ^ R := by
              intro s'
              obtain ⟨hne_z, htv_z⟩ := hTV s' z
              let E : Finset (Option (ProtoTranscript (pBar s'))) := univ.filter fun o =>
                match o with
                | none => false
                | some t =>
                  ∃ x ∈ (protoLeafRect (pBar s') t.1).1,
                  ∃ y ∈ (protoLeafRect (pBar s') t.1).2,
                  ind x y = z ∧ P2.evalBranch s' x y = b
              have htv_E := isTVClose_iff_forall_finset.mp (isTVClose_symm htv_z) E
              -- Lower bound the real-side probability on `E` by `Pr_{Gz}[P2 = b]`.
              have hreal_lb :
                  ((Gz.filter fun p => P2.evalBranch s' p.1 p.2 = b).card : ℝ) / (Gz.card : ℝ) ≤
                  ∑ o ∈ E,
                    (((PMF.uniformOfFinset _ hne_z).map
                      fun p => some (protoTranscriptOf (pBar s') p.1 p.2)) o).toReal := by
                have hGz_pmf :
                    PMF.uniformOfFinset _ hne_z = PMF.uniformOfFinset Gz hslice_ne := by
                  have hset : ((univ ×ˢ univ).filter
                      (fun p : (Fin n → Fin m) × (Fin n → Fin m → Bool) =>
                        ind p.1 p.2 = z)) = Gz := by
                    ext p; simp [Gz]
                  ext p
                  simp only [PMF.uniformOfFinset_apply, hset]
                rw [hGz_pmf]
                have hmap_sum : ∀ o : Option (ProtoTranscript (pBar s')),
                    (((PMF.uniformOfFinset Gz hslice_ne).map
                      fun p => some (protoTranscriptOf (pBar s') p.1 p.2)) o).toReal =
                    ((Gz.filter fun p => some (protoTranscriptOf (pBar s') p.1 p.2) = o).card : ℝ) /
                      (Gz.card : ℝ) := fun o => by
                  rw [PMF.map_apply,
                    tsum_eq_sum (s := Gz) (fun p hp => by simp [PMF.uniformOfFinset_apply, hp]),
                    ENNReal.toReal_sum (fun p _ => by
                      split_ifs <;> [exact PMF.apply_ne_top _ p; exact ENNReal.zero_ne_top])]
                  trans (∑ p ∈ Gz,
                    if some (protoTranscriptOf (pBar s') p.1 p.2) = o
                    then (1 : ℝ) / (Gz.card : ℝ) else 0)
                  · refine sum_congr rfl fun p hp => ?_
                    split_ifs with h1 h2 h3
                    · simp [PMF.uniformOfFinset_apply, hp, ENNReal.toReal_inv]
                    · exact absurd h1.symm h2
                    · exact absurd h3.symm h1
                    · simp
                  rw [sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero, mul_one_div]
                simp_rw [hmap_sum, ← sum_div]
                gcongr
                have hpart : (Gz.filter fun p =>
                      some (protoTranscriptOf (pBar s') p.1 p.2) ∈ E).card =
                    ∑ o ∈ E,
                      (Gz.filter fun p => some (protoTranscriptOf (pBar s') p.1 p.2) = o).card := by
                  rw [← card_biUnion]
                  · congr 1; ext p
                    simp only [mem_biUnion, mem_filter]
                    exact ⟨fun ⟨hp, hpE⟩ => ⟨_, hpE, hp, rfl⟩,
                      fun ⟨_, hoE, hp, hpo⟩ => ⟨hp, hpo ▸ hoE⟩⟩
                  · intro o₁ _ o₂ _ hne'
                    dsimp only [Function.onFun]
                    rw [disjoint_left]; intro p hp1 hp2
                    exact hne' ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
                rw [← Nat.cast_sum]
                exact_mod_cast (by
                  rw [← hpart]
                  exact card_le_card fun p hp => by
                    obtain ⟨hpGz, hPb⟩ := mem_filter.mp hp
                    refine mem_filter.mpr ⟨hpGz, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
                    have hrect := (mem_protoLeafRect_iff (pBar s')
                      (protoTranscriptOf (pBar s') p.1 p.2).2 p.1 p.2).mpr rfl
                    exact ⟨p.1, hrect.1, p.2, hrect.2, (mem_filter.mp hpGz).2, hPb⟩)
              -- Upper bound the simulation-side probability on `E` by `Pr_u[T = b]`.
              have hsim_ub :
                  ∑ o ∈ E,
                    (((PMF.uniformOfFintype (Fin (rSim s') → Bool)).map
                      fun u => (Tsim s' u).eval z) o).toReal ≤
                  ((univ.filter fun u : Fin R → Bool =>
                    T.evalBranch (splitEquiv.symm (s', u)) z = b).card : ℝ) / (2 : ℝ) ^ R := by
                have hproj_eq :
                    (PMF.uniformOfFintype (Fin (rSim s') → Bool)).map
                      (fun u => (Tsim s' u).eval z) =
                    (PMF.uniformOfFintype (Fin R → Bool)).map
                      (fun u => (Tsim s' (projR s' u)).eval z) := by
                  rw [← uniform_map_proj (le_sup (f := rSim) (mem_univ s')), PMF.map_comp]
                  rfl
                rw [hproj_eq]
                have hmap_sum : ∀ o : Option (ProtoTranscript (pBar s')),
                    (((PMF.uniformOfFintype (Fin R → Bool)).map
                      fun u => (Tsim s' (projR s' u)).eval z) o).toReal =
                    ((univ.filter fun u : Fin R → Bool =>
                      (Tsim s' (projR s' u)).eval z = o).card : ℝ) / (2 : ℝ) ^ R := fun o => by
                  rw [PMF.map_apply, tsum_fintype,
                    ENNReal.toReal_sum (fun u _ => by
                      split_ifs <;> [exact PMF.apply_ne_top _ u; exact ENNReal.zero_ne_top])]
                  trans (∑ u : Fin R → Bool,
                    if (Tsim s' (projR s' u)).eval z = o
                    then (1 : ℝ) / (2 : ℝ) ^ R else 0)
                  · refine sum_congr rfl fun u _ => ?_
                    split_ifs with h1 h2 h3
                    · simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
                    · exact absurd h1.symm h2
                    · exact absurd h3.symm h1
                    · simp
                  rw [sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero, mul_one_div]
                simp_rw [hmap_sum, ← sum_div]
                gcongr
                have hpart : (univ.filter fun u : Fin R → Bool =>
                      (Tsim s' (projR s' u)).eval z ∈ E).card =
                    ∑ o ∈ E,
                      (univ.filter fun u : Fin R → Bool =>
                        (Tsim s' (projR s' u)).eval z = o).card := by
                  rw [← card_biUnion]
                  · congr 1; ext u
                    simp only [mem_biUnion, mem_filter]
                    exact ⟨fun ⟨hu, huE⟩ => ⟨_, huE, hu, rfl⟩,
                      fun ⟨_, hoE, hu, huo⟩ => ⟨hu, huo ▸ hoE⟩⟩
                  · intro o₁ _ o₂ _ hne'
                    dsimp only [Function.onFun]
                    rw [disjoint_left]; intro u hu1 hu2
                    exact hne' ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
                rw [← Nat.cast_sum]
                exact_mod_cast (by
                  rw [← hpart]
                  exact card_le_card fun u hu => by
                    have hmemE := (mem_filter.mp hu).2
                    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                    cases ho : (Tsim s' (projR s' u)).eval z with
                    | none =>
                      have hfalse := (mem_filter.mp (ho ▸ hmemE)).2
                      exact absurd hfalse (by simp)
                    | some t =>
                      have hmemE' : some t ∈ E := ho ▸ hmemE
                      have hwit : ∃ x ∈ (protoLeafRect (pBar s') t.1).1,
                          ∃ y ∈ (protoLeafRect (pBar s') t.1).2,
                          ind x y = z ∧ P2.evalBranch s' x y = b :=
                        (mem_filter.mp hmemE').2
                      have hlm : leafMem (some t) (Tsim s' (projR s' u)) :=
                        ho ▸ leafMem_eval _ z
                      have hcons_z := hCons s' z (projR s' u) t ho
                      have hspec := ((hlabel_spec s' (some t)).choose_spec.1 t rfl
                        ⟨projR s' u, hlm⟩).2 z b hcons_z hfz
                      have hevT : T.evalBranch (splitEquiv.symm (s', u)) z =
                          (label s' (some t)).eval z := by
                        simp only [CautiousBPPNP1DT.evalBranch_eq, T]
                        have hp : splitEquiv (splitEquiv.symm (s', u)) = (s', u) :=
                          splitEquiv.apply_symm_apply (s', u)
                        generalize splitEquiv (splitEquiv.symm (s', u)) = p at hp ⊢
                        subst hp
                        simp only [DecisionTree.eval_map, ho]
                      rw [hevT]
                      exact hspec.2 hwit)
              linarith
            -- Sum `hper_s'` over `s' : Fin P2.r → Bool` and swap with `p ∈ Gz`.
            have hsum_s' := sum_le_sum fun s' (_ : s' ∈ univ) => hper_s' s'
            have hswap : ∑ s' : Fin P2.r → Bool,
                  ((Gz.filter fun p => P2.evalBranch s' p.1 p.2 = b).card : ℝ) =
                ∑ p ∈ Gz,
                  ((univ.filter fun s' : Fin P2.r → Bool =>
                    P2.evalBranch s' p.1 p.2 = b).card : ℝ) := by
              have h1 : ∀ s' : Fin P2.r → Bool,
                  ((Gz.filter fun p => P2.evalBranch s' p.1 p.2 = b).card : ℝ) =
                    ∑ p ∈ Gz, if P2.evalBranch s' p.1 p.2 = b then (1 : ℝ) else 0 := fun s' => by
                simp [sum_boole]
              have h2 : ∀ p ∈ Gz,
                  ((univ.filter fun s' : Fin P2.r → Bool =>
                    P2.evalBranch s' p.1 p.2 = b).card : ℝ) =
                    ∑ s' : Fin P2.r → Bool, if P2.evalBranch s' p.1 p.2 = b then (1 : ℝ) else 0 :=
                fun p _ => by simp [sum_boole]
              simp_rw [h1]
              rw [sum_comm]
              exact sum_congr rfl fun p hp => (h2 p hp).symm
            have hGz_good : (7 / 8 : ℝ) * (2 : ℝ) ^ P2.r ≤
                ∑ s' : Fin P2.r → Bool,
                  ((Gz.filter fun p => P2.evalBranch s' p.1 p.2 = b).card : ℝ) / (Gz.card : ℝ) := by
              rw [← sum_div, hswap, le_div_iff₀ hGz_pos]
              have h78 : (7 / 8 : ℝ) ≤ 1 - (1 - 4 * (1 / 4 : ℝ) ^ 2) ^ 8 := by norm_num
              calc (7 / 8 : ℝ) * (2 : ℝ) ^ P2.r * (Gz.card : ℝ)
                  = ∑ _p ∈ Gz, ((7 / 8 : ℝ) * (2 : ℝ) ^ P2.r) := by
                    rw [sum_const, nsmul_eq_mul]; ring
                _ ≤ ∑ p ∈ Gz,
                      ((univ.filter fun s' : Fin P2.r → Bool =>
                        P2.evalBranch s' p.1 p.2 = b).card : ℝ) := by
                    refine sum_le_sum fun p hp => ?_
                    have hind : ind p.1 p.2 = z := (mem_filter.mp hp).2
                    have h2 := (hP2solves p.1 p.2 b (by simpa [composeInd_apply, hind] using hfz)).2
                    have hmul : (7 / 8 : ℝ) * (2 : ℝ) ^ P2.r ≤
                        (1 - (1 - 4 * (1 / 4 : ℝ) ^ 2) ^ 8) * (2 : ℝ) ^ P2.r :=
                      mul_le_mul_of_nonneg_right h78 (by positivity)
                    exact hmul.trans h2
            have hcard_total :
                (∑ s' : Fin P2.r → Bool,
                  ((univ.filter fun u : Fin R → Bool =>
                    T.evalBranch (splitEquiv.symm (s', u)) z = b).card : ℝ)) =
                ((univ.filter fun v : Fin (P2.r + R) → Bool => T.evalBranch v z = b).card : ℝ) := by
              have hnat : (∑ s' : Fin P2.r → Bool,
                    (univ.filter fun u : Fin R → Bool =>
                      T.evalBranch (splitEquiv.symm (s', u)) z = b).card) =
                  (univ.filter fun v : Fin (P2.r + R) → Bool => T.evalBranch v z = b).card := by
                have hprod : (univ.filter fun p : (Fin P2.r → Bool) × (Fin R → Bool) =>
                      T.evalBranch (splitEquiv.symm p) z = b).card =
                    (univ.filter fun v : Fin (P2.r + R) → Bool => T.evalBranch v z = b).card := by
                  refine Finset.card_bij (fun p _ => splitEquiv.symm p)
                    (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
                    (fun _ _ _ _ h => splitEquiv.symm.injective h)
                    (fun v hv => ⟨splitEquiv v,
                      mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hv).2⟩,
                      splitEquiv.symm_apply_apply v⟩)
                rw [← hprod]
                have h1 : ∀ s' : Fin P2.r → Bool,
                    (univ.filter fun u : Fin R → Bool =>
                      T.evalBranch (splitEquiv.symm (s', u)) z = b).card =
                    ∑ u : Fin R → Bool,
                      if T.evalBranch (splitEquiv.symm (s', u)) z = b then 1 else 0 := fun _ => by
                  simp [sum_boole]
                simp_rw [h1]
                rw [← Fintype.sum_prod_type']
                simp [sum_boole]
              exact_mod_cast hnat
            rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← sum_div, ← sum_div,
              hcard_total] at hsum_s'
            rw [← sum_div] at hGz_good
            have hfrac : (3 / 4 : ℝ) * (2 : ℝ) ^ P2.r ≤
                ((univ.filter fun v : Fin (P2.r + R) → Bool =>
                  T.evalBranch v z = b).card : ℝ) / (2 : ℝ) ^ R := by
              have h2r_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P2.r := by positivity
              linarith
            rw [le_div_iff₀ (by positivity)] at hfrac
            dsimp only [T]
            rw [pow_add]
            linarith
        -- Bound `T.cost` via `hDep` and `hlabel_spec`.
        have hTcost_R : (T.cost : ℝ) * (3 * Real.logb 2 n) ≤ 500 * (P.cost : ℝ) := by
          have hTd : (T.maxDepth : ℝ) * (3 * Real.logb 2 n) ≤ 4 * (P2.maxDepth : ℝ) + 14 := by
            have h1 : ∀ v : Fin (P2.r + R) → Bool,
                ((T.trees v).depth : ℝ) * (3 * Real.logb 2 n) ≤ 4 * (P2.maxDepth : ℝ) + 14 := by
              intro v
              dsimp only [T]
              rw [depth_map_eq]
              have hd2 : ((P2.protos (splitEquiv v).1).depth : ℝ) ≤ (P2.maxDepth : ℝ) := by
                exact_mod_cast le_sup (f := fun s0 => (P2.protos s0).depth)
                  (mem_univ (splitEquiv v).1)
              linarith [hDep (splitEquiv v).1 (projR (splitEquiv v).1 (splitEquiv v).2)]
            have hnat : T.maxDepth ≤ ⌊(4 * (P2.maxDepth : ℝ) + 14) / (3 * Real.logb 2 n)⌋₊ :=
              Finset.sup_le fun v _ => Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (h1 v))
            have hR : (T.maxDepth : ℝ) ≤ (4 * (P2.maxDepth : ℝ) + 14) / (3 * Real.logb 2 n) :=
              (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
            exact (le_div_iff₀ (by positivity)).mp hR
          have hTw : (T.maxWidth : ℝ) * (3 * Real.logb 2 n) ≤
              4 * (P2.maxDepth : ℝ) + (P2.maxK : ℝ) + 15 := by
            have h1 : ∀ v : Fin (P2.r + R) → Bool,
                (treeLeafMax CautiousLeafDT.width (T.trees v) : ℝ) * (3 * Real.logb 2 n) ≤
                  4 * (P2.maxDepth : ℝ) + (P2.maxK : ℝ) + 15 := by
              intro v
              set s' := (splitEquiv v).1
              set u := projR s' (splitEquiv v).2
              have hnat : treeLeafMax CautiousLeafDT.width (T.trees v) ≤
                  ⌊(4 * (P2.maxDepth : ℝ) + (P2.maxK : ℝ) + 15) / (3 * Real.logb 2 n)⌋₊ := by
                dsimp only [T]
                refine treeLeafMax_map_le CautiousLeafDT.width (label s') (Tsim s' u) _
                  fun o ho => ?_
                refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
                cases o with
                | none =>
                  have hdir : label s' none = .direct false :=
                    (hlabel_spec s' none).choose_spec.2.1 rfl
                  rw [hdir]; simp only [CautiousLeafDT.width_direct, Nat.cast_zero,
                    zero_mul]; positivity
                | some t =>
                  have hw : ((label s' (some t)).width : ℝ) * (3 * Real.logb 2 n) ≤
                      4 * ((P2.protos s').depth : ℝ) + (P2.maxK : ℝ) + 15 :=
                    ((hlabel_spec s' (some t)).choose_spec.1 t rfl ⟨u, ho⟩).1
                  have hd2 : ((P2.protos s').depth : ℝ) ≤ (P2.maxDepth : ℝ) := by
                    exact_mod_cast le_sup (f := fun s0 => (P2.protos s0).depth) (mem_univ s')
                  linarith
              have hR : (treeLeafMax CautiousLeafDT.width (T.trees v) : ℝ) ≤
                  (4 * (P2.maxDepth : ℝ) + (P2.maxK : ℝ) + 15) / (3 * Real.logb 2 n) :=
                (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
              exact (le_div_iff₀ (by positivity)).mp hR
            have hnat : T.maxWidth ≤
                ⌊(4 * (P2.maxDepth : ℝ) + (P2.maxK : ℝ) + 15) / (3 * Real.logb 2 n)⌋₊ :=
              Finset.sup_le fun v _ => Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (h1 v))
            have hR : (T.maxWidth : ℝ) ≤
                (4 * (P2.maxDepth : ℝ) + (P2.maxK : ℝ) + 15) / (3 * Real.logb 2 n) :=
              (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
            exact (le_div_iff₀ (by positivity)).mp hR
          have hP2dR : (P2.maxDepth : ℝ) ≤ 16 * (P.maxDepth : ℝ) := by exact_mod_cast hP2d
          have hP2kR : (P2.maxK : ℝ) ≤ (P.maxK : ℝ) := by exact_mod_cast hP2k
          have hPcostR : (P.cost : ℝ) = (P.maxDepth : ℝ) + (P.maxK : ℝ) := by
            rw [CautiousBPPNP1CC.cost_eq]; push_cast; rfl
          have hTcost_eq : (T.cost : ℝ) = (T.maxDepth : ℝ) + (T.maxWidth : ℝ) := by
            rw [CautiousBPPNP1DT.cost_eq]; push_cast; rfl
          have hP1R : (1 : ℝ) ≤ (P.cost : ℝ) := by exact_mod_cast hPcost1
          rw [hTcost_eq, add_mul]
          linarith
        have hnat : Nat.log 2 n * T.cost ≤ 500 * P.cost := by
          have hR : (Nat.log 2 n : ℝ) * (T.cost : ℝ) ≤ 500 * (P.cost : ℝ) := by
            have h1 : (Nat.log 2 n : ℝ) * (T.cost : ℝ) ≤ (T.cost : ℝ) * (3 * Real.logb 2 n) := by
              nlinarith [hnatlog_le, hlogn_pos]
            linarith
          exact_mod_cast hR
        calc ((Nat.log 2 n : ℕ) : ℕ∞) * cautiousBPPNP1DT f
            ≤ ((Nat.log 2 n : ℕ) : ℕ∞) * (T.cost : ℕ∞) := by
              gcongr; exact cautiousBPPNP1DT_le_cost hTsolves
          _ = ((Nat.log 2 n * T.cost : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ ((500 * P.cost : ℕ) : ℕ∞) := by exact_mod_cast hnat
          _ = (500 : ℕ∞) * (P.cost : ℕ∞) := by push_cast; rfl
  · have : IsEmpty
        { P : CautiousBPPNP1CC (Fin n → Fin m) (Fin n → Fin m → Bool) //
            P.Solves (3 / 4) (composeInd (m := m) f) } := not_nonempty_iff.mp hne
    have htop : cautiousBPPNP1CC (composeInd (m := m) f) = ⊤ := by
      rw [cautiousBPPNP1CC_eq, cautiousBPPNP1CCWith_eq, iInf_of_empty]
    rw [htop, ENat.mul_top (by norm_num)]
    exact le_top

end LowerBound

/-! ### Theorem 2: The `CautiousBPP^{NP[1]}` and `ZPP^{NP[1]}` Lifting Theorems -/

section Theorem2

/-- **Theorem 2(ii)** (`CautiousBPP^{NP[1]}` lifting theorem): for `1024 ≤ n`, `m = n ^ 30`, and
every partial Boolean function `f : {0, 1}^n → {0, 1}`,
`CautiousBPP^{NP[1]cc}(f ∘ IND_m^n) = Θ(CautiousBPP^{NP[1]dt}(f) * log n)`. -/
public theorem theorem2_cautious {n m : ℕ} (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (f : PartialBoolFun (Fin n → Bool)) :
    cautiousBPPNP1CC (composeInd (m := m) f) ≤
      ((33 * (Nat.log 2 n + 1) : ℕ) : ℕ∞) * cautiousBPPNP1DT f ∧
    ((Nat.log 2 n : ℕ) : ℕ∞) * cautiousBPPNP1DT f ≤
      (500 : ℕ∞) * cautiousBPPNP1CC (composeInd (m := m) f) :=
  ⟨cautiousBPPNP1CC_composeInd_le (by omega) hm f,
   cautiousBPPNP1DT_le_cautiousBPPNP1CC_composeInd hn hm f⟩

/-- **Theorem 2(i)** (`ZPP^{NP[1]}` lifting theorem): for `1024 ≤ n`, `m = n ^ 30`, and every
partial Boolean function `f : {0, 1}^n → {0, 1}`, `ZPP^{NP[1]cc}(f ∘ IND_m^n)` and
`ZPP^{NP[1]dt}(f) * log n` agree up to polylogarithmic factors (`O(log n * (log log n)^2)`). -/
public theorem theorem2_zpp {n m : ℕ} (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (f : PartialBoolFun (Fin n → Bool)) :
    let N : ℕ := 2 * n * n ^ 30
    let Ccc : ℕ := 3000 * (Nat.log 2 (72 * (N + 1)) + 2) *
      (Nat.log 2 (Nat.log 2 (72 * (N + 1)) + 2) + 10) ^ 2
    let Cdt : ℕ := 3000 * (Nat.log 2 (72 * (n + 1)) + 2) *
      (Nat.log 2 (Nat.log 2 (72 * (n + 1)) + 2) + 10) ^ 2
    zppNP1CC (composeInd (m := m) f) ≤
      (Ccc : ℕ∞) * (((33 * (Nat.log 2 n + 1) : ℕ) : ℕ∞) * zppNP1DT f + 1) ∧
    ((Nat.log 2 n : ℕ) : ℕ∞) * zppNP1DT f ≤
      ((500 * Cdt : ℕ) : ℕ∞) * zppNP1CC (composeInd (m := m) f) := by
  intro N Ccc Cdt
  have hN : (Fintype.card (Fin n → Fin m) : ℝ) * Fintype.card (Fin n → Fin m → Bool) ≤
      (2 : ℝ) ^ N := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have h1 : (m : ℝ) ^ n ≤ ((2 : ℝ) ^ m) ^ n := pow_le_pow_left₀ (by positivity) hm_le n
    rw [← pow_mul] at h1
    calc (m : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n
        ≤ (2 : ℝ) ^ (m * n) * (2 : ℝ) ^ (m * n) := by rw [← pow_mul]; gcongr
      _ = (2 : ℝ) ^ (m * n + m * n) := (pow_add 2 _ _).symm
      _ = (2 : ℝ) ^ N := by congr 1; dsimp only [N]; rw [hm]; ring
  have h1dt := theorem1_dt f
  have h1cc := theorem1_cc (composeInd (m := m) f) hN
  have h2c := theorem2_cautious hn hm f
  refine ⟨?_, ?_⟩
  · calc zppNP1CC (composeInd (m := m) f)
        ≤ (Ccc : ℕ∞) * (cautiousBPPNP1CC (composeInd (m := m) f) + 1) := h1cc.2
      _ ≤ (Ccc : ℕ∞) * (((33 * (Nat.log 2 n + 1) : ℕ) : ℕ∞) * cautiousBPPNP1DT f + 1) := by
          gcongr; exact h2c.1
      _ ≤ (Ccc : ℕ∞) * (((33 * (Nat.log 2 n + 1) : ℕ) : ℕ∞) * zppNP1DT f + 1) := by
          gcongr; exact h1dt.1
  · calc ((Nat.log 2 n : ℕ) : ℕ∞) * zppNP1DT f
        ≤ ((Nat.log 2 n : ℕ) : ℕ∞) * ((Cdt : ℕ∞) * cautiousBPPNP1DT f) := by
          gcongr; exact h1dt.2
      _ = (Cdt : ℕ∞) * (((Nat.log 2 n : ℕ) : ℕ∞) * cautiousBPPNP1DT f) := by
          rw [← mul_assoc, mul_comm ((Nat.log 2 n : ℕ) : ℕ∞) (Cdt : ℕ∞), mul_assoc]
      _ ≤ (Cdt : ℕ∞) * ((500 : ℕ∞) * cautiousBPPNP1CC (composeInd (m := m) f)) :=
          mul_le_mul_of_nonneg_left h2c.2 zero_le
      _ = ((500 * Cdt : ℕ) : ℕ∞) * cautiousBPPNP1CC (composeInd (m := m) f) := by
          rw [← mul_assoc, mul_comm (Cdt : ℕ∞) (500 : ℕ∞)]; push_cast; rfl
      _ ≤ ((500 * Cdt : ℕ) : ℕ∞) * zppNP1CC (composeInd (m := m) f) := by
          gcongr; exact h1cc.1

end Theorem2

end Papers.lipics_stacs_2019_59
