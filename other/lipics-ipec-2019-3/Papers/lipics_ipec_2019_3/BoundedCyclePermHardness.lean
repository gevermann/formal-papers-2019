module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.Defs
public import Papers.lipics_ipec_2019_3.BoundedCycleGadgets
import Papers.lipics_ipec_2019_3.BoundedCycleNet
import Papers.lipics_ipec_2019_3.BoundedCycleNetEval
import Papers.lipics_ipec_2019_3.Closure
import Papers.lipics_ipec_2019_3.OracleLinearComb
import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

/-!
# Section 8.2 (Part 3): `VW[t]`-Hardness of the Bounded-Cycle `k`-Permanent (Theorem 8.3)

Compiles any constant-depth, polynomial-size unbounded fan-in arithmetic formula
`F : Formula (unboundedArithSignature K) (p + q)` into a `ConstraintNet K p` of size
`O(F.size + q)` whose bounded-cycle permanent (with cycle bound `c = 6` and target cycle length
`7 + 3 * k`) equals a nonzero field scalar times `∑_{e ∈ ⟨q, k⟩} F(X, e)`.

Applying `isFptCReduction_of_linearComb` (with a single oracle call `T = 1`) and transitivity of
`IsFptCReduction` establishes Theorem 8.3 of Bläser (IPEC 2019): over every field `K` of
characteristic `≠ 2`, `boundedCyclePermFamily K 6` is `VW[t]`-hard under fpt-c-reductions for
every `t : ℕ` (and hence `∃ c ≥ 3, IsVWHardC t (boundedCyclePermFamily K c)`).
-/

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

public section

section FormulaCompiler

/-- Port activity value inside a `SubNet`: wire port `wire w s` is traversed iff `act w = false`. -/
private def subPortVal {q W : ℕ} (act : Fin W → Bool) : PortId q W → Bool
  | .sel _ => false
  | .wire w _ => !(act w)

/-- A composable sub-network compiling a formula over `p` formal variables and `q` Boolean selector
variables. All gadget ports use wire indices in `Fin W`, are pairwise distinct, and are disjoint
from the exposed root output port `PortId.wire root 0`. -/
private structure SubNet (K : Type*) [CommRing K] (p q : ℕ) where
  W : ℕ
  root : Fin W
  wireWeight : Fin W → MvPolynomial (Fin p) K
  wireWeight_cw : ∀ w, ComputedWithin (wireWeight w) 1
  iffList : List (PortId q W × PortId q W)
  orList : List (PortId q W × Fin q)
  addList : List (PortId q W × PortId q W × PortId q W)
  usedPorts_nodup :
    (PortId.wire root ⟨0, by omega⟩ ::
      ((iffList.flatMap fun x => [x.1, x.2]) ++
       (orList.map fun x => x.1) ++
       (addList.flatMap fun x => [x.1, x.2.1, x.2.2]))).Nodup
  ports_are_wire :
    ∀ pt ∈ (iffList.flatMap fun x => [x.1, x.2]) ++
           (orList.map fun x => x.1) ++
           (addList.flatMap fun x => [x.1, x.2.1, x.2.2]),
      ∃ w s, pt = PortId.wire w s

variable {K : Type*} [CommRing K] {p q : ℕ}

/-- Satisfaction predicate for internal wire assignment `act : Fin S.W → Bool` given selector
assignment `e : Fin q → Bool`. -/
private def SubNet.Satisfies (S : SubNet K p q) (e : Fin q → Bool) (act : Fin S.W → Bool) : Prop :=
  (∀ x ∈ S.iffList, subPortVal act x.1 = subPortVal act x.2) ∧
  (∀ x ∈ S.orList, (subPortVal act x.1 || e x.2) = true) ∧
  (∀ x ∈ S.addList,
    (subPortVal act x.2.1 = true ∧ subPortVal act x.1 = true ∧ subPortVal act x.2.2 = true) ∨
    (subPortVal act x.2.1 = false ∧ subPortVal act x.1 = false ∧ subPortVal act x.2.2 = true) ∨
    (subPortVal act x.2.1 = false ∧ subPortVal act x.1 = true ∧ subPortVal act x.2.2 = false))

/-- Root evaluation of `S` conditioned on `act S.root = b`. -/
private noncomputable def SubNet.evalRoot (S : SubNet K p q) (e : Fin q → Bool) (b : Bool) :
    MvPolynomial (Fin p) K := by
  classical
  exact ∑ act : Fin S.W → Bool,
    if act S.root = b ∧ S.Satisfies e act then
      ∏ w : Fin S.W, if act w then S.wireWeight w else 1
    else 0

/-- Lift a `PortId q W` along an injective wire embedding `f : Fin W → Fin W'`. -/
private def mapPort {W W' : ℕ} (f : Fin W → Fin W') : PortId q W → PortId q W'
  | .sel j => .sel j
  | .wire w s => .wire (f w) s

private lemma mapPort_injective {W W' : ℕ} {f : Fin W → Fin W'} (hf : Function.Injective f) :
    Function.Injective (mapPort (q := q) f) := by
  intro a b hab
  cases a <;> cases b <;> dsimp only [mapPort] at hab
  · exact congrArg PortId.sel (PortId.sel.inj hab)
  · cases hab
  · cases hab
  · exact congrArg₂ PortId.wire (hf (PortId.wire.inj hab).1) (PortId.wire.inj hab).2

private lemma subPortVal_mapPort {W W' : ℕ} (f : Fin W → Fin W') (act : Fin W' → Bool)
    (pt : PortId q W) :
    subPortVal act (mapPort f pt) = subPortVal (act ∘ f) pt := by
  cases pt <;> rfl

/-- Constant / `X`-variable leaf sub-network with arbitrary weight `c` of complexity `≤ 1`. -/
private def subNetLeaf (c : MvPolynomial (Fin p) K) (hc : ComputedWithin c 1) : SubNet K p q where
  W := 1
  root := ⟨0, by omega⟩
  wireWeight := fun _ => c
  wireWeight_cw := fun _ => hc
  iffList := []
  orList := []
  addList := []
  usedPorts_nodup := by simp
  ports_are_wire := by simp

private lemma evalRoot_subNetLeaf (c : MvPolynomial (Fin p) K) (hc : ComputedWithin c 1)
    (e : Fin q → Bool) (b : Bool) :
    (subNetLeaf (q := q) c hc).evalRoot e b = if b then c else 1 := by
  classical
  unfold SubNet.evalRoot subNetLeaf SubNet.Satisfies
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0
      invFun := fun x _ => x
      left_inv := fun f => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool]
  cases b <;> simp [e1]

/-- `Y_j`-variable leaf sub-network using one `M_or` gadget on port `(0, 1)`. -/
private noncomputable def subNetYVar (j : Fin q) : SubNet K p q where
  W := 1
  root := ⟨0, by omega⟩
  wireWeight := fun _ => 1
  wireWeight_cw := fun _ => by
    simpa using (computedWithin_C (K := K) (σ := Fin p) (1 : K)).mono (by omega)
  iffList := []
  orList := [(PortId.wire ⟨0, by omega⟩ ⟨1, by omega⟩, j)]
  addList := []
  usedPorts_nodup := by simp
  ports_are_wire := by
    intro pt hpt; simp only [List.flatMap_nil, List.nil_append, List.map_cons, List.map_nil,
      List.append_nil, List.mem_singleton] at hpt
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hpt⟩

private lemma evalRoot_subNetYVar (j : Fin q) (e : Fin q → Bool) (b : Bool) :
    (subNetYVar (K := K) (p := p) j).evalRoot e b =
      if b then (if e j then 1 else 0) else 1 := by
  classical
  unfold SubNet.evalRoot subNetYVar SubNet.Satisfies
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0
      invFun := fun x _ => x
      left_inv := fun f => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool]
  cases b <;> cases hej : e j <;> simp [e1, subPortVal, hej]

/-- Wire embeddings into `1 + W₁ + W₂`. -/
private def embLeft (W₁ W₂ : ℕ) (w : Fin W₁) : Fin (1 + W₁ + W₂) :=
  ⟨1 + w.val, by omega⟩

private def embRight (W₁ W₂ : ℕ) (w : Fin W₂) : Fin (1 + W₁ + W₂) :=
  ⟨1 + W₁ + w.val, by omega⟩

private lemma embLeft_inj (W₁ W₂ : ℕ) : Function.Injective (embLeft W₁ W₂) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [embLeft] at this; omega)

private lemma embRight_inj (W₁ W₂ : ℕ) : Function.Injective (embRight W₁ W₂) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [embRight] at this; omega)

/-- Equivalence splitting `Fin (1 + W₁ + W₂) → Bool` into root bit, left bits, and right bits. -/
private def splitActEquiv (W₁ W₂ : ℕ) :
    (Bool × (Fin W₁ → Bool) × (Fin W₂ → Bool)) ≃ (Fin (1 + W₁ + W₂) → Bool) where
  toFun := fun ⟨b₀, a₁, a₂⟩ w =>
    if h0 : w.val = 0 then b₀
    else if h1 : w.val < 1 + W₁ then a₁ ⟨w.val - 1, by omega⟩
    else a₂ ⟨w.val - (1 + W₁), by omega⟩
  invFun := fun a => (a ⟨0, by omega⟩, a ∘ embLeft W₁ W₂, a ∘ embRight W₁ W₂)
  left_inv := fun ⟨b₀, a₁, a₂⟩ => by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · funext w; dsimp [embLeft]; simp [show 1 + w.val < 1 + W₁ by omega]
    · funext w; dsimp [embRight]; simp [show ¬ (1 + W₁ + w.val < 1 + W₁) by omega]
  right_inv := fun a => by
    funext w; dsimp only
    by_cases h0 : w.val = 0
    · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : w.val < 1 + W₁
      · simp only [h1, ↓reduceDIte, Function.comp_apply, embLeft]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [h1, ↓reduceDIte, Function.comp_apply, embRight]
        congr 1; exact Fin.ext (by dsimp; omega)

/-- Shared wire-weight assignment for binary `mul`/`add` combination of `S₁` and `S₂`. -/
private noncomputable def combWireWeight (S₁ S₂ : SubNet K p q) (w : Fin (1 + S₁.W + S₂.W)) :
    MvPolynomial (Fin p) K :=
  if h0 : w.val = 0 then 1
  else if h1 : w.val < 1 + S₁.W then S₁.wireWeight ⟨w.val - 1, by omega⟩
  else S₂.wireWeight ⟨w.val - (1 + S₁.W), by omega⟩

private lemma combWireWeight_cw (S₁ S₂ : SubNet K p q) (w : Fin (1 + S₁.W + S₂.W)) :
    ComputedWithin (combWireWeight S₁ S₂ w) 1 := by
  unfold combWireWeight
  split_ifs
  · simpa using (computedWithin_C (K := K) (σ := Fin p) (1 : K)).mono (by omega)
  · exact S₁.wireWeight_cw _
  · exact S₂.wireWeight_cw _

private lemma prod_combWireWeight (S₁ S₂ : SubNet K p q) (b₀ : Bool)
    (a₁ : Fin S₁.W → Bool) (a₂ : Fin S₂.W → Bool) :
    (∏ w : Fin (1 + S₁.W + S₂.W),
      if splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) w then combWireWeight S₁ S₂ w else 1) =
    (∏ w : Fin S₁.W, if a₁ w then S₁.wireWeight w else 1) *
    (∏ w : Fin S₂.W, if a₂ w then S₂.wireWeight w else 1) := by
  let eW : (Unit ⊕ Fin S₁.W ⊕ Fin S₂.W) ≃ Fin (1 + S₁.W + S₂.W) :=
    { toFun := fun x => match x with
        | Sum.inl () => ⟨0, by omega⟩
        | Sum.inr (Sum.inl w) => embLeft S₁.W S₂.W w
        | Sum.inr (Sum.inr w) => embRight S₁.W S₂.W w
      invFun := fun w =>
        if h0 : w.val = 0 then Sum.inl ()
        else if h1 : w.val < 1 + S₁.W then Sum.inr (Sum.inl ⟨w.val - 1, by omega⟩)
        else Sum.inr (Sum.inr ⟨w.val - (1 + S₁.W), by omega⟩)
      left_inv := fun x => by
        rcases x with ⟨⟩ | w | w
        · simp
        · dsimp [embLeft]; simp [show 1 + w.val < 1 + S₁.W by omega]
        · dsimp [embRight]; simp [show ¬ (1 + S₁.W + w.val < 1 + S₁.W) by omega]
      right_inv := fun w => by
        dsimp only
        by_cases h0 : w.val = 0
        · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
        · simp only [h0, ↓reduceDIte]
          by_cases h1 : w.val < 1 + S₁.W
          · simp only [h1, ↓reduceDIte, embLeft]; exact Fin.ext (by dsimp; omega)
          · simp only [h1, ↓reduceDIte, embRight]; exact Fin.ext (by dsimp; omega) }
  rw [← Equiv.prod_comp eW, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
  have hu : (if splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) (eW (Sum.inl ())) then
      combWireWeight S₁ S₂ (eW (Sum.inl ())) else 1) = 1 := by
    simp [eW, splitActEquiv, combWireWeight]
  rw [hu, one_mul]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    simp [eW, splitActEquiv, combWireWeight, embLeft, show 1 + w.val < 1 + S₁.W by omega]
  · refine Finset.prod_congr rfl fun w _ => ?_
    simp [eW, splitActEquiv, combWireWeight, embRight,
      show ¬ (1 + S₁.W + w.val < 1 + S₁.W) by omega]

/-- Helper for proving `usedPorts_nodup` in `subNetMul` and `subNetAdd`. -/
private lemma comb_ports_helper (S₁ S₂ : SubNet K p q) :
    let mL := mapPort (q := q) (embLeft S₁.W S₂.W)
    let mR := mapPort (q := q) (embRight S₁.W S₂.W)
    let L₁ := mL (PortId.wire S₁.root ⟨0, by omega⟩) ::
      ((S₁.iffList.flatMap fun x => [mL x.1, mL x.2]) ++
       (S₁.orList.map fun x => mL x.1) ++
       (S₁.addList.flatMap fun x => [mL x.1, mL x.2.1, mL x.2.2]))
    let L₂ := mR (PortId.wire S₂.root ⟨0, by omega⟩) ::
      ((S₂.iffList.flatMap fun x => [mR x.1, mR x.2]) ++
       (S₂.orList.map fun x => mR x.1) ++
       (S₂.addList.flatMap fun x => [mR x.1, mR x.2.1, mR x.2.2]))
    L₁.Nodup ∧ L₂.Nodup ∧
    (∀ pt ∈ L₁, ∃ (w : Fin (1 + S₁.W + S₂.W)) (s : Fin 3), pt = .wire w s ∧ 1 ≤ w.val ∧
      w.val < 1 + S₁.W) ∧
    (∀ pt ∈ L₂, ∃ (w : Fin (1 + S₁.W + S₂.W)) (s : Fin 3), pt = .wire w s ∧ 1 + S₁.W ≤ w.val) := by
  intro mL mR L₁ L₂
  have hmap1 : L₁ = (PortId.wire S₁.root ⟨0, by omega⟩ ::
      ((S₁.iffList.flatMap fun x => [x.1, x.2]) ++ (S₁.orList.map fun x => x.1) ++
       (S₁.addList.flatMap fun x => [x.1, x.2.1, x.2.2]))).map mL := by
    simp [L₁, List.map_flatMap, Function.comp_def]
  have hmap2 : L₂ = (PortId.wire S₂.root ⟨0, by omega⟩ ::
      ((S₂.iffList.flatMap fun x => [x.1, x.2]) ++ (S₂.orList.map fun x => x.1) ++
       (S₂.addList.flatMap fun x => [x.1, x.2.1, x.2.2]))).map mR := by
    simp [L₂, List.map_flatMap, Function.comp_def]
  refine ⟨hmap1 ▸ S₁.usedPorts_nodup.map (mapPort_injective (embLeft_inj S₁.W S₂.W)),
    hmap2 ▸ S₂.usedPorts_nodup.map (mapPort_injective (embRight_inj S₁.W S₂.W)), ?_, ?_⟩
  · intro pt hpt
    rw [hmap1, List.mem_map] at hpt
    obtain ⟨pt₀, hpt₀, rfl⟩ := hpt
    rcases List.mem_cons.mp hpt₀ with rfl | hmem
    · exact ⟨embLeft S₁.W S₂.W S₁.root, ⟨0, by omega⟩, rfl, by dsimp [embLeft]; omega,
        by dsimp [embLeft]; omega⟩
    · obtain ⟨w, s, rfl⟩ := S₁.ports_are_wire pt₀ hmem
      exact ⟨embLeft S₁.W S₂.W w, s, rfl, by dsimp [embLeft]; omega, by dsimp [embLeft]; omega⟩
  · intro pt hpt
    rw [hmap2, List.mem_map] at hpt
    obtain ⟨pt₀, hpt₀, rfl⟩ := hpt
    rcases List.mem_cons.mp hpt₀ with rfl | hmem
    · exact ⟨embRight S₁.W S₂.W S₂.root, ⟨0, by omega⟩, rfl, by dsimp [embRight]; omega⟩
    · obtain ⟨w, s, rfl⟩ := S₂.ports_are_wire pt₀ hmem
      exact ⟨embRight S₁.W S₂.W w, s, rfl, by dsimp [embRight]; omega⟩

private lemma perm_interleave3 {α : Type*} (A₁ B₁ A₂ B₂ A₃ B₃ : List α) :
    (A₁ ++ (B₁ ++ (A₂ ++ (B₂ ++ (A₃ ++ B₃))))).Perm
      ((A₁ ++ (A₂ ++ A₃)) ++ (B₁ ++ (B₂ ++ B₃))) := by
  have h1 : (B₂ ++ (A₃ ++ B₃)).Perm (A₃ ++ (B₂ ++ B₃)) := by
    simpa [List.append_assoc] using (List.perm_append_comm (l₁ := B₂) (l₂ := A₃)).append_right B₃
  have h2 : (B₁ ++ (A₂ ++ (A₃ ++ (B₂ ++ B₃)))).Perm ((A₂ ++ A₃) ++ (B₁ ++ (B₂ ++ B₃))) := by
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := B₁) (l₂ := A₂ ++ A₃)).append_right (B₂ ++ B₃)
  simpa [List.append_assoc] using
    List.Perm.append_left A₁ ((List.Perm.append_left B₁ (List.Perm.append_left A₂ h1)).trans h2)

/-- Binary multiplication combinator of two sub-networks using two `M_iff` gates. -/
private noncomputable def subNetMul (S₁ S₂ : SubNet K p q) : SubNet K p q :=
  let mL := mapPort (q := q) (embLeft S₁.W S₂.W)
  let mR := mapPort (q := q) (embRight S₁.W S₂.W)
  { W := 1 + S₁.W + S₂.W
    root := ⟨0, by omega⟩
    wireWeight := combWireWeight S₁ S₂
    wireWeight_cw := combWireWeight_cw S₁ S₂
    iffList :=
      (PortId.wire ⟨0, by omega⟩ ⟨1, by omega⟩, mL (.wire S₁.root ⟨0, by omega⟩)) ::
      (PortId.wire ⟨0, by omega⟩ ⟨2, by omega⟩, mR (.wire S₂.root ⟨0, by omega⟩)) ::
      (S₁.iffList.map fun x => (mL x.1, mL x.2)) ++
      (S₂.iffList.map fun x => (mR x.1, mR x.2))
    orList :=
      (S₁.orList.map fun x => (mL x.1, x.2)) ++
      (S₂.orList.map fun x => (mR x.1, x.2))
    addList :=
      (S₁.addList.map fun x => (mL x.1, mL x.2.1, mL x.2.2)) ++
      (S₂.addList.map fun x => (mR x.1, mR x.2.1, mR x.2.2))
    usedPorts_nodup := by
      obtain ⟨hnd1, hnd2, hw1, hw2⟩ := comb_ports_helper S₁ S₂
      have hperm :
          (PortId.wire (q := q) ⟨0, by omega⟩ ⟨0, by omega⟩ ::
            ((((PortId.wire ⟨0, by omega⟩ ⟨1, by omega⟩, mL (.wire S₁.root ⟨0, by omega⟩)) ::
              (PortId.wire ⟨0, by omega⟩ ⟨2, by omega⟩, mR (.wire S₂.root ⟨0, by omega⟩)) ::
              (S₁.iffList.map fun x => (mL x.1, mL x.2)) ++
              (S₂.iffList.map fun x => (mR x.1, mR x.2))).flatMap fun x => [x.1, x.2]) ++
             (((S₁.orList.map fun x => (mL x.1, x.2)) ++
               (S₂.orList.map fun x => (mR x.1, x.2))).map fun x => x.1) ++
             (((S₁.addList.map fun x => (mL x.1, mL x.2.1, mL x.2.2)) ++
               (S₂.addList.map fun x => (mR x.1, mR x.2.1, mR x.2.2))).flatMap
               fun x => [x.1, x.2.1, x.2.2]))).Perm
          ([PortId.wire ⟨0, by omega⟩ ⟨0, by omega⟩,
            PortId.wire ⟨0, by omega⟩ ⟨1, by omega⟩,
            PortId.wire ⟨0, by omega⟩ ⟨2, by omega⟩] ++
            (mL (.wire S₁.root ⟨0, by omega⟩) ::
              ((S₁.iffList.flatMap fun x => [mL x.1, mL x.2]) ++
               (S₁.orList.map fun x => mL x.1) ++
               (S₁.addList.flatMap fun x => [mL x.1, mL x.2.1, mL x.2.2]))) ++
            (mR (.wire S₂.root ⟨0, by omega⟩) ::
              ((S₂.iffList.flatMap fun x => [mR x.1, mR x.2]) ++
               (S₂.orList.map fun x => mR x.1) ++
               (S₂.addList.flatMap fun x => [mR x.1, mR x.2.1, mR x.2.2])))) := by
        simp only [List.flatMap_cons, List.flatMap_append, List.map_append, List.flatMap_map,
          List.map_map, Function.comp_def, List.cons_append, List.nil_append, List.append_assoc]
        refine List.Perm.cons _ (List.Perm.cons _ ((List.Perm.swap _ _ _).trans
          (List.Perm.cons _ (List.Perm.cons _ ?_))))
        have hm := (List.perm_middle (a := mR (.wire S₂.root ⟨0, by omega⟩))
          (l₁ := (S₁.iffList.flatMap fun x => [mL x.1, mL x.2]) ++
            ((S₁.orList.map fun x => mL x.1) ++
              (S₁.addList.flatMap fun x => [mL x.1, mL x.2.1, mL x.2.2])))
          (l₂ := (S₂.iffList.flatMap fun x => [mR x.1, mR x.2]) ++
            ((S₂.orList.map fun x => mR x.1) ++
              (S₂.addList.flatMap fun x => [mR x.1, mR x.2.1, mR x.2.2])))).symm
        simpa [List.append_assoc] using (List.Perm.cons _ (perm_interleave3 _ _ _ _ _ _)).trans hm
      rw [hperm.nodup_iff, List.nodup_append, List.nodup_append]
      refine ⟨⟨by simp, hnd1, fun a ha b hb hab => ?_⟩, hnd2, fun a ha b hb hab => ?_⟩
      · subst hab; obtain ⟨w, s, rfl, hge, _⟩ := hw1 a hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h | h | h <;> (cases h; dsimp at hge; omega)
      · subst hab; obtain ⟨w₂, s₂, rfl, hge₂⟩ := hw2 a hb
        rcases List.mem_append.mp ha with ha | ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with h | h | h <;> (cases h; dsimp at hge₂; omega)
        · obtain ⟨w₁, s₁, heq, _, hlt₁⟩ := hw1 _ ha; cases heq; omega
    ports_are_wire := by
      obtain ⟨_, _, hw1, hw2⟩ := comb_ports_helper S₁ S₂
      intro pt hpt
      simp only [List.flatMap_cons, List.flatMap_append, List.map_append, List.flatMap_map,
        List.map_map, Function.comp_def, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_append, or_assoc] at hpt
      rcases hpt with h1 | h2 | h3 | h4 | ha | hb | hc | hd | he | hf
      · exact ⟨_, _, h1⟩
      · exact ⟨_, _, by simpa [mL, mapPort] using h2⟩
      · exact ⟨_, _, h3⟩
      · exact ⟨_, _, by simpa [mR, mapPort] using h4⟩
      · exact let ⟨w, s, h, _⟩ := hw1 pt (by simp [mL, ha]); ⟨w, s, h⟩
      · exact let ⟨w, s, h, _⟩ := hw2 pt (by simp [mR, hb]); ⟨w, s, h⟩
      · exact let ⟨w, s, h, _⟩ := hw1 pt (by simp [mL, hc]); ⟨w, s, h⟩
      · exact let ⟨w, s, h, _⟩ := hw2 pt (by simp [mR, hd]); ⟨w, s, h⟩
      · exact let ⟨w, s, h, _⟩ := hw1 pt (by simp [mL, he]); ⟨w, s, h⟩
      · exact let ⟨w, s, h, _⟩ := hw2 pt (by simp [mR, hf]); ⟨w, s, h⟩ }

private lemma evalRoot_subNetMul (S₁ S₂ : SubNet K p q) (e : Fin q → Bool) (b : Bool) :
    (subNetMul S₁ S₂).evalRoot e b = S₁.evalRoot e b * S₂.evalRoot e b := by
  classical
  unfold SubNet.evalRoot
  change (∑ act : Fin (1 + S₁.W + S₂.W) → Bool, _) = _
  rw [← Equiv.sum_comp (splitActEquiv S₁.W S₂.W)]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ b₀ a₁ a₂,
      (splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) (subNetMul S₁ S₂).root = b ∧
        (subNetMul S₁ S₂).Satisfies e (splitActEquiv S₁.W S₂.W (b₀, a₁, a₂))) ↔
      (b₀ = b ∧ a₁ S₁.root = b₀ ∧ a₂ S₂.root = b₀ ∧ S₁.Satisfies e a₁ ∧ S₂.Satisfies e a₂) := by
    intro b₀ a₁ a₂
    have hcomp1 : splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) ∘ embLeft S₁.W S₂.W = a₁ := by
      funext w; dsimp [splitActEquiv, embLeft]
      simp [show 1 + w.val < 1 + S₁.W by omega]
    have hcomp2 : splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) ∘ embRight S₁.W S₂.W = a₂ := by
      funext w; dsimp [splitActEquiv, embRight]
      simp [show ¬ (1 + S₁.W + w.val < 1 + S₁.W) by omega]
    have hroot0 : splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) ⟨0, by omega⟩ = b₀ := by
      simp [splitActEquiv]
    unfold SubNet.Satisfies subNetMul
    simp only [List.mem_cons, List.mem_append, List.mem_map, or_imp, forall_and, forall_eq,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, subPortVal_mapPort, hcomp1, hcomp2]
    simp only [subPortVal, hroot0]
    constructor
    · rintro ⟨hb, ⟨⟨⟨h1, h2, hI1⟩, hI2⟩, ⟨hO1, hO2⟩, ⟨hA1, hA2⟩⟩⟩
      refine ⟨hb, ?_, ?_, ⟨hI1, hO1, hA1⟩, ⟨hI2, hO2, hA2⟩⟩
      · cases b₀ <;> cases h : a₁ S₁.root <;> simp [h] at h1 ⊢
      · cases b₀ <;> cases h : a₂ S₂.root <;> simp [h] at h2 ⊢
    · rintro ⟨hb, h1, h2, ⟨hI1, hO1, hA1⟩, ⟨hI2, hO2, hA2⟩⟩
      exact ⟨hb, ⟨⟨by simp [h1], by simp [h2], hI1⟩, hI2⟩, ⟨hO1, hO2⟩, ⟨hA1, hA2⟩⟩
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [if_congr (hsplit b a₁ a₂) rfl rfl]
    change (if b = b ∧ _ then ∏ w, if splitActEquiv S₁.W S₂.W (b, a₁, a₂) w then
      combWireWeight S₁ S₂ w else 1 else 0) = _
    rw [prod_combWireWeight]
    by_cases hr1 : a₁ S₁.root = b <;> by_cases hr2 : a₂ S₂.root = b <;>
      by_cases hs1 : S₁.Satisfies e a₁ <;> by_cases hs2 : S₂.Satisfies e a₂ <;>
      simp [hr1, hr2, hs1, hs2]
  · intro b₀ _ hne
    exact Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => by
      have hnot : ¬ (splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) (subNetMul S₁ S₂).root = b ∧
          (subNetMul S₁ S₂).Satisfies e (splitActEquiv S₁.W S₂.W (b₀, a₁, a₂))) := fun h =>
        hne ((hsplit b₀ a₁ a₂).mp h).1
      simp only [hnot, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma perm_subNetAdd {α : Type*} (p0 p1 rL rR : α) (A₁ B₁ A₂ B₂ A₃ B₃ : List α) :
    (p0 :: (A₁ ++ (B₁ ++ (A₂ ++ (B₂ ++ (rL :: p1 :: rR :: (A₃ ++ B₃))))))).Perm
      (p0 :: p1 :: rL :: (A₁ ++ (A₂ ++ (A₃ ++ (rR :: (B₁ ++ (B₂ ++ B₃))))))) := by
  have h1 : (A₁ ++ (B₁ ++ (A₂ ++ (B₂ ++ (rL :: p1 :: rR :: (A₃ ++ B₃)))))).Perm
      (p1 :: (A₁ ++ (B₁ ++ (A₂ ++ (B₂ ++ (rL :: rR :: (A₃ ++ B₃))))))) := by
    simpa [List.append_assoc] using List.perm_middle (a := p1)
      (l₁ := A₁ ++ B₁ ++ A₂ ++ B₂ ++ [rL]) (l₂ := rR :: (A₃ ++ B₃))
  have h2 : (A₁ ++ (B₁ ++ (A₂ ++ (B₂ ++ (rL :: rR :: (A₃ ++ B₃)))))).Perm
      (rL :: (A₁ ++ (B₁ ++ (A₂ ++ (B₂ ++ (rR :: (A₃ ++ B₃))))))) := by
    simpa [List.append_assoc] using List.perm_middle (a := rL)
      (l₁ := A₁ ++ B₁ ++ A₂ ++ B₂) (l₂ := rR :: (A₃ ++ B₃))
  have h3 : (A₁ ++ (B₁ ++ (A₂ ++ (B₂ ++ (rR :: (A₃ ++ B₃)))))).Perm
      (rR :: (A₁ ++ (B₁ ++ (A₂ ++ (B₂ ++ (A₃ ++ B₃)))))) := by
    simpa [List.append_assoc] using List.perm_middle (a := rR)
      (l₁ := A₁ ++ B₁ ++ A₂ ++ B₂) (l₂ := A₃ ++ B₃)
  have h4 : (rR :: (A₁ ++ (B₁ ++ (A₂ ++ (B₂ ++ (A₃ ++ B₃)))))).Perm
      (A₁ ++ (A₂ ++ (A₃ ++ (rR :: (B₁ ++ (B₂ ++ B₃)))))) := by
    simpa [List.append_assoc] using (List.Perm.cons rR (perm_interleave3 A₁ B₁ A₂ B₂ A₃ B₃)).trans
      (List.perm_middle (a := rR) (l₁ := A₁ ++ (A₂ ++ A₃)) (l₂ := B₁ ++ (B₂ ++ B₃))).symm
  exact List.Perm.cons p0
    (h1.trans (List.Perm.cons p1 (h2.trans (List.Perm.cons rL (h3.trans h4)))))

/-- Binary addition combinator of two sub-networks using one `M_add` gate. -/
private noncomputable def subNetAdd (S₁ S₂ : SubNet K p q) : SubNet K p q :=
  let mL := mapPort (q := q) (embLeft S₁.W S₂.W)
  let mR := mapPort (q := q) (embRight S₁.W S₂.W)
  { W := 1 + S₁.W + S₂.W
    root := ⟨0, by omega⟩
    wireWeight := combWireWeight S₁ S₂
    wireWeight_cw := combWireWeight_cw S₁ S₂
    iffList :=
      (S₁.iffList.map fun x => (mL x.1, mL x.2)) ++
      (S₂.iffList.map fun x => (mR x.1, mR x.2))
    orList :=
      (S₁.orList.map fun x => (mL x.1, x.2)) ++
      (S₂.orList.map fun x => (mR x.1, x.2))
    addList :=
      (mL (.wire S₁.root ⟨0, by omega⟩),
       PortId.wire ⟨0, by omega⟩ ⟨1, by omega⟩,
       mR (.wire S₂.root ⟨0, by omega⟩)) ::
      (S₁.addList.map fun x => (mL x.1, mL x.2.1, mL x.2.2)) ++
      (S₂.addList.map fun x => (mR x.1, mR x.2.1, mR x.2.2))
    usedPorts_nodup := by
      obtain ⟨hnd1, hnd2, hw1, hw2⟩ := comb_ports_helper S₁ S₂
      have hperm :
          (PortId.wire (q := q) ⟨0, by omega⟩ ⟨0, by omega⟩ ::
            ((((S₁.iffList.map fun x => (mL x.1, mL x.2)) ++
               (S₂.iffList.map fun x => (mR x.1, mR x.2))).flatMap fun x => [x.1, x.2]) ++
             (((S₁.orList.map fun x => (mL x.1, x.2)) ++
               (S₂.orList.map fun x => (mR x.1, x.2))).map fun x => x.1) ++
             (((mL (.wire S₁.root ⟨0, by omega⟩),
                PortId.wire ⟨0, by omega⟩ ⟨1, by omega⟩,
                mR (.wire S₂.root ⟨0, by omega⟩)) ::
               (S₁.addList.map fun x => (mL x.1, mL x.2.1, mL x.2.2)) ++
               (S₂.addList.map fun x => (mR x.1, mR x.2.1, mR x.2.2))).flatMap
               fun x => [x.1, x.2.1, x.2.2]))).Perm
          ([PortId.wire ⟨0, by omega⟩ ⟨0, by omega⟩,
            PortId.wire ⟨0, by omega⟩ ⟨1, by omega⟩] ++
            (mL (.wire S₁.root ⟨0, by omega⟩) ::
              ((S₁.iffList.flatMap fun x => [mL x.1, mL x.2]) ++
               (S₁.orList.map fun x => mL x.1) ++
               (S₁.addList.flatMap fun x => [mL x.1, mL x.2.1, mL x.2.2]))) ++
            (mR (.wire S₂.root ⟨0, by omega⟩) ::
              ((S₂.iffList.flatMap fun x => [mR x.1, mR x.2]) ++
               (S₂.orList.map fun x => mR x.1) ++
               (S₂.addList.flatMap fun x => [mR x.1, mR x.2.1, mR x.2.2])))) := by
        simp only [List.flatMap_cons, List.flatMap_append, List.map_append, List.flatMap_map,
          List.map_map, Function.comp_def, List.cons_append, List.nil_append, List.append_assoc]
        exact perm_subNetAdd _ _ _ _ _ _ _ _ _ _
      rw [hperm.nodup_iff, List.nodup_append, List.nodup_append]
      refine ⟨⟨by simp, hnd1, fun a ha b hb hab => ?_⟩, hnd2, fun a ha b hb hab => ?_⟩
      · subst hab; obtain ⟨w, s, rfl, hge, _⟩ := hw1 a hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h | h <;> (cases h; dsimp at hge; omega)
      · subst hab; obtain ⟨w₂, s₂, rfl, hge₂⟩ := hw2 a hb
        rcases List.mem_append.mp ha with ha | ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with h | h <;> (cases h; dsimp at hge₂; omega)
        · obtain ⟨w₁, s₁, heq, _, hlt₁⟩ := hw1 _ ha; cases heq; omega
    ports_are_wire := by
      obtain ⟨_, _, hw1, hw2⟩ := comb_ports_helper S₁ S₂
      intro pt hpt
      simp only [List.flatMap_cons, List.flatMap_append, List.map_append, List.flatMap_map,
        List.map_map, Function.comp_def, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_append] at hpt
      rcases hpt with ((ha | hb) | (hc | hd)) | (h1 | h2 | h3 | he | hf)
      · exact let ⟨w, s, h, _⟩ := hw1 pt (by simp [mL, ha]); ⟨w, s, h⟩
      · exact let ⟨w, s, h, _⟩ := hw2 pt (by simp [mR, hb]); ⟨w, s, h⟩
      · exact let ⟨w, s, h, _⟩ := hw1 pt (by simp [mL, hc]); ⟨w, s, h⟩
      · exact let ⟨w, s, h, _⟩ := hw2 pt (by simp [mR, hd]); ⟨w, s, h⟩
      · exact ⟨_, _, by simpa [mL, mapPort] using h1⟩
      · exact ⟨_, _, h2⟩
      · exact ⟨_, _, by simpa [mR, mapPort] using h3⟩
      · exact let ⟨w, s, h, _⟩ := hw1 pt (by simp [mL, he]); ⟨w, s, h⟩
      · exact let ⟨w, s, h, _⟩ := hw2 pt (by simp [mR, hf]); ⟨w, s, h⟩ }

private lemma evalRoot_subNetAdd (S₁ S₂ : SubNet K p q) (e : Fin q → Bool) (b : Bool) :
    (subNetAdd S₁ S₂).evalRoot e b =
      if b then S₁.evalRoot e true * S₂.evalRoot e false + S₁.evalRoot e false * S₂.evalRoot e true
      else S₁.evalRoot e false * S₂.evalRoot e false := by
  classical
  unfold SubNet.evalRoot
  change (∑ act : Fin (1 + S₁.W + S₂.W) → Bool, _) = _
  rw [← Equiv.sum_comp (splitActEquiv S₁.W S₂.W)]
  simp_rw [Fintype.sum_prod_type]
  have hsplit : ∀ b₀ a₁ a₂,
      (splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) (subNetAdd S₁ S₂).root = b ∧
        (subNetAdd S₁ S₂).Satisfies e (splitActEquiv S₁.W S₂.W (b₀, a₁, a₂))) ↔
      (b₀ = b ∧
        ((b₀ = false ∧ a₁ S₁.root = false ∧ a₂ S₂.root = false) ∨
         (b₀ = true ∧ a₁ S₁.root = true ∧ a₂ S₂.root = false) ∨
         (b₀ = true ∧ a₁ S₁.root = false ∧ a₂ S₂.root = true)) ∧
        S₁.Satisfies e a₁ ∧ S₂.Satisfies e a₂) := by
    intro b₀ a₁ a₂
    have hcomp1 : splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) ∘ embLeft S₁.W S₂.W = a₁ := by
      funext w; dsimp [splitActEquiv, embLeft]
      simp [show 1 + w.val < 1 + S₁.W by omega]
    have hcomp2 : splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) ∘ embRight S₁.W S₂.W = a₂ := by
      funext w; dsimp [splitActEquiv, embRight]
      simp [show ¬ (1 + S₁.W + w.val < 1 + S₁.W) by omega]
    have hroot0 : splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) ⟨0, by omega⟩ = b₀ := by
      simp [splitActEquiv]
    unfold SubNet.Satisfies subNetAdd
    simp only [List.mem_cons, List.mem_append, List.mem_map, or_imp, forall_and, forall_eq,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, subPortVal_mapPort, hcomp1, hcomp2]
    simp only [subPortVal, hroot0]
    cases b₀ <;> cases a₁ S₁.root <;> cases a₂ S₂.root <;> simp <;> tauto
  rw [Finset.sum_eq_single b]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      rw [if_congr (hsplit false a₁ a₂) rfl rfl]
      change (if false = false ∧ _ then ∏ w, if splitActEquiv S₁.W S₂.W (false, a₁, a₂) w then
        combWireWeight S₁ S₂ w else 1 else 0) = _
      rw [prod_combWireWeight]
      by_cases hr1 : a₁ S₁.root = false <;> by_cases hr2 : a₂ S₂.root = false <;>
        by_cases hs1 : S₁.Satisfies e a₁ <;> by_cases hs2 : S₂.Satisfies e a₂ <;>
        simp [hr1, hr2, hs1, hs2]
    · simp only [↓reduceIte]
      rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      rw [if_congr (hsplit true a₁ a₂) rfl rfl]
      change (if true = true ∧ _ then ∏ w, if splitActEquiv S₁.W S₂.W (true, a₁, a₂) w then
        combWireWeight S₁ S₂ w else 1 else 0) = _
      rw [prod_combWireWeight]
      cases h1 : a₁ S₁.root <;> cases h2 : a₂ S₂.root <;>
        by_cases hs1 : S₁.Satisfies e a₁ <;> by_cases hs2 : S₂.Satisfies e a₂ <;>
        simp [hs1, hs2]
  · intro b₀ _ hne
    exact Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => by
      have hnot : ¬ (splitActEquiv S₁.W S₂.W (b₀, a₁, a₂) (subNetAdd S₁ S₂).root = b ∧
          (subNetAdd S₁ S₂).Satisfies e (splitActEquiv S₁.W S₂.W (b₀, a₁, a₂))) := fun h =>
        hne ((hsplit b₀ a₁ a₂).mp h).1
      simp only [hnot, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Compile any unbounded fan-in arithmetic formula `F` over `p + q` variables into a `SubNet`. -/
private noncomputable def compileFormula :
    Formula (unboundedArithSignature K) (p + q) → SubNet K p q
  | .input i =>
      if hi : i.val < p then
        subNetLeaf (X ⟨i.val, hi⟩) (computedWithin_X (K := K) (⟨i.val, hi⟩ : Fin p))
      else subNetYVar ⟨i.val - p, by omega⟩
  | .gate op args =>
      let subs : Fin ((unboundedArithSignature K).Arity op) → SubNet K p q :=
        fun j => compileFormula (args j)
      match op, subs with
      | .const a, _ => subNetLeaf (C a) ((computedWithin_C (K := K) (σ := Fin p) a).mono (by omega))
      | .add _, subs => (List.ofFn subs).foldr subNetAdd (subNetLeaf 0
          (by simpa using (computedWithin_C (K := K) (σ := Fin p) (0 : K)).mono (by omega)))
      | .mul _, subs => (List.ofFn subs).foldr subNetMul (subNetLeaf 1
          (by simpa using (computedWithin_C (K := K) (σ := Fin p) (1 : K)).mono (by omega)))

private noncomputable def formulaPolyBC {m : ℕ} (F : Formula (unboundedArithSignature K) m) :
    MvPolynomial (Fin m) K :=
  F.eval (unboundedArithInterpWith (K := K) C) X

private lemma compileFormula_eval (F : Formula (unboundedArithSignature K) (p + q))
    (e : Fin q → Bool) :
    (compileFormula F).evalRoot e false = 1 ∧
    (compileFormula F).evalRoot e true = projection (booleanAssignment e) (formulaPolyBC F) := by
  induction F with
  | input i =>
    dsimp only [compileFormula, formulaPolyBC, Formula.eval]
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, evalRoot_subNetLeaf]
      exact ⟨rfl, by rw [projection_X, booleanAssignment, Fin.append_left]; rfl⟩
    | right j =>
      have hnot : ¬ (p + j.val < p) := by omega
      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, evalRoot_subNetYVar]
      refine ⟨rfl, ?_⟩
      have hj : (⟨p + j.val - p, by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
      rw [hj, projection_X, booleanAssignment, Fin.append_right]; cases e j <;> simp
  | gate op args ih =>
    cases op with
    | const a =>
      dsimp only [compileFormula, formulaPolyBC, Formula.eval]
      rw [unboundedArithInterpWith_const]; simp [evalRoot_subNetLeaf, projection]
    | add r =>
      dsimp only [compileFormula, formulaPolyBC, Formula.eval]
      rw [unboundedArithInterpWith_add, map_sum]
      have hfold : ∀ (l : List (Fin r)),
          let S := (l.map fun j => compileFormula (args j)).foldr subNetAdd (subNetLeaf 0
            (by simpa using (computedWithin_C (K := K) (σ := Fin p) (0 : K)).mono (by omega)))
          S.evalRoot e false = 1 ∧ S.evalRoot e true = (l.map fun j =>
            projection (booleanAssignment e) (formulaPolyBC (args j))).sum := by
        intro l; induction l with
        | nil => exact ⟨evalRoot_subNetLeaf _ _ _ false, evalRoot_subNetLeaf _ _ _ true⟩
        | cons j l ihL =>
          simp only [List.map_cons, List.foldr_cons, List.sum_cons, evalRoot_subNetAdd]
          rw [(ih j).1, (ih j).2, ihL.1, ihL.2]; exact ⟨by simp, by simp⟩
      have hfin := hfold (List.finRange r); rw [List.ofFn_eq_map]
      exact ⟨hfin.1, hfin.2.trans (by rw [← Fin.sum_univ_def]; rfl)⟩
    | mul r =>
      dsimp only [compileFormula, formulaPolyBC, Formula.eval]
      rw [unboundedArithInterpWith_mul, map_prod]
      have hfold : ∀ (l : List (Fin r)),
          let S := (l.map fun j => compileFormula (args j)).foldr subNetMul (subNetLeaf 1
            (by simpa using (computedWithin_C (K := K) (σ := Fin p) (1 : K)).mono (by omega)))
          S.evalRoot e false = 1 ∧ S.evalRoot e true = (l.map fun j =>
            projection (booleanAssignment e) (formulaPolyBC (args j))).prod := by
        intro l; induction l with
        | nil => exact ⟨evalRoot_subNetLeaf _ _ _ false, evalRoot_subNetLeaf _ _ _ true⟩
        | cons j l ihL =>
          simp only [List.map_cons, List.foldr_cons, List.prod_cons, evalRoot_subNetMul]
          rw [(ih j).1, (ih j).2, ihL.1, ihL.2]; exact ⟨by simp, by simp⟩
      have hfin := hfold (List.finRange r); rw [List.ofFn_eq_map]
      exact ⟨hfin.1, hfin.2.trans (by rw [← Fin.prod_univ_def]; rfl)⟩

private lemma compileFormula_size_bounds (F : Formula (unboundedArithSignature K) (p + q)) :
    (compileFormula F).W + 1 ≤ 3 * (F.size + F.leafSize) ∧
    (compileFormula F).iffList.length + 2 ≤ 4 * (F.size + F.leafSize) ∧
    (compileFormula F).orList.length ≤ F.size + F.leafSize ∧
    (compileFormula F).addList.length + 1 ≤ 2 * (F.size + F.leafSize) := by
  induction F with
  | input i =>
    induction i using Fin.addCases with
    | left i =>
      have h : compileFormula (K := K) (p := p) (q := q) (.input (Fin.castAdd q i)) =
          subNetLeaf (X i) (computedWithin_X (K := K) i) := by simp [compileFormula]
      rw [h]; simp [Formula.size, Formula.leafSize, subNetLeaf]
    | right j =>
      have h : compileFormula (K := K) (p := p) (q := q) (.input (Fin.natAdd p j)) =
          subNetYVar ⟨p + j.val - p, by omega⟩ := by
        simp [compileFormula, show ¬ (p + j.val < p) by omega]
      rw [h]; simp [Formula.size, Formula.leafSize, subNetYVar]
  | gate op args ih =>
    have hsum_le : ∀ {r : ℕ} (f g : Fin r → ℕ), (∀ j, f j ≤ g j) →
        ((List.finRange r).map f).sum ≤ ((List.finRange r).map g).sum := fun f g hfg => by
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]; exact Finset.sum_le_sum fun j _ => hfg j
    have hsum_mul : ∀ {r : ℕ} (c : ℕ) (f : Fin r → ℕ),
        ((List.finRange r).map fun j => c * f j).sum = c * ∑ j : Fin r, f j := fun c f => by
      rw [← Fin.sum_univ_def, Finset.mul_sum]
    cases op with
    | const a => simp [compileFormula, Formula.size, Formula.leafSize, subNetLeaf]
    | add r =>
      have htot : (Formula.gate (σ := unboundedArithSignature K) (UnboundedArithOp.add r) args).size
          + (Formula.gate (σ := unboundedArithSignature K) (UnboundedArithOp.add r) args).leafSize =
          (∑ j : Fin r, ((args j).size + (args j).leafSize)) + 1 := by
        rw [Formula.size, Formula.leafSize, Finset.sum_add_distrib, Nat.add_right_comm]
      rw [htot]; simp only [compileFormula]
      have hsub : ∀ A B : SubNet K p q, (subNetAdd A B).W = 1 + A.W + B.W ∧
          (subNetAdd A B).iffList.length = A.iffList.length + B.iffList.length ∧
          (subNetAdd A B).orList.length = A.orList.length + B.orList.length ∧
          (subNetAdd A B).addList.length = 1 + A.addList.length + B.addList.length := fun A B =>
        ⟨rfl, by simp [subNetAdd], by simp [subNetAdd], by simp [subNetAdd]; omega⟩
      let base0 : SubNet K p q := subNetLeaf 0 (by simpa using
        (computedWithin_C (K := K) (σ := Fin p) (0 : K)).mono (by omega))
      have hfold : ∀ (l : List (Fin r)),
          let S := (l.map fun j => compileFormula (args j)).foldr subNetAdd base0
          S.W ≤ 1 + (l.map fun j => 1 + (compileFormula (args j)).W).sum ∧
          S.iffList.length ≤ (l.map fun j => (compileFormula (args j)).iffList.length).sum ∧
          S.orList.length ≤ (l.map fun j => (compileFormula (args j)).orList.length).sum ∧
          S.addList.length ≤ (l.map fun j => 1 + (compileFormula (args j)).addList.length).sum := by
        intro l; induction l with
        | nil => dsimp only; rw [List.map_nil, List.foldr_nil]; simp [base0, subNetLeaf]
        | cons j l ihL =>
          dsimp only at ihL ⊢
          rw [show ((j :: l).map fun i => compileFormula (args i)).foldr subNetAdd base0 =
            subNetAdd (compileFormula (args j))
              ((l.map fun i => compileFormula (args i)).foldr subNetAdd base0) from rfl]
          simp only [List.map_cons, List.sum_cons]
          have h1 := hsub (compileFormula (args j))
            ((l.map fun i => compileFormula (args i)).foldr subNetAdd base0)
          exact ⟨by rw [h1.1]; exact (Nat.add_le_add_left ihL.1 _).trans (by omega),
            by rw [h1.2.1]; exact Nat.add_le_add_left ihL.2.1 _,
            by rw [h1.2.2.1]; exact Nat.add_le_add_left ihL.2.2.1 _,
            by rw [h1.2.2.2]; exact (Nat.add_le_add_left ihL.2.2.2 _).trans (by omega)⟩
      have hf := hfold (List.finRange r); dsimp only [base0] at hf
      rw [List.ofFn_eq_map]
      have hW : ((List.finRange r).map fun j => 1 + (compileFormula (args j)).W).sum ≤
          3 * ∑ j : Fin r, ((args j).size + (args j).leafSize) :=
        (hsum_mul (r := r) 3 _).symm ▸ hsum_le (r := r) _ _ fun j => by have := (ih j).1; omega
      have hI : ((List.finRange r).map fun j => (compileFormula (args j)).iffList.length).sum ≤
          4 * ∑ j : Fin r, ((args j).size + (args j).leafSize) :=
        (hsum_mul (r := r) 4 _).symm ▸ hsum_le (r := r) _ _ fun j => by have := (ih j).2.1; omega
      have hO : ((List.finRange r).map fun j => (compileFormula (args j)).orList.length).sum ≤
          ∑ j : Fin r, ((args j).size + (args j).leafSize) :=
        (Fin.sum_univ_def fun j : Fin r => (args j).size + (args j).leafSize).symm ▸
          hsum_le (r := r) _ _ fun j => (ih j).2.2.1
      have hA : ((List.finRange r).map fun j => 1 + (compileFormula (args j)).addList.length).sum ≤
          2 * ∑ j : Fin r, ((args j).size + (args j).leafSize) :=
        (hsum_mul (r := r) 2 _).symm ▸ hsum_le (r := r) _ _ fun j => by have := (ih j).2.2.2; omega
      exact ⟨(Nat.add_le_add_right (hf.1.trans (Nat.add_le_add_left hW 1)) 1).trans (by omega),
        (Nat.add_le_add_right (hf.2.1.trans hI) 2).trans (by omega),
        (hf.2.2.1.trans hO).trans (by omega),
        (Nat.add_le_add_right (hf.2.2.2.trans hA) 1).trans (by omega)⟩
    | mul r =>
      have htot : (Formula.gate (σ := unboundedArithSignature K) (UnboundedArithOp.mul r) args).size
          + (Formula.gate (σ := unboundedArithSignature K) (UnboundedArithOp.mul r) args).leafSize =
          (∑ j : Fin r, ((args j).size + (args j).leafSize)) + 1 := by
        rw [Formula.size, Formula.leafSize, Finset.sum_add_distrib, Nat.add_right_comm]
      rw [htot]; simp only [compileFormula]
      have hsub : ∀ A B : SubNet K p q, (subNetMul A B).W = 1 + A.W + B.W ∧
          (subNetMul A B).iffList.length = 2 + A.iffList.length + B.iffList.length ∧
          (subNetMul A B).orList.length = A.orList.length + B.orList.length ∧
          (subNetMul A B).addList.length = A.addList.length + B.addList.length := fun A B =>
        ⟨rfl, by simp [subNetMul]; omega, by simp [subNetMul], by simp [subNetMul]⟩
      let base1 : SubNet K p q := subNetLeaf 1 (by simpa using
        (computedWithin_C (K := K) (σ := Fin p) (1 : K)).mono (by omega))
      have hfold : ∀ (l : List (Fin r)),
          let S := (l.map fun j => compileFormula (args j)).foldr subNetMul base1
          S.W ≤ 1 + (l.map fun j => 1 + (compileFormula (args j)).W).sum ∧
          S.iffList.length ≤ (l.map fun j => 2 + (compileFormula (args j)).iffList.length).sum ∧
          S.orList.length ≤ (l.map fun j => (compileFormula (args j)).orList.length).sum ∧
          S.addList.length ≤ (l.map fun j => (compileFormula (args j)).addList.length).sum := by
        intro l; induction l with
        | nil => dsimp only; rw [List.map_nil, List.foldr_nil]; simp [base1, subNetLeaf]
        | cons j l ihL =>
          dsimp only at ihL ⊢
          rw [show ((j :: l).map fun i => compileFormula (args i)).foldr subNetMul base1 =
            subNetMul (compileFormula (args j))
              ((l.map fun i => compileFormula (args i)).foldr subNetMul base1) from rfl]
          simp only [List.map_cons, List.sum_cons]
          have h1 := hsub (compileFormula (args j))
            ((l.map fun i => compileFormula (args i)).foldr subNetMul base1)
          exact ⟨by rw [h1.1]; exact (Nat.add_le_add_left ihL.1 _).trans (by omega),
            by rw [h1.2.1]; exact (Nat.add_le_add_left ihL.2.1 _).trans (by omega),
            by rw [h1.2.2.1]; exact Nat.add_le_add_left ihL.2.2.1 _,
            by rw [h1.2.2.2]; exact Nat.add_le_add_left ihL.2.2.2 _⟩
      have hf := hfold (List.finRange r); dsimp only [base1] at hf
      rw [List.ofFn_eq_map]
      have hW : ((List.finRange r).map fun j => 1 + (compileFormula (args j)).W).sum ≤
          3 * ∑ j : Fin r, ((args j).size + (args j).leafSize) :=
        (hsum_mul (r := r) 3 _).symm ▸ hsum_le (r := r) _ _ fun j => by have := (ih j).1; omega
      have hI : ((List.finRange r).map fun j => 2 + (compileFormula (args j)).iffList.length).sum ≤
          4 * ∑ j : Fin r, ((args j).size + (args j).leafSize) :=
        (hsum_mul (r := r) 4 _).symm ▸ hsum_le (r := r) _ _ fun j => by have := (ih j).2.1; omega
      have hO : ((List.finRange r).map fun j => (compileFormula (args j)).orList.length).sum ≤
          ∑ j : Fin r, ((args j).size + (args j).leafSize) :=
        (Fin.sum_univ_def fun j : Fin r => (args j).size + (args j).leafSize).symm ▸
          hsum_le (r := r) _ _ fun j => (ih j).2.2.1
      have hA : ((List.finRange r).map fun j => (compileFormula (args j)).addList.length).sum ≤
          2 * ∑ j : Fin r, ((args j).size + (args j).leafSize) :=
        (hsum_mul (r := r) 2 _).symm ▸ hsum_le (r := r) _ _ fun j => by have := (ih j).2.2.2; omega
      refine ⟨(Nat.add_le_add_right (hf.1.trans (Nat.add_le_add_left hW 1)) 1).trans (by omega),
        (Nat.add_le_add_right (hf.2.1.trans hI) 2).trans (by omega),
        (hf.2.2.1.trans hO).trans (by omega),
        (Nat.add_le_add_right (hf.2.2.2.trans hA) 1).trans (by omega)⟩

end FormulaCompiler

/-! ### Converting a `SubNet` to a `ConstraintNet` via Selector Fan-Out Chains -/

section SubNetToConstraintNet

variable {K : Type*} [Field K] [NeZero (2 : K)] {p q : ℕ}

/-- Build an `M_iff` fan-out chain from `src` through fresh wires `W + m` for `m ∈ ms`. -/
private def chainWires {W L : ℕ} (src : PortId q (W + L)) :
    List (Fin L) → List (PortId q (W + L) × PortId q (W + L))
  | [] => []
  | m :: ms =>
      (src, PortId.wire ⟨W + m.val, by omega⟩ ⟨0, by omega⟩) ::
        chainWires (PortId.wire ⟨W + m.val, by omega⟩ ⟨1, by omega⟩) ms

private lemma chainWires_length {W L : ℕ} (src : PortId q (W + L)) (ms : List (Fin L)) :
    (chainWires src ms).length = ms.length := by
  induction ms generalizing src with
  | nil => rfl
  | cons m ms ih => simp [chainWires, ih]

private lemma mem_chainWires_flat {W L : ℕ} (src : PortId q (W + L)) (ms : List (Fin L))
    {pt : PortId q (W + L)}
    (hpt : pt ∈ (chainWires src ms).flatMap fun x => [x.1, x.2]) :
    pt = src ∨ ∃ m ∈ ms, pt = .wire ⟨W + m.val, by omega⟩ ⟨0, by omega⟩ ∨
      pt = .wire ⟨W + m.val, by omega⟩ ⟨1, by omega⟩ := by
  induction ms generalizing src with
  | nil => simp [chainWires] at hpt
  | cons m ms ih =>
    simp only [chainWires, List.flatMap_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hpt
    rcases hpt with (rfl | rfl) | htail
    · exact Or.inl rfl
    · exact Or.inr ⟨m, List.mem_cons_self, Or.inl rfl⟩
    · rcases ih _ htail with rfl | ⟨m', hm', hm''⟩
      · exact Or.inr ⟨m, List.mem_cons_self, Or.inr rfl⟩
      · exact Or.inr ⟨m', List.mem_cons_of_mem _ hm', hm''⟩

private lemma nodup_chainWires_flat {W L : ℕ} (src : PortId q (W + L)) (ms : List (Fin L))
    (hms : ms.Nodup)
    (hsrc : ∀ m ∈ ms, src ≠ .wire ⟨W + m.val, by omega⟩ ⟨0, by omega⟩ ∧
      src ≠ .wire ⟨W + m.val, by omega⟩ ⟨1, by omega⟩) :
    ((chainWires src ms).flatMap fun x => [x.1, x.2]).Nodup := by
  induction ms generalizing src with
  | nil => simp [chainWires]
  | cons m ms ih =>
    obtain ⟨hm_not, hms_nd⟩ := List.nodup_cons.mp hms
    simp only [chainWires, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨(hsrc m List.mem_cons_self).1, fun hmem => ?_⟩
      rcases mem_chainWires_flat _ ms hmem with heq | ⟨m', hm', heq | heq⟩
      · exact (hsrc m List.mem_cons_self).2 heq
      · exact (hsrc m' (List.mem_cons_of_mem _ hm')).1 heq
      · exact (hsrc m' (List.mem_cons_of_mem _ hm')).2 heq
    · intro hmem
      rcases mem_chainWires_flat _ ms hmem with heq | ⟨m', hm', heq | heq⟩
      · have hs := congrArg Fin.val (PortId.wire.inj heq).2; dsimp at hs; omega
      · have hval := congrArg Fin.val (PortId.wire.inj heq).1; dsimp at hval
        have hmEq : m' = m := Fin.ext (by omega)
        exact hm_not (hmEq ▸ hm')
      · have hs := congrArg Fin.val (PortId.wire.inj heq).2; dsimp at hs; omega
    · refine ih _ hms_nd fun m' hm' => ⟨fun heq => ?_, fun heq => ?_⟩
      · have hs := congrArg Fin.val (PortId.wire.inj heq).2; dsimp at hs; omega
      · have hval := congrArg Fin.val (PortId.wire.inj heq).1; dsimp at hval
        have hmEq : m' = m := Fin.ext (by omega)
        exact hm_not (hmEq ▸ hm')

private lemma chainWires_sat_iff {W L : ℕ} (e : Fin q → Bool) (act : Fin (W + L) → Bool)
    (src : PortId q (W + L)) (ms : List (Fin L)) :
    (∀ x ∈ chainWires src ms,
      (match x.1 with | .sel j => e j | .wire w _ => !(act w)) =
      (match x.2 with | .sel j => e j | .wire w _ => !(act w))) ↔
    (∀ m ∈ ms, (!(act ⟨W + m.val, by omega⟩)) =
      (match src with | .sel j => e j | .wire w _ => !(act w))) := by
  induction ms generalizing src with
  | nil => simp [chainWires]
  | cons m ms ih =>
    simp only [chainWires, List.mem_cons, forall_eq_or_imp, ih]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun m' hm' => (h2 m' hm').trans h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun m' hm' => (h2 m' hm').trans h1.symm⟩

/-- Fan-out occurrence list of selector `j : Fin q` inside `S.orList`. -/
private def SubNet.selOccs (S : SubNet K p q) (j : Fin q) : List (Fin S.orList.length) :=
  (List.finRange S.orList.length).filter fun m => decide ((S.orList[m]).2 = j)

/-- Embed an original wire `Fin S.W` into `Fin (S.W + S.orList.length)`. -/
private def embOrig {W L : ℕ} (w : Fin W) : Fin (W + L) := ⟨w.val, by omega⟩

private lemma embOrig_injective {W L : ℕ} : Function.Injective (embOrig (W := W) (L := L)) :=
  fun _ _ h => Fin.ext (by simpa [embOrig] using congrArg Fin.val h)

/-- Convert a `SubNet K p q` into a complete `ConstraintNet K p` using selector fan-out chains
and `2⁻¹` selector loop weights to cancel all `M_or` `2`-factors. -/
private noncomputable def SubNet.toConstraintNet (S : SubNet K p q) : ConstraintNet K p :=
  let L := S.orList.length
  let fanoutIffs : List (PortId q (S.W + L) × PortId q (S.W + L)) :=
    (List.finRange q).flatMap fun j => chainWires (.sel j) (S.selOccs j)
  let allIffs : List (PortId q (S.W + L) × PortId q (S.W + L)) :=
    S.iffList.map (fun x => (mapPort embOrig x.1, mapPort embOrig x.2)) ++ fanoutIffs
  let orP0Fn : Fin L → PortId q (S.W + L) := fun m => mapPort embOrig (S.orList[m]).1
  let orP1Fn : Fin L → PortId q (S.W + L) := fun m => .wire ⟨S.W + m.val, by omega⟩ ⟨2, by omega⟩
  let addP0Fn : Fin S.addList.length → PortId q (S.W + L) :=
    fun r => mapPort embOrig (S.addList[r]).1
  let addP1Fn : Fin S.addList.length → PortId q (S.W + L) :=
    fun r => mapPort embOrig (S.addList[r]).2.1
  let addP2Fn : Fin S.addList.length → PortId q (S.W + L) :=
    fun r => mapPort embOrig (S.addList[r]).2.2
  { q := q
    W := S.W + L
    I := allIffs.length
    O := L
    A := S.addList.length
    selLoopWeight := fun j => C (((2 : K)⁻¹) ^ (S.selOccs j).length)
    wireWeight := fun w => if hw : w.val < S.W then S.wireWeight ⟨w.val, hw⟩ else 1
    forcedZero := fun w => decide (w.val = S.root.val)
    iffP0 := fun r => (allIffs[r]).1
    iffP1 := fun r => (allIffs[r]).2
    orP0 := orP0Fn
    orP1 := orP1Fn
    addP0 := addP0Fn
    addP1 := addP1Fn
    addP2 := addP2Fn
    ports_nodup := by
      have hfan_mem : ∀ pt ∈ fanoutIffs.flatMap fun x => [x.1, x.2],
          (∃ j : Fin q, pt = .sel j) ∨
          (∃ m : Fin L, pt = .wire ⟨S.W + m.val, by omega⟩ ⟨0, by omega⟩ ∨
            pt = .wire ⟨S.W + m.val, by omega⟩ ⟨1, by omega⟩) := by
        intro pt hpt
        dsimp only [fanoutIffs] at hpt
        rw [List.flatMap_assoc, List.mem_flatMap] at hpt
        obtain ⟨j, _, hj⟩ := hpt
        rcases mem_chainWires_flat (.sel j) (S.selOccs j) hj with rfl | ⟨m, _, hm⟩
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr ⟨m, hm⟩
      have hfan_nd : (fanoutIffs.flatMap fun x => [x.1, x.2]).Nodup := by
        simp only [fanoutIffs, List.flatMap_assoc]
        refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
        · refine nodup_chainWires_flat (.sel j) (S.selOccs j)
            ((List.nodup_finRange L).filter _)
            (fun m _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩)
        · refine (List.nodup_finRange q).imp fun {j₁ j₂} hne => ?_
          intro pt h1 h2
          rcases mem_chainWires_flat (.sel j₁) (S.selOccs j₁) h1 with rfl | ⟨m₁, hm₁, hm₁'⟩ <;>
            rcases mem_chainWires_flat (.sel j₂) (S.selOccs j₂) h2 with heq | ⟨m₂, hm₂, hm₂'⟩
          · exact hne (PortId.sel.inj heq)
          · rcases hm₂' with h | h <;> cases h
          · rcases hm₁' with rfl | rfl <;> cases heq
          · have hval : S.W + m₁.val = S.W + m₂.val := by
              rcases hm₁' with rfl | rfl <;> rcases hm₂' with h | h
              · exact congrArg Fin.val (PortId.wire.inj h).1
              · have hs := congrArg Fin.val (PortId.wire.inj h).2; dsimp at hs; omega
              · have hs := congrArg Fin.val (PortId.wire.inj h).2; dsimp at hs; omega
              · exact congrArg Fin.val (PortId.wire.inj h).1
            have hmEq : m₁ = m₂ := Fin.ext (by omega)
            subst hmEq
            simp only [SubNet.selOccs, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq] at hm₁ hm₂
            exact hne (hm₁.symm.trans hm₂)
      have horig_nd : ((S.iffList.flatMap fun x => [x.1, x.2]) ++
          (S.orList.map fun x => x.1) ++
          (S.addList.flatMap fun x => [x.1, x.2.1, x.2.2])).Nodup :=
        (List.nodup_cons.mp S.usedPorts_nodup).2
      have hmap_orig_nd : (((S.iffList.flatMap fun x => [x.1, x.2]) ++
          (S.orList.map fun x => x.1) ++
          (S.addList.flatMap fun x => [x.1, x.2.1, x.2.2])).map
          (mapPort (embOrig (L := L)))).Nodup :=
        horig_nd.map (mapPort_injective (embOrig_injective (L := L)))
      have horig_lt : ∀ pt ∈ ((S.iffList.flatMap fun x => [x.1, x.2]) ++
          (S.orList.map fun x => x.1) ++
          (S.addList.flatMap fun x => [x.1, x.2.1, x.2.2])).map (mapPort (embOrig (L := L))),
          ∃ (w : Fin S.W) (s : Fin 3), pt = .wire (embOrig w) s := by
        intro pt hpt
        obtain ⟨pt₀, hpt₀, rfl⟩ := List.mem_map.mp hpt
        obtain ⟨w, s, rfl⟩ := S.ports_are_wire pt₀ hpt₀
        exact ⟨w, s, rfl⟩
      have hperm_all :
          (List.ofFn (fun r : Fin allIffs.length => (allIffs[r]).1) ++
           List.ofFn (fun r : Fin allIffs.length => (allIffs[r]).2) ++
           List.ofFn orP0Fn ++ List.ofFn orP1Fn ++
           List.ofFn addP0Fn ++ List.ofFn addP1Fn ++ List.ofFn addP2Fn).Perm
          ((((S.iffList.flatMap fun x => [x.1, x.2]) ++
             (S.orList.map fun x => x.1) ++
             (S.addList.flatMap fun x => [x.1, x.2.1, x.2.2])).map (mapPort embOrig)) ++
           (fanoutIffs.flatMap fun x => [x.1, x.2]) ++
           List.ofFn orP1Fn) := by
        have hiff_eq : (List.ofFn (fun r : Fin allIffs.length => (allIffs[r]).1) ++
            List.ofFn (fun r : Fin allIffs.length => (allIffs[r]).2)).Perm
            (allIffs.flatMap fun x => [x.1, x.2]) := by
          have h1 : List.ofFn (fun r : Fin allIffs.length => (allIffs[r]).1) =
              allIffs.map Prod.fst := List.ext_get (by simp) (by simp)
          have h2 : List.ofFn (fun r : Fin allIffs.length => (allIffs[r]).2) =
              allIffs.map Prod.snd := List.ext_get (by simp) (by simp)
          rw [h1, h2]; clear h1 h2
          induction allIffs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
            exact List.Perm.cons x.1 (List.perm_middle.trans (List.Perm.cons x.2 ih))
        have hadd_eq : (List.ofFn addP0Fn ++ List.ofFn addP1Fn ++ List.ofFn addP2Fn).Perm
            ((S.addList.flatMap fun x => [x.1, x.2.1, x.2.2]).map (mapPort embOrig)) := by
          let mO : PortId q S.W → PortId q (S.W + L) := mapPort embOrig
          have h0 : List.ofFn addP0Fn = S.addList.map (fun x => mO x.1) :=
            List.ext_get (by simp) (by simp [addP0Fn, mO])
          have h1 : List.ofFn addP1Fn = S.addList.map (fun x => mO x.2.1) :=
            List.ext_get (by simp) (by simp [addP1Fn, mO])
          have h2 : List.ofFn addP2Fn = S.addList.map (fun x => mO x.2.2) :=
            List.ext_get (by simp) (by simp [addP2Fn, mO])
          rw [h0, h1, h2]; clear h0 h1 h2
          induction S.addList with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
            have hp1 : (mO x.1 :: xs.map (fun y => mO y.1) ++
                mO x.2.1 :: xs.map (fun y => mO y.2.1) ++
                mO x.2.2 :: xs.map (fun y => mO y.2.2)).Perm
                (mO x.1 :: mO x.2.1 :: mO x.2.2 ::
                  (xs.map (fun y => mO y.1) ++ xs.map (fun y => mO y.2.1) ++
                    xs.map (fun y => mO y.2.2))) := by
              refine List.Perm.cons _ ?_
              have hp_b : (xs.map (fun y => mO y.1) ++ mO x.2.1 :: (xs.map (fun y => mO y.2.1) ++
                  mO x.2.2 :: xs.map (fun y => mO y.2.2))).Perm
                  (mO x.2.1 :: (xs.map (fun y => mO y.1) ++ (xs.map (fun y => mO y.2.1) ++
                    mO x.2.2 :: xs.map (fun y => mO y.2.2)))) := List.perm_middle
              have hp_c : ((xs.map (fun y => mO y.1) ++ xs.map (fun y => mO y.2.1)) ++
                  mO x.2.2 :: xs.map (fun y => mO y.2.2)).Perm
                  (mO x.2.2 :: ((xs.map (fun y => mO y.1) ++ xs.map (fun y => mO y.2.1)) ++
                    xs.map (fun y => mO y.2.2))) := List.perm_middle
              simpa [List.append_assoc] using
                hp_b.trans (List.Perm.cons _ (by simpa [List.append_assoc] using hp_c))
            exact hp1.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ih)))
        have hor0_eq : List.ofFn orP0Fn = (S.orList.map fun x => x.1).map (mapPort embOrig) :=
          List.ext_get (by simp [L]) (by simp [orP0Fn])
        have hiff_split : (allIffs.flatMap fun x => [x.1, x.2]) =
            ((S.iffList.flatMap fun x => [x.1, x.2]).map (mapPort embOrig)) ++
            (fanoutIffs.flatMap fun x => [x.1, x.2]) := by
          simp only [allIffs, List.flatMap_append, List.flatMap_map, List.map_flatMap]; rfl
        simp only [List.map_append]; rw [hor0_eq]
        have hstep1 := hiff_eq.append_right (List.map (mapPort embOrig) (S.orList.map fun x => x.1))
        have hstep2 := (hstep1.append_right (List.ofFn orP1Fn)).append hadd_eq
        rw [hiff_split] at hstep2
        simp only [List.append_assoc] at hstep2 ⊢
        refine hstep2.trans (List.Perm.append_left _ ?_)
        set F := fanoutIffs.flatMap fun x => [x.1, x.2]
        set O0 := (S.orList.map fun x => x.1).map (mapPort embOrig)
        set O1 := List.ofFn orP1Fn
        set Ad := (S.addList.flatMap fun x => [x.1, x.2.1, x.2.2]).map (mapPort embOrig)
        have hp1 : (F ++ (O0 ++ (O1 ++ Ad))).Perm ((O0 ++ (O1 ++ Ad)) ++ F) := List.perm_append_comm
        have hp2 : ((O0 ++ (O1 ++ Ad)) ++ F).Perm (O0 ++ ((Ad ++ O1) ++ F)) := by
          rw [List.append_assoc]
          exact List.Perm.append_left O0 (List.perm_append_comm.append_right F)
        have hp3 : (O0 ++ ((Ad ++ O1) ++ F)).Perm (O0 ++ (Ad ++ (F ++ O1))) := by
          refine List.Perm.append_left O0 ?_; rw [List.append_assoc]
          exact List.Perm.append_left Ad List.perm_append_comm
        exact hp1.trans (hp2.trans hp3)
      rw [hperm_all.nodup_iff]
      have horP1_nd : (List.ofFn orP1Fn).Nodup := by
        rw [List.nodup_ofFn]; intro m₁ m₂ h
        have hv := congrArg Fin.val (PortId.wire.inj h).1
        exact Fin.ext (by dsimp at hv; omega)
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hmap_orig_nd, hfan_nd, ?_⟩, horP1_nd, ?_⟩
      · intro a ha b hb hab; subst hab
        obtain ⟨w, s, rfl⟩ := horig_lt a ha
        rcases hfan_mem _ hb with ⟨j, h⟩ | ⟨m, h | h⟩
        · cases h
        · have hv := congrArg Fin.val (PortId.wire.inj h).1; dsimp [embOrig] at hv; omega
        · have hv := congrArg Fin.val (PortId.wire.inj h).1; dsimp [embOrig] at hv; omega
      · intro a ha b hb hab; subst hab
        obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hb
        rcases List.mem_append.mp ha with h1a | h1b
        · obtain ⟨w, s, h⟩ := horig_lt _ h1a
          have hv := congrArg Fin.val (PortId.wire.inj h).1; dsimp [embOrig, orP1Fn] at hv; omega
        · rcases hfan_mem _ h1b with ⟨j, h⟩ | ⟨m', h | h⟩
          · cases h
          · have hs := congrArg Fin.val (PortId.wire.inj h).2; dsimp [orP1Fn] at hs; omega
          · have hs := congrArg Fin.val (PortId.wire.inj h).2; dsimp [orP1Fn] at hs; omega }

omit [NeZero (2 : K)] in
private lemma SubNet.toConstraintNet_sizes (S : SubNet K p q) :
    S.toConstraintNet.q = q ∧
    S.toConstraintNet.W = S.W + S.orList.length ∧
    S.toConstraintNet.I = S.iffList.length + S.orList.length ∧
    S.toConstraintNet.O = S.orList.length ∧
    S.toConstraintNet.A = S.addList.length := by
  have hfan_len : ((List.finRange q).flatMap fun j =>
      chainWires (W := S.W) (L := S.orList.length) (.sel j) (S.selOccs j)).length =
      S.orList.length := by
    rw [List.length_flatMap]
    simp_rw [chainWires_length]
    rw [← Fin.sum_univ_def]
    have hcard : ∀ j : Fin q, (S.selOccs j).length =
        (Finset.univ.filter fun m : Fin S.orList.length => (S.orList[m]).2 = j).card := fun j => by
      unfold SubNet.selOccs
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext m; simp
    simp_rw [hcard]
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin S.orList.length)))
      (t := (Finset.univ : Finset (Fin q)))
      (f := fun m : Fin S.orList.length => (S.orList[m]).2) (fun _ _ => Finset.mem_univ _)
    simpa using hpart.symm
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  change (S.iffList.map (fun x : PortId q S.W × PortId q S.W =>
      (mapPort embOrig x.1, mapPort embOrig x.2)) ++
    (List.finRange q).flatMap fun j =>
      chainWires (W := S.W) (L := S.orList.length) (.sel j) (S.selOccs j)).length = _
  rw [List.length_append, List.length_map, hfan_len]

omit [NeZero (2 : K)] in
private lemma SubNet.toConstraintNet_cw (S : SubNet K p q) :
    (∀ j : Fin S.toConstraintNet.q, ComputedWithin (S.toConstraintNet.selLoopWeight j) 1) ∧
    (∀ w : Fin S.toConstraintNet.W, ComputedWithin (S.toConstraintNet.wireWeight w) 1) := by
  refine ⟨fun j => (computedWithin_C _).mono (by omega), fun w => ?_⟩
  change ComputedWithin (if hw : w.val < S.W then S.wireWeight ⟨w.val, hw⟩ else 1) 1
  split_ifs
  · exact S.wireWeight_cw _
  · simpa using (computedWithin_C (K := K) (σ := Fin p) (1 : K)).mono (by omega)

/-- Exact evaluation of `S.toConstraintNet`: the bounded-cycle permanent (`c = 6`, target cycle
length `7 + 3 * k`) equals a nonzero field scalar times `∑_{e ∈ ⟨q, k⟩} S.evalRoot e true`. -/
private lemma SubNet.toConstraintNet_eval (S : SubNet K p q) (k : ℕ)
    {n : ℕ} (eVert : Fin n ≃ NetVert S.toConstraintNet.q S.toConstraintNet.W S.toConstraintNet.M) :
    let N := S.toConstraintNet
    let α : K := (4 : K) ^ N.I * (-8 : K) ^ N.A * (-2 : K) ^ N.O
    α ≠ 0 ∧
    aeval (fun idx : Fin (n * n) =>
        let rc := finProdFinEquiv.symm idx
        netMat N (eVert rc.1) (eVert rc.2))
      (boundedCyclePermPoly K 6 n (7 + 3 * k)) =
    C α * ∑ e ∈ weightKVectors q k, S.evalRoot e true := by
  classical
  let N := S.toConstraintNet
  set α : K := (4 : K) ^ N.I * (-8 : K) ^ N.A * (-2 : K) ^ N.O
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hm2 : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
  have hm8 : (-8 : K) ≠ 0 := by
    rw [show (-8 : K) = -((2 * 2) * 2) by norm_num]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 h2) h2)
  have hα : α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ h4) (pow_ne_zero _ hm8)) (pow_ne_zero _ hm2)
  refine ⟨hα, ?_⟩
  rw [aeval_boundedCyclePermPoly_netMat N k eVert]
  have hCα : C (σ := Fin p) (4 : K) ^ N.I * C (-8 : K) ^ N.A * C (-2 : K) ^ N.O = C α := by
    simp only [α, map_mul, map_pow]
  rw [hCα]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  -- Split `act : Fin (S.W + L) → Bool` into `a₀ : Fin S.W → Bool` and `af : Fin L → Bool`!
  let L := S.orList.length
  let hNW : N.W = S.W + L := rfl
  let eAct : ((Fin S.W → Bool) × (Fin L → Bool)) ≃ (Fin N.W → Bool) :=
    { toFun := fun p w => if hw : w.val < S.W then p.1 ⟨w.val, hw⟩
        else p.2 ⟨w.val - S.W, by have := w.isLt; omega⟩
      invFun := fun act =>
        (fun w => act ⟨w.val, by omega⟩, fun m => act ⟨S.W + m.val, by omega⟩)
      left_inv := fun ⟨a₀, af⟩ => Prod.ext (funext fun w => by simp [w.isLt]) (funext fun m => by
        have hnot : ¬ (S.W + m.val < S.W) := by omega
        simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega))
      right_inv := fun act => funext fun w => by
        by_cases hw : w.val < S.W
        · simp [hw]
        · simp only [hw, ↓reduceDIte]; exact congrArg act (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp eAct, Fintype.sum_prod_type]
  unfold SubNet.evalRoot
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  let afStar : Fin L → Bool := fun m => !(e (S.orList[m]).2)
  have hsat_iff : ∀ af : Fin L → Bool,
      N.Satisfies e (eAct (a₀, af)) ↔
      (af = afStar ∧ a₀ S.root = true ∧ S.Satisfies e a₀) := by
    intro af
    have hpt_wire : ∀ (w : Fin (S.W + L)) (s : Fin 3),
        N.portTraversed e (eAct (a₀, af)) (PortId.wire (q := q) w s) = !(eAct (a₀, af) w) :=
      fun _ _ => rfl
    have hpt_orig : ∀ pt : PortId q S.W, (∃ w s, pt = .wire w s) →
        N.portTraversed e (eAct (a₀, af)) (mapPort embOrig pt) = subPortVal a₀ pt := by
      rintro pt ⟨w, s, rfl⟩
      exact (hpt_wire (embOrig w) s).trans (by simp [embOrig, eAct, subPortVal, w.isLt])
    have hpt_fan : ∀ m : Fin L, ∀ s : Fin 3,
        N.portTraversed e (eAct (a₀, af))
          (PortId.wire (q := q) (W := S.W + L) ⟨S.W + m.val, by omega⟩ s) = !(af m) := by
      intro m s; have hnot : ¬ (S.W + m.val < S.W) := by omega
      refine (hpt_wire ⟨S.W + m.val, by omega⟩ s).trans ?_
      simp only [eAct, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    have hfz_iff : (∀ w : Fin N.W, N.forcedZero w = true → eAct (a₀, af) w = true) ↔
        a₀ S.root = true := by
      refine ⟨fun h => by
        simpa [eAct, S.root.isLt] using
          h ⟨S.root.val, by omega⟩ (by simp [N, SubNet.toConstraintNet]),
        fun h w hw => ?_⟩
      have hweq : w.val = S.root.val := by simpa [N, SubNet.toConstraintNet] using hw
      have hlt : w.val < S.W := by omega
      simp only [eAct, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
      have : (⟨w.val, hlt⟩ : Fin S.W) = S.root := Fin.ext hweq; rwa [this]
    have hiff_iff : (∀ r : Fin N.I, N.portTraversed e (eAct (a₀, af)) (N.iffP0 r) =
          N.portTraversed e (eAct (a₀, af)) (N.iffP1 r)) ↔
        ((∀ x ∈ S.iffList, subPortVal a₀ x.1 = subPortVal a₀ x.2) ∧ af = afStar) := by
      have hall_iff : (∀ r : Fin N.I, N.portTraversed e (eAct (a₀, af)) (N.iffP0 r) =
            N.portTraversed e (eAct (a₀, af)) (N.iffP1 r)) ↔
          (∀ x ∈ S.iffList.map (fun y => (mapPort embOrig y.1, mapPort embOrig y.2)),
              N.portTraversed e (eAct (a₀, af)) x.1 = N.portTraversed e (eAct (a₀, af)) x.2) ∧
          (∀ j : Fin q, ∀ x ∈ chainWires (W := S.W) (L := L) (.sel j) (S.selOccs j),
              N.portTraversed e (eAct (a₀, af)) x.1 = N.portTraversed e (eAct (a₀, af)) x.2) := by
        constructor
        · intro h
          let allIff := S.iffList.map (fun y => (mapPort embOrig y.1, mapPort embOrig y.2)) ++
            (List.finRange q).flatMap fun j => chainWires (W := S.W) (L := L) (.sel j) (S.selOccs j)
          have hmem_all : ∀ x ∈ allIff,
              N.portTraversed e (eAct (a₀, af)) x.1 = N.portTraversed e (eAct (a₀, af)) x.2 := by
            intro x hx; obtain ⟨r, hr⟩ := List.mem_iff_getElem.mp hx
            simpa [N, SubNet.toConstraintNet, allIff, hr.2] using h ⟨r, hr.1⟩
          exact ⟨fun x hx => hmem_all x (List.mem_append_left _ hx), fun j x hx =>
            hmem_all x (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hx⟩))⟩
        · rintro ⟨h1, h2⟩ r
          rcases List.mem_append.mp (List.getElem_mem r.isLt) with h1' | h2'
          · exact h1 _ h1'
          · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2'; exact h2 j _ hj
      rw [hall_iff]
      have h1_iff : (∀ x ∈ S.iffList.map (fun y => (mapPort embOrig y.1, mapPort embOrig y.2)),
            N.portTraversed e (eAct (a₀, af)) x.1 = N.portTraversed e (eAct (a₀, af)) x.2) ↔
          (∀ x ∈ S.iffList, subPortVal a₀ x.1 = subPortVal a₀ x.2) := by
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        refine forall₂_congr fun x hx => ?_
        have hx1 : ∃ w s, x.1 = .wire w s := S.ports_are_wire x.1
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨x, hx, by simp⟩)))
        have hx2 : ∃ w s, x.2 = .wire w s := S.ports_are_wire x.2
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨x, hx, by simp⟩)))
        exact Iff.of_eq (congrArg₂ Eq (hpt_orig x.1 hx1) (hpt_orig x.2 hx2))
      have h2_iff : (∀ j : Fin q, ∀ x ∈ chainWires (W := S.W) (L := L) (.sel j) (S.selOccs j),
            N.portTraversed e (eAct (a₀, af)) x.1 = N.portTraversed e (eAct (a₀, af)) x.2) ↔
          af = afStar := by
        have hch : ∀ j : Fin q, (∀ x ∈ chainWires (W := S.W) (L := L) (.sel j) (S.selOccs j),
            N.portTraversed e (eAct (a₀, af)) x.1 = N.portTraversed e (eAct (a₀, af)) x.2) ↔
            ∀ m ∈ S.selOccs j, (!(af m)) = e j := fun j => by
          let e' : Fin q → Bool := e
          let act' : Fin (S.W + L) → Bool := eAct (a₀, af)
          have h := chainWires_sat_iff (W := S.W) (L := L) e' act' (.sel j) (S.selOccs j)
          have hev : ∀ m : Fin L, act' ⟨S.W + m.val, by omega⟩ = af m := fun m => by
            have hnot : ¬ (S.W + m.val < S.W) := by omega
            have hfin : (⟨S.W + m.val - S.W, by omega⟩ : Fin L) = m := Fin.ext (by dsimp; omega)
            simp only [act', eAct, Equiv.coe_fn_mk, hnot, ↓reduceDIte, hfin]
          have hptE : ∀ pt : PortId q (S.W + L),
              N.portTraversed e (eAct (a₀, af)) pt =
              (match pt with | .sel j => e' j | .wire w _ => !(act' w)) :=
            fun pt => by cases pt <;> rfl
          refine ⟨fun h1 m hm => ?_, fun h1 x hx => ?_⟩
          · have h2 := h.mp (fun x hx => by
              have hEq := (hptE x.1).symm.trans ((h1 x hx).trans (hptE x.2))
              cases hx1 : x.1 <;> cases hx2 : x.2 <;> simpa [hx1, hx2] using hEq) m hm
            simpa [hev m] using h2
          · have h2 := h.mpr (fun m hm => by simpa [hev m] using h1 m hm) x hx
            refine (hptE x.1).trans (Eq.trans ?_ (hptE x.2).symm)
            cases hx1 : x.1 <;> cases hx2 : x.2 <;> simpa [hx1, hx2] using h2
        simp_rw [hch]
        constructor
        · intro h; funext m
          have hm : m ∈ S.selOccs (S.orList[m]).2 := by simp [SubNet.selOccs]
          have hEq := h (S.orList[m]).2 m hm
          dsimp only [afStar]; cases h1 : af m <;> cases h2 : e (S.orList[m]).2 <;> simp_all
        · rintro rfl j m hm
          simp only [SubNet.selOccs, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq] at hm
          dsimp only [afStar]; rw [Bool.not_not]; exact congrArg e hm
      rw [h1_iff, h2_iff]
    have hor_iff : af = afStar →
        ((∀ m : Fin N.O, (N.portTraversed e (eAct (a₀, af)) (N.orP0 m) ||
            N.portTraversed e (eAct (a₀, af)) (N.orP1 m)) = true) ↔
         (∀ x ∈ S.orList, (subPortVal a₀ x.1 || e x.2) = true)) := by
      rintro rfl
      have hpair : ∀ m : Fin N.O,
          N.portTraversed e (eAct (a₀, afStar)) (N.orP0 m) = subPortVal a₀ (S.orList[m.val]).1 ∧
          N.portTraversed e (eAct (a₀, afStar)) (N.orP1 m) = e (S.orList[m.val]).2 := fun m => by
        refine ⟨hpt_orig _ (S.ports_are_wire _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨S.orList[m.val], List.getElem_mem m.isLt, rfl⟩)))), ?_⟩
        have := hpt_fan m ⟨2, by omega⟩
        simpa [N, SubNet.toConstraintNet, afStar] using this
      constructor
      · intro h x hx; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
        have ⟨hp0, hp1⟩ := hpair ⟨m, hm⟩; have h1 := h ⟨m, hm⟩; rwa [hp0, hp1] at h1
      · intro h m; have ⟨hp0, hp1⟩ := hpair m; rw [hp0, hp1]; exact h _ (List.getElem_mem m.isLt)
    have hadd_iff : (∀ r : Fin N.A,
          (N.portTraversed e (eAct (a₀, af)) (N.addP1 r) = true ∧
            N.portTraversed e (eAct (a₀, af)) (N.addP0 r) = true ∧
            N.portTraversed e (eAct (a₀, af)) (N.addP2 r) = true) ∨
          (N.portTraversed e (eAct (a₀, af)) (N.addP1 r) = false ∧
            N.portTraversed e (eAct (a₀, af)) (N.addP0 r) = false ∧
            N.portTraversed e (eAct (a₀, af)) (N.addP2 r) = true) ∨
          (N.portTraversed e (eAct (a₀, af)) (N.addP1 r) = false ∧
            N.portTraversed e (eAct (a₀, af)) (N.addP0 r) = true ∧
            N.portTraversed e (eAct (a₀, af)) (N.addP2 r) = false)) ↔
        (∀ x ∈ S.addList,
          (subPortVal a₀ x.2.1 = true ∧ subPortVal a₀ x.1 = true ∧ subPortVal a₀ x.2.2 = true) ∨
          (subPortVal a₀ x.2.1 = false ∧ subPortVal a₀ x.1 = false ∧ subPortVal a₀ x.2.2 = true) ∨
          (subPortVal a₀ x.2.1 = false ∧ subPortVal a₀ x.1 = true ∧
            subPortVal a₀ x.2.2 = false)) := by
      have hconv : ∀ r : Fin N.A,
          N.portTraversed e (eAct (a₀, af)) (N.addP0 r) = subPortVal a₀ (S.addList[r.val]).1 ∧
          N.portTraversed e (eAct (a₀, af)) (N.addP1 r) = subPortVal a₀ (S.addList[r.val]).2.1 ∧
          N.portTraversed e (eAct (a₀, af)) (N.addP2 r) = subPortVal a₀ (S.addList[r.val]).2.2 := by
        intro r; have hm := List.getElem_mem r.isLt
        exact ⟨hpt_orig _ (S.ports_are_wire _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨S.addList[r.val], hm, List.mem_cons_self⟩))),
          hpt_orig _ (S.ports_are_wire _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨S.addList[r.val], hm,
              List.mem_cons_of_mem _ List.mem_cons_self⟩))),
          hpt_orig _ (S.ports_are_wire _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨S.addList[r.val], hm,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)))⟩
      constructor
      · intro h x hx; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨h0, h1, h2⟩ := hconv ⟨r, hr⟩; have hr' := h ⟨r, hr⟩; rwa [h0, h1, h2] at hr'
      · intro h r; obtain ⟨h0, h1, h2⟩ := hconv r; rw [h0, h1, h2]
        exact h _ (List.getElem_mem r.isLt)
    rw [ConstraintNet.satisfies_iff]; unfold SubNet.Satisfies
    constructor
    · rintro ⟨hfz, hI, hO, hA⟩
      obtain ⟨hI', rfl⟩ := hiff_iff.mp hI
      exact ⟨rfl, hfz_iff.mp hfz, hI', (hor_iff rfl).mp hO, hadd_iff.mp hA⟩
    · rintro ⟨rfl, hroot, hI', hO', hA'⟩
      exact ⟨hfz_iff.mpr hroot, hiff_iff.mpr ⟨hI', rfl⟩, (hor_iff rfl).mpr hO', hadd_iff.mpr hA'⟩
  rw [Finset.sum_eq_single afStar]
  · rw [if_congr (hsat_iff afStar) rfl rfl]
    simp only [true_and]
    by_cases hcond : a₀ S.root = true ∧ S.Satisfies e a₀
    · simp only [hcond]
      have hcancel :
          (∏ r : Fin N.O,
            if N.portTraversed e (eAct (a₀, afStar)) (N.orP1 r) then 1 else C (2 : K)) *
          (∏ j : Fin N.q, if e j then 1 else N.selLoopWeight j) = 1 := by
        have hpor : (∏ r : Fin N.O,
            if N.portTraversed e (eAct (a₀, afStar)) (N.orP1 r) then 1
            else C (σ := Fin p) (2 : K)) =
            ∏ j : Fin N.q, (if e j then 1 else C (σ := Fin p) (2 : K) ^ (S.selOccs j).length) := by
          have hterm : ∀ m : Fin L,
              (if N.portTraversed e (eAct (a₀, afStar)) (N.orP1 m) then 1
                else C (σ := Fin p) (2 : K)) =
              (if e (S.orList[m]).2 then 1 else C (σ := Fin p) (2 : K)) := fun m => by
            have hnot : ¬ (S.W + m.val < S.W) := by omega
            have htr : N.portTraversed e (eAct (a₀, afStar)) (N.orP1 m) = e (S.orList[m]).2 :=
              (ConstraintNet.portTraversed_wire N e (eAct (a₀, afStar))
                ⟨S.W + m.val, by omega⟩ ⟨2, by omega⟩).trans (by simp [eAct, hnot, afStar])
            rw [htr]
          change (∏ m : Fin L, _) = _; simp_rw [hterm]
          rw [← Finset.prod_fiberwise_of_maps_to (g := fun m : Fin L => (S.orList[m]).2)
            (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hcard : (Finset.univ.filter fun m : Fin L => (S.orList[m]).2 = j).card =
              (S.selOccs j).length := by
            unfold SubNet.selOccs
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange L).filter _)]
            congr 1; ext m; simp
          have hconst : ∀ m ∈ Finset.univ.filter (fun m : Fin L => (S.orList[m]).2 = j),
              (if e (S.orList[m]).2 = true then (1 : MvPolynomial (Fin p) K) else C (2 : K)) =
              (if e j = true then 1 else C (2 : K)) := fun m hm => by
            rw [(Finset.mem_filter.mp hm).2]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard]; cases e j <;> simp
        rw [hpor, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j _ => ?_
        cases e j
        · simp only [Bool.false_eq_true, ↓reduceIte, N, SubNet.toConstraintNet]
          rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ h2, one_pow, map_one]
        · simp
      have hwire : (∏ w : Fin N.W, if eAct (a₀, afStar) w then N.wireWeight w else 1) =
          ∏ w : Fin S.W, if a₀ w then S.wireWeight w else 1 := by
        change (∏ w : Fin (S.W + L), _) = _
        rw [← Equiv.prod_comp (finSumFinEquiv (m := S.W) (n := L)), Fintype.prod_sum_type]
        have h1 : (∏ w : Fin S.W, if eAct (a₀, afStar) (finSumFinEquiv (Sum.inl w)) then
            N.wireWeight (finSumFinEquiv (Sum.inl w)) else 1) =
            ∏ w : Fin S.W, if a₀ w then S.wireWeight w else 1 := Finset.prod_congr rfl fun w _ => by
          have he : eAct (a₀, afStar) (finSumFinEquiv (Sum.inl w)) = a₀ w := by
            dsimp only [eAct, Equiv.coe_fn_mk, finSumFinEquiv]; simp [w.isLt]
          rw [he]; simp [finSumFinEquiv, N, SubNet.toConstraintNet, w.isLt]
        have h2' : (∏ m : Fin L, if eAct (a₀, afStar) (finSumFinEquiv (Sum.inr m)) then
            N.wireWeight (finSumFinEquiv (Sum.inr m)) else 1) = 1 :=
          Finset.prod_eq_one fun m _ => by
            simp [finSumFinEquiv, N, SubNet.toConstraintNet, show ¬ (S.W + m.val < S.W) by omega]
        rw [h1, h2', mul_one]
      rw [hcancel, one_mul, hwire]
    · simp [hcond]
  · intro af _ hne; split_ifs with h; · exact absurd ((hsat_iff af).mp h).1 hne
    · rfl
  · exact fun h => absurd (Finset.mem_univ afStar) h

end SubNetToConstraintNet

/-! ### Formula Size Bound & Main Theorem 8.3 -/

section BoundedCyclePermTheorem83

variable {K : Type*} [Field K] [NeZero (2 : K)]

omit [Field K] [NeZero (2 : K)] in
private lemma circuit_fanInAtMost_unboundedSize_bc {m k B : ℕ}
    (c : Circuit (unboundedArithSignature K) m k) (hB : unboundedSize c ≤ B) : c.FanInAtMost B := by
  have hprog : ∀ {g : ℕ} (prog : Program (unboundedArithSignature K) m g),
      (∑ idx : Fin g, ((prog.lines idx).op.arity + 1)) ≤ B → prog.FanInAtMost B := by
    intro g prog; induction prog with
    | empty => intro _; trivial
    | gate prog line ih =>
      intro hle; rw [Fin.sum_univ_castSucc] at hle
      simp only [Program.lines_gate_castSucc, Program.lines_gate_last] at hle
      refine ⟨ih (Nat.le_trans (Nat.le_add_right _ _) hle), ?_⟩
      have h1 : line.op.arity + 1 ≤ B := Nat.le_trans (Nat.le_add_left _ _) hle
      change line.op.arity ≤ B; omega
  exact hprog c.program hB

/-- Any weight-`k` Boolean-sum family defined by constant-depth polynomial-size unbounded fan-in
circuits fpt-c-reduces to `boundedCyclePermFamily K 6` (with a single oracle call `T = 1`!). -/
private theorem weightKSumFamily_isFptCReduction_boundedCyclePerm
    {p q : ℕ → ℕ} {d : ℕ} (c : (n : ℕ) → Circuit (unboundedArithSignature K) (p n + q n) 1)
    (hq : PolynomiallyBounded q) (hsize : PolynomiallyBounded fun n => unboundedSize (c n))
    (hdepth : ∀ n, (c n).depth ≤ d) :
    IsFptCReduction (weightKSumFamily p q fun n => unboundedPolynomial (c n) 0)
      (boundedCyclePermFamily K 6) := by
  classical
  have hbcVars : PolynomiallyBounded (boundedCyclePermFamily K 6).vars :=
    PolynomiallyBounded.id.mul PolynomiallyBounded.id
  let qBound : ℕ → ℕ := fun n => 88 * (unboundedSize (c n) + 2) ^ d + 3 * q n + 7
  have hqBound : PolynomiallyBounded qBound :=
    (((PolynomiallyBounded.const 88).mul ((hsize.add (PolynomiallyBounded.const 2)).pow d)).add
      ((PolynomiallyBounded.const 3).mul hq)).add (PolynomiallyBounded.const 7)
  refine isFptCReduction_of_linearComb hbcVars qBound (fun _ => 1) (fun k => 7 + 3 * k) hqBound
    (fun _ _ => 1) (fun _ _ => 1) (FptBounded.const 1) (FptBounded.const 1) fun n k => ?_
  let F : Formula (unboundedArithSignature K) (p n + q n) := (c n).toFormula 0
  have hFpoly : formulaPolyBC F = unboundedPolynomial (c n) 0 :=
    (c n).eval_toFormula 0 (unboundedArithInterpWith C) X
  have hCfan : (c n).FanInAtMost (unboundedSize (c n) + 2) :=
    circuit_fanInAtMost_unboundedSize_bc (c n) (by omega)
  have hFsize : F.size + F.leafSize ≤ 2 * (unboundedSize (c n) + 2) ^ d := by
    have h1 := ((c n).size_toFormula_lt 0 hCfan (by omega)).le.trans
      (Nat.pow_le_pow_right (by omega) (hdepth n))
    have h2 := (Formula.leafSize_le_pow_depth ((c n).fanInAtMost_toFormula 0 hCfan)).trans
      (Nat.pow_le_pow_right (by omega) (((c n).depth_toFormula_le 0).trans (hdepth n)))
    dsimp only [F]; omega
  let S := compileFormula F; let N := S.toConstraintNet
  let nVert := Fintype.card (NetVert N.q N.W N.M)
  let eVert : Fin nVert ≃ NetVert N.q N.W N.M := (Fintype.equivFin _).symm
  have hNVert_le : nVert ≤ qBound n * 1 := by
    have hcard := card_netVert N.q N.W N.M
    obtain ⟨hqN, hWN, hIN, hON, hAN⟩ := S.toConstraintNet_sizes
    obtain ⟨hSW, hSI, hSO, hSA⟩ := compileFormula_size_bounds F
    have hMN : N.M = N.I + N.O + 2 * N.A := rfl
    dsimp only [N, S, qBound, nVert] at hcard hqN hWN hIN hON hAN hMN ⊢; omega
  obtain ⟨hα_ne, hEval⟩ := S.toConstraintNet_eval k eVert
  set α : K := (4 : K) ^ N.I * (-8 : K) ^ N.A * (-2 : K) ^ N.O
  let hSub : Fin (nVert * nVert) → MvPolynomial (Fin (p n)) K := fun idx =>
    let rc := finProdFinEquiv.symm idx; netMat N (eVert rc.1) (eVert rc.2)
  have hCW : ∀ j : Fin (nVert * nVert),
      ∃ circ : Circuit (arithSignature K) (p n) 1, circ.polynomial 0 = hSub j ∧ circ.size ≤ 1 := by
    intro j; obtain ⟨_, x, circ, hsz, hc⟩ :=
      computedWithin_netMat N S.toConstraintNet_cw.1 S.toConstraintNet_cw.2 _ _
    exact ⟨circ.mapInputs x,
      by rw [Circuit.polynomial, Circuit.eval_mapInputs, ← Circuit.rename_polynomial, hc],
      (Nat.le_add_left _ _).trans hsz⟩
  refine ⟨1, le_rfl, fun _ => α⁻¹, fun _ => nVert, fun _ => 7 + 3 * k,
    fun _ => hSub, fun _ => hNVert_le, fun _ => le_rfl, fun _ => hCW, ?_⟩
  change weightKBooleanSum (q n) k (unboundedPolynomial (c n) 0) =
    ∑ _ : Fin 1, C (σ := Fin (p n)) (α⁻¹) * aeval hSub (boundedCyclePermPoly K 6 nVert (7 + 3 * k))
  rw [Fin.sum_univ_one, hEval, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hα_ne, map_one, one_mul,
    ← hFpoly]
  exact Finset.sum_congr rfl fun e _ => (compileFormula_eval F e).2.symm

/-- **Theorem 8.3 (Explicit Constant `c = 6`)**: Over every field `K` of characteristic `≠ 2`,
the bounded-cycle `k`-permanent family `(per_{≤ 6, n, k})` is `VW[t]`-hard under fpt-c-reductions
for every `t : ℕ`. -/
theorem boundedCyclePermFamily_six_isVWHardC (t : ℕ) :
    IsVWHardC t (boundedCyclePermFamily K 6) := by
  intro g hg; obtain ⟨_, p, q, d, c, hp, hq, hsize, _, hdepth, _, hsubst⟩ := hg
  exact (hsubst.to_isFptCReduction hp).trans
    (weightKSumFamily_isFptCReduction_boundedCyclePerm c hq hsize hdepth)

/-- **Theorem 8.3 (Existential Statement)**: Over every field `K` of characteristic `≠ 2`, there
exists a constant `c ≥ 3` (namely `c = 6`) such that `(per_{≤ c, n, k})` is `VW[t]`-hard under
fpt-c-reductions for every `t : ℕ`. -/
theorem exists_boundedCyclePermFamily_isVWHardC (t : ℕ) :
    ∃ c ≥ 3, IsVWHardC t (boundedCyclePermFamily K c) :=
  ⟨6, by omega, boundedCyclePermFamily_six_isVWHardC t⟩
end BoundedCyclePermTheorem83
end
end Papers.lipics_ipec_2019_3
