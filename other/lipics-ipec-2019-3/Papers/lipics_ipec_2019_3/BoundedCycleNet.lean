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

public import Papers.lipics_ipec_2019_3.BoundedCycleGadgets
public import Papers.lipics_ipec_2019_3.OracleLinearComb
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Section 8.2 (Part 2a): Constraint Networks & External Permutation Characterization

Defines the constraint-network directed graph `netMat N` and proves `sum_external_net`, which
characterizes the bounded-cycle permanent sum on the external vertices remaining after removing
all coupler blocks via `sum_boundedCycles_couplerBlocks`.
-/

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

public section

/-! ### Vertex and Port Types -/

/-- Port identifiers in a constraint network: one port per selector variable `j : Fin q` and
three ports per wire `w : Fin W`. -/
inductive PortId (q W : ℕ) : Type
  | sel (j : Fin q)
  | wire (w : Fin W) (s : Fin 3)
  deriving DecidableEq

/-- Equivalence between `PortId q W` and `Fin q ⊕ (Fin W × Fin 3)`. -/
@[expose] def portIdEquiv (q W : ℕ) : PortId q W ≃ Fin q ⊕ (Fin W × Fin 3) where
  toFun
    | .sel j => Sum.inl j
    | .wire w s => Sum.inr (w, s)
  invFun
    | Sum.inl j => .sel j
    | Sum.inr (w, s) => .wire w s
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with j | ⟨w, s⟩ <;> rfl

instance instFintypePortId (q W : ℕ) : Fintype (PortId q W) :=
  Fintype.ofEquiv _ (portIdEquiv q W).symm

/-- Vertices of the constraint-network directed graph with `q` selectors, `W` wires, and `M`
coupler blocks. -/
inductive NetVert (q W M : ℕ) : Type
  | anchor (r : Fin 7)
  | selIn (j : Fin q)
  | selOut (j : Fin q)
  | wireNode (w : Fin W) (s : Fin 3)
  | port (pt : PortId q W)
  | blockU (i : Fin M)
  | blockV (i : Fin M)
  deriving DecidableEq

/-- Equivalence decomposing `NetVert q W M` into a finite sum of `Fin` types. -/
@[expose] def netVertEquiv (q W M : ℕ) :
    NetVert q W M ≃
      Fin 7 ⊕ Fin q ⊕ Fin q ⊕ (Fin W × Fin 3) ⊕ PortId q W ⊕ Fin M ⊕ Fin M where
  toFun
    | .anchor r => Sum.inl r
    | .selIn j => Sum.inr (Sum.inl j)
    | .selOut j => Sum.inr (Sum.inr (Sum.inl j))
    | .wireNode w s => Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, s))))
    | .port pt => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pt))))
    | .blockU i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    | .blockV i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
  invFun
    | Sum.inl r => .anchor r
    | Sum.inr (Sum.inl j) => .selIn j
    | Sum.inr (Sum.inr (Sum.inl j)) => .selOut j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, s)))) => .wireNode w s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pt)))) => .port pt
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => .blockU i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) => .blockV i
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with r | j | j | ⟨w, s⟩ | pt | i | i <;> rfl

instance instFintypeNetVert (q W M : ℕ) : Fintype (NetVert q W M) :=
  Fintype.ofEquiv _ (netVertEquiv q W M).symm

theorem card_netVert (q W M : ℕ) :
    Fintype.card (NetVert q W M) = 7 + 3 * q + 6 * W + 2 * M := by
  have hP : Fintype.card (PortId q W) = q + 3 * W := by
    rw [Fintype.card_congr (portIdEquiv q W)]
    simp [Fintype.card_sum, Fintype.card_prod]
    omega
  rw [Fintype.card_congr (netVertEquiv q W M)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hP]
  omega

/-! ### Constraint Network Specification -/

/-- A constraint network over `MvPolynomial (Fin p) K` with `q` selector variables, `W` wires,
`I` equality (`M_iff`) gadgets, `O` disjunction (`M_or`) gadgets, and `A` addition (`M_add`)
gadgets attached to pairwise distinct ports. -/
structure ConstraintNet (K : Type*) [CommRing K] (p : ℕ) where
  /-- Number of selector variables `Y_0, …, Y_{q-1}`. -/
  q : ℕ
  /-- Number of internal Boolean wires. -/
  W : ℕ
  /-- Number of equality (`M_iff`) constraint gadgets. -/
  I : ℕ
  /-- Number of disjunction (`M_or`) constraint gadgets. -/
  O : ℕ
  /-- Number of addition (`M_add`) constraint gadgets. -/
  A : ℕ
  /-- Self-loop weight on selector `j` (cancelling `M_or` fan-out factors of `2`). -/
  selLoopWeight : Fin q → MvPolynomial (Fin p) K
  /-- Multiplicative polynomial weight carried when wire `w` is active. -/
  wireWeight : Fin W → MvPolynomial (Fin p) K
  /-- Indicator forcing wire `w` to be active (`true`) in every satisfying assignment. -/
  forcedZero : Fin W → Bool
  /-- First port of the `r`-th `M_iff` gadget. -/
  iffP0 : Fin I → PortId q W
  /-- Second port of the `r`-th `M_iff` gadget. -/
  iffP1 : Fin I → PortId q W
  /-- First port of the `r`-th `M_or` gadget. -/
  orP0 : Fin O → PortId q W
  /-- Second port of the `r`-th `M_or` gadget. -/
  orP1 : Fin O → PortId q W
  /-- Output port (`p_0`) of the `r`-th `M_add` gadget. -/
  addP0 : Fin A → PortId q W
  /-- First input port (`p_1`) of the `r`-th `M_add` gadget. -/
  addP1 : Fin A → PortId q W
  /-- Second input port (`p_2`) of the `r`-th `M_add` gadget. -/
  addP2 : Fin A → PortId q W
  /-- All gadget-attached ports are pairwise distinct. -/
  ports_nodup :
    (List.ofFn iffP0 ++ List.ofFn iffP1 ++ List.ofFn orP0 ++ List.ofFn orP1 ++
      List.ofFn addP0 ++ List.ofFn addP1 ++ List.ofFn addP2).Nodup

variable {K : Type*} [CommRing K] {p : ℕ}

/-- Total number of 2-vertex coupler blocks in `N`. -/
@[expose] def ConstraintNet.M (N : ConstraintNet K p) : ℕ := N.I + N.O + 2 * N.A

/-- Equivalence classifying each coupler block index `i : Fin N.M`. -/
@[expose] def ConstraintNet.blockEquiv (N : ConstraintNet K p) :
    Fin N.M ≃ Fin N.I ⊕ Fin N.O ⊕ (Fin N.A × Bool) :=
  let eBool : Fin 2 ≃ Bool :=
    { toFun := fun x => decide (x.val = 1)
      invFun := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Fin.ext; dsimp only; split_ifs with h <;> simp at h ⊢ <;> omega
      right_inv := fun b => by cases b <;> rfl }
  ((finSumFinEquiv (m := N.I + N.O) (n := 2 * N.A)).symm.trans <|
    Equiv.sumCongr (finSumFinEquiv (m := N.I) (n := N.O)).symm <|
      (finCongr (mul_comm 2 N.A)).trans <|
        (finProdFinEquiv (m := N.A) (n := 2)).symm.trans <|
          Equiv.prodCongr (Equiv.refl (Fin N.A)) eBool).trans (Equiv.sumAssoc _ _ _)

/-- First endpoint port of coupler block `i : Fin N.M`. -/
@[expose] def ConstraintNet.blockP (N : ConstraintNet K p) (i : Fin N.M) : PortId N.q N.W :=
  match N.blockEquiv i with
  | Sum.inl r => N.iffP0 r
  | Sum.inr (Sum.inl r) => N.orP0 r
  | Sum.inr (Sum.inr (r, false)) => N.addP0 r
  | Sum.inr (Sum.inr (r, true)) => N.addP1 r

theorem ConstraintNet.blockP_eq (N : ConstraintNet K p) (i : Fin N.M) :
    N.blockP i = match N.blockEquiv i with
      | Sum.inl r => N.iffP0 r
      | Sum.inr (Sum.inl r) => N.orP0 r
      | Sum.inr (Sum.inr (r, false)) => N.addP0 r
      | Sum.inr (Sum.inr (r, true)) => N.addP1 r := rfl

/-- Second endpoint port of coupler block `i : Fin N.M`. -/
@[expose] def ConstraintNet.blockQ (N : ConstraintNet K p) (i : Fin N.M) : PortId N.q N.W :=
  match N.blockEquiv i with
  | Sum.inl r => N.iffP1 r
  | Sum.inr (Sum.inl r) => N.orP1 r
  | Sum.inr (Sum.inr (r, false)) => N.addP1 r
  | Sum.inr (Sum.inr (r, true)) => N.addP2 r

theorem ConstraintNet.blockQ_eq (N : ConstraintNet K p) (i : Fin N.M) :
    N.blockQ i = match N.blockEquiv i with
      | Sum.inl r => N.iffP1 r
      | Sum.inr (Sum.inl r) => N.orP1 r
      | Sum.inr (Sum.inr (r, false)) => N.addP1 r
      | Sum.inr (Sum.inr (r, true)) => N.addP2 r := rfl

/-- Self-loop weight on port `pt`. -/
@[expose] noncomputable def ConstraintNet.portDiag (N : ConstraintNet K p)
    (pt : PortId N.q N.W) : MvPolynomial (Fin p) K := by
  classical
  exact
    if (∃ r : Fin N.I, N.iffP0 r = pt ∨ N.iffP1 r = pt) ∨
       (∃ r : Fin N.A, N.addP0 r = pt ∨ N.addP1 r = pt ∨ N.addP2 r = pt) then 0
    else if ∃ r : Fin N.O, N.orP1 r = pt then C 2
    else 1

theorem ConstraintNet.portDiag_eq (N : ConstraintNet K p) (pt : PortId N.q N.W) :
    N.portDiag pt = by
      classical
      exact
        if (∃ r : Fin N.I, N.iffP0 r = pt ∨ N.iffP1 r = pt) ∨
           (∃ r : Fin N.A, N.addP0 r = pt ∨ N.addP1 r = pt ∨ N.addP2 r = pt) then 0
        else if ∃ r : Fin N.O, N.orP1 r = pt then C 2
        else 1 := rfl

/-- Exit-edge multiplier on port `pt` (`-2` on `iffP0` and `addP1`, `1` elsewhere). -/
@[expose] noncomputable def ConstraintNet.portExitScale (N : ConstraintNet K p)
    (pt : PortId N.q N.W) : MvPolynomial (Fin p) K := by
  classical
  exact
    if (∃ r : Fin N.I, N.iffP0 r = pt) ∨ (∃ r : Fin N.A, N.addP1 r = pt) then C (-2)
    else 1

theorem ConstraintNet.portExitScale_eq (N : ConstraintNet K p) (pt : PortId N.q N.W) :
    N.portExitScale pt = by
      classical
      exact
        if (∃ r : Fin N.I, N.iffP0 r = pt) ∨ (∃ r : Fin N.A, N.addP1 r = pt) then C (-2)
        else 1 := rfl

/-- Next index modulo 3. -/
@[expose] def nextFin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

/-- Weighted directed adjacency matrix of the constraint network `N`. -/
@[expose] noncomputable def netMat (N : ConstraintNet K p) :
    NetVert N.q N.W N.M → NetVert N.q N.W N.M → MvPolynomial (Fin p) K
  | .anchor r, .anchor r' =>
      if r.val + 1 = r'.val ∨ (r.val = 6 ∧ r'.val = 0) then 1 else 0
  | .anchor r, .selIn _ =>
      if r.val = 6 then 1 else 0
  | .selIn j, .selIn j' =>
      if j = j' then N.selLoopWeight j else 0
  | .selIn j, .port (.sel j') =>
      if j = j' then 1 else 0
  | .selOut j, .selOut j' =>
      if j = j' then 1 else 0
  | .selOut j, .selIn j' =>
      if j.val < j'.val then 1 else 0
  | .selOut _, .anchor r =>
      if r.val = 0 then 1 else 0
  | .wireNode w s, .wireNode w' s' =>
      if w = w' ∧ s = s' then (if s.val = 0 then N.wireWeight w else 1) else 0
  | .wireNode w s, .port (.wire w' s') =>
      if N.forcedZero w = false ∧ w = w' ∧ s = s' then 1 else 0
  | .port pt, .port pt' =>
      if pt = pt' then N.portDiag pt else 0
  | .port (.sel j), .selOut j' =>
      if j = j' then N.portExitScale (.sel j) else 0
  | .port (.wire w s), .wireNode w' s' =>
      if N.forcedZero w = false ∧ w = w' ∧ nextFin3 s = s' then
        N.portExitScale (.wire w s)
      else 0
  | .port pt, .blockU i =>
      if pt = N.blockP i ∨ pt = N.blockQ i then 1 else 0
  | .port pt, .blockV i =>
      if pt = N.blockP i ∨ pt = N.blockQ i then 1 else 0
  | .blockU i, .blockU j => if i = j then 1 else 0
  | .blockU i, .blockV j => if i = j then 1 else 0
  | .blockV i, .blockU j => if i = j then -1 else 0
  | .blockV i, .blockV j => if i = j then -1 else 0
  | .blockU i, .port pt =>
      if pt = N.blockP i ∨ pt = N.blockQ i then 1 else 0
  | .blockV i, .port pt =>
      if pt = N.blockP i ∨ pt = N.blockQ i then 1 else 0
  | _, _ => 0

theorem netMat_anchor_lt_ne_zero (N : ConstraintNet K p) {r : Fin 7} (hr : r.val < 6)
    {y : NetVert N.q N.W N.M} (h0 : netMat N (.anchor r) y ≠ 0) :
    y = .anchor ⟨r.val + 1, by omega⟩ := by
  cases y with
  | anchor r' =>
    simp only [netMat] at h0
    have : r.val + 1 = r'.val ∨ (r.val = 6 ∧ r'.val = 0) := by
      by_contra hc; simp only [hc, ↓reduceIte] at h0; exact h0 rfl
    exact congrArg NetVert.anchor (Fin.ext (by dsimp; omega))
  | selIn _ => simp [netMat, show r.val ≠ 6 by omega] at h0
  | _ => simp [netMat] at h0

theorem netMat_anchor6_ne_zero (N : ConstraintNet K p) {y : NetVert N.q N.W N.M}
    (h0 : netMat N (.anchor ⟨6, by omega⟩) y ≠ 0) :
    y = .anchor ⟨0, by omega⟩ ∨ ∃ j : Fin N.q, y = .selIn j := by
  cases y with
  | anchor r' =>
    simp only [netMat] at h0
    split_ifs at h0 with hc
    · exact Or.inl (congrArg NetVert.anchor (Fin.ext (by dsimp at hc ⊢; omega)))
    · exact absurd rfl h0
  | selIn j => exact Or.inr ⟨j, rfl⟩
  | _ => simp [netMat] at h0

theorem netMat_selIn_ne_zero (N : ConstraintNet K p) (j : Fin N.q) {y : NetVert N.q N.W N.M}
    (h0 : netMat N (.selIn j) y ≠ 0) :
    y = .selIn j ∨ y = .port (.sel j) := by
  cases y with
  | selIn j' =>
    simp only [netMat] at h0
    have : j = j' := by by_contra hc; simp [hc] at h0
    exact Or.inl (congrArg NetVert.selIn this.symm)
  | port pt =>
    cases pt with
    | sel j' =>
      simp only [netMat] at h0
      have : j = j' := by by_contra hc; simp [hc] at h0
      exact Or.inr (by subst this; rfl)
    | wire _ _ => simp [netMat] at h0
  | _ => simp [netMat] at h0

theorem netMat_port_sel_ne_zero (N : ConstraintNet K p) (j : Fin N.q) {y : NetVert N.q N.W N.M}
    (h0 : netMat N (.port (.sel j)) y ≠ 0)
    (hnbU : ∀ i, y ≠ .blockU i) (hnbV : ∀ i, y ≠ .blockV i) :
    y = .port (.sel j) ∨ y = .selOut j := by
  cases y with
  | port pt' =>
    simp only [netMat] at h0
    have : PortId.sel j = pt' := by by_contra hc; simp [hc] at h0
    exact Or.inl (congrArg NetVert.port this.symm)
  | selOut j' =>
    simp only [netMat] at h0
    have : j = j' := by by_contra hc; simp [hc] at h0
    exact Or.inr (congrArg NetVert.selOut this.symm)
  | blockU i => exact absurd rfl (hnbU i)
  | blockV i => exact absurd rfl (hnbV i)
  | _ => simp [netMat] at h0

theorem netMat_selOut_ne_zero (N : ConstraintNet K p) (j : Fin N.q) {y : NetVert N.q N.W N.M}
    (h0 : netMat N (.selOut j) y ≠ 0) :
    y = .selOut j ∨ y = .anchor ⟨0, by omega⟩ ∨ ∃ j' : Fin N.q, j.val < j'.val ∧ y = .selIn j' := by
  cases y with
  | selOut j' =>
    simp only [netMat] at h0
    have : j = j' := by by_contra hc; simp [hc] at h0
    exact Or.inl (congrArg NetVert.selOut this.symm)
  | anchor r =>
    simp only [netMat] at h0
    have : r.val = 0 := by by_contra hc; simp [hc] at h0
    exact Or.inr (Or.inl (congrArg NetVert.anchor (Fin.ext this)))
  | selIn j' =>
    simp only [netMat] at h0
    have : j.val < j'.val := by by_contra hc; simp [hc] at h0
    exact Or.inr (Or.inr ⟨j', this, rfl⟩)
  | _ => simp [netMat] at h0

theorem netMat_wireNode_ne_zero (N : ConstraintNet K p) (w : Fin N.W) (s : Fin 3)
    {y : NetVert N.q N.W N.M} (h0 : netMat N (.wireNode w s) y ≠ 0) :
    y = .wireNode w s ∨ (N.forcedZero w = false ∧ y = .port (.wire w s)) := by
  cases y with
  | wireNode w' s' =>
    simp only [netMat] at h0
    have hcond : w = w' ∧ s = s' := by by_contra hc; simp [hc] at h0
    exact Or.inl (by rw [hcond.1, hcond.2])
  | port pt =>
    cases pt with
    | wire w' s' =>
      simp only [netMat] at h0
      have hcond : N.forcedZero w = false ∧ w = w' ∧ s = s' := by
        by_contra hc; simp [hc] at h0
      exact Or.inr ⟨hcond.1, by rw [hcond.2.1, hcond.2.2]⟩
    | sel _ => simp [netMat] at h0
  | _ => simp [netMat] at h0

theorem netMat_port_wire_ne_zero (N : ConstraintNet K p) (w : Fin N.W) (s : Fin 3)
    {y : NetVert N.q N.W N.M} (h0 : netMat N (.port (.wire w s)) y ≠ 0)
    (hnbU : ∀ i, y ≠ .blockU i) (hnbV : ∀ i, y ≠ .blockV i) :
    y = .port (.wire w s) ∨ (N.forcedZero w = false ∧ y = .wireNode w (nextFin3 s)) := by
  cases y with
  | port pt' =>
    simp only [netMat] at h0
    have : PortId.wire w s = pt' := by by_contra hc; simp [hc] at h0
    exact Or.inl (congrArg NetVert.port this.symm)
  | wireNode w' s' =>
    simp only [netMat] at h0
    have hcond : N.forcedZero w = false ∧ w = w' ∧ nextFin3 s = s' := by
      by_contra hc; simp [hc] at h0
    exact Or.inr ⟨hcond.1, by rw [hcond.2.1, hcond.2.2]⟩
  | blockU i => exact absurd rfl (hnbU i)
  | blockV i => exact absurd rfl (hnbV i)
  | _ => simp [netMat] at h0

theorem netMat_to_port_sel_ne_zero (N : ConstraintNet K p) (j : Fin N.q)
    {x : NetVert N.q N.W N.M} (h0 : netMat N x (.port (.sel j)) ≠ 0)
    (hnbU : ∀ i, x ≠ .blockU i) (hnbV : ∀ i, x ≠ .blockV i) :
    x = .selIn j ∨ x = .port (.sel j) := by
  cases x with
  | selIn j' =>
    simp only [netMat] at h0
    have : j' = j := by by_contra hc; simp [hc] at h0
    exact Or.inl (congrArg NetVert.selIn this)
  | port pt' =>
    simp only [netMat] at h0
    have : pt' = .sel j := by by_contra hc; simp [hc] at h0
    exact Or.inr (congrArg NetVert.port this)
  | blockU i => exact absurd rfl (hnbU i)
  | blockV i => exact absurd rfl (hnbV i)
  | _ => simp [netMat] at h0

theorem netMat_to_selOut_ne_zero (N : ConstraintNet K p) (j : Fin N.q)
    {x : NetVert N.q N.W N.M} (h0 : netMat N x (.selOut j) ≠ 0) :
    x = .selOut j ∨ x = .port (.sel j) := by
  cases x with
  | selOut j' =>
    simp only [netMat] at h0
    have : j' = j := by by_contra hc; simp [hc] at h0
    exact Or.inl (congrArg NetVert.selOut this)
  | port pt =>
    cases pt with
    | sel j' =>
      simp only [netMat] at h0
      have : j' = j := by by_contra hc; simp [hc] at h0
      exact Or.inr (by subst this; rfl)
    | wire _ _ => simp [netMat] at h0
  | _ => simp [netMat] at h0

theorem netMat_to_selIn_ne_zero (N : ConstraintNet K p) (j : Fin N.q)
    {x : NetVert N.q N.W N.M} (h0 : netMat N x (.selIn j) ≠ 0) :
    x = .anchor ⟨6, by omega⟩ ∨ x = .selIn j ∨
      ∃ j' : Fin N.q, j'.val < j.val ∧ x = .selOut j' := by
  cases x with
  | anchor r =>
    simp only [netMat] at h0
    have : r.val = 6 := by by_contra hc; simp [hc] at h0
    exact Or.inl (congrArg NetVert.anchor (Fin.ext this))
  | selIn j' =>
    simp only [netMat] at h0
    have : j' = j := by by_contra hc; simp [hc] at h0
    exact Or.inr (Or.inl (congrArg NetVert.selIn this))
  | selOut j' =>
    simp only [netMat] at h0
    have : j'.val < j.val := by by_contra hc; simp [hc] at h0
    exact Or.inr (Or.inr ⟨j', this, rfl⟩)
  | _ => simp [netMat] at h0

/-- Every entry of `netMat N` has complexity `≤ 1` whenever the selector loop weights and wire
weights do. -/
theorem computedWithin_netMat (N : ConstraintNet K p)
    (hsel : ∀ j : Fin N.q, ComputedWithin (N.selLoopWeight j) 1)
    (hw : ∀ w : Fin N.W, ComputedWithin (N.wireWeight w) 1)
    (x y : NetVert N.q N.W N.M) :
    ComputedWithin (netMat N x y) 1 := by
  have hC : ∀ a : K, ComputedWithin (C (σ := Fin p) a) 1 := fun a =>
    (computedWithin_C (K := K) (σ := Fin p) a).mono (by omega)
  have h0 : ComputedWithin (0 : MvPolynomial (Fin p) K) 1 := by simpa using hC 0
  have h1 : ComputedWithin (1 : MvPolynomial (Fin p) K) 1 := by simpa using hC 1
  have hm1 : ComputedWithin (-1 : MvPolynomial (Fin p) K) 1 := by simpa using hC (-1)
  have hdiag : ∀ pt, ComputedWithin (N.portDiag pt) 1 := fun pt => by
    unfold ConstraintNet.portDiag; split_ifs <;> [exact h0; exact hC 2; exact h1]
  have hexit : ∀ pt, ComputedWithin (N.portExitScale pt) 1 := fun pt => by
    unfold ConstraintNet.portExitScale; split_ifs <;> [exact hC (-2); exact h1]
  cases x with
  | port pt =>
    cases pt <;> cases y <;> dsimp only [netMat] <;> try split_ifs
    all_goals
      first | exact h0 | exact h1 | exact hdiag _ | exact hexit _
  | _ =>
    cases y with
    | port pt =>
      cases pt <;> dsimp only [netMat] <;> try split_ifs
      all_goals first | exact h0 | exact h1
    | _ =>
      dsimp only [netMat]
      try split_ifs
      all_goals first | exact h0 | exact h1 | exact hm1 | exact hsel _ | exact hw _

/-! ### Port Semantics and Network Satisfaction -/

/-- Whether port `pt` is traversed (by the big selector cycle or by its wire's 6-cycle). -/
@[expose] def ConstraintNet.portTraversed (N : ConstraintNet K p)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool) : PortId N.q N.W → Bool
  | .sel j => e j
  | .wire w _ => !(act w)

@[simp]
theorem ConstraintNet.portTraversed_sel (N : ConstraintNet K p)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool) (j : Fin N.q) :
    N.portTraversed e act (.sel j) = e j := rfl

@[simp]
theorem ConstraintNet.portTraversed_wire (N : ConstraintNet K p)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool) (w : Fin N.W) (s : Fin 3) :
    N.portTraversed e act (.wire w s) = !(act w) := rfl

/-- Predicate asserting that `(e, act)` satisfies all wire-forcing and gadget constraints of `N`. -/
@[expose] def ConstraintNet.Satisfies (N : ConstraintNet K p)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool) : Prop :=
  (∀ w : Fin N.W, N.forcedZero w = true → act w = true) ∧
  (∀ r : Fin N.I, N.portTraversed e act (N.iffP0 r) = N.portTraversed e act (N.iffP1 r)) ∧
  (∀ r : Fin N.O, (N.portTraversed e act (N.orP0 r) || N.portTraversed e act (N.orP1 r)) = true) ∧
  (∀ r : Fin N.A,
    (N.portTraversed e act (N.addP1 r) = true ∧
      N.portTraversed e act (N.addP0 r) = true ∧ N.portTraversed e act (N.addP2 r) = true) ∨
    (N.portTraversed e act (N.addP1 r) = false ∧
      N.portTraversed e act (N.addP0 r) = false ∧ N.portTraversed e act (N.addP2 r) = true) ∨
    (N.portTraversed e act (N.addP1 r) = false ∧
      N.portTraversed e act (N.addP0 r) = true ∧ N.portTraversed e act (N.addP2 r) = false))

/-- Decidability of `ConstraintNet.Satisfies`. -/
instance ConstraintNet.instDecidableSatisfies (N : ConstraintNet K p)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool) :
    Decidable (N.Satisfies e act) := by
  unfold ConstraintNet.Satisfies
  infer_instance

theorem ConstraintNet.satisfies_iff (N : ConstraintNet K p)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool) :
    N.Satisfies e act ↔
      (∀ w : Fin N.W, N.forcedZero w = true → act w = true) ∧
      (∀ r : Fin N.I, N.portTraversed e act (N.iffP0 r) = N.portTraversed e act (N.iffP1 r)) ∧
      (∀ r : Fin N.O,
        (N.portTraversed e act (N.orP0 r) || N.portTraversed e act (N.orP1 r)) = true) ∧
      (∀ r : Fin N.A,
        (N.portTraversed e act (N.addP1 r) = true ∧
          N.portTraversed e act (N.addP0 r) = true ∧ N.portTraversed e act (N.addP2 r) = true) ∨
        (N.portTraversed e act (N.addP1 r) = false ∧
          N.portTraversed e act (N.addP0 r) = false ∧ N.portTraversed e act (N.addP2 r) = true) ∨
        (N.portTraversed e act (N.addP1 r) = false ∧
          N.portTraversed e act (N.addP0 r) = true ∧ N.portTraversed e act (N.addP2 r) = false)) :=
  Iff.rfl

/-! ### Port Distinctness and Coupler Blocks -/

private lemma nodup_append_disj {α : Type*} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    l₁.Nodup ∧ l₂.Nodup ∧ ∀ a ∈ l₁, a ∉ l₂ := by
  rw [List.nodup_append] at h
  exact ⟨h.1, h.2.1, fun a ha hb => h.2.2 a ha a hb rfl⟩

private lemma ofFn_injective_of_nodup {α : Type*} {n : ℕ} {f : Fin n → α}
    (h : (List.ofFn f).Nodup) : Function.Injective f := by
  intro i j hij
  rw [List.nodup_iff_injective_getElem] at h
  have h1 : (List.ofFn f)[i.val]'(by simp) = (List.ofFn f)[j.val]'(by simp) := by
    simpa using hij
  have h2 := @h ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ h1
  exact Fin.ext (by simpa using congrArg Fin.val h2)

/-- Packaged pairwise distinctness of all gadget ports in `N`. -/
structure PortDisj (N : ConstraintNet K p) : Prop where
  iff0_inj : Function.Injective N.iffP0
  iff1_inj : Function.Injective N.iffP1
  or0_inj : Function.Injective N.orP0
  or1_inj : Function.Injective N.orP1
  add0_inj : Function.Injective N.addP0
  add1_inj : Function.Injective N.addP1
  add2_inj : Function.Injective N.addP2
  iff0_iff1 : ∀ i j, N.iffP0 i ≠ N.iffP1 j
  iff0_or0 : ∀ i j, N.iffP0 i ≠ N.orP0 j
  iff0_or1 : ∀ i j, N.iffP0 i ≠ N.orP1 j
  iff0_add0 : ∀ i j, N.iffP0 i ≠ N.addP0 j
  iff0_add1 : ∀ i j, N.iffP0 i ≠ N.addP1 j
  iff0_add2 : ∀ i j, N.iffP0 i ≠ N.addP2 j
  iff1_or0 : ∀ i j, N.iffP1 i ≠ N.orP0 j
  iff1_or1 : ∀ i j, N.iffP1 i ≠ N.orP1 j
  iff1_add0 : ∀ i j, N.iffP1 i ≠ N.addP0 j
  iff1_add1 : ∀ i j, N.iffP1 i ≠ N.addP1 j
  iff1_add2 : ∀ i j, N.iffP1 i ≠ N.addP2 j
  or0_or1 : ∀ i j, N.orP0 i ≠ N.orP1 j
  or0_add0 : ∀ i j, N.orP0 i ≠ N.addP0 j
  or0_add1 : ∀ i j, N.orP0 i ≠ N.addP1 j
  or0_add2 : ∀ i j, N.orP0 i ≠ N.addP2 j
  or1_add0 : ∀ i j, N.orP1 i ≠ N.addP0 j
  or1_add1 : ∀ i j, N.orP1 i ≠ N.addP1 j
  or1_add2 : ∀ i j, N.orP1 i ≠ N.addP2 j
  add0_add1 : ∀ i j, N.addP0 i ≠ N.addP1 j
  add0_add2 : ∀ i j, N.addP0 i ≠ N.addP2 j
  add1_add2 : ∀ i j, N.addP1 i ≠ N.addP2 j

theorem portDisj (N : ConstraintNet K p) : PortDisj N := by
  have h := N.ports_nodup
  obtain ⟨h6, ha2, hd6⟩ := nodup_append_disj h
  obtain ⟨h5, ha1, hd5⟩ := nodup_append_disj h6
  obtain ⟨h4, ha0, hd4⟩ := nodup_append_disj h5
  obtain ⟨h3, ho1, hd3⟩ := nodup_append_disj h4
  obtain ⟨h2, ho0, hd2⟩ := nodup_append_disj h3
  obtain ⟨hi0, hi1, hd1⟩ := nodup_append_disj h2
  have m0 : ∀ i, N.iffP0 i ∈ List.ofFn N.iffP0 := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have m1 : ∀ i, N.iffP1 i ∈ List.ofFn N.iffP1 := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have m2 : ∀ i, N.orP0 i ∈ List.ofFn N.orP0 := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have m3 : ∀ i, N.orP1 i ∈ List.ofFn N.orP1 := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have m4 : ∀ i, N.addP0 i ∈ List.ofFn N.addP0 := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have m5 : ∀ i, N.addP1 i ∈ List.ofFn N.addP1 := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have m6 : ∀ i, N.addP2 i ∈ List.ofFn N.addP2 := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  refine
    { iff0_inj := ofFn_injective_of_nodup hi0
      iff1_inj := ofFn_injective_of_nodup hi1
      or0_inj := ofFn_injective_of_nodup ho0
      or1_inj := ofFn_injective_of_nodup ho1
      add0_inj := ofFn_injective_of_nodup ha0
      add1_inj := ofFn_injective_of_nodup ha1
      add2_inj := ofFn_injective_of_nodup ha2
      iff0_iff1 := fun i j heq => hd1 _ (m0 i) (heq ▸ m1 j)
      iff0_or0 := fun i j heq => hd2 _ (by simp [m0 i]) (heq ▸ m2 j)
      iff0_or1 := fun i j heq => hd3 _ (by simp [m0 i]) (heq ▸ m3 j)
      iff0_add0 := fun i j heq => hd4 _ (by simp [m0 i]) (heq ▸ m4 j)
      iff0_add1 := fun i j heq => hd5 _ (by simp [m0 i]) (heq ▸ m5 j)
      iff0_add2 := fun i j heq => hd6 _ (by simp [m0 i]) (heq ▸ m6 j)
      iff1_or0 := fun i j heq => hd2 _ (by simp [m1 i]) (heq ▸ m2 j)
      iff1_or1 := fun i j heq => hd3 _ (by simp [m1 i]) (heq ▸ m3 j)
      iff1_add0 := fun i j heq => hd4 _ (by simp [m1 i]) (heq ▸ m4 j)
      iff1_add1 := fun i j heq => hd5 _ (by simp [m1 i]) (heq ▸ m5 j)
      iff1_add2 := fun i j heq => hd6 _ (by simp [m1 i]) (heq ▸ m6 j)
      or0_or1 := fun i j heq => hd3 _ (by simp [m2 i]) (heq ▸ m3 j)
      or0_add0 := fun i j heq => hd4 _ (by simp [m2 i]) (heq ▸ m4 j)
      or0_add1 := fun i j heq => hd5 _ (by simp [m2 i]) (heq ▸ m5 j)
      or0_add2 := fun i j heq => hd6 _ (by simp [m2 i]) (heq ▸ m6 j)
      or1_add0 := fun i j heq => hd4 _ (by simp [m3 i]) (heq ▸ m4 j)
      or1_add1 := fun i j heq => hd5 _ (by simp [m3 i]) (heq ▸ m5 j)
      or1_add2 := fun i j heq => hd6 _ (by simp [m3 i]) (heq ▸ m6 j)
      add0_add1 := fun i j heq => hd5 _ (by simp [m4 i]) (heq ▸ m5 j)
      add0_add2 := fun i j heq => hd6 _ (by simp [m4 i]) (heq ▸ m6 j)
      add1_add2 := fun i j heq => hd6 _ (by simp [m5 i]) (heq ▸ m6 j) }

theorem blockP_ne_blockQ (N : ConstraintNet K p) (i : Fin N.M) :
    N.blockP i ≠ N.blockQ i := by
  have hd := portDisj N
  unfold ConstraintNet.blockP ConstraintNet.blockQ
  rcases N.blockEquiv i with r | r | ⟨r, b⟩
  · exact hd.iff0_iff1 r r
  · exact hd.or0_or1 r r
  · cases b
    · exact hd.add0_add1 r r
    · exact hd.add1_add2 r r

/-- The family of `N.M` disjoint coupler blocks in `netMat N`. -/
@[expose] noncomputable def netBlocks (N : ConstraintNet K p) :
    Fin N.M → CouplerBlock (NetVert N.q N.W N.M) (MvPolynomial (Fin p) K) (netMat N) := fun i =>
  { u := .blockU i
    v := .blockV i
    p := .port (N.blockP i)
    q := .port (N.blockQ i)
    huv := by intro h; cases h
    hpq := fun h => blockP_ne_blockQ N i (NetVert.port.inj h)
    hpu := by intro h; cases h
    hpv := by intro h; cases h
    hqu := by intro h; cases h
    hqv := by intro h; cases h
    huu := by simp [netMat]
    huv_w := by simp [netMat]
    hvu_w := by simp [netMat]
    hvv := by simp [netMat]
    hsym := fun x hxu hxv => by
      cases x with
      | blockU j =>
        have hij : j ≠ i := fun h => hxu (congrArg NetVert.blockU h)
        simp [netMat, hij, hij.symm]
      | blockV j =>
        have hij : j ≠ i := fun h => hxv (congrArg NetVert.blockV h)
        simp [netMat, hij, hij.symm]
      | port pt => simp [netMat]
      | _ => simp [netMat]
    hzero := fun x hxu hxv hxp hxq => by
      cases x with
      | blockU j =>
        have hij : j ≠ i := fun h => hxu (congrArg NetVert.blockU h)
        simp [netMat, hij, hij.symm]
      | blockV j =>
        have hij : j ≠ i := fun h => hxv (congrArg NetVert.blockV h)
        simp [netMat, hij, hij.symm]
      | port pt =>
        have hp : pt ≠ N.blockP i := fun h => hxp (congrArg NetVert.port h)
        have hq : pt ≠ N.blockQ i := fun h => hxq (congrArg NetVert.port h)
        simp [netMat, hp, hq]
      | _ => simp [netMat]
    hpu_w := by simp [netMat]
    hqu_w := by simp [netMat]
    hup_w := by simp [netMat]
    huq_w := by simp [netMat] }

@[simp]
theorem netBlocks_u (N : ConstraintNet K p) (i : Fin N.M) :
    (netBlocks N i).u = .blockU i := rfl

@[simp]
theorem netBlocks_v (N : ConstraintNet K p) (i : Fin N.M) :
    (netBlocks N i).v = .blockV i := rfl

@[simp]
theorem netBlocks_p (N : ConstraintNet K p) (i : Fin N.M) :
    (netBlocks N i).p = .port (N.blockP i) := rfl

@[simp]
theorem netBlocks_q (N : ConstraintNet K p) (i : Fin N.M) :
    (netBlocks N i).q = .port (N.blockQ i) := rfl

/-- Set of ports absorbed by open coupler blocks under bitvector `b : Fin N.M → Bool`. -/
@[expose] def absPorts (N : ConstraintNet K p) (b : Fin N.M → Bool) :
    Finset (PortId N.q N.W) :=
  Finset.univ.biUnion fun i => if b i then {N.blockP i, N.blockQ i} else ∅

theorem absPorts_eq (N : ConstraintNet K p) (b : Fin N.M → Bool) :
    absPorts N b = Finset.univ.biUnion fun i => if b i then {N.blockP i, N.blockQ i} else ∅ := rfl

theorem mem_absorbedSet_iff (N : ConstraintNet K p) (b : Fin N.M → Bool)
    (v : NetVert N.q N.W N.M) :
    v ∈ absorbedSet (netBlocks N) b ↔
      (∃ i, v = .blockU i) ∨ (∃ i, v = .blockV i) ∨
      (∃ pt ∈ absPorts N b, v = .port pt) := by
  rw [absorbedSet_eq]
  unfold absPorts
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    dsimp only [netBlocks] at hi
    cases hbi : b i
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · simp only [hbi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨N.blockP i, ⟨i, by simp [hbi]⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨N.blockQ i, ⟨i, by simp [hbi]⟩, rfl⟩)
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨pt, ⟨i, hi⟩, rfl⟩)
    · refine ⟨i, ?_⟩; dsimp only [netBlocks]; split_ifs <;> simp
    · refine ⟨i, ?_⟩; dsimp only [netBlocks]; split_ifs <;> simp
    · refine ⟨i, ?_⟩
      cases hbi : b i
      · simp [hbi] at hi
      · simp only [hbi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hi
        dsimp only [netBlocks]
        rcases hi with rfl | rfl <;> simp

/-! ### Canonical External Permutation & Exact External Sum -/

/-- Set of active selector indices for selector bitvector `e`. -/
@[expose] def selSet {q : ℕ} (e : Fin q → Bool) : Finset (Fin q) :=
  Finset.univ.filter fun j => e j = true

/-- Canonical monotone enumeration of active selector indices `selSet e`. -/
@[expose] def selEmb {q : ℕ} (e : Fin q → Bool) : Fin (selSet e).card ≃o selSet e :=
  (selSet e).orderIsoOfFin rfl

/-- Underlying vertex map of the canonical external permutation `extPermOf`. -/
@[expose] def extPermFun (N : ConstraintNet K p)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool) :
    NetVert N.q N.W N.M → NetVert N.q N.W N.M
  | .anchor r =>
      if hr : r.val < 6 then .anchor ⟨r.val + 1, by omega⟩
      else if hm : 0 < (selSet e).card then .selIn (selEmb e ⟨0, hm⟩).1
      else .anchor ⟨0, by omega⟩
  | .selIn j => if e j then .port (.sel j) else .selIn j
  | .port (.sel j) => if e j then .selOut j else .port (.sel j)
  | .selOut j =>
      if hj : j ∈ selSet e then
        let idx := (selEmb e).symm ⟨j, hj⟩
        if hlt : idx.val + 1 < (selSet e).card then .selIn (selEmb e ⟨idx.val + 1, hlt⟩).1
        else .anchor ⟨0, by omega⟩
      else .selOut j
  | .wireNode w s => if act w then .wireNode w s else .port (.wire w s)
  | .port (.wire w s) => if act w then .port (.wire w s) else .wireNode w (nextFin3 s)
  | .blockU i => .blockU i
  | .blockV i => .blockV i

@[simp]
theorem extPermFun_anchor (N : ConstraintNet K p) (e : Fin N.q → Bool) (act : Fin N.W → Bool)
    (r : Fin 7) :
    extPermFun N e act (.anchor r) =
      if hr : r.val < 6 then .anchor ⟨r.val + 1, by omega⟩
      else if hm : 0 < (selSet e).card then .selIn (selEmb e ⟨0, hm⟩).1
      else .anchor ⟨0, by omega⟩ := rfl

@[simp]
theorem extPermFun_selIn (N : ConstraintNet K p) (e : Fin N.q → Bool) (act : Fin N.W → Bool)
    (j : Fin N.q) :
    extPermFun N e act (.selIn j) = if e j then .port (.sel j) else .selIn j := rfl

@[simp]
theorem extPermFun_port_sel (N : ConstraintNet K p) (e : Fin N.q → Bool) (act : Fin N.W → Bool)
    (j : Fin N.q) :
    extPermFun N e act (.port (.sel j)) = if e j then .selOut j else .port (.sel j) := rfl

@[simp]
theorem extPermFun_selOut (N : ConstraintNet K p) (e : Fin N.q → Bool) (act : Fin N.W → Bool)
    (j : Fin N.q) :
    extPermFun N e act (.selOut j) =
      if hj : j ∈ selSet e then
        let idx := (selEmb e).symm ⟨j, hj⟩
        if hlt : idx.val + 1 < (selSet e).card then .selIn (selEmb e ⟨idx.val + 1, hlt⟩).1
        else .anchor ⟨0, by omega⟩
      else .selOut j := rfl

@[simp]
theorem extPermFun_wireNode (N : ConstraintNet K p) (e : Fin N.q → Bool) (act : Fin N.W → Bool)
    (w : Fin N.W) (s : Fin 3) :
    extPermFun N e act (.wireNode w s) = if act w then .wireNode w s else .port (.wire w s) := rfl

@[simp]
theorem extPermFun_port_wire (N : ConstraintNet K p) (e : Fin N.q → Bool) (act : Fin N.W → Bool)
    (w : Fin N.W) (s : Fin 3) :
    extPermFun N e act (.port (.wire w s)) =
      if act w then .port (.wire w s) else .wireNode w (nextFin3 s) := rfl

/-- Canonical external permutation associated with selector bits `e` and wire activities `act`. -/
def extPermOf (N : ConstraintNet K p) (b : Fin N.M → Bool)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool)
    (habs : ∀ pt ∈ absPorts N b, N.portTraversed e act pt = false) :
    Equiv.Perm {v : NetVert N.q N.W N.M // v ∉ absorbedSet (netBlocks N) b} := by
  let fV : NetVert N.q N.W N.M → NetVert N.q N.W N.M := extPermFun N e act
  let prevFin3 : Fin 3 → Fin 3
    | ⟨0, _⟩ => ⟨2, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
  let gV : NetVert N.q N.W N.M → NetVert N.q N.W N.M
    | .anchor r =>
        if hr : 0 < r.val then .anchor ⟨r.val - 1, by omega⟩
        else if hm : 0 < (selSet e).card then .selOut (selEmb e ⟨(selSet e).card - 1, by omega⟩).1
        else .anchor ⟨6, by omega⟩
    | .selIn j =>
        if hj : j ∈ selSet e then
          let idx := (selEmb e).symm ⟨j, hj⟩
          if hgt : 0 < idx.val then .selOut (selEmb e ⟨idx.val - 1, by omega⟩).1
          else .anchor ⟨6, by omega⟩
        else .selIn j
    | .port (.sel j) => if e j then .selIn j else .port (.sel j)
    | .selOut j => if e j then .port (.sel j) else .selOut j
    | .wireNode w s => if act w then .wireNode w s else .port (.wire w (prevFin3 s))
    | .port (.wire w s) => if act w then .port (.wire w s) else .wireNode w s
    | .blockU i => .blockU i
    | .blockV i => .blockV i
  have hnext_prev : ∀ s : Fin 3, nextFin3 (prevFin3 s) = s := by
    rintro ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  have hprev_next : ∀ s : Fin 3, prevFin3 (nextFin3 s) = s := by
    rintro ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  have hS_iff : ∀ j : Fin N.q, j ∈ selSet e ↔ e j = true := fun j => by simp [selSet]
  have hfg : Function.LeftInverse gV fV ∧ Function.RightInverse gV fV := by
    constructor
    · intro v
      cases v with
      | anchor r =>
        dsimp only [fV, extPermFun]
        by_cases hr : r.val < 6
        · simp only [hr, ↓reduceDIte, gV]
          have hpos : 0 < r.val + 1 := by omega
          simp only [hpos, ↓reduceDIte]; congr 1
        · simp only [hr, ↓reduceDIte]
          have hr6 : r.val = 6 := by omega
          by_cases hm : 0 < (selSet e).card
          · simp only [hm, ↓reduceDIte, gV]
            have hmem : (selEmb e ⟨0, hm⟩).1 ∈ selSet e := (selEmb e ⟨0, hm⟩).2
            simp only [hmem, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]
            have h0 : ¬ (0 < (⟨0, hm⟩ : Fin (selSet e).card).val) := by simp
            simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext hr6.symm
          · simp only [hm, ↓reduceDIte, gV]
            have h0 : ¬ (0 < (⟨0, by omega⟩ : Fin 7).val) := by simp
            simp only [h0, ↓reduceDIte]
            congr 1; exact Fin.ext hr6.symm
      | selIn j =>
        dsimp only [fV, extPermFun]
        cases hej : e j
        · simp only [Bool.false_eq_true, ↓reduceIte, gV]
          have hnot : j ∉ selSet e := by rw [hS_iff]; simp [hej]
          simp [hnot]
        · simp [hej, gV]
      | selOut j =>
        dsimp only [fV, extPermFun]
        by_cases hj : j ∈ selSet e
        · simp only [hj, ↓reduceDIte]
          set idx := (selEmb e).symm ⟨j, hj⟩
          by_cases hlt : idx.val + 1 < (selSet e).card
          · simp only [hlt, ↓reduceDIte, gV]
            have hmem : (selEmb e ⟨idx.val + 1, hlt⟩).1 ∈ selSet e :=
              (selEmb e ⟨idx.val + 1, hlt⟩).2
            simp only [hmem, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]
            have hgt : 0 < (⟨idx.val + 1, hlt⟩ : Fin (selSet e).card).val := by dsimp only; omega
            simp only [hgt, ↓reduceDIte]
            have hsub : (⟨idx.val + 1 - 1, by omega⟩ : Fin (selSet e).card) = idx :=
              Fin.ext (by simp)
            rw [hsub]
            exact congrArg NetVert.selOut
              (congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j, hj⟩))
          · simp only [hlt, ↓reduceDIte, gV]
            have h0 : ¬ (0 < (⟨0, by omega⟩ : Fin 7).val) := by simp
            have hm : 0 < (selSet e).card := Nat.lt_of_le_of_lt (Nat.zero_le idx.val) idx.isLt
            simp only [h0, hm, ↓reduceDIte]
            have hsub : (⟨(selSet e).card - 1, by omega⟩ : Fin (selSet e).card) = idx :=
              Fin.ext (by dsimp; omega)
            rw [hsub]
            exact congrArg NetVert.selOut
              (congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j, hj⟩))
        · simp only [hj, ↓reduceDIte, gV]
          have hnot : e j ≠ true := fun h => hj ((hS_iff j).mpr h)
          simp [hnot]
      | wireNode w s => dsimp only [fV, extPermFun]; cases haw : act w <;> simp [haw, gV]
      | port pt =>
        cases pt with
        | sel j => dsimp only [fV, extPermFun]; cases hej : e j <;> simp [hej, gV]
        | wire w s =>
          dsimp only [fV, extPermFun]; cases haw : act w <;> simp [haw, gV, hprev_next]
      | blockU i => rfl
      | blockV i => rfl
    · intro v
      cases v with
      | anchor r =>
        dsimp only [gV]
        by_cases hr : 0 < r.val
        · simp only [hr, ↓reduceDIte, fV, extPermFun]
          have hlt : r.val - 1 < 6 := by omega
          simp only [hlt, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        · simp only [hr, ↓reduceDIte]
          have hr0 : r.val = 0 := by omega
          by_cases hm : 0 < (selSet e).card
          · simp only [hm, ↓reduceDIte, fV, extPermFun]
            have hmem : (selEmb e ⟨(selSet e).card - 1, by omega⟩).1 ∈ selSet e :=
              (selEmb e ⟨(selSet e).card - 1, by omega⟩).2
            simp only [hmem, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]
            have hnot : ¬ ((⟨(selSet e).card - 1, by omega⟩ : Fin (selSet e).card).val + 1 <
                (selSet e).card) := by dsimp; omega
            simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext hr0.symm
          · simp only [hm, ↓reduceDIte, fV, extPermFun]
            have h6 : ¬ ((⟨6, by omega⟩ : Fin 7).val < 6) := by simp
            simp only [h6, ↓reduceDIte]; congr 1; exact Fin.ext hr0.symm
      | selIn j =>
        dsimp only [gV]
        by_cases hj : j ∈ selSet e
        · simp only [hj, ↓reduceDIte]
          set idx := (selEmb e).symm ⟨j, hj⟩
          by_cases hgt : 0 < idx.val
          · rw [dite_eq_left hgt]; dsimp only [fV, extPermFun]
            have hmem : (selEmb e ⟨idx.val - 1, by omega⟩).1 ∈ selSet e :=
              (selEmb e ⟨idx.val - 1, by omega⟩).2
            rw [dite_eq_left hmem]
            simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
            have hlt : (⟨idx.val - 1, by omega⟩ : Fin (selSet e).card).val + 1 <
                (selSet e).card := by dsimp; omega
            rw [dite_eq_left hlt]
            have hsub : (⟨idx.val - 1 + 1, hlt⟩ : Fin (selSet e).card) = idx :=
              Fin.ext (by dsimp; omega)
            rw [hsub]
            exact congrArg NetVert.selIn
              (congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j, hj⟩))
          · rw [dite_eq_right hgt]; dsimp only [fV, extPermFun]
            have hm : 0 < (selSet e).card := Nat.lt_of_le_of_lt (Nat.zero_le idx.val) idx.isLt
            have h6 : ¬ ((⟨6, by omega⟩ : Fin 7).val < 6) := by simp
            simp only [h6, hm, ↓reduceDIte]
            have hsub : (⟨0, hm⟩ : Fin (selSet e).card) = idx := Fin.ext (by dsimp; omega)
            rw [hsub]
            exact congrArg NetVert.selIn
              (congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j, hj⟩))
        · simp only [hj, ↓reduceDIte, fV, extPermFun]
          have hnot : e j ≠ true := fun h => hj ((hS_iff j).mpr h)
          simp [hnot]
      | selOut j =>
        dsimp only [gV]
        cases hej : e j
        · simp only [Bool.false_eq_true, ↓reduceIte, fV, extPermFun]
          have hnot : j ∉ selSet e := by rw [hS_iff]; simp [hej]
          simp [hnot]
        · simp [hej, fV]
      | wireNode w s =>
        dsimp only [gV]; cases haw : act w <;> simp [haw, fV, hnext_prev]
      | port pt =>
        cases pt with
        | sel j => dsimp only [gV]; cases hej : e j <;> simp [hej, fV]
        | wire w s => dsimp only [gV]; cases haw : act w <;> simp [haw, fV]
      | blockU i => rfl
      | blockV i => rfl
  let globalPerm : Equiv.Perm (NetVert N.q N.W N.M) := ⟨fV, gV, hfg.1, hfg.2⟩
  have hfix_abs : ∀ v ∈ absorbedSet (netBlocks N) b, globalPerm v = v := by
    intro v hv
    rw [mem_absorbedSet_iff] at hv
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨pt, hpt, rfl⟩
    · rfl
    · rfl
    · have hpt0 := habs pt hpt
      cases pt with
      | sel j =>
        simp only [ConstraintNet.portTraversed] at hpt0
        simp [globalPerm, fV, extPermFun, hpt0]
      | wire w s =>
        simp only [ConstraintNet.portTraversed, Bool.not_eq_false'] at hpt0
        simp [globalPerm, fV, extPermFun, hpt0]
  have hinv : ∀ v, (globalPerm v ∉ absorbedSet (netBlocks N) b) ↔
      (v ∉ absorbedSet (netBlocks N) b) := fun v => by
    constructor
    · intro h hmem; rw [hfix_abs v hmem] at h; exact h hmem
    · intro h hmem
      have heq : globalPerm v = v := globalPerm.injective (hfix_abs (globalPerm v) hmem)
      rw [heq] at hmem; exact h hmem
  exact globalPerm.subtypePerm hinv

theorem extPermOf_val (N : ConstraintNet K p) (b : Fin N.M → Bool)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool)
    (habs : ∀ pt ∈ absPorts N b, N.portTraversed e act pt = false)
    (x : {v : NetVert N.q N.W N.M // v ∉ absorbedSet (netBlocks N) b}) :
    (extPermOf N b e act habs x).1 = extPermFun N e act x.1 := by
  unfold extPermOf
  rfl

/-- Cycle structure and weight of `extPermOf N b e act habs`:
1. `cycleLen τ (anchor 0) = 7 + 3 * |{j | e j = true}|`;
2. every vertex outside the anchor cycle has `cycleLen ≤ 6`;
3. if `N.forcedZero w → act w`, its product weight equals the factored selector/wire/port weight. -/
theorem extPermOf_cycle_and_weight (N : ConstraintNet K p) (b : Fin N.M → Bool)
    (e : Fin N.q → Bool) (act : Fin N.W → Bool)
    (habs : ∀ pt ∈ absPorts N b, N.portTraversed e act pt = false) :
    let Ext := {v : NetVert N.q N.W N.M // v ∉ absorbedSet (netBlocks N) b}
    let τ := extPermOf N b e act habs
    let ha0 : NetVert.anchor (q := N.q) (W := N.W) (M := N.M) ⟨0, by omega⟩ ∉
        absorbedSet (netBlocks N) b := fun h => by
      rw [mem_absorbedSet_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    cycleLen τ ⟨.anchor ⟨0, by omega⟩, ha0⟩ =
        7 + 3 * (Finset.univ.filter fun j : Fin N.q => e j = true).card ∧
    (∀ y : Ext, ¬ τ.SameCycle ⟨.anchor ⟨0, by omega⟩, ha0⟩ y → cycleLen τ y ≤ 6) ∧
    ((∀ w, N.forcedZero w = true → act w = true) →
      (∏ x : Ext, netMat N x.1 (τ x).1) =
        (∏ j : Fin N.q, if e j then 1 else N.selLoopWeight j) *
        (∏ w : Fin N.W, if act w then N.wireWeight w else 1) *
        (∏ pt : PortId N.q N.W,
          if pt ∈ absPorts N b then 1
          else if N.portTraversed e act pt then N.portExitScale pt
          else N.portDiag pt)) := by
  classical
  let Ext := {v : NetVert N.q N.W N.M // v ∉ absorbedSet (netBlocks N) b}
  set τ := extPermOf N b e act habs
  have hτ : ∀ x : Ext, (τ x).1 = extPermFun N e act x.1 := fun x =>
    extPermOf_val N b e act habs x
  have hanchor_mem : ∀ r : Fin 7, NetVert.anchor (q := N.q) (W := N.W) (M := N.M) r ∉
      absorbedSet (netBlocks N) b := fun r h => by
    rw [mem_absorbedSet_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hselIn_mem : ∀ j : Fin N.q, NetVert.selIn (W := N.W) (M := N.M) j ∉
      absorbedSet (netBlocks N) b := fun j h => by
    rw [mem_absorbedSet_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hselOut_mem : ∀ j : Fin N.q, NetVert.selOut (W := N.W) (M := N.M) j ∉
      absorbedSet (netBlocks N) b := fun j h => by
    rw [mem_absorbedSet_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hwire_mem : ∀ w s, NetVert.wireNode (q := N.q) (M := N.M) w s ∉
      absorbedSet (netBlocks N) b := fun w s h => by
    rw [mem_absorbedSet_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hport_mem_iff : ∀ pt : PortId N.q N.W,
      (NetVert.port (M := N.M) pt ∉ absorbedSet (netBlocks N) b) ↔ pt ∉ absPorts N b := fun pt => by
    rw [mem_absorbedSet_iff]; constructor
    · intro h hpt; exact h (Or.inr (Or.inr ⟨pt, hpt, rfl⟩))
    · intro h hmem
      rcases hmem with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨pt', hpt', h'⟩ <;> cases h'
      exact h hpt'
  let AO : Finset Ext :=
    Finset.univ.filter fun x =>
      (∃ r : Fin 7, x.1 = .anchor r) ∨
      (∃ j ∈ selSet e, x.1 = .selIn j ∨ x.1 = .port (.sel j) ∨ x.1 = .selOut j)
  have hAO_mem_a : ∀ r : Fin 7, (⟨.anchor r, hanchor_mem r⟩ : Ext) ∈ AO := fun r =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨r, rfl⟩⟩
  have hport_sel_mem : ∀ j ∈ selSet e,
      NetVert.port (M := N.M) (.sel j) ∉ absorbedSet (netBlocks N) b := by
    intro j hj hmem
    have hpt : PortId.sel j ∈ absPorts N b := by
      by_contra hnot; exact ((hport_mem_iff _).mpr hnot) hmem
    have := habs (.sel j) hpt
    have hej : e j = true := (Finset.mem_filter.mp hj).2
    simp [ConstraintNet.portTraversed, hej] at this
  have hport_wire_mem : ∀ w s, act w = false →
      NetVert.port (M := N.M) (.wire w s) ∉ absorbedSet (netBlocks N) b := by
    intro w s haw hmem
    have hpt : PortId.wire w s ∈ absPorts N b := by
      by_contra hnot; exact ((hport_mem_iff _).mpr hnot) hmem
    have := habs (.wire w s) hpt
    simp [ConstraintNet.portTraversed, haw] at this
  have hstep_r : ∀ r : Fin 7,
      (τ ^ r.val) ⟨.anchor ⟨0, by omega⟩, hanchor_mem _⟩ = ⟨.anchor r, hanchor_mem r⟩ := by
    rintro ⟨v, hv⟩
    induction v with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      apply Subtype.ext; rw [hτ]; dsimp only [extPermFun]
      have hlt : n < 6 := by omega
      simp [hlt]
  have hreach_sel : ∀ (t : ℕ) (ht : t < (selSet e).card),
      (τ ^ (7 + 3 * t)) ⟨.anchor ⟨0, by omega⟩, hanchor_mem _⟩ =
        ⟨.selIn (selEmb e ⟨t, ht⟩).1, hselIn_mem _⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      change (τ ^ (6 + 1)) _ = _
      rw [pow_succ', Equiv.Perm.mul_apply, hstep_r ⟨6, by omega⟩]
      apply Subtype.ext; rw [hτ]; dsimp only [extPermFun]
      split_ifs <;> try omega
      rfl
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hj : (selEmb e ⟨t, by omega⟩).1 ∈ selSet e := (selEmb e ⟨t, by omega⟩).2
      have hej : e (selEmb e ⟨t, by omega⟩).1 = true := (Finset.mem_filter.mp hj).2
      have h1 : (τ ^ (7 + 3 * t + 1)) ⟨.anchor ⟨0, by omega⟩, hanchor_mem _⟩ =
          ⟨.port (.sel (selEmb e ⟨t, by omega⟩).1), hport_sel_mem _ hj⟩ := by
        rw [pow_succ', Equiv.Perm.mul_apply, hprev]
        apply Subtype.ext; rw [hτ]; dsimp only [extPermFun]; simp [hej]
      have h2 : (τ ^ (7 + 3 * t + 2)) ⟨.anchor ⟨0, by omega⟩, hanchor_mem _⟩ =
          ⟨.selOut (selEmb e ⟨t, by omega⟩).1, hselOut_mem _⟩ := by
        rw [pow_succ', Equiv.Perm.mul_apply, h1]
        apply Subtype.ext; rw [hτ]; dsimp only [extPermFun]; simp [hej]
      rw [show 7 + 3 * (t + 1) = (7 + 3 * t + 2) + 1 by omega, pow_succ',
        Equiv.Perm.mul_apply, h2]
      apply Subtype.ext; rw [hτ]; dsimp only [extPermFun]
      simp only [hj, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]
      simp [ht]
  have hAO_inv : ∀ x ∈ AO, τ x ∈ AO := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hx).2 with ⟨r, hr⟩ | ⟨j, hj, h1 | h2 | h3⟩
    · have hxe : x = ⟨.anchor r, hanchor_mem r⟩ := Subtype.ext hr
      rw [hxe, hτ]; dsimp only [extPermFun]
      by_cases hlt : r.val < 6
      · simp only [hlt, ↓reduceDIte]; exact Or.inl ⟨⟨r.val + 1, by omega⟩, rfl⟩
      · by_cases hm : 0 < (selSet e).card
        · simp only [hlt, hm, ↓reduceDIte]
          exact Or.inr ⟨(selEmb e ⟨0, hm⟩).1, (selEmb e ⟨0, hm⟩).2, Or.inl rfl⟩
        · simp only [hlt, hm, ↓reduceDIte]; exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
    · have hxe : x = ⟨.selIn j, hselIn_mem j⟩ := Subtype.ext h1
      have hej : e j = true := (Finset.mem_filter.mp hj).2
      rw [hxe, hτ]; dsimp only [extPermFun]
      simp only [hej, ↓reduceIte]; exact Or.inr ⟨j, hj, Or.inr (Or.inl rfl)⟩
    · have hxe : x = ⟨.port (.sel j), hport_sel_mem j hj⟩ := Subtype.ext h2
      have hej : e j = true := (Finset.mem_filter.mp hj).2
      rw [hxe, hτ]; dsimp only [extPermFun]
      simp only [hej, ↓reduceIte]; exact Or.inr ⟨j, hj, Or.inr (Or.inr rfl)⟩
    · have hxe : x = ⟨.selOut j, hselOut_mem j⟩ := Subtype.ext h3
      rw [hxe, hτ]; dsimp only [extPermFun]
      simp only [hj, ↓reduceDIte]
      split_ifs with hlt
      · exact Or.inr ⟨(selEmb e ⟨((selEmb e).symm ⟨j, hj⟩).val + 1, hlt⟩).1,
          (selEmb e ⟨((selEmb e).symm ⟨j, hj⟩).val + 1, hlt⟩).2, Or.inl rfl⟩
      · exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
  have hsc_AO : ∀ x : Ext, τ.SameCycle ⟨.anchor ⟨0, by omega⟩, hanchor_mem _⟩ x ↔ x ∈ AO := by
    intro x
    constructor
    · rintro ⟨q, rfl⟩
      have himg : Finset.image τ AO = AO :=
        Finset.eq_of_subset_of_card_le
          (fun z hz => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact hAO_inv y hy)
          (by rw [Finset.card_image_of_injective _ τ.injective])
      have hinv_iff : ∀ y, τ y ∈ AO ↔ y ∈ AO := fun y =>
        ⟨fun h => by
          rw [← himg] at h; obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp h
          exact τ.injective hzy ▸ hz, hAO_inv y⟩
      have hpow : ∀ (z : ℤ) (y : Ext), y ∈ AO → (τ ^ z) y ∈ AO := by
        intro z
        induction z using Int.induction_on with
        | zero => intro y hy; simpa using hy
        | succ n ih =>
          intro y hy
          rw [show ((n : ℤ) + 1) = (n : ℤ) + (1 : ℤ) from rfl, zpow_add,
            Equiv.Perm.mul_apply, zpow_one]
          exact ih (τ y) (hAO_inv y hy)
        | pred n ih =>
          intro y hy
          rw [show (-(n : ℤ) - 1) = (-(n : ℤ)) + (-1 : ℤ) from rfl, zpow_add,
            Equiv.Perm.mul_apply, zpow_neg_one]
          exact ih (τ⁻¹ y) ((hinv_iff _).mp (by simpa using hy))
      exact hpow q _ (hAO_mem_a _)
    · intro hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨r, hr⟩ | ⟨j, hj, h1 | h2 | h3⟩
      · refine ⟨(r.val : ℤ), ?_⟩
        rw [zpow_natCast, hstep_r r]; exact Subtype.ext hr.symm
      · set idx := (selEmb e).symm ⟨j, hj⟩
        have hj_eq : (selEmb e idx).1 = j :=
          congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j, hj⟩)
        refine ⟨((7 + 3 * idx.val : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, hreach_sel idx.val idx.isLt]
        exact Subtype.ext (by rw [hj_eq, h1])
      · set idx := (selEmb e).symm ⟨j, hj⟩
        have hj_eq : (selEmb e idx).1 = j :=
          congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j, hj⟩)
        have hej : e j = true := (Finset.mem_filter.mp hj).2
        refine ⟨((7 + 3 * idx.val + 1 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hreach_sel idx.val idx.isLt]
        apply Subtype.ext; rw [hτ]; dsimp only [extPermFun]
        rw [hj_eq, h2]; simp [hej]
      · set idx := (selEmb e).symm ⟨j, hj⟩
        have hj_eq : (selEmb e idx).1 = j :=
          congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j, hj⟩)
        have hej : e j = true := (Finset.mem_filter.mp hj).2
        refine ⟨((7 + 3 * idx.val + 2 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
          hreach_sel idx.val idx.isLt]
        apply Subtype.ext
        have h1' : τ ⟨.selIn (selEmb e idx).1, hselIn_mem _⟩ =
            ⟨.port (.sel j), hport_sel_mem j hj⟩ := by
          apply Subtype.ext; rw [hτ]; dsimp only [extPermFun]
          rw [hj_eq]; simp [hej]
        rw [h1', hτ]; dsimp only [extPermFun]
        rw [h3]; simp [hej]
  refine ⟨?_, ?_, ?_⟩
  · have hfilt_eq :
        Finset.univ.filter (τ.SameCycle ⟨.anchor ⟨0, by omega⟩, hanchor_mem _⟩) = AO := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsc_AO x
    rw [cycleLen_eq_card, hfilt_eq]
    have hcard_AO : AO.card = Fintype.card (Fin 7 ⊕ (Fin (selSet e).card × Fin 3)) := by
      symm
      refine Finset.card_bij
        (fun a _ => match a with
          | Sum.inl r => ⟨.anchor r, hanchor_mem r⟩
          | Sum.inr (idx, ⟨0, _⟩) => ⟨.selIn (selEmb e idx).1, hselIn_mem _⟩
          | Sum.inr (idx, ⟨1, _⟩) =>
              ⟨.port (.sel (selEmb e idx).1), hport_sel_mem _ (selEmb e idx).2⟩
          | Sum.inr (idx, ⟨2, _⟩) => ⟨.selOut (selEmb e idx).1, hselOut_mem _⟩) ?_ ?_ ?_
      · intro a _
        rcases a with r | ⟨idx, ⟨v, hv⟩⟩
        · exact hAO_mem_a r
        · interval_cases v
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Or.inr ⟨_, (selEmb e idx).2, Or.inl rfl⟩⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Or.inr ⟨_, (selEmb e idx).2, Or.inr (Or.inl rfl)⟩⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Or.inr ⟨_, (selEmb e idx).2, Or.inr (Or.inr rfl)⟩⟩
      · intro a₁ _ a₂ _ heq
        rcases a₁ with r₁ | ⟨i₁, ⟨v₁, hv₁⟩⟩ <;> rcases a₂ with r₂ | ⟨i₂, ⟨v₂, hv₂⟩⟩
        · have := congrArg Subtype.val heq; cases this; rfl
        · interval_cases v₂ <;> (have := congrArg Subtype.val heq; cases this)
        · interval_cases v₁ <;> (have := congrArg Subtype.val heq; cases this)
        · interval_cases v₁ <;> interval_cases v₂ <;>
            (have hv := congrArg Subtype.val heq; try cases hv)
          · have := (selEmb e).injective (Subtype.ext (NetVert.selIn.inj hv)); subst this; rfl
          · have := (selEmb e).injective (Subtype.ext (PortId.sel.inj (NetVert.port.inj hv)))
            subst this; rfl
          · have := (selEmb e).injective (Subtype.ext (NetVert.selOut.inj hv)); subst this; rfl
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨r, hr⟩ | ⟨j, hj, h1 | h2 | h3⟩
        · exact ⟨Sum.inl r, Finset.mem_univ _, Subtype.ext hr.symm⟩
        · refine ⟨Sum.inr ((selEmb e).symm ⟨j, hj⟩, ⟨0, by omega⟩),
            Finset.mem_univ _, Subtype.ext ?_⟩
          dsimp only; rw [h1]
          exact congrArg NetVert.selIn (congrArg Subtype.val ((selEmb e).apply_symm_apply _))
        · refine ⟨Sum.inr ((selEmb e).symm ⟨j, hj⟩, ⟨1, by omega⟩),
            Finset.mem_univ _, Subtype.ext ?_⟩
          dsimp only; rw [h2]
          exact congrArg (fun z => NetVert.port (.sel z))
            (congrArg Subtype.val ((selEmb e).apply_symm_apply _))
        · refine ⟨Sum.inr ((selEmb e).symm ⟨j, hj⟩, ⟨2, by omega⟩),
            Finset.mem_univ _, Subtype.ext ?_⟩
          dsimp only; rw [h3]
          exact congrArg NetVert.selOut (congrArg Subtype.val ((selEmb e).apply_symm_apply _))
    rw [hcard_AO, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    change 7 + (selSet e).card * 3 = 7 + 3 * (selSet e).card
    omega
  · intro y hy
    have hy_not_AO : y ∉ AO := fun h => hy ((hsc_AO y).mpr h)
    have hfix_le : ∀ z : Ext, τ z = z → cycleLen τ z ≤ 6 := fun z hz => by
      have hinv : ∀ u ∈ ({z} : Finset Ext), τ u ∈ ({z} : Finset Ext) := by
        intro u hu; rw [Finset.mem_singleton] at hu ⊢; rw [hu, hz]
      exact (cycleLen_le_card_of_invariant hinv (Finset.mem_singleton_self z)).trans (by simp)
    have hwire_le : ∀ (w : Fin N.W) (haw : act w = false) (z : Ext),
        (∃ s : Fin 3, z.1 = .wireNode w s ∨ z.1 = .port (.wire w s)) →
        cycleLen τ z ≤ 6 := by
      intro w haw z hz
      let WSet : Finset Ext :=
        Finset.univ.filter fun u => ∃ s : Fin 3, u.1 = .wireNode w s ∨ u.1 = .port (.wire w s)
      have hW_inv : ∀ u ∈ WSet, τ u ∈ WSet := by
        intro u hu
        obtain ⟨s, hs | hs⟩ := (Finset.mem_filter.mp hu).2
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, Or.inr ?_⟩⟩
          have hue : u = ⟨.wireNode w s, hwire_mem w s⟩ := Subtype.ext hs
          rw [hue, hτ]; dsimp only [extPermFun]; simp [haw]
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨nextFin3 s, Or.inl ?_⟩⟩
          have hue : u = ⟨.port (.wire w s), hport_wire_mem w s haw⟩ := Subtype.ext hs
          rw [hue, hτ]; dsimp only [extPermFun]; simp [haw]
      have hW_card : WSet.card ≤ 6 := by
        have hcard_eq : WSet.card = Fintype.card (Fin 3 ⊕ Fin 3) := by
          symm
          refine Finset.card_bij
            (fun a _ => match a with
              | Sum.inl s => ⟨.wireNode w s, hwire_mem w s⟩
              | Sum.inr s => ⟨.port (.wire w s), hport_wire_mem w s haw⟩) ?_ ?_ ?_
          · intro a _; rcases a with s | s
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, Or.inl rfl⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, Or.inr rfl⟩⟩
          · intro a₁ _ a₂ _ heq
            rcases a₁ with s₁ | s₁ <;> rcases a₂ with s₂ | s₂
            · have hv := congrArg Subtype.val heq; cases hv; rfl
            · have hv := congrArg Subtype.val heq; cases hv
            · have hv := congrArg Subtype.val heq; cases hv
            · have hv := congrArg Subtype.val heq; cases hv; rfl
          · intro u hu
            obtain ⟨s, hs | hs⟩ := (Finset.mem_filter.mp hu).2
            · exact ⟨Sum.inl s, Finset.mem_univ _, Subtype.ext hs.symm⟩
            · exact ⟨Sum.inr s, Finset.mem_univ _, Subtype.ext hs.symm⟩
        rw [hcard_eq, Fintype.card_sum, Fintype.card_fin]
      exact (cycleLen_le_card_of_invariant hW_inv
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)).trans hW_card
    rcases y with ⟨v, hv⟩
    cases v with
    | anchor r => exact absurd (hAO_mem_a r) hy_not_AO
    | selIn j =>
      cases hej : e j
      · exact hfix_le _ (Subtype.ext (by rw [hτ]; dsimp only [extPermFun]; simp [hej]))
      · exact False.elim (hy_not_AO (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩, Or.inl rfl⟩⟩))
    | selOut j =>
      cases hej : e j
      · have hnot : j ∉ selSet e := by simp [selSet, hej]
        exact hfix_le _ (Subtype.ext (by rw [hτ]; dsimp only [extPermFun]; simp [hnot]))
      · exact False.elim (hy_not_AO (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩, Or.inr (Or.inr rfl)⟩⟩))
    | wireNode w s =>
      cases haw : act w
      · exact hwire_le w haw _ ⟨s, Or.inl rfl⟩
      · exact hfix_le _ (Subtype.ext (by rw [hτ]; dsimp only [extPermFun]; simp [haw]))
    | port pt =>
      cases pt with
      | sel j =>
        cases hej : e j
        · exact hfix_le _ (Subtype.ext (by rw [hτ]; dsimp only [extPermFun]; simp [hej]))
        · exact False.elim (hy_not_AO (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩, Or.inr (Or.inl rfl)⟩⟩))
      | wire w s =>
        cases haw : act w
        · exact hwire_le w haw _ ⟨s, Or.inr rfl⟩
        · exact hfix_le _ (Subtype.ext (by rw [hτ]; dsimp only [extPermFun]; simp [haw]))
    | blockU i => exact absurd ((mem_absorbedSet_iff N b _).mpr (Or.inl ⟨i, rfl⟩)) hv
    | blockV i => exact absurd ((mem_absorbedSet_iff N b _).mpr (Or.inr (Or.inl ⟨i, rfl⟩))) hv
  · intro hfz
    let ExtSum := Fin 7 ⊕ Fin N.q ⊕ Fin N.q ⊕ (Fin N.W × Fin 3) ⊕
      {pt : PortId N.q N.W // pt ∉ absPorts N b}
    let eExt : ExtSum ≃ Ext :=
      { toFun := fun a => match a with
          | Sum.inl r => ⟨.anchor r, hanchor_mem r⟩
          | Sum.inr (Sum.inl j) => ⟨.selIn j, hselIn_mem j⟩
          | Sum.inr (Sum.inr (Sum.inl j)) => ⟨.selOut j, hselOut_mem j⟩
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, s)))) => ⟨.wireNode w s, hwire_mem w s⟩
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨pt, hpt⟩))) =>
              ⟨.port pt, (hport_mem_iff pt).mpr hpt⟩
        invFun := fun ⟨v, hv⟩ => match v with
          | .anchor r => Sum.inl r
          | .selIn j => Sum.inr (Sum.inl j)
          | .selOut j => Sum.inr (Sum.inr (Sum.inl j))
          | .wireNode w s => Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, s))))
          | .port pt => Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨pt, (hport_mem_iff pt).mp hv⟩)))
          | .blockU i => absurd ((mem_absorbedSet_iff N b _).mpr (Or.inl ⟨i, rfl⟩)) hv
          | .blockV i => absurd ((mem_absorbedSet_iff N b _).mpr (Or.inr (Or.inl ⟨i, rfl⟩))) hv
        left_inv := fun a => by rcases a with r | j | j | ⟨w, s⟩ | ⟨pt, hpt⟩ <;> rfl
        right_inv := fun ⟨v, hv⟩ => by
          cases v with
          | blockU i => exact absurd ((mem_absorbedSet_iff N b _).mpr (Or.inl ⟨i, rfl⟩)) hv
          | blockV i => exact absurd ((mem_absorbedSet_iff N b _).mpr (Or.inr (Or.inl ⟨i, rfl⟩))) hv
          | _ => rfl }
    rw [← Equiv.prod_comp eExt]
    dsimp only [ExtSum]
    simp only [Fintype.prod_sum_type, eExt, Equiv.coe_fn_mk]
    have hA : (∏ r : Fin 7, netMat N (.anchor r) (τ ⟨.anchor r, hanchor_mem r⟩).1) = 1 := by
      refine Finset.prod_eq_one fun r _ => ?_
      rw [hτ]; dsimp only [extPermFun]
      by_cases hlt : r.val < 6
      · simp [hlt, netMat]
      · have hr6 : r.val = 6 := by omega
        by_cases hm : 0 < (selSet e).card <;> simp [hm, netMat, hr6]
    have hSI : (∏ j : Fin N.q, netMat N (.selIn j) (τ ⟨.selIn j, hselIn_mem j⟩).1) =
        ∏ j : Fin N.q, if e j then 1 else N.selLoopWeight j := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hτ]; dsimp only [extPermFun]
      cases hej : e j <;> simp [netMat]
    have hSO : (∏ j : Fin N.q, netMat N (.selOut j) (τ ⟨.selOut j, hselOut_mem j⟩).1) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      rw [hτ]; dsimp only [extPermFun]
      by_cases hj : j ∈ selSet e
      · simp only [hj, ↓reduceDIte]
        set idx := (selEmb e).symm ⟨j, hj⟩
        by_cases hlt : idx.val + 1 < (selSet e).card
        · simp only [hlt, ↓reduceDIte, netMat]
          have hlt_j : j.val < (selEmb e ⟨idx.val + 1, hlt⟩).1.val := by
            have h1 : idx < ⟨idx.val + 1, hlt⟩ := Nat.lt_succ_self idx.val
            have h2 : (selEmb e idx).1 < (selEmb e ⟨idx.val + 1, hlt⟩).1 := (selEmb e).strictMono h1
            have hj_eq : (selEmb e idx).1 = j :=
              congrArg Subtype.val ((selEmb e).apply_symm_apply ⟨j, hj⟩)
            rw [hj_eq] at h2
            exact h2
          simp [hlt_j]
        · simp [hlt, netMat]
      · simp [hj, netMat]
    have hWN : (∏ ws : Fin N.W × Fin 3,
          netMat N (.wireNode ws.1 ws.2) (τ ⟨.wireNode ws.1 ws.2, hwire_mem ws.1 ws.2⟩).1) =
        ∏ w : Fin N.W, if act w then N.wireWeight w else 1 := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Fin.prod_univ_three]
      simp only [hτ, extPermFun]
      cases haw : act w
      · have hfz0 : N.forcedZero w = false := by
          cases hf : N.forcedZero w
          · rfl
          · have := hfz w hf; rw [haw] at this; cases this
        simp [hfz0, netMat]
      · simp [netMat]
    have hPT : (∏ x : {pt : PortId N.q N.W // pt ∉ absPorts N b},
          netMat N (.port x.1) (τ ⟨.port x.1, (hport_mem_iff x.1).mpr x.2⟩).1) =
        ∏ pt : PortId N.q N.W,
          if pt ∈ absPorts N b then 1
          else if N.portTraversed e act pt then N.portExitScale pt
          else N.portDiag pt := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun pt => pt ∈ absPorts N b)]
      have h1 : (∏ pt ∈ Finset.univ.filter (fun pt => pt ∈ absPorts N b),
          if pt ∈ absPorts N b then 1
          else if N.portTraversed e act pt then N.portExitScale pt
          else N.portDiag pt) = 1 :=
        Finset.prod_eq_one fun pt hpt => by simp [(Finset.mem_filter.mp hpt).2]
      rw [h1, one_mul]
      refine Finset.prod_bij (fun x _ => x.1)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun pt hpt => ⟨⟨pt, (Finset.mem_filter.mp hpt).2⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨pt, hpt⟩ _ => ?_)
      simp only [hpt, ↓reduceIte]
      rw [hτ]; dsimp only [extPermFun]
      cases pt with
      | sel j =>
        dsimp only [ConstraintNet.portTraversed]
        by_cases hej : e j = true <;> simp [hej, netMat]
      | wire w s =>
        dsimp only [ConstraintNet.portTraversed]
        by_cases haw : act w = true
        · simp [haw, netMat]
        · have hfz0 : N.forcedZero w = false := by
            cases hf : N.forcedZero w
            · rfl
            · exact absurd (hfz w hf) haw
          simp [haw, hfz0, netMat]
    rw [hA, hSI, hSO, hWN, hPT]
    ring

end

end Papers.lipics_ipec_2019_3
