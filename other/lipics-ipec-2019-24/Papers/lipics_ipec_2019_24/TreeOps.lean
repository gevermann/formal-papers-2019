module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_24.TreeRep
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 3): Exact Tree Validity and Randomized AC⁰ Calculus

This module builds on `HashCircuit` and `TreeRep` to formalize:

1. **Deterministic AC⁰ gadgets and `mapAtDepth` semantics**: `eqConstWordCircuit`,
   `maskBitsCircuit`, `selectOrBitsCircuit`, `constBitsCircuit`, `castCircuit`, and exact
   evaluation lemmas for `mapAtDepth`.
2. **Exact tree validity (`ValidSubtree`, `ValidTree`)**: recursive specification of Rosenthal's
   tree representation $T(H, \pi)$ of $\mathrm{Sub}_X(H)$ via partial vertex assignments
   `PartialAssign` and `ExtendsTo`, together with `validTree_root_iff`, `extendsTo_sup_iff`, and
   the `IsGoodGraph` branching-capacity bridge `card_extending_le_branchCap`.
3. **Finite randomized AC⁰ circuit calculus (`RandAC0`)**: deterministic lift, independent
   sequential composition (`RandAC0.comp`), independent pairing (`RandAC0.pair`), child hashing
   (`RandAC0.hashChildren`), and the shared-randomness depth-`d` union-bound lemma
   `RandAC0.mapAtDepth_validSubtree_failProb_le`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Part 1: Deterministic AC⁰ Gadgets and `mapAtDepth` Semantics -/

section TreeGadgets

/-- Cast the input/output bit-widths of an `AC0Circuit` along bit-width equalities. -/
def castCircuit {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (C : AC0Circuit n₁ m₁) :
    AC0Circuit n₂ m₂ :=
  hn ▸ hm ▸ C

lemma depth_castCircuit {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (C : AC0Circuit n₁ m₁) :
    (castCircuit hn hm C).depth = C.depth := by
  subst hn; subst hm; rfl

lemma wireCount_castCircuit {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (C : AC0Circuit n₁ m₁) :
    wireCount (castCircuit hn hm C) = wireCount C := by
  subst hn; subst hm; rfl

lemma eval_castCircuit {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (C : AC0Circuit n₁ m₁)
    (x : Fin n₂ → Bool) (i : Fin m₂) :
    ac0Eval (castCircuit hn hm C) x i =
      ac0Eval C (fun k => x (Fin.cast hn k)) (Fin.cast hm.symm i) := by
  subst hn; subst hm; rfl

/-- Compare a `(w + 1)`-bit word against a fixed constant word `target : Word w`.
Depth `≤ 2`, wire count `≤ 2 * (w + 1)`. -/
def eqConstWordCircuit (w : ℕ) (target : Word w) : AC0Circuit (w + 1) 1 :=
  let lit : AC0Circuit (w + 1) (w + 1) :=
    Circuit.pi fun c : Fin (w + 1) =>
      if target c then Circuit.wiring Unbounded.signature (fun _ : Fin 1 => c)
      else notCircuit c
  (andCircuit (fun c : Fin (w + 1) => c)).comp lit

lemma eval_eqConstWordCircuit (w : ℕ) (target x : Word w) :
    ac0Eval (eqConstWordCircuit w target) x 0 = decide (x = target) := by
  simp only [eqConstWordCircuit, Circuit.eval_comp, eval_andCircuit, Circuit.eval_pi]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro hall
    funext c
    have hc := hall c
    cases htc : target c
    · simp only [htc, Bool.false_eq_true, ↓reduceIte] at hc
      change ac0Eval (notCircuit c) x 0 = true at hc
      rw [eval_notCircuit, Bool.not_eq_true'] at hc
      exact hc
    · simp only [htc, ↓reduceIte, Circuit.eval_wiring, Function.comp_apply] at hc
      exact hc
  · rintro rfl c
    cases hxc : x c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change ac0Eval (notCircuit c) x 0 = true
      rw [eval_notCircuit, hxc]; rfl
    · simp only [↓reduceIte, Circuit.eval_wiring, Function.comp_apply, hxc]

lemma depth_eqConstWordCircuit_le (w : ℕ) (target : Word w) :
    (eqConstWordCircuit w target).depth ≤ 2 := by
  dsimp only [eqConstWordCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [depth_andCircuit]
  have h1 : (Circuit.pi fun c : Fin (w + 1) =>
      if target c then Circuit.wiring Unbounded.signature (fun _ : Fin 1 => c)
      else notCircuit c).depth ≤ 1 := by
    refine Circuit.depth_pi_le _ fun c => ?_
    split_ifs
    · exact (depth_wiring_eq_zero _).le.trans (by omega)
    · exact (depth_notCircuit c).le
  omega

lemma wireCount_eqConstWordCircuit_le (w : ℕ) (target : Word w) :
    wireCount (eqConstWordCircuit w target) ≤ 2 * (w + 1) := by
  dsimp only [eqConstWordCircuit]
  rw [wireCount_comp, wireCount_andCircuit, wireCount_pi]
  have hsum : ∑ c : Fin (w + 1),
      wireCount (if target c then Circuit.wiring Unbounded.signature (fun _ : Fin 1 => c)
        else notCircuit c) ≤ w + 1 := by
    calc ∑ c : Fin (w + 1), _
        ≤ ∑ _c : Fin (w + 1), 1 := by
          refine Finset.sum_le_sum fun c _ => ?_
          split_ifs
          · rw [wireCount_wiring]; omega
          · rw [wireCount_notCircuit]
      _ = w + 1 := by simp
  omega

/-- Mask an `m`-bit vector by a single leading control bit: `output k = b && bits k`.
Depth `≤ 1`, wire count `= 2 * m`. -/
def maskBitsCircuit (m : ℕ) : AC0Circuit (1 + m) m :=
  Circuit.pi fun k : Fin m => and2Circuit (Fin.castAdd m 0) (Fin.natAdd 1 k)

lemma eval_maskBitsCircuit (m : ℕ) (b : Bool) (bits : Fin m → Bool) (k : Fin m) :
    ac0Eval (maskBitsCircuit m) (Fin.append (fun _ : Fin 1 => b) bits) k = (b && bits k) := by
  simp [maskBitsCircuit, eval_and2Circuit]

lemma depth_maskBitsCircuit_le (m : ℕ) : (maskBitsCircuit m).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ => (depth_and2Circuit _ _).le

lemma wireCount_maskBitsCircuit (m : ℕ) : wireCount (maskBitsCircuit m) = 2 * m := by
  rw [maskBitsCircuit, wireCount_pi]
  simp [wireCount_and2Circuit, mul_comm]

/-- Given `k` selector bits `sel : Fin k → Bool` appended with `k` packed `m`-bit blocks
`xs : Fin k → Fin m → Bool`, output bitwise `OR_{j : Fin k} (sel j && xs j c)`.
Depth `≤ 2`, wire count `= 3 * k * m`. -/
def selectOrBitsCircuit (k m : ℕ) : AC0Circuit (k + k * m) m :=
  let masked : AC0Circuit (k + k * m) (k * m) :=
    Circuit.pi fun idx : Fin (k * m) =>
      let p := finProdFinEquiv.symm idx
      and2Circuit (Fin.castAdd (k * m) p.1) (Fin.natAdd k idx)
  let combine : AC0Circuit (k * m) m :=
    Circuit.pi fun c : Fin m =>
      orCircuit fun j : Fin k => finProdFinEquiv (j, c)
  combine.comp masked

lemma eval_selectOrBitsCircuit (k m : ℕ) (sel : Fin k → Bool) (xs : Fin k → Fin m → Bool)
    (c : Fin m) :
    ac0Eval (selectOrBitsCircuit k m)
      (Fin.append sel (fun idx => xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2))
      c =
      decide (∃ j : Fin k, sel j = true ∧ xs j c = true) := by
  simp only [selectOrBitsCircuit, Circuit.eval_comp, Circuit.eval_pi, eval_orCircuit,
    eval_and2Circuit, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply, Bool.and_eq_true]

lemma depth_selectOrBitsCircuit_le (k m : ℕ) : (selectOrBitsCircuit k m).depth ≤ 2 := by
  dsimp only [selectOrBitsCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  exact Nat.add_le_add
    (Circuit.depth_pi_le _ fun _ => (depth_orCircuit _).le)
    (Circuit.depth_pi_le _ fun _ => (depth_and2Circuit _ _).le)

lemma wireCount_selectOrBitsCircuit (k m : ℕ) :
    wireCount (selectOrBitsCircuit k m) = 3 * k * m := by
  dsimp only [selectOrBitsCircuit]
  rw [wireCount_comp, wireCount_pi, wireCount_pi]
  simp only [wireCount_orCircuit, wireCount_and2Circuit, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- Constant `m`-bit vector circuit. Depth `≤ 1`, wire count `= 0`. -/
def constBitsCircuit (n m : ℕ) (bits : Fin m → Bool) : AC0Circuit n m :=
  Circuit.pi fun c : Fin m => constCircuit (bits c) n

lemma eval_constBitsCircuit (n m : ℕ) (bits : Fin m → Bool) (x : Fin n → Bool) :
    ac0Eval (constBitsCircuit n m bits) x = bits := by
  funext c; simp [constBitsCircuit, eval_constCircuit]

lemma depth_constBitsCircuit_le (n m : ℕ) (bits : Fin m → Bool) :
    (constBitsCircuit n m bits).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ => (depth_constCircuit _ _).le

lemma wireCount_constBitsCircuit (n m : ℕ) (bits : Fin m → Bool) :
    wireCount (constBitsCircuit n m bits) = 0 := by
  rw [constBitsCircuit, wireCount_pi]; simp [wireCount_constCircuit]

lemma eval_mapAtDepth_zero (w : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (treeBits w (bs.drop 0)) (treeBits w bsOut))
    (t : Fin (treeBits w bs) → Bool) :
    ac0Eval (mapAtDepth w 0 bs bsOut C) t = ac0Eval C t := rfl

lemma eval_mapAtDepth_succ_root (w d b : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (treeBits w ((b :: bs).drop (d + 1))) (treeBits w bsOut))
    (t : Fin (treeBits w (b :: bs)) → Bool) :
    treeRootWord (ac0Eval (mapAtDepth w (d + 1) (b :: bs) bsOut C) t) = treeRootWord t := by
  funext c
  let t0 : Fin (w + 1 + b * treeBits w bs) → Bool := t
  change ((Circuit.wiring Unbounded.signature fun c' : Fin (w + 1) =>
      Fin.castAdd (b * treeBits w bs) c').append (stackCircuits fun j : Fin b =>
      (mapAtDepth w d bs bsOut C).comp (Circuit.wiring Unbounded.signature fun k' =>
        Fin.natAdd (w + 1) (finProdFinEquiv (j, k'))))).eval Unbounded.interpretation t0
      (Fin.castAdd (b * treeBits w (bs.take d ++ bsOut)) c) =
    t0 (Fin.castAdd (b * treeBits w bs) c)
  rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]; rfl

lemma eval_mapAtDepth_succ_child (w d b : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (treeBits w ((b :: bs).drop (d + 1))) (treeBits w bsOut))
    (t : Fin (treeBits w (b :: bs)) → Bool) (i : Fin b) :
    treeChild (ac0Eval (mapAtDepth w (d + 1) (b :: bs) bsOut C) t) i =
      ac0Eval (mapAtDepth w d bs bsOut C) (treeChild t i) := by
  funext k
  let t0 : Fin (w + 1 + b * treeBits w bs) → Bool := t
  change ((Circuit.wiring Unbounded.signature fun c' : Fin (w + 1) =>
      Fin.castAdd (b * treeBits w bs) c').append (stackCircuits fun j : Fin b =>
      (mapAtDepth w d bs bsOut C).comp (Circuit.wiring Unbounded.signature fun k' =>
        Fin.natAdd (w + 1) (finProdFinEquiv (j, k'))))).eval Unbounded.interpretation t0
      (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))) = _
  rw [Circuit.eval_append, Fin.append_right]
  change ac0Eval (stackCircuits fun j : Fin b =>
      (mapAtDepth w d bs bsOut C).comp (Circuit.wiring Unbounded.signature fun k' =>
        Fin.natAdd (w + 1) (finProdFinEquiv (j, k')))) t0 (finProdFinEquiv (i, k)) = _
  rw [eval_stackCircuits]
  change ((mapAtDepth w d bs bsOut C).comp (Circuit.wiring Unbounded.signature fun k' =>
      Fin.natAdd (w + 1) (finProdFinEquiv (i, k')))).eval Unbounded.interpretation t0 k = _
  rw [Circuit.eval_comp]
  rfl

lemma treeRootWord_bit0 {w : ℕ} {bs : List ℕ} (t : Fin (treeBits w bs) → Bool) :
    treeRootWord t 0 = t ⟨0, treeBits_pos w bs⟩ := by
  cases bs <;> rfl

end TreeGadgets

/-! ### Part 2: Partial Assignments, `ExtendsTo`, `ValidSubtree`, and `ValidTree` -/

section TreeValidity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Partial assignment of pattern vertices `v : V` to host vertices in `Fin (partSize Δ n v)`. -/
abbrev PartialAssign {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) : Type _ :=
  (v : V) → Option (Fin (partSize Δ n v))

/-- A partial assignment `ρ` extends to a copy of `H` in host graph `X` if some copy
`φ ∈ subCopies X H` agrees with `ρ` on every vertex `v ∈ V(H)` where `ρ v` is defined. -/
@[expose] def ExtendsTo {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H : G.Subgraph) (ρ : PartialAssign Δ n) : Prop :=
  ∃ φ ∈ subCopies X H,
    ∀ (v : V) (hv : v ∈ H.verts) (x : Fin (partSize Δ n v)),
      ρ v = some x → φ ⟨v, mem_subgraphVertsFinset.mpr hv⟩ = x

lemma extendsTo_none_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n) (H : G.Subgraph) :
    ExtendsTo X H (fun _ => none) ↔ (subCopies X H).Nonempty := by
  constructor
  · rintro ⟨φ, hφ, _⟩; exact ⟨φ, hφ⟩
  · rintro ⟨φ, hφ⟩; exact ⟨φ, hφ, fun _ _ _ h => by simp at h⟩

lemma extendsTo_of_update {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H : G.Subgraph}
    {ρ : PartialAssign Δ n} {v : V} (hnone : ρ v = none) {x : Fin (partSize Δ n v)}
    (hext : ExtendsTo X H (Function.update ρ v (some x))) :
    ExtendsTo X H ρ := by
  obtain ⟨φ, hφ, hagree⟩ := hext
  refine ⟨φ, hφ, fun u hu y hru => ?_⟩
  have hne : u ≠ v := fun h => by subst h; rw [hnone] at hru; simp at hru
  exact hagree u hu y (by rw [Function.update_of_ne hne]; exact hru)

lemma extendsTo_congr {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H : G.Subgraph}
    {ρ₁ ρ₂ : PartialAssign Δ n} (h : ∀ v ∈ H.verts, ρ₁ v = ρ₂ v) :
    ExtendsTo X H ρ₁ ↔ ExtendsTo X H ρ₂ := by
  constructor <;> rintro ⟨φ, hφ, ha⟩ <;> refine ⟨φ, hφ, fun v hv x hr => ha v hv x ?_⟩
  · rwa [h v hv]
  · rwa [← h v hv]

lemma mem_subCopies_iff_slot {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H : G.Subgraph) (φ : SubAssignment Δ n H) :
    φ ∈ subCopies X H ↔ ∀ e : subgraphEdgesFinset H, X (slotOf Δ n H φ e) = true := by
  rw [mem_subCopies_iff, requiredSlots_eq_image]
  constructor
  · intro h e
    exact h (slotOf Δ n H φ e) (Finset.mem_image.mpr ⟨e, Finset.mem_attach _ e, rfl⟩)
  · intro h s hs
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    exact h e

/-- **Gluing equivalence for `H ⊔ H'`**: whenever `ρ` assigns a value to every shared vertex in
`V(H) ∩ V(H')`, `ρ` extends to `H ⊔ H'` if and only if `ρ` extends to `H` and to `H'`. -/
theorem extendsTo_sup_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H H' : G.Subgraph) (ρ : PartialAssign Δ n)
    (hshared : ∀ v : V, v ∈ H.verts → v ∈ H'.verts → ρ v ≠ none) :
    ExtendsTo X (H ⊔ H') ρ ↔ ExtendsTo X H ρ ∧ ExtendsTo X H' ρ := by
  classical
  have hslot_congr : ∀ {H₁ H₂ : G.Subgraph} (φ₁ : SubAssignment Δ n H₁) (φ₂ : SubAssignment Δ n H₂)
      (e₁ : subgraphEdgesFinset H₁) (e₂ : subgraphEdgesFinset H₂), e₁.1 = e₂.1 →
      (∀ (v : V) (hv₁ : v ∈ subgraphVertsFinset H₁) (hv₂ : v ∈ subgraphVertsFinset H₂),
        v = edgeFst e₁.1 ∨ v = edgeSnd e₁.1 → φ₁ ⟨v, hv₁⟩ = φ₂ ⟨v, hv₂⟩) →
      slotOf Δ n H₁ φ₁ e₁ = slotOf Δ n H₂ φ₂ e₂ := by
    intro H₁ H₂ φ₁ φ₂ ⟨e, he₁⟩ ⟨e', he₂⟩ he hpt; cases he
    have hm1 := mem_subgraphEdgesFinset.mp he₁
    rw [← mk_edgeFst_edgeSnd e, Subgraph.mem_edgeSet] at hm1
    have hm2 := mem_subgraphEdgesFinset.mp he₂
    rw [← mk_edgeFst_edgeSnd e, Subgraph.mem_edgeSet] at hm2
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · rw [slotOf_fst _ _ _ _ _ (mem_subgraphVertsFinset.mpr (H₁.edge_vert hm1)),
        slotOf_fst _ _ _ _ _ (mem_subgraphVertsFinset.mpr (H₂.edge_vert hm2))]
      exact hpt _ _ _ (Or.inl rfl)
    · rw [slotOf_snd _ _ _ _ _ (mem_subgraphVertsFinset.mpr (H₁.edge_vert hm1.symm)),
        slotOf_snd _ _ _ _ _ (mem_subgraphVertsFinset.mpr (H₂.edge_vert hm2.symm))]
      exact hpt _ _ _ (Or.inr rfl)
  constructor
  · rintro ⟨φ, hφ, hagree⟩
    rw [mem_subCopies_iff_slot] at hφ
    constructor
    · let φ₁ : SubAssignment Δ n H := fun u =>
        φ ⟨u.1, mem_subgraphVertsFinset.mpr (Or.inl (mem_subgraphVertsFinset.mp u.2))⟩
      refine ⟨φ₁, (mem_subCopies_iff_slot X H φ₁).mpr fun e => ?_,
        fun v hv x hr => hagree v (Or.inl hv) x hr⟩
      have heU : e.1 ∈ subgraphEdgesFinset (H ⊔ H') :=
        mem_subgraphEdgesFinset.mpr
          (Subgraph.edgeSet_mono le_sup_left (mem_subgraphEdgesFinset.mp e.2))
      rw [hslot_congr φ₁ φ e ⟨e.1, heU⟩ rfl fun _ _ _ _ => rfl]; exact hφ ⟨e.1, heU⟩
    · let φ₂ : SubAssignment Δ n H' := fun u =>
        φ ⟨u.1, mem_subgraphVertsFinset.mpr (Or.inr (mem_subgraphVertsFinset.mp u.2))⟩
      refine ⟨φ₂, (mem_subCopies_iff_slot X H' φ₂).mpr fun e => ?_,
        fun v hv x hr => hagree v (Or.inr hv) x hr⟩
      have heU : e.1 ∈ subgraphEdgesFinset (H ⊔ H') :=
        mem_subgraphEdgesFinset.mpr
          (Subgraph.edgeSet_mono le_sup_right (mem_subgraphEdgesFinset.mp e.2))
      rw [hslot_congr φ₂ φ e ⟨e.1, heU⟩ rfl fun _ _ _ _ => rfl]; exact hφ ⟨e.1, heU⟩
  · rintro ⟨⟨φ₁, hφ₁, h1⟩, ⟨φ₂, hφ₂, h2⟩⟩
    rw [mem_subCopies_iff_slot] at hφ₁ hφ₂
    let φ : SubAssignment Δ n (H ⊔ H') := fun u =>
      if hu : u.1 ∈ H.verts then φ₁ ⟨u.1, mem_subgraphVertsFinset.mpr hu⟩
      else φ₂ ⟨u.1, mem_subgraphVertsFinset.mpr (by
        rcases mem_subgraphVertsFinset.mp u.2 with h | h
        · exact (hu h).elim
        · exact h)⟩
    have hφ_on_H : ∀ (v : V) (hv : v ∈ H.verts),
        φ ⟨v, mem_subgraphVertsFinset.mpr (Or.inl hv)⟩ =
          φ₁ ⟨v, mem_subgraphVertsFinset.mpr hv⟩ := fun v hv => by
      dsimp only [φ]; simp only [hv, ↓reduceDIte]
    have hφ_on_H' : ∀ (v : V) (hv : v ∈ H'.verts),
        φ ⟨v, mem_subgraphVertsFinset.mpr (Or.inr hv)⟩ =
          φ₂ ⟨v, mem_subgraphVertsFinset.mpr hv⟩ := fun v hv => by
      dsimp only [φ]
      by_cases hvH : v ∈ H.verts
      · simp only [hvH, ↓reduceDIte]
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hshared v hvH hv)
        rw [h1 v hvH x hx, h2 v hv x hx]
      · simp only [hvH, ↓reduceDIte]
    refine ⟨φ, (mem_subCopies_iff_slot X (H ⊔ H') φ).mpr fun e => ?_, fun v hv x hr => ?_⟩
    · have heU := mem_subgraphEdgesFinset.mp e.2
      rw [Subgraph.edgeSet_sup, Set.mem_union] at heU
      rcases heU with heH | heH'
      · rw [hslot_congr φ φ₁ e ⟨e.1, mem_subgraphEdgesFinset.mpr heH⟩ rfl fun v _ hv1 _ =>
          hφ_on_H v (mem_subgraphVertsFinset.mp hv1)]
        exact hφ₁ ⟨e.1, mem_subgraphEdgesFinset.mpr heH⟩
      · rw [hslot_congr φ φ₂ e ⟨e.1, mem_subgraphEdgesFinset.mpr heH'⟩ rfl fun v _ hv2 _ =>
          hφ_on_H' v (mem_subgraphVertsFinset.mp hv2)]
        exact hφ₂ ⟨e.1, mem_subgraphEdgesFinset.mpr heH'⟩
    · rcases hv with hvH | hvH'
      · rw [hφ_on_H v hvH]; exact h1 v hvH x hr
      · rw [hφ_on_H' v hvH']; exact h2 v hvH' x hr

omit [DecidableEq V] in
/-- `partSize Δ n v ≤ n` for `n ≥ 1` (since `Δ.α v ≤ 1`). -/
lemma partSize_le_n {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {n : ℕ} (hn : 1 ≤ n) (v : V) :
    partSize Δ n v ≤ n := by
  have h1 : (partSize Δ n v : ℝ) ≤ (n : ℝ) :=
    (partSize_le_rpow Δ n v).trans
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Δ.α_le_one v)).trans_eq
        (Real.rpow_one _))
  exact_mod_cast h1

omit [DecidableEq V] in
lemma partSize_lt_two_pow_vertWordBits {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {n : ℕ} (hn : 1 ≤ n) (v : V) (x : Fin (partSize Δ n v)) :
    x.val < 2 ^ vertWordBits n :=
  lt_of_lt_of_le (lt_of_lt_of_le x.isLt (partSize_le_n Δ hn v)) (lt_two_pow_vertWordBits n).le

/-- Recursive exact tree validity `ValidSubtree X H w ρ rem bs t`:
- `t` is `TreeOK w bs t`,
- bit `0` of `t` is `true` iff `ExtendsTo X H ρ`,
- for `rem = v :: rem'` and `bs = b :: bs'`:
  - every non-null child encodes a vertex `x : Fin (partSize Δ n v)` and recursively satisfies
    `ValidSubtree X H w (Function.update ρ v (some x)) rem' bs'`,
  - distinct non-null children carry distinct root words,
  - every `x` with `ExtendsTo X H (Function.update ρ v (some x))` appears as some non-null child. -/
@[expose] def ValidSubtree {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H : G.Subgraph) (w : ℕ) (ρ : PartialAssign Δ n) :
    (rem : List V) → (bs : List ℕ) → (Fin (treeBits w bs) → Bool) → Prop
  | [], [], t => WordOK t ∧ (t ⟨0, treeBits_pos w []⟩ = true ↔ ExtendsTo X H ρ)
  | v :: rem', b :: bs', t =>
      TreeOK w (b :: bs') t ∧
      (treeRootWord t 0 = true ↔ ExtendsTo X H ρ) ∧
      (∀ i : Fin b, treeChild t i ⟨0, treeBits_pos w bs'⟩ = true →
        ∃ x : Fin (partSize Δ n v),
          treeRootWord (treeChild t i) = encodeNatWord w x.val ∧
          ValidSubtree X H w (Function.update ρ v (some x)) rem' bs' (treeChild t i)) ∧
      (∀ i₁ i₂ : Fin b,
        treeChild t i₁ ⟨0, treeBits_pos w bs'⟩ = true →
        treeChild t i₂ ⟨0, treeBits_pos w bs'⟩ = true →
        treeRootWord (treeChild t i₁) = treeRootWord (treeChild t i₂) → i₁ = i₂) ∧
      (∀ x : Fin (partSize Δ n v),
        ExtendsTo X H (Function.update ρ v (some x)) →
        ∃ i : Fin b,
          treeChild t i ⟨0, treeBits_pos w bs'⟩ = true ∧
          treeRootWord (treeChild t i) = encodeNatWord w x.val)
  | _, _, _ => False

lemma validSubtree_treeOK {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H : G.Subgraph}
    {w : ℕ} {ρ : PartialAssign Δ n} {rem : List V} {bs : List ℕ}
    {t : Fin (treeBits w bs) → Bool} (hv : ValidSubtree X H w ρ rem bs t) :
    TreeOK w bs t := by
  cases rem with
  | nil => cases bs with
    | nil => exact hv.1
    | cons _ _ => exact hv.elim
  | cons _ _ => cases bs with
    | nil => exact hv.elim
    | cons _ _ => exact hv.1

lemma validSubtree_root_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H : G.Subgraph}
    {w : ℕ} {ρ : PartialAssign Δ n} {rem : List V} {bs : List ℕ}
    {t : Fin (treeBits w bs) → Bool} (hv : ValidSubtree X H w ρ rem bs t) :
    t ⟨0, treeBits_pos w bs⟩ = true ↔ ExtendsTo X H ρ := by
  cases rem with
  | nil => cases bs with
    | nil => exact hv.2
    | cons _ _ => exact hv.elim
  | cons _ _ => cases bs with
    | nil => exact hv.elim
    | cons _ _ => exact hv.2.1

/-- Full tree validity predicate for Rosenthal's representation `T(H, π)` of `Sub_X(H)`. -/
@[expose] def ValidTree {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H : G.Subgraph) (π : List V)
    (t : Fin (treeBits (vertWordBits n) (treeShape Δ n H π)) → Bool) : Prop :=
  ValidSubtree X H (vertWordBits n) (fun _ => none) π (treeShape Δ n H π) t

lemma validTree_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    (H : G.Subgraph) (π : List V)
    (t : Fin (treeBits (vertWordBits n) (treeShape Δ n H π)) → Bool) :
    ValidTree X H π t ↔
      ValidSubtree X H (vertWordBits n) (fun _ => none) π (treeShape Δ n H π) t := Iff.rfl

lemma validTree_root_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H : G.Subgraph} {π : List V}
    {t : Fin (treeBits (vertWordBits n) (treeShape Δ n H π)) → Bool}
    (hv : ValidTree X H π t) :
    t ⟨0, treeBits_pos _ _⟩ = true ↔ (subCopies X H).Nonempty :=
  (validSubtree_root_iff hv).trans (extendsTo_none_iff X H)

/-- On any `goodBound G n`-good host graph `X`, the number of values `x : Fin (partSize Δ n π[d])`
extending a partial assignment supported on `π.take d` to `H` is at most `branchCap Δ n H π d`. -/
theorem card_extending_le_branchCap {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n}
    (hGood : IsGoodGraph Δ n (goodBound G n) X)
    {H : G.Subgraph} {π : List V} (hπ : IsVertOrdering H π)
    {d : ℕ} (hd : d < π.length) {ρ : PartialAssign Δ n}
    (hsupp : ∀ u : V, ρ u ≠ none ↔ u ∈ π.take d) :
    (@Finset.filter (Fin (partSize Δ n π[d]))
        (fun x => ExtendsTo X H (Function.update ρ π[d] (some x)))
        (Classical.decPred _) Finset.univ).card ≤
      branchCap Δ n H π ⟨d, hd⟩ := by
  classical
  let A := prefixSubgraph G π d
  have hAH : A ≤ H := prefixSubgraph_le_subgraph hπ d
  have hvH : π[d] ∈ H.verts := (hπ.2 π[d]).mp (List.getElem_mem hd)
  have hvNotA : π[d] ∉ A.verts := by
    intro hmem
    have htake : π[d] ∈ π.take d := hmem
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp htake
    have hj_lt' : j < d := by
      have := List.length_take_le d π; omega
    have hget : (π.take d)[j] = π[j] := List.getElem_take
    rw [hget] at hj_eq
    have heq_idx := (List.Nodup.getElem_inj_iff hπ.1).mp hj_eq
    omega
  let 𝒜 : SubAssignment Δ n A := fun u =>
    have hmem : u.1 ∈ π.take d := mem_subgraphVertsFinset.mp u.2
    Option.get (ρ u.1) (Option.isSome_iff_ne_none.mpr ((hsupp u.1).mpr hmem))
  have hsub :
      (Finset.univ.filter fun x : Fin (partSize Δ n π[d]) =>
          ExtendsTo X H (Function.update ρ π[d] (some x))) ⊆
        extendingValues X hAH 𝒜 hvH := by
    intro x hx
    obtain ⟨φ, hφ, hagree⟩ := (Finset.mem_filter.mp hx).2
    rw [extendingValues_eq, Finset.mem_image]
    refine ⟨φ, ?_, ?_⟩
    · rw [mem_extensions_iff]
      refine ⟨funext fun u => ?_, (mem_subCopies_iff X H φ).mp hφ⟩
      have hu_take : u.1 ∈ π.take d := mem_subgraphVertsFinset.mp u.2
      have hne : u.1 ≠ π[d] := fun heq => hvNotA (heq ▸ hu_take)
      have hsome : ρ u.1 = some (𝒜 u) := (Option.some_get _).symm
      exact hagree u.1 (hAH.1 hu_take) (𝒜 u) (by rw [Function.update_of_ne hne]; exact hsome)
    · exact hagree π[d] hvH x (by simp)
  have hcard_le :
      ((Finset.univ.filter fun x : Fin (partSize Δ n π[d]) =>
          ExtendsTo X H (Function.update ρ π[d] (some x))).card : ℝ) ≤
        goodBound G n * (n : ℝ) ^ (phiExp Δ H π ⟨d, hd⟩) := by
    have h1 : ((Finset.univ.filter fun x : Fin (partSize Δ n π[d]) =>
        ExtendsTo X H (Function.update ρ π[d] (some x))).card : ℝ) ≤
        ((extendingValues X hAH 𝒜 hvH).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 := hGood H A hAH 𝒜 π[d] hvH hvNotA
    have hAv : addVertexSubgraph A π[d] = prefixSubgraph G π (d + 1) :=
      (prefixSubgraph_succ G π ⟨d, hd⟩).symm
    rw [hAv] at h2
    exact h1.trans h2
  have hceil : (Finset.univ.filter fun x : Fin (partSize Δ n π[d]) =>
      ExtendsTo X H (Function.update ρ π[d] (some x))).card ≤
      Nat.ceil (goodBound G n * (n : ℝ) ^ (phiExp Δ H π ⟨d, hd⟩)) := by
    exact Nat.le_of_lt_succ (by
      have hlt : ((Finset.univ.filter fun x : Fin (partSize Δ n π[d]) =>
          ExtendsTo X H (Function.update ρ π[d] (some x))).card : ℝ) <
          ((Nat.ceil (goodBound G n * (n : ℝ) ^ (phiExp Δ H π ⟨d, hd⟩)) + 1 : ℕ) : ℝ) := by
        have h3 := Nat.le_ceil (goodBound G n * (n : ℝ) ^ (phiExp Δ H π ⟨d, hd⟩))
        push_cast; linarith
      exact_mod_cast hlt)
  exact hceil.trans (le_max_right _ _)

end TreeValidity

/-! ### Part 3: Finite Randomized AC⁰ Circuit Calculus -/

section RandAC0Calculus

/-- A finite probability distribution `(Ω, μ)` over unbounded-fan-in Boolean circuits
`AC0Circuit inBits outBits`. -/
structure RandAC0 (inBits outBits : ℕ) where
  /-- Finite sample space of random seeds. -/
  Ω : Type
  /-- Fintype instance on the sample space `Ω`. -/
  [fintypeΩ : Fintype Ω]
  /-- Probability mass function on the sample space `Ω`. -/
  μ : PMF Ω
  /-- Circuit realization indexed by a random seed `ω : Ω`. -/
  circ : Ω → AC0Circuit inBits outBits

instance RandAC0.instFintypeΩ {inBits outBits : ℕ} (R : RandAC0 inBits outBits) :
    Fintype R.Ω := R.fintypeΩ

/-- Error probability `Pr_{ω ~ R.μ}[¬ Q (ac0Eval (R.circ ω) x)]` written as a pointwise `if` sum
over `Finset.univ` (avoiding `DecidablePred` instance mismatches on `Finset.filter`). -/
@[expose] noncomputable def RandAC0.failProb {inBits outBits : ℕ} (R : RandAC0 inBits outBits)
    (x : Fin inBits → Bool) (Q : (Fin outBits → Bool) → Prop) : ℝ :=
  ∑ ω : R.Ω, @ite ℝ (Q (ac0Eval (R.circ ω) x)) (Classical.propDecidable _) 0 (R.μ ω).toReal

lemma RandAC0.failProb_eq {inBits outBits : ℕ} (R : RandAC0 inBits outBits)
    (x : Fin inBits → Bool) (Q : (Fin outBits → Bool) → Prop) :
    R.failProb x Q =
      ∑ ω : R.Ω, @ite ℝ (Q (ac0Eval (R.circ ω) x)) (Classical.propDecidable _) 0
        (R.μ ω).toReal := rfl

lemma RandAC0.failProb_nonneg {inBits outBits : ℕ} (R : RandAC0 inBits outBits)
    (x : Fin inBits → Bool) (Q : (Fin outBits → Bool) → Prop) :
    0 ≤ R.failProb x Q :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

lemma RandAC0.failProb_mono {inBits outBits : ℕ} (R : RandAC0 inBits outBits)
    (x : Fin inBits → Bool) {Q₁ Q₂ : (Fin outBits → Bool) → Prop}
    (himp : ∀ y, Q₁ y → Q₂ y) :
    R.failProb x Q₂ ≤ R.failProb x Q₁ := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : Q₁ (ac0Eval (R.circ ω) x)
  · have h2 : Q₂ (ac0Eval (R.circ ω) x) := himp _ h1
    simp [h1, h2]
  · by_cases h2 : Q₂ (ac0Eval (R.circ ω) x)
    · simp [h1, h2, ENNReal.toReal_nonneg]
    · simp [h1, h2]

lemma RandAC0.failProb_congr {inBits outBits : ℕ} (R : RandAC0 inBits outBits)
    (x : Fin inBits → Bool) {Q₁ Q₂ : (Fin outBits → Bool) → Prop}
    (hiff : ∀ ω, Q₁ (ac0Eval (R.circ ω) x) ↔ Q₂ (ac0Eval (R.circ ω) x)) :
    R.failProb x Q₁ = R.failProb x Q₂ := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h1 : Q₁ (ac0Eval (R.circ ω) x)
  · simp [h1, (hiff ω).mp h1]
  · have h2 : ¬ Q₂ (ac0Eval (R.circ ω) x) := fun h => h1 ((hiff ω).mpr h)
    simp [h1, h2]

/-- Lift a deterministic `AC0Circuit` into `RandAC0` (on `Unit`, zero error). -/
@[expose] noncomputable def RandAC0.det {inBits outBits : ℕ} (C : AC0Circuit inBits outBits) :
    RandAC0 inBits outBits :=
  { Ω := Unit, μ := PMF.pure (), circ := fun _ => C }

lemma RandAC0.det_Ω {inBits outBits : ℕ} (C : AC0Circuit inBits outBits) :
    (RandAC0.det C).Ω = Unit := rfl
lemma RandAC0.det_μ {inBits outBits : ℕ} (C : AC0Circuit inBits outBits) :
    (RandAC0.det C).μ = PMF.pure () := rfl
lemma RandAC0.det_circ {inBits outBits : ℕ} (C : AC0Circuit inBits outBits)
    (ω : (RandAC0.det C).Ω) : (RandAC0.det C).circ ω = C := rfl
lemma RandAC0.det_depth {inBits outBits : ℕ} (C : AC0Circuit inBits outBits)
    (ω : (RandAC0.det C).Ω) : ((RandAC0.det C).circ ω).depth = C.depth := rfl
lemma RandAC0.det_wireCount {inBits outBits : ℕ} (C : AC0Circuit inBits outBits)
    (ω : (RandAC0.det C).Ω) : wireCount ((RandAC0.det C).circ ω) = wireCount C := rfl
lemma RandAC0.det_failProb {inBits outBits : ℕ} (C : AC0Circuit inBits outBits)
    (x : Fin inBits → Bool) (Q : (Fin outBits → Bool) → Prop) (hQ : Q (ac0Eval C x)) :
    (RandAC0.det C).failProb x Q = 0 := by simp [RandAC0.failProb, RandAC0.det, hQ]
lemma RandAC0.det_failProb_eq {inBits outBits : ℕ} (C : AC0Circuit inBits outBits)
    (x : Fin inBits → Bool) (Q : (Fin outBits → Bool) → Prop) :
    (RandAC0.det C).failProb x Q =
      @ite ℝ (Q (ac0Eval C x)) (Classical.propDecidable _) 0 1 := by
  dsimp only [RandAC0.failProb, RandAC0.det]; simp

/-- Cast input/output bit-widths of a `RandAC0`. -/
@[expose] noncomputable def RandAC0.cast {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (R : RandAC0 n₁ m₁) : RandAC0 n₂ m₂ :=
  { Ω := R.Ω, μ := R.μ, circ := fun ω => castCircuit hn hm (R.circ ω) }

lemma RandAC0.cast_Ω {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (R : RandAC0 n₁ m₁) :
    (R.cast hn hm).Ω = R.Ω := rfl
lemma RandAC0.cast_circ {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (R : RandAC0 n₁ m₁)
    (ω : (R.cast hn hm).Ω) : (R.cast hn hm).circ ω = castCircuit hn hm (R.circ ω) := rfl
lemma RandAC0.cast_failProb {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (R : RandAC0 n₁ m₁)
    (x : Fin n₂ → Bool) (Q : (Fin m₂ → Bool) → Prop) :
    (R.cast hn hm).failProb x Q =
      ∑ ω : R.Ω, @ite ℝ (Q (ac0Eval (castCircuit hn hm (R.circ ω)) x))
        (Classical.propDecidable _) 0 (R.μ ω).toReal := rfl
lemma RandAC0.cast_det_circ {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (C : AC0Circuit n₁ m₁) (ω : ((RandAC0.det C).cast hn hm).Ω) :
    ((RandAC0.det C).cast hn hm).circ ω = castCircuit hn hm C := rfl
lemma RandAC0.cast_det_failProb {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (C : AC0Circuit n₁ m₁) (x : Fin n₂ → Bool) (Q : (Fin m₂ → Bool) → Prop)
    (hQ : Q (ac0Eval (castCircuit hn hm C) x)) :
    ((RandAC0.det C).cast hn hm).failProb x Q = 0 := by
  dsimp only [RandAC0.failProb, RandAC0.cast, RandAC0.det]
  simp only [Fintype.sum_unique, PMF.pure_apply_self, ENNReal.toReal_one, ite_eq_left_iff]
  exact fun h => absurd hQ h

/-- Independent sequential composition `R₂.comp R₁` on product randomness `R₁.Ω × R₂.Ω`. -/
@[expose] noncomputable def RandAC0.comp {n m k : ℕ} (R₂ : RandAC0 m k) (R₁ : RandAC0 n m) :
    RandAC0 n k :=
  { Ω := R₁.Ω × R₂.Ω, μ := R₁.μ.bind fun ω₁ => R₂.μ.map fun ω₂ => (ω₁, ω₂),
    circ := fun ω => (R₂.circ ω.2).comp (R₁.circ ω.1) }

lemma RandAC0.comp_circ {n m k : ℕ} (R₂ : RandAC0 m k) (R₁ : RandAC0 n m)
    (ω : (R₂.comp R₁).Ω) : (R₂.comp R₁).circ ω = (R₂.circ ω.2).comp (R₁.circ ω.1) := rfl

lemma RandAC0.comp_depth_le {n m k : ℕ} (R₂ : RandAC0 m k) (R₁ : RandAC0 n m)
    {D₁ D₂ : ℕ} (h1 : ∀ ω, (R₁.circ ω).depth ≤ D₁) (h2 : ∀ ω, (R₂.circ ω).depth ≤ D₂)
    (ω : (R₂.comp R₁).Ω) :
    ((R₂.comp R₁).circ ω).depth ≤ D₁ + D₂ := by
  change ((R₂.circ ω.2).comp (R₁.circ ω.1)).depth ≤ D₁ + D₂
  have hc := Circuit.depth_comp_le (R₂.circ ω.2) (R₁.circ ω.1)
  have hd1 := h1 ω.1; have hd2 := h2 ω.2
  omega

lemma RandAC0.comp_wireCount_le {n m k : ℕ} (R₂ : RandAC0 m k) (R₁ : RandAC0 n m)
    {W₁ W₂ : ℕ} (h1 : ∀ ω, wireCount (R₁.circ ω) ≤ W₁)
    (h2 : ∀ ω, wireCount (R₂.circ ω) ≤ W₂) (ω : (R₂.comp R₁).Ω) :
    wireCount ((R₂.comp R₁).circ ω) ≤ W₁ + W₂ := by
  change wireCount ((R₂.circ ω.2).comp (R₁.circ ω.1)) ≤ W₁ + W₂
  rw [wireCount_comp]
  have hw1 := h1 ω.1; have hw2 := h2 ω.2
  omega

private lemma prodPMF_apply {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (q : PMF β) (a : α) (b : β) :
    ((p.bind fun a' => q.map fun b' => (a', b')) (a, b)).toReal = (p a).toReal * (q b).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [PMF.bind_apply, tsum_fintype]
  have hsingle : ∀ a' : α,
      p a' * (q.map (fun b' => (a', b'))) (a, b) = if a' = a then p a * q b else 0 := by
    intro a'
    rw [PMF.map_apply, tsum_fintype]
    by_cases ha : a' = a
    · subst ha
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [hne.symm]
      · intro hnot; exact (hnot (Finset.mem_univ b)).elim
    · simp only [ha, ↓reduceIte, Prod.mk.injEq, Ne.symm ha, false_and,
        Finset.sum_const_zero, mul_zero]
  simp_rw [hsingle, Finset.sum_ite_eq']
  simp [ENNReal.toReal_mul]

/-- Union bound for independent sequential composition `R₂.comp R₁`. -/
theorem RandAC0.comp_failProb_le {n m k : ℕ} (R₂ : RandAC0 m k) (R₁ : RandAC0 n m)
    (x : Fin n → Bool) (Q₁ : (Fin m → Bool) → Prop) (Q₂ : (Fin k → Bool) → Prop)
    {ε₁ ε₂ : ℝ} (hε₂_nn : 0 ≤ ε₂) (hε₁ : R₁.failProb x Q₁ ≤ ε₁)
    (hε₂ : ∀ y, Q₁ y → R₂.failProb y Q₂ ≤ ε₂) :
    (R₂.comp R₁).failProb x Q₂ ≤ ε₁ + ε₂ := by
  classical
  dsimp only [RandAC0.failProb, RandAC0.comp]
  rw [Fintype.sum_prod_type]
  have hsum2_one : ∑ ω₂ : R₂.Ω, (R₂.μ ω₂).toReal = 1 := Cslib.Probability.PMF.sum_toReal _
  have hsum1_one : ∑ ω₁ : R₁.Ω, (R₁.μ ω₁).toReal = 1 := Cslib.Probability.PMF.sum_toReal _
  refine le_trans (Finset.sum_le_sum fun ω₁ _ =>
      show ∑ ω₂ : R₂.Ω, _ ≤
          (if Q₁ (ac0Eval (R₁.circ ω₁) x) then (0 : ℝ) else (R₁.μ ω₁).toReal) +
            (R₁.μ ω₁).toReal * ε₂ from ?_) ?_
  · have hterm : ∀ ω₂ : R₂.Ω,
        ((R₁.μ.bind fun ω₁' => R₂.μ.map fun ω₂' => (ω₁', ω₂')) (ω₁, ω₂)).toReal =
          (R₁.μ ω₁).toReal * (R₂.μ ω₂).toReal := fun ω₂ => prodPMF_apply R₁.μ R₂.μ ω₁ ω₂
    simp_rw [hterm]
    by_cases h1 : Q₁ (ac0Eval (R₁.circ ω₁) x)
    · simp only [h1, ↓reduceIte, zero_add]
      have h2 := hε₂ (ac0Eval (R₁.circ ω₁) x) h1
      unfold RandAC0.failProb at h2
      calc ∑ ω₂ : R₂.Ω, _
          = (R₁.μ ω₁).toReal * ∑ ω₂ : R₂.Ω,
              (if Q₂ (ac0Eval (R₂.circ ω₂) (ac0Eval (R₁.circ ω₁) x))
                then (0 : ℝ) else (R₂.μ ω₂).toReal) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₂ _ => ?_
            have hev : ac0Eval ((R₂.circ ω₂).comp (R₁.circ ω₁)) x =
                ac0Eval (R₂.circ ω₂) (ac0Eval (R₁.circ ω₁) x) := Circuit.eval_comp _ _ _
            by_cases h2' : Q₂ (ac0Eval (R₂.circ ω₂) (ac0Eval (R₁.circ ω₁) x)) <;>
              simp [hev, h2']
        _ ≤ (R₁.μ ω₁).toReal * ε₂ := mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
    · simp only [h1, ↓reduceIte]
      have hle1 : ∑ ω₂ : R₂.Ω,
            (if Q₂ (ac0Eval ((R₂.circ ω₂).comp (R₁.circ ω₁)) x)
              then (0 : ℝ) else (R₁.μ ω₁).toReal * (R₂.μ ω₂).toReal) ≤
          (R₁.μ ω₁).toReal := by
        calc ∑ ω₂ : R₂.Ω, _
            ≤ ∑ ω₂ : R₂.Ω, (R₁.μ ω₁).toReal * (R₂.μ ω₂).toReal :=
              Finset.sum_le_sum fun ω₂ _ => by split_ifs <;> [positivity; exact le_rfl]
          _ = (R₁.μ ω₁).toReal * ∑ ω₂ : R₂.Ω, (R₂.μ ω₂).toReal := (Finset.mul_sum _ _ _).symm
          _ = (R₁.μ ω₁).toReal := by rw [hsum2_one, mul_one]
      have hnn : 0 ≤ (R₁.μ ω₁).toReal * ε₂ := mul_nonneg ENNReal.toReal_nonneg hε₂_nn
      linarith
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1_one]
    unfold RandAC0.failProb at hε₁; linarith

/-- Independent parallel pairing `R₁.append R₂` on the same input bits `Fin n → Bool`. -/
@[expose] noncomputable def RandAC0.pair {n m₁ m₂ : ℕ} (R₁ : RandAC0 n m₁) (R₂ : RandAC0 n m₂) :
    RandAC0 n (m₁ + m₂) where
  Ω := R₁.Ω × R₂.Ω
  μ := R₁.μ.bind fun ω₁ => R₂.μ.map fun ω₂ => (ω₁, ω₂)
  circ := fun ω => (R₁.circ ω.1).append (R₂.circ ω.2)

lemma RandAC0.pair_depth_le {n m₁ m₂ : ℕ} (R₁ : RandAC0 n m₁) (R₂ : RandAC0 n m₂)
    {D₁ D₂ : ℕ} (h1 : ∀ ω, (R₁.circ ω).depth ≤ D₁) (h2 : ∀ ω, (R₂.circ ω).depth ≤ D₂)
    (ω : (R₁.pair R₂).Ω) : ((R₁.pair R₂).circ ω).depth ≤ max D₁ D₂ :=
  (Circuit.depth_append_le _ _).trans (max_le_max (h1 ω.1) (h2 ω.2))

lemma RandAC0.pair_wireCount_le {n m₁ m₂ : ℕ} (R₁ : RandAC0 n m₁) (R₂ : RandAC0 n m₂)
    {W₁ W₂ : ℕ} (h1 : ∀ ω, wireCount (R₁.circ ω) ≤ W₁)
    (h2 : ∀ ω, wireCount (R₂.circ ω) ≤ W₂) (ω : (R₁.pair R₂).Ω) :
    wireCount ((R₁.pair R₂).circ ω) ≤ W₁ + W₂ := by
  change wireCount ((R₁.circ ω.1).append (R₂.circ ω.2)) ≤ W₁ + W₂
  rw [wireCount_append]; exact Nat.add_le_add (h1 ω.1) (h2 ω.2)

theorem RandAC0.pair_failProb_le {n m₁ m₂ : ℕ} (R₁ : RandAC0 n m₁) (R₂ : RandAC0 n m₂)
    (x : Fin n → Bool) (Q₁ : (Fin m₁ → Bool) → Prop) (Q₂ : (Fin m₂ → Bool) → Prop)
    {ε₁ ε₂ : ℝ} (hε₁ : R₁.failProb x Q₁ ≤ ε₁) (hε₂ : R₂.failProb x Q₂ ≤ ε₂) :
    (R₁.pair R₂).failProb x (fun z =>
      Q₁ (fun i => z (Fin.castAdd m₂ i)) ∧ Q₂ (fun j => z (Fin.natAdd m₁ j))) ≤ ε₁ + ε₂ := by
  classical
  dsimp only [RandAC0.failProb, RandAC0.pair]
  rw [Fintype.sum_prod_type]
  have hsum1 : ∑ ω₁ : R₁.Ω, (R₁.μ ω₁).toReal = 1 := Cslib.Probability.PMF.sum_toReal _
  have hsum2 : ∑ ω₂ : R₂.Ω, (R₂.μ ω₂).toReal = 1 := Cslib.Probability.PMF.sum_toReal _
  refine le_trans (Finset.sum_le_sum fun ω₁ _ => Finset.sum_le_sum fun ω₂ _ =>
      show _ ≤ (if Q₁ (ac0Eval (R₁.circ ω₁) x) then (0 : ℝ)
          else (R₁.μ ω₁).toReal * (R₂.μ ω₂).toReal) +
        (if Q₂ (ac0Eval (R₂.circ ω₂) x) then (0 : ℝ)
          else (R₁.μ ω₁).toReal * (R₂.μ ω₂).toReal) from ?_) ?_
  · rw [prodPMF_apply]
    have hnn : 0 ≤ (R₁.μ ω₁).toReal * (R₂.μ ω₂).toReal := by positivity
    by_cases h1 : Q₁ (ac0Eval (R₁.circ ω₁) x) <;> by_cases h2 : Q₂ (ac0Eval (R₂.circ ω₂) x) <;>
      simp [h1, h2]
    linarith
  · calc ∑ ω₁ : R₁.Ω, ∑ ω₂ : R₂.Ω,
            ((if Q₁ (ac0Eval (R₁.circ ω₁) x) then (0 : ℝ)
                else (R₁.μ ω₁).toReal * (R₂.μ ω₂).toReal) +
             (if Q₂ (ac0Eval (R₂.circ ω₂) x) then (0 : ℝ)
                else (R₁.μ ω₁).toReal * (R₂.μ ω₂).toReal))
        = (∑ ω₁, if Q₁ (ac0Eval (R₁.circ ω₁) x) then (0 : ℝ) else (R₁.μ ω₁).toReal) +
          (∑ ω₂, if Q₂ (ac0Eval (R₂.circ ω₂) x) then (0 : ℝ) else (R₂.μ ω₂).toReal) := by
          simp_rw [Finset.sum_add_distrib]; congr 1
          · refine Finset.sum_congr rfl fun ω₁ _ => ?_
            split_ifs <;> [simp; rw [← Finset.mul_sum, hsum2, mul_one]]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω₂ _ => ?_
            split_ifs <;> [simp; rw [← Finset.sum_mul, hsum1, one_mul]]
      _ ≤ ε₁ + ε₂ := by unfold RandAC0.failProb at hε₁ hε₂; linarith

/-- Union bound over a finite index set `ι` for a single shared `RandAC0` distribution. -/
lemma RandAC0.failProb_forall_le {inBits outBits : ℕ} {ι : Type*} [Fintype ι]
    (R : RandAC0 inBits outBits) (x : Fin inBits → Bool)
    (P : ι → (Fin outBits → Bool) → Prop) :
    R.failProb x (fun y => ∀ i : ι, P i y) ≤ ∑ i : ι, R.failProb x (P i) := by
  classical
  unfold RandAC0.failProb; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hnn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ (if P i (ac0Eval (R.circ ω) x) then (0 : ℝ) else (R.μ ω).toReal) :=
    fun i _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  split_ifs with hall
  · exact Finset.sum_nonneg hnn
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have hle := Finset.single_le_sum hnn (Finset.mem_univ i₀)
    simpa [hi₀] using hle

/-- Shared-randomness parallel application of `R` at depth `d` inside a tree of shape `bs`. -/
@[expose] noncomputable def RandAC0.mapAtDepth (w d : ℕ) (bs bsOut : List ℕ)
    (R : RandAC0 (treeBits w (bs.drop d)) (treeBits w bsOut)) :
    RandAC0 (treeBits w bs) (treeBits w (bs.take d ++ bsOut)) where
  Ω := R.Ω
  μ := R.μ
  circ := fun ω => Papers.lipics_ipec_2019_24.mapAtDepth w d bs bsOut (R.circ ω)

lemma RandAC0.mapAtDepth_depth_le (w d : ℕ) (bs bsOut : List ℕ)
    (R : RandAC0 (treeBits w (bs.drop d)) (treeBits w bsOut))
    {D : ℕ} (hD : ∀ ω, (R.circ ω).depth ≤ D) (ω : (R.mapAtDepth w d bs bsOut).Ω) :
    ((R.mapAtDepth w d bs bsOut).circ ω).depth ≤ D :=
  (depth_mapAtDepth_le w d bs bsOut (R.circ ω)).trans (hD ω)

lemma RandAC0.mapAtDepth_wireCount_le (w d : ℕ) (bs bsOut : List ℕ)
    (R : RandAC0 (treeBits w (bs.drop d)) (treeBits w bsOut))
    {W : ℕ} (hW : ∀ ω, wireCount (R.circ ω) ≤ W) (ω : (R.mapAtDepth w d bs bsOut).Ω) :
    wireCount ((R.mapAtDepth w d bs bsOut).circ ω) ≤ (bs.take d).prod * W := by
  change wireCount (Papers.lipics_ipec_2019_24.mapAtDepth w d bs bsOut (R.circ ω)) ≤ _
  rw [wireCount_mapAtDepth]
  exact Nat.mul_le_mul_left _ (hW ω)

/-- Clean universal polynomial wire-count bound for `hashCircuit` (eliminating `Nat.div`):
for all `1 ≤ m` and `1 ≤ r`, `wireCount (hashCircuit l m w r h g) ≤ 200*r^3*(l+m)*(l+w+2)`. -/
lemma wireCount_hashCircuit_simple_le {l m w r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (h : Fin l → Fin m) (g : Fin r → Fin l → Fin (hashBuckets r)) :
    wireCount (hashCircuit l m w r h g) ≤ 200 * r ^ 3 * (l + m) * (l + w + 2) := by
  have hwc := wireCount_hashCircuit_le l m w r h g
  have hmdiv : m * (l / m) ≤ l := Nat.mul_div_le l m
  have hcap_le : hashCap l m r ≤ 8 * r * (l + 1) := by
    rw [hashCap_eq]
    have hdiv : l / m ≤ l := Nat.div_le_self l m
    have h1 : l / m + 1 + 3 * r ≤ 4 * r * (l + 1) := by nlinarith
    nlinarith
  have hmcap_le : m * hashCap l m r ≤ 8 * r * (l + m) := by
    rw [hashCap_eq]
    have h1 : m * (l / m + 1 + 3 * r) = m * (l / m) + m + 3 * r * m := by ring
    have h2 : m * (l / m) + m + 3 * r * m ≤ 4 * r * (l + m) := by nlinarith
    nlinarith
  have hterm1 : m * (3 * r * (hashCap l m r) ^ 2) ≤ 192 * r ^ 3 * (l + m) * (l + 1) := by
    have hsq : m * (hashCap l m r) ^ 2 = (m * hashCap l m r) * hashCap l m r := by ring
    have h1 : (m * hashCap l m r) * hashCap l m r ≤ (8 * r * (l + m)) * (8 * r * (l + 1)) :=
      Nat.mul_le_mul hmcap_le hcap_le
    nlinarith
  have hterm2 : m * (r + r ^ 2) ≤ 2 * r ^ 3 * (l + m) * (l + 1) := by
    have hr2 : r ≤ r ^ 2 := Nat.le_self_pow (by omega) r
    have hr3 : r ^ 2 ≤ r ^ 3 := by nlinarith
    have hm1 : m ≤ (l + m) * (l + 1) := by nlinarith
    nlinarith
  have hterm3 : m * (3 * r * hashCap l m r * (w + 1)) ≤ 24 * r ^ 3 * (l + m) * (w + 1) := by
    have h1 : m * (3 * r * hashCap l m r * (w + 1)) = 3 * r * (m * hashCap l m r) * (w + 1) := by
      ring
    have h2 : 3 * r * (m * hashCap l m r) ≤ 24 * r ^ 2 * (l + m) := by nlinarith
    have hr23 : r ^ 2 ≤ r ^ 3 := by nlinarith
    have h3 : 24 * r ^ 2 * (l + m) ≤ 24 * r ^ 3 * (l + m) := by nlinarith
    exact (h1 ▸ Nat.mul_le_mul_right (w + 1) (h2.trans h3))
  have htot : m * (3 * r * (hashCap l m r) ^ 2 + r + r ^ 2 + 3 * r * hashCap l m r * (w + 1)) =
      m * (3 * r * (hashCap l m r) ^ 2) + m * (r + r ^ 2) +
        m * (3 * r * hashCap l m r * (w + 1)) := by ring
  nlinarith

/-- Package `hashCircuit` + `hashDist` as a `RandAC0`! -/
@[expose] noncomputable def RandAC0.hash (l m w r : ℕ) (hm : 0 < m) (hr : 1 ≤ r) :
    RandAC0 (l * (w + 1)) ((m * hashBuckets r) * (w + 1)) where
  Ω := (Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r))
  μ := hashDist l m r hm hr
  circ := fun hg => hashCircuit l m w r hg.1 hg.2

lemma RandAC0.hash_Ω (l m w r : ℕ) (hm : 0 < m) (hr : 1 ≤ r) :
    (RandAC0.hash l m w r hm hr).Ω =
      ((Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r))) := rfl

lemma RandAC0.hash_μ (l m w r : ℕ) (hm : 0 < m) (hr : 1 ≤ r) :
    (RandAC0.hash l m w r hm hr).μ = hashDist l m r hm hr := rfl

lemma RandAC0.hash_circ (l m w r : ℕ) (hm : 0 < m) (hr : 1 ≤ r)
    (ω : (RandAC0.hash l m w r hm hr).Ω) :
    (RandAC0.hash l m w r hm hr).circ ω = hashCircuit l m w r ω.1 ω.2 := rfl

lemma RandAC0.hash_depth_le (l m w r : ℕ) (hm : 0 < m) (hr : 1 ≤ r)
    (ω : (RandAC0.hash l m w r hm hr).Ω) :
    ((RandAC0.hash l m w r hm hr).circ ω).depth ≤ 6 :=
  depth_hashCircuit_le l m w r ω.1 ω.2

lemma RandAC0.hash_wireCount_le (l m w r : ℕ) (hm : 0 < m) (hr : 1 ≤ r)
    (ω : (RandAC0.hash l m w r hm hr).Ω) :
    wireCount ((RandAC0.hash l m w r hm hr).circ ω) ≤
      200 * r ^ 3 * (l + m) * (l + w + 2) :=
  wireCount_hashCircuit_simple_le hm hr ω.1 ω.2

lemma RandAC0.hash_failProb_le {l m w r : ℕ} (hm : 0 < m) (hr : 1 ≤ r)
    (xs : Fin l → Word w) (hok : ∀ i, WordOK (xs i))
    (hcard : (Finset.univ.filter fun i : Fin l => xs i 0 = true).card ≤ m) :
    (RandAC0.hash l m w r hm hr).failProb (packWords xs)
      (fun bits => PreservesNonNullWords xs (unpackWords bits)) ≤
      3 * (m : ℝ) * (1 / 2 : ℝ) ^ r := by
  have hlem := lemma_6_11 hm hr xs hok hcard
  refine le_trans (le_of_eq ?_) hlem
  classical
  unfold RandAC0.failProb
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : PreservesNonNullWords xs (unpackWords (ac0Eval (hashCircuit l m w r ω.1 ω.2)
      (packWords xs)))
  · simp [RandAC0.hash, h]
  · simp [RandAC0.hash, h]; rfl

private def hashChildrenRootW (w l : ℕ) (bs : List ℕ) :
    AC0Circuit (w + 1 + l * treeBits w bs) (w + 1) :=
  Circuit.wiring Unbounded.signature fun c => Fin.castAdd (l * treeBits w bs) c

private def hashChildrenExtr (w l : ℕ) (bs : List ℕ) :
    AC0Circuit (w + 1 + l * treeBits w bs) (l * (treeBits w bs - 1 + 1)) :=
  Circuit.wiring Unbounded.signature fun idx =>
    Fin.natAdd (w + 1) (Fin.cast (by rw [Nat.sub_add_cancel (treeBits_pos w bs)]) idx)

/-- Apply `hashCircuit` to the `l` child subtrees of a node (leaving the node's root word
unchanged by pure wiring). Depth `≤ 6`, wire count `≤ 200 * r^3 * (l + m) * (l + subBits + 1)`. -/
noncomputable def RandAC0.hashChildren (w : ℕ) (l m r : ℕ) (bs : List ℕ)
    (hm : 0 < m) (hr : 1 ≤ r) :
    RandAC0 (treeBits w (l :: bs)) (treeBits w ((m * hashBuckets r) :: bs)) :=
  let sub := treeBits w bs
  have hsub_eq : sub - 1 + 1 = sub := Nat.sub_add_cancel (treeBits_pos w bs)
  { Ω := (Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r))
    μ := hashDist l m r hm hr
    circ := fun hg =>
      let hashed : AC0Circuit (w + 1 + l * sub) ((m * hashBuckets r) * sub) :=
        castCircuit rfl (by rw [hsub_eq])
          ((hashCircuit l m (sub - 1) r hg.1 hg.2).comp (hashChildrenExtr w l bs))
      (hashChildrenRootW w l bs).append hashed }

lemma RandAC0.hashChildren_depth_le (w l m r : ℕ) (bs : List ℕ) (hm : 0 < m) (hr : 1 ≤ r)
    (ω : (RandAC0.hashChildren w l m r bs hm hr).Ω) :
    ((RandAC0.hashChildren w l m r bs hm hr).circ ω).depth ≤ 6 := by
  let sub := treeBits w bs
  have hsub_eq : sub - 1 + 1 = sub := Nat.sub_add_cancel (treeBits_pos w bs)
  let hg : (Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r)) := ω
  change ((hashChildrenRootW w l bs).append (castCircuit rfl (by rw [hsub_eq])
    ((hashCircuit l m (sub - 1) r hg.1 hg.2).comp (hashChildrenExtr w l bs)))).depth ≤ 6
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · dsimp only [hashChildrenRootW]; rw [depth_wiring_eq_zero]; omega
  · rw [depth_castCircuit]
    refine (Circuit.depth_comp_le _ _).trans ?_
    dsimp only [hashChildrenExtr]; rw [depth_wiring_eq_zero, Nat.add_zero]
    exact depth_hashCircuit_le _ _ _ _ _ _

lemma RandAC0.hashChildren_wireCount_le (w l m r : ℕ) (bs : List ℕ) (hm : 0 < m) (hr : 1 ≤ r)
    (ω : (RandAC0.hashChildren w l m r bs hm hr).Ω) :
    wireCount ((RandAC0.hashChildren w l m r bs hm hr).circ ω) ≤
      200 * r ^ 3 * (l + m) * (l + treeBits w bs + 1) := by
  let sub := treeBits w bs
  have hsub : 1 ≤ sub := treeBits_pos w bs
  have hsub_eq : sub - 1 + 1 = sub := Nat.sub_add_cancel hsub
  let hg : (Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r)) := ω
  change wireCount ((hashChildrenRootW w l bs).append (castCircuit rfl (by rw [hsub_eq])
    ((hashCircuit l m (sub - 1) r hg.1 hg.2).comp (hashChildrenExtr w l bs)))) ≤ _
  rw [wireCount_append, hashChildrenRootW, wireCount_wiring, Nat.zero_add, wireCount_castCircuit,
    wireCount_comp, hashChildrenExtr, wireCount_wiring, Nat.zero_add]
  have h1 := wireCount_hashCircuit_simple_le (w := sub - 1) hm hr hg.1 hg.2
  have h2 : l + (sub - 1) + 2 = l + sub + 1 := by omega
  rwa [h2] at h1

/-- An all-false bitvector is `TreeOK` for any branching list `bs`. -/
lemma allFalse_treeOK (w : ℕ) (bs : List ℕ) (u : Fin (treeBits w bs) → Bool)
    (hu : ∀ k, u k = false) : TreeOK w bs u := by
  induction bs with
  | nil => intro _ c; exact hu c
  | cons b bs ih =>
    exact ⟨fun _ c => hu _, fun i => ih _ fun k => hu _, fun _ k => hu k⟩

/-- Exact preservation of child subtrees by `RandAC0.hashChildren`. -/
theorem RandAC0.hashChildren_failProb_le {w l m r : ℕ} {bs : List ℕ}
    (hm : 0 < m) (hr : 1 ≤ r) (t : Fin (treeBits w (l :: bs)) → Bool)
    (hok : TreeOK w (l :: bs) t)
    (hcard : (Finset.univ.filter fun i : Fin l =>
        treeChild t i ⟨0, treeBits_pos w bs⟩ = true).card ≤ m) :
    (RandAC0.hashChildren w l m r bs hm hr).failProb t
      (fun t' =>
        TreeOK w ((m * hashBuckets r) :: bs) t' ∧
        treeRootWord t' = treeRootWord t ∧
        ∃ loc : Fin l → Fin (m * hashBuckets r),
          Set.InjOn loc {i : Fin l | treeChild t i ⟨0, treeBits_pos w bs⟩ = true} ∧
          (∀ i : Fin l, treeChild t i ⟨0, treeBits_pos w bs⟩ = true →
            treeChild t' (loc i) = treeChild t i) ∧
          (∀ o : Fin (m * hashBuckets r), treeChild t' o ⟨0, treeBits_pos w bs⟩ = true →
            ∃ i : Fin l, treeChild t i ⟨0, treeBits_pos w bs⟩ = true ∧ loc i = o)) ≤
      3 * (m : ℝ) * (1 / 2 : ℝ) ^ r := by
  let sub := treeBits w bs
  have hsub : 1 ≤ sub := treeBits_pos w bs
  have hsub_eq : sub - 1 + 1 = sub := Nat.sub_add_cancel hsub
  let xs : Fin l → Word (sub - 1) := fun i c => treeChild t i (Fin.cast hsub_eq c)
  have hxs_ok : ∀ i, WordOK (xs i) := fun i => treeOK_as_wordOK (hok.2.1 i)
  have hxs_card : (Finset.univ.filter fun i : Fin l => xs i 0 = true).card ≤ m := hcard
  have hlem := RandAC0.hash_failProb_le hm hr xs hxs_ok hxs_card
  refine le_trans ?_ hlem
  refine Finset.sum_le_sum fun hg _ => ?_
  by_cases hpres : PreservesNonNullWords xs
      (unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg.1 hg.2) (packWords xs)))
  · suffices hgood :
        let t' := ac0Eval ((RandAC0.hashChildren w l m r bs hm hr).circ hg) t
        TreeOK w ((m * hashBuckets r) :: bs) t' ∧
        treeRootWord t' = treeRootWord t ∧
        ∃ loc : Fin l → Fin (m * hashBuckets r),
          Set.InjOn loc {i : Fin l | treeChild t i ⟨0, treeBits_pos w bs⟩ = true} ∧
          (∀ i : Fin l, treeChild t i ⟨0, treeBits_pos w bs⟩ = true →
            treeChild t' (loc i) = treeChild t i) ∧
          (∀ o : Fin (m * hashBuckets r), treeChild t' o ⟨0, treeBits_pos w bs⟩ = true →
            ∃ i : Fin l, treeChild t i ⟨0, treeBits_pos w bs⟩ = true ∧ loc i = o) by
      dsimp only at hgood ⊢; simp only [hgood, and_self, RandAC0.hash, hpres, ↓reduceIte, le_rfl]
    let t' := ac0Eval ((RandAC0.hashChildren w l m r bs hm hr).circ hg) t
    let t0 : Fin (w + 1 + l * sub) → Bool := t
    have hroot : treeRootWord t' = treeRootWord t := by
      funext c
      change ((hashChildrenRootW w l bs).append (castCircuit rfl (by rw [hsub_eq])
        ((hashCircuit l m (sub - 1) r hg.1 hg.2).comp (hashChildrenExtr w l bs)))).eval
          Unbounded.interpretation t0 (Fin.castAdd (m * hashBuckets r * sub) c) =
          t0 (Fin.castAdd (l * sub) c)
      rw [Circuit.eval_append, Fin.append_left]
      dsimp only [hashChildrenRootW]; rw [Circuit.eval_wiring]; rfl
    have hpack_eq :
        (fun idx : Fin (l * (sub - 1 + 1)) =>
            t0 (Fin.natAdd (w + 1) (Fin.cast (by rw [hsub_eq]) idx))) =
          packWords xs := by
      funext idx
      obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [packWords_apply, Equiv.symm_apply_apply, xs, treeChild_apply, t0]
      congr 1; apply Fin.ext; simp [finProdFinEquiv, hsub_eq, sub]
    have hchild_eq : ∀ (o : Fin (m * hashBuckets r)) (c : Fin (sub - 1 + 1)),
        treeChild t' o (Fin.cast hsub_eq c) =
          unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg.1 hg.2) (packWords xs)) o c := by
      intro o c
      change ((hashChildrenRootW w l bs).append (castCircuit rfl (by rw [hsub_eq])
        ((hashCircuit l m (sub - 1) r hg.1 hg.2).comp (hashChildrenExtr w l bs)))).eval
          Unbounded.interpretation t0
          (Fin.natAdd (w + 1) (finProdFinEquiv (o, Fin.cast hsub_eq c))) = _
      rw [Circuit.eval_append, Fin.append_right]
      change ac0Eval (castCircuit rfl (by rw [hsub_eq]) _) t0 _ = _
      rw [eval_castCircuit]
      simp only [hashChildrenExtr, ac0Eval_eq, Circuit.eval_comp, Circuit.eval_wiring,
        unpackWords_apply]
      have harg : ((fun k => t0 (Fin.cast rfl k)) ∘
          fun idx : Fin (l * (sub - 1 + 1)) =>
            Fin.natAdd (w + 1) (Fin.cast (by rw [hsub_eq]) idx)) = packWords xs := hpack_eq
      rw [harg]; congr 1; apply Fin.ext; simp [finProdFinEquiv, hsub_eq]
    rcases hpres with ⟨hys_ok, loc, hloc_inj, hloc_val, hloc_surj⟩
    have hchild_val : ∀ i : Fin l, treeChild t i ⟨0, treeBits_pos w bs⟩ = true →
        treeChild t' (loc i) = treeChild t i := by
      intro i hi; funext k
      have hk := hchild_eq (loc i) (Fin.cast hsub_eq.symm k)
      have hval := congrFun (hloc_val i hi) (Fin.cast hsub_eq.symm k)
      simpa [xs] using hk.trans hval
    have hchild_surj : ∀ o : Fin (m * hashBuckets r),
        treeChild t' o ⟨0, treeBits_pos w bs⟩ = true →
        ∃ i : Fin l, treeChild t i ⟨0, treeBits_pos w bs⟩ = true ∧ loc i = o := by
      intro o ho
      have ho' : unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg.1 hg.2) (packWords xs)) o 0 =
          true := by have hk := hchild_eq o 0; simpa using hk.symm.trans ho
      exact hloc_surj o ho'
    have hok_t' : TreeOK w ((m * hashBuckets r) :: bs) t' := by
      refine ⟨hroot ▸ hok.1, fun o => ?_, fun h0 idx => ?_⟩
      · by_cases ho : treeChild t' o ⟨0, treeBits_pos w bs⟩ = true
        · obtain ⟨i, hi, rfl⟩ := hchild_surj o ho
          rw [hchild_val i hi]; exact hok.2.1 i
        · have hof : treeChild t' o ⟨0, treeBits_pos w bs⟩ = false := Bool.eq_false_iff.mpr ho
          refine allFalse_treeOK w bs (treeChild t' o) fun k => ?_
          have hk := hchild_eq o (Fin.cast hsub_eq.symm k)
          have h0' : unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg.1 hg.2) (packWords xs))
              o 0 = false := by have := hchild_eq o 0; simpa using this.symm.trans hof
          simpa using hk.trans (hys_ok o h0' (Fin.cast hsub_eq.symm k))
      · have h0t : treeRootWord t 0 = false := hroot ▸ h0
        have hall_t : ∀ idx', t idx' = false := hok.2.2 h0t
        refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
        · change treeRootWord t' c = false; rw [hroot]; exact hall_t _
        · obtain ⟨⟨o, k⟩, rfl⟩ := finProdFinEquiv.surjective p
          change treeChild t' o k = false
          by_contra hne
          have htrue : treeChild t' o k = true := Bool.eq_true_of_not_eq_false hne
          have h0o : treeChild t' o ⟨0, treeBits_pos w bs⟩ = true := by
            by_contra h0f
            have h0f' : treeChild t' o ⟨0, treeBits_pos w bs⟩ = false := Bool.eq_false_iff.mpr h0f
            have hk := hchild_eq o (Fin.cast hsub_eq.symm k)
            have h0' : unpackWords (ac0Eval (hashCircuit l m (sub - 1) r hg.1 hg.2) (packWords xs))
                o 0 = false := by have := hchild_eq o 0; simpa using this.symm.trans h0f'
            have hkf : treeChild t' o k = false := by simpa using hk.trans (hys_ok o h0' _)
            rw [hkf] at htrue; exact Bool.noConfusion htrue
          obtain ⟨i, hi, _⟩ := hchild_surj o h0o
          have htf := hall_t (Fin.natAdd (w + 1) (finProdFinEquiv (i, ⟨0, treeBits_pos w bs⟩)))
          change treeChild t i ⟨0, treeBits_pos w bs⟩ = false at htf
          rw [htf] at hi; exact Bool.noConfusion hi
    exact ⟨hok_t', hroot, loc, hloc_inj, hchild_val, hchild_surj⟩
  · simp only [RandAC0.hash, hpres, ↓reduceIte]
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- `RandAC0.hashChildren` maps the all-false tree to the all-false tree deterministically. -/
lemma RandAC0.hashChildren_allFalse (w l m r : ℕ) (bs : List ℕ) (hm : 0 < m) (hr : 1 ≤ r)
    (u : Fin (treeBits w (l :: bs)) → Bool) (hu : ∀ k, u k = false)
    (ω : (RandAC0.hashChildren w l m r bs hm hr).Ω)
    (idx : Fin (treeBits w ((m * hashBuckets r) :: bs))) :
    ac0Eval ((RandAC0.hashChildren w l m r bs hm hr).circ ω) u idx = false := by
  let sub := treeBits w bs
  have hsub_eq : sub - 1 + 1 = sub := Nat.sub_add_cancel (treeBits_pos w bs)
  let u0 : Fin (w + 1 + l * sub) → Bool := u
  let hg : (Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r)) := ω
  change ((hashChildrenRootW w l bs).append (castCircuit rfl (by rw [hsub_eq])
    ((hashCircuit l m (sub - 1) r hg.1 hg.2).comp (hashChildrenExtr w l bs)))).eval
      Unbounded.interpretation u0 idx = false
  refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
  · rw [Circuit.eval_append, Fin.append_left]
    dsimp only [hashChildrenRootW]; rw [Circuit.eval_wiring]; exact hu _
  · rw [Circuit.eval_append, Fin.append_right]
    change ac0Eval (castCircuit rfl (by rw [hsub_eq]) _) u0 p = false
    rw [eval_castCircuit]
    simp only [hashChildrenExtr, Circuit.eval_comp, Circuit.eval_wiring]
    exact eval_hashCircuit_allFalse l m (sub - 1) r hg.1 hg.2
      (fun k => u0 (Fin.natAdd (w + 1) (Fin.cast (by rw [hsub_eq]) k))) (fun _ => hu _) _

/-- `RandAC0.mapAtDepth` preserves the all-false tree whenever `R` does. -/
lemma RandAC0.mapAtDepth_allFalse (w d : ℕ) (bs bsOut : List ℕ)
    (R : RandAC0 (treeBits w (bs.drop d)) (treeBits w bsOut))
    (hnull : ∀ u, (∀ k, u k = false) → ∀ ω k, ac0Eval (R.circ ω) u k = false)
    (t : Fin (treeBits w bs) → Bool) (ht : ∀ k, t k = false)
    (ω : (R.mapAtDepth w d bs bsOut).Ω) (idx : Fin (treeBits w (bs.take d ++ bsOut))) :
    ac0Eval ((R.mapAtDepth w d bs bsOut).circ ω) t idx = false := by
  induction d generalizing bs with
  | zero => exact hnull t ht ω idx
  | succ d ih =>
    cases bs with
    | nil => exact hnull t ht ω idx
    | cons b bs' =>
      let R' : RandAC0 (treeBits w (bs'.drop d)) (treeBits w bsOut) := R
      let ω' : R'.Ω := ω
      change ac0Eval (Papers.lipics_ipec_2019_24.mapAtDepth w (d + 1) (b :: bs') bsOut
        (R'.circ ω')) t idx = false
      refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
      · have hroot := eval_mapAtDepth_succ_root w d b bs' bsOut (R'.circ ω') t
        change treeRootWord (ac0Eval (Papers.lipics_ipec_2019_24.mapAtDepth w (d + 1)
          (b :: bs') bsOut (R'.circ ω')) t) c = false
        rw [hroot]; exact ht _
      · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
        have hch := eval_mapAtDepth_succ_child w d b bs' bsOut (R'.circ ω') t i
        change treeChild (ac0Eval (Papers.lipics_ipec_2019_24.mapAtDepth w (d + 1)
          (b :: bs') bsOut (R'.circ ω')) t) i k = false
        rw [hch]
        exact ih bs' R' hnull (treeChild t i) (fun j => ht _) ω' k

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hashing children of a `ValidSubtree` node via `PreservesNonNullWords` preserves `ValidSubtree`
and keeps the root word unchanged. -/
lemma validSubtree_of_hashChildren {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H : G.Subgraph}
    {w l l' : ℕ} {ρ : PartialAssign Δ n} {v : V} {rem' : List V} {bs' : List ℕ}
    {t : Fin (treeBits w (l :: bs')) → Bool} {t' : Fin (treeBits w (l' :: bs')) → Bool}
    (hv : ValidSubtree X H w ρ (v :: rem') (l :: bs') t)
    (hok' : TreeOK w (l' :: bs') t') (hroot : treeRootWord t' = treeRootWord t)
    (loc : Fin l → Fin l')
    (hval : ∀ i : Fin l, treeChild t i ⟨0, treeBits_pos w bs'⟩ = true →
      treeChild t' (loc i) = treeChild t i)
    (hsurj : ∀ o : Fin l', treeChild t' o ⟨0, treeBits_pos w bs'⟩ = true →
      ∃ i : Fin l, treeChild t i ⟨0, treeBits_pos w bs'⟩ = true ∧ loc i = o) :
    ValidSubtree X H w ρ (v :: rem') (l' :: bs') t' := by
  rcases hv with ⟨_, hroot_iff, hch, huniq, hcomp⟩
  refine ⟨hok', by rwa [hroot], ?_, ?_, ?_⟩
  · intro o ho; obtain ⟨i, hi, rfl⟩ := hsurj o ho; rw [hval i hi]; exact hch i hi
  · intro o₁ o₂ ho₁ ho₂ hEq
    obtain ⟨i₁, hi₁, rfl⟩ := hsurj o₁ ho₁; obtain ⟨i₂, hi₂, rfl⟩ := hsurj o₂ ho₂
    rw [hval i₁ hi₁, hval i₂ hi₂] at hEq; rw [huniq i₁ i₂ hi₁ hi₂ hEq]
  · intro x hx; obtain ⟨i, hi, hroot_i⟩ := hcomp x hx
    exact ⟨loc i, by rw [hval i hi]; exact hi, by rw [hval i hi]; exact hroot_i⟩

/-- In any `ValidSubtree` node at vertex `v`, the number of non-null children is at most the
number of host values `x : Fin (partSize Δ n v)` extending `ρ` to `H`. -/
lemma validSubtree_card_children_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H : G.Subgraph}
    {w b : ℕ} {ρ : PartialAssign Δ n} {v : V} {rem' : List V} {bs' : List ℕ}
    {t : Fin (treeBits w (b :: bs')) → Bool}
    (hv : ValidSubtree X H w ρ (v :: rem') (b :: bs') t) :
    (Finset.univ.filter fun i : Fin b =>
        treeChild t i ⟨0, treeBits_pos w bs'⟩ = true).card ≤
      (@Finset.filter (Fin (partSize Δ n v))
        (fun x => ExtendsTo X H (Function.update ρ v (some x)))
        (Classical.decPred _) Finset.univ).card := by
  classical
  let f : {i : Fin b // treeChild t i ⟨0, treeBits_pos w bs'⟩ = true} →
      {x : Fin (partSize Δ n v) // ExtendsTo X H (Function.update ρ v (some x))} :=
    fun ⟨i, hi⟩ =>
      let x := (hv.2.2.1 i hi).choose
      let hx := (hv.2.2.1 i hi).choose_spec
      ⟨x, (validSubtree_root_iff hx.2).mp hi⟩
  have hfinj : Function.Injective f := fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq => by
    have hx1 := (hv.2.2.1 i₁ hi₁).choose_spec.1
    have hx2 := (hv.2.2.1 i₂ hi₂).choose_spec.1
    have hxv : (hv.2.2.1 i₁ hi₁).choose = (hv.2.2.1 i₂ hi₂).choose := congrArg Subtype.val hEq
    exact Subtype.ext (hv.2.2.2.1 i₁ i₂ hi₁ hi₂ (by rw [hx1, hx2, hxv]))
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective f hfinj

/-- **Universal shared-randomness union-bound lemma at depth `d`**:
applies `R` at depth `d` inside a `ValidSubtree`, with total failure probability at most
`(bs.take d).prod * ε`. -/
theorem RandAC0.mapAtDepth_validSubtree_failProb_le
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ThresholdWeighting G} {n : ℕ}
    {X : HostGraph G Δ n} {H : G.Subgraph} {w : ℕ}
    (d : ℕ) (bs bsOut : List ℕ) (rem remOut : List V)
    (hd_rem : d ≤ rem.length) (hd_bs : d ≤ bs.length)
    (R : RandAC0 (treeBits w (bs.drop d)) (treeBits w bsOut))
    (hnull : ∀ u : Fin (treeBits w (bs.drop d)) → Bool,
      (∀ k, u k = false) → ∀ ω k, ac0Eval (R.circ ω) u k = false)
    {ε : ℝ} (hε_nn : 0 ≤ ε)
    {ρ : PartialAssign Δ n} {t : Fin (treeBits w bs) → Bool}
    (hv : ValidSubtree X H w ρ rem bs t)
    (hstep : ∀ (ρ' : PartialAssign Δ n) (u : Fin (treeBits w (bs.drop d)) → Bool),
      (∀ v : V, ρ' v ≠ none ↔ ρ v ≠ none ∨ v ∈ rem.take d) →
      ValidSubtree X H w ρ' (rem.drop d) (bs.drop d) u →
      R.failProb u (fun out =>
        treeRootWord out = treeRootWord u ∧
        ValidSubtree X H w ρ' remOut bsOut out) ≤ ε) :
    (R.mapAtDepth w d bs bsOut).failProb t (fun out =>
      treeRootWord out = treeRootWord t ∧
      ValidSubtree X H w ρ (rem.take d ++ remOut) (bs.take d ++ bsOut) out) ≤
      (((bs.take d).prod : ℕ) : ℝ) * ε := by
  induction d generalizing bs rem ρ with
  | zero =>
    simp only [List.take_zero, List.nil_append, List.prod_nil, Nat.cast_one, one_mul]
    exact hstep ρ t (fun v => by simp) hv
  | succ d ih =>
    cases rem with
    | nil => simp at hd_rem
    | cons v rem' =>
      cases bs with
      | nil => simp at hd_bs
      | cons b bs' =>
        have hd_rem' : d ≤ rem'.length := Nat.le_of_succ_le_succ hd_rem
        have hd_bs' : d ≤ bs'.length := Nat.le_of_succ_le_succ hd_bs
        let R' : RandAC0 (treeBits w (bs'.drop d)) (treeBits w bsOut) := R
        let P (i : Fin b) (out : Fin (treeBits w ((b :: bs').take (d + 1) ++ bsOut)) → Bool) :
            Prop :=
          if treeChild t i ⟨0, treeBits_pos w bs'⟩ = true then
            ∃ x : Fin (partSize Δ n v),
              treeRootWord (treeChild t i) = encodeNatWord w x.val ∧
              treeRootWord (treeChild out i) = treeRootWord (treeChild t i) ∧
              ValidSubtree X H w (Function.update ρ v (some x))
                (rem'.take d ++ remOut) (bs'.take d ++ bsOut) (treeChild out i)
          else
            ∀ k, treeChild out i k = false
        have hmono :
            (R.mapAtDepth w (d + 1) (b :: bs') bsOut).failProb t (fun out =>
              treeRootWord out = treeRootWord t ∧
              ValidSubtree X H w ρ ((v :: rem').take (d + 1) ++ remOut)
                ((b :: bs').take (d + 1) ++ bsOut) out) ≤
            (R.mapAtDepth w (d + 1) (b :: bs') bsOut).failProb t (fun out =>
              treeRootWord out = treeRootWord t ∧ ∀ i : Fin b, P i out) := by
          refine RandAC0.failProb_mono _ _ fun out ⟨hroot, hall⟩ => ⟨hroot, ?_⟩
          rcases hv with ⟨hok, hroot_iff, _, huniq, hcomp⟩
          have hroot_allFalse : ∀ {bs₀ : List ℕ} (u : Fin (treeBits w bs₀) → Bool),
              (∀ k, u k = false) → ∀ c, treeRootWord u c = false := fun {bs₀} u hu c => by
            cases bs₀ <;> exact hu _
          have hch_root : ∀ i : Fin b,
              treeRootWord (treeChild (out : Fin (treeBits w (b :: (bs'.take d ++ bsOut))) → Bool)
                i) = treeRootWord (treeChild t i) := by
            intro i
            by_cases hi : treeChild t i ⟨0, treeBits_pos w bs'⟩ = true
            · have hpi := hall i; dsimp only [P] at hpi
              simp only [hi, ↓reduceIte] at hpi; obtain ⟨_, _, hri, _⟩ := hpi; exact hri
            · have hpi' : ∀ k, treeChild (out : Fin (treeBits w (b :: (bs'.take d ++ bsOut))) →
                  Bool) i k = false := by
                have h := hall i; dsimp only [P] at h; split_ifs at h; exact h
              have htf := treeOK_bit0_false_implies_all_false (hok.2.1 i)
                (Bool.eq_false_iff.mpr hi)
              funext c
              rw [hroot_allFalse _ hpi' c, hroot_allFalse _ htf c]
          have hch_b0 : ∀ i : Fin b,
              treeChild (out : Fin (treeBits w (b :: (bs'.take d ++ bsOut))) → Bool) i
                ⟨0, treeBits_pos w (bs'.take d ++ bsOut)⟩ =
                treeChild t i ⟨0, treeBits_pos w bs'⟩ := fun i => by
            have h1 := treeRootWord_bit0 (treeChild
              (out : Fin (treeBits w (b :: (bs'.take d ++ bsOut))) → Bool) i)
            have h2 := treeRootWord_bit0 (treeChild t i)
            rw [← h1, ← h2, hch_root i]
          have hok_out : TreeOK w (b :: (bs'.take d ++ bsOut)) out := by
            refine ⟨hroot ▸ hok.1, fun i => ?_, fun h0 idx => ?_⟩
            · by_cases hi : treeChild t i ⟨0, treeBits_pos w bs'⟩ = true
              · have hpi := hall i; dsimp only [P] at hpi
                simp only [hi, ↓reduceIte] at hpi; obtain ⟨_, _, _, hvx⟩ := hpi
                exact validSubtree_treeOK hvx
              · have hpi' : ∀ k, treeChild (out : Fin (treeBits w (b :: (bs'.take d ++ bsOut))) →
                    Bool) i k = false := by
                  have h := hall i; dsimp only [P] at h; split_ifs at h; exact h
                exact allFalse_treeOK w (bs'.take d ++ bsOut) (treeChild out i) hpi'
            · have h0t : treeRootWord t 0 = false := hroot ▸ h0
              have hall_t := hok.2.2 h0t
              refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
              · change treeRootWord out c = false; rw [hroot]; exact hall_t _
              · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
                change treeChild out i k = false
                have hpi := hall i; dsimp only [P] at hpi
                have hif : treeChild t i ⟨0, treeBits_pos w bs'⟩ = false := hall_t _
                simp only [hif, Bool.false_eq_true, ↓reduceIte] at hpi; exact hpi k
          refine ⟨hok_out, ?_, ?_, ?_, ?_⟩
          · change treeRootWord out 0 = true ↔ ExtendsTo X H ρ
            rw [hroot]; exact hroot_iff
          · intro i hi
            have hit : treeChild t i ⟨0, treeBits_pos w bs'⟩ = true := by rwa [hch_b0 i] at hi
            have hpi := hall i; dsimp only [P] at hpi; simp only [hit, ↓reduceIte] at hpi
            obtain ⟨x, hrx, hri, hvx⟩ := hpi; exact ⟨x, hri.trans hrx, hvx⟩
          · intro i₁ i₂ hi₁ hi₂ hEq
            have h1t : treeChild t i₁ ⟨0, treeBits_pos w bs'⟩ = true := by rwa [hch_b0 i₁] at hi₁
            have h2t : treeChild t i₂ ⟨0, treeBits_pos w bs'⟩ = true := by rwa [hch_b0 i₂] at hi₂
            rw [hch_root i₁, hch_root i₂] at hEq; exact huniq i₁ i₂ h1t h2t hEq
          · intro x hx
            obtain ⟨i, hit, hrx⟩ := hcomp x hx
            exact ⟨i, by rw [hch_b0 i]; exact hit, (hch_root i).trans hrx⟩
        have hdrop_root :
            (R.mapAtDepth w (d + 1) (b :: bs') bsOut).failProb t (fun out =>
              treeRootWord out = treeRootWord t ∧ ∀ i : Fin b, P i out) =
            (R.mapAtDepth w (d +
              1) (b :: bs') bsOut).failProb t (fun out => ∀ i : Fin b, P i out) :=
          RandAC0.failProb_congr _ t fun ω => by
            simp only [RandAC0.mapAtDepth, eval_mapAtDepth_succ_root, true_and]
        have hper_i : ∀ i : Fin b,
            (R.mapAtDepth w (d + 1) (b :: bs') bsOut).failProb t (P i) ≤
              (((bs'.take d).prod : ℕ) : ℝ) * ε := by
          intro i
          by_cases hi : treeChild t i ⟨0, treeBits_pos w bs'⟩ = true
          · obtain ⟨x, hrx, hvx⟩ := hv.2.2.1 i hi
            have hstep' : ∀ (ρ' : PartialAssign Δ n) (u : Fin (treeBits w (bs'.drop d)) → Bool),
                (∀ z : V, ρ' z ≠ none ↔ Function.update ρ v (some x) z ≠ none ∨ z ∈ rem'.take d) →
                ValidSubtree X H w ρ' (rem'.drop d) (bs'.drop d) u →
                R'.failProb u (fun out =>
                  treeRootWord out = treeRootWord u ∧
                  ValidSubtree X H w ρ' remOut bsOut out) ≤ ε := by
              intro ρ' u hsupp hu
              refine hstep ρ' u (fun z => ?_) hu
              rw [hsupp z]
              by_cases hzv : z = v
              · subst hzv; simp
              · simp [hzv]
            have hih := ih bs' rem' hd_rem' hd_bs' R' hnull hvx hstep'
            refine le_trans ?_ hih
            simp only [RandAC0.failProb, RandAC0.mapAtDepth]
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hgood :
                treeRootWord (ac0Eval (lipics_ipec_2019_24.mapAtDepth w d bs' bsOut (R'.circ ω))
                    (treeChild t i)) = treeRootWord (treeChild t i) ∧
                ValidSubtree X H w (Function.update ρ v (some x)) (rem'.take d ++ remOut)
                  (bs'.take d ++ bsOut)
                  (ac0Eval (lipics_ipec_2019_24.mapAtDepth w d bs' bsOut (R'.circ ω))
                    (treeChild t i))
            · have hp : P i (ac0Eval
                  (lipics_ipec_2019_24.mapAtDepth w (d + 1) (b :: bs') bsOut (R.circ ω)) t) := by
                dsimp only [P]; simp only [hi, ↓reduceIte]
                exact ⟨x, hrx,
                  (eval_mapAtDepth_succ_child w d b bs' bsOut (R.circ ω) t i).symm ▸ hgood⟩
              simp only [hp, hgood, and_self, ↓reduceIte]; exact le_rfl
            · simp only [hgood, ↓reduceIte]
              by_cases hp : P i (ac0Eval
                  (lipics_ipec_2019_24.mapAtDepth w (d + 1) (b :: bs') bsOut (R.circ ω)) t)
              · simp only [hp, ↓reduceIte]; exact ENNReal.toReal_nonneg
              · simp only [hp, ↓reduceIte]; exact le_rfl
          · have htf := treeOK_bit0_false_implies_all_false (hv.1.2.1 i) (Bool.eq_false_iff.mpr hi)
            have hzero : (R.mapAtDepth w (d + 1) (b :: bs') bsOut).failProb t (P i) = 0 := by
              simp only [RandAC0.failProb, RandAC0.mapAtDepth]
              refine Finset.sum_eq_zero fun ω _ => ?_
              have hp : P i (ac0Eval
                  (lipics_ipec_2019_24.mapAtDepth w (d + 1) (b :: bs') bsOut (R.circ ω)) t) := by
                dsimp only [P]; simp only [hi]; intro k
                exact (congrFun (eval_mapAtDepth_succ_child w d b bs' bsOut (R.circ ω) t i) k).trans
                  (RandAC0.mapAtDepth_allFalse w d bs' bsOut R' hnull (treeChild t i) htf ω k)
              simp only [hp, ↓reduceIte]
            rw [hzero]; exact mul_nonneg (Nat.cast_nonneg _) hε_nn
        calc (R.mapAtDepth w (d + 1) (b :: bs') bsOut).failProb t _
            ≤ (R.mapAtDepth w (d + 1) (b :: bs') bsOut).failProb t (fun out =>
                treeRootWord out = treeRootWord t ∧ ∀ i : Fin b, P i out) := hmono
          _ = (R.mapAtDepth w (d + 1) (b :: bs') bsOut).failProb t (fun out =>
                ∀ i : Fin b, P i out) := hdrop_root
          _ ≤ ∑ i : Fin b, (R.mapAtDepth w (d + 1) (b :: bs') bsOut).failProb t (P i) :=
              RandAC0.failProb_forall_le _ t P
          _ ≤ ∑ _i : Fin b, (((bs'.take d).prod : ℕ) : ℝ) * ε :=
              Finset.sum_le_sum fun i _ => hper_i i
          _ = (((b :: bs').take (d + 1)).prod : ℝ) * ε := by
              simp [List.take_succ_cons, List.prod_cons, Nat.cast_mul, mul_assoc]

omit [DecidableEq V] in
/-- Prefix product bound on `treeShape Δ n H π`:
`((treeShape Δ n H π).take d).prod ≤ (16 * goodBound G n * (rLog n)^2)^d * n^{Δ(H)}`. -/
lemma prod_take_treeShape_le {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) (d : ℕ) (hd : d ≤ π.length) :
    (((treeShape Δ n H π).take d).prod : ℝ) ≤
      (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ d * (n : ℝ) ^ (Δ.delta H) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgb0 : (0 : ℝ) ≤ goodBound G n := by linarith [goodBound_ge_one G n]
  have htake : (treeShape Δ n H π).take d =
      List.ofFn fun i : Fin d => branchWidth Δ n H π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ := by
    refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
    · simp; omega
    · simp
  rw [htake, List.prod_ofFn, Nat.cast_prod]
  calc ∏ i : Fin d, (branchWidth Δ n H π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : ℝ)
      ≤ ∏ i : Fin d, ((16 * goodBound G n * ((rLog n : ℝ) ^ 2)) *
          (n : ℝ) ^ (phiExp Δ H π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
        rw [branchWidth_eq, hashBuckets_eq]; push_cast
        have hbc := branchCap_le_real Δ n hn hπ ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
        have hr2 : (0 : ℝ) ≤ 8 * (rLog n : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hbc hr2; linarith
    _ = (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ d *
          (n : ℝ) ^ (∑ i : Fin d, phiExp Δ H π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_sum_of_pos hn_pos]
    _ ≤ (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ d * (n : ℝ) ^ (Δ.delta H) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (sum_phiExp_take_le Δ hπ d hd)) (by positivity)

omit [DecidableEq V] in
/-- Product of `treeShape Δ n H π` splits as prefix × suffix. -/
lemma prod_take_mul_drop_treeShape {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (H : G.Subgraph) (π : List V) (d : ℕ) :
    ((treeShape Δ n H π).take d).prod * ((treeShape Δ n H π).drop d).prod =
      (treeShape Δ n H π).prod := by
  rw [← List.prod_append, List.take_append_drop]

omit [DecidableEq V] in
/-- Combined prefix-times-suffix bit bound: for any `d`,
`((treeShape Δ n H π).take d).prod * treeBits (vertWordBits n) ((treeShape Δ n H π).drop d)` is
bounded by `Õ(n^{Δ(H)})`. -/
lemma prod_take_mul_treeBits_drop_le {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H : G.Subgraph} {π : List V}
    (hπ : IsVertOrdering H π) (d : ℕ) :
    ((((treeShape Δ n H π).take d).prod *
        treeBits (vertWordBits n) ((treeShape Δ n H π).drop d) : ℕ) : ℝ) ≤
      ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
        (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ π.length * (n : ℝ) ^ (Δ.delta H) := by
  have hpos_all : ∀ b ∈ treeShape Δ n H π, 1 ≤ b := by
    intro b hb; rw [treeShape_eq, List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb; exact one_le_branchWidth Δ n H π i
  have hpos_drop : ∀ b ∈ (treeShape Δ n H π).drop d, 1 ≤ b :=
    fun b hb => hpos_all b (List.mem_of_mem_drop hb)
  have htb := treeBits_le (vertWordBits n) ((treeShape Δ n H π).drop d) hpos_drop
  have hlen_drop : ((treeShape Δ n H π).drop d).length ≤ π.length := by simp
  have hnat : ((treeShape Δ n H π).take d).prod *
        treeBits (vertWordBits n) ((treeShape Δ n H π).drop d) ≤
      (vertWordBits n + 1) * (π.length + 1) * (treeShape Δ n H π).prod := by
    calc ((treeShape Δ n H π).take d).prod *
            treeBits (vertWordBits n) ((treeShape Δ n H π).drop d)
        ≤ ((treeShape Δ n H π).take d).prod *
            ((vertWordBits n + 1) * (((treeShape Δ n H π).drop d).length + 1) *
              ((treeShape Δ n H π).drop d).prod) := Nat.mul_le_mul_left _ htb
      _ = (vertWordBits n + 1) * (((treeShape Δ n H π).drop d).length + 1) *
            (((treeShape Δ n H π).take d).prod * ((treeShape Δ n H π).drop d).prod) := by ring
      _ = (vertWordBits n + 1) * (((treeShape Δ n H π).drop d).length + 1) *
            (treeShape Δ n H π).prod := by rw [prod_take_mul_drop_treeShape]
      _ ≤ (vertWordBits n + 1) * (π.length + 1) * (treeShape Δ n H π).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlen_drop 1))
  have hprod : (((treeShape Δ n H π).prod : ℕ) : ℝ) ≤
      (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ π.length * (n : ℝ) ^ (Δ.delta H) := by
    have htake_all : (treeShape Δ n H π).take π.length = treeShape Δ n H π := by simp
    simpa [htake_all] using prod_take_treeShape_le Δ n hn hπ π.length le_rfl
  calc ((((treeShape Δ n H π).take d).prod *
          treeBits (vertWordBits n) ((treeShape Δ n H π).drop d) : ℕ) : ℝ)
      ≤ ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
          (((treeShape Δ n H π).prod : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ ((vertWordBits n + 1 : ℕ) : ℝ) * ((π.length + 1 : ℕ) : ℝ) *
          ((16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ π.length * (n : ℝ) ^ (Δ.delta H)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring
end RandAC0Calculus
end
end Papers.lipics_ipec_2019_24
