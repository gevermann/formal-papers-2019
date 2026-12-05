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

public import Papers.lipics_ipec_2019_24.ReorderCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 6): Union of Tree Representations (Lemma 6.15)

This module formalizes **Lemma 6.15** of Rosenthal (IPEC 2019): given subgraphs `H, H' ≤ G` and
vertex orderings `π` of `H`, `π'` of `H'`, and `πU` of `H ⊔ H'`, there is a constant-depth
randomized AC⁰ circuit combining valid trees `T(H, π)` and `T(H', π')` into a valid tree
`T(H ⊔ H', πU)`:

1. **Union shape identities**: splitting `π₁ = A ++ B`, `π₂ = A ++ C`, `πU₀ = A ++ B ++ C` where
   `A = V(H) ∩ V(H')`, `B = V(H) \ V(H')`, `C = V(H') \ V(H)`:
   - Along `A`, `branchWidth (H ⊔ H') ≤ min (branchWidth H) (branchWidth H')` (via
     `deltaStar_sub_le_of_le`).
   - Along `B` and `C`, `treeShape Δ n (H ⊔ H') (A ++ B ++ C) = bsUA ++ bsB ++ bsC` (via
     `deltaStar_sup_eq_add_sub`).
2. **Generalized leaf-width trees (`genTreeBits`)**: trees of branching shape `bs` whose leaves
   carry `leafBits`-bit payloads (used to store paired subtrees `(sub₁, sub₂)` along the shared
   prefix `A`), with `genTreeBits w (treeBits w tail) bs = treeBits w (bs ++ tail)`.
3. **Top-down matching & hashing** (`matchPairStepRand`): walks `d = 0, ..., a - 1`, intersecting
   children of `sub₁` and `sub₂` and hashing down to `min (branchCap H) (branchCap H') * 8 r²`.
4. **Bottom-up pruning & hashing** (`pruneHashStepRand`): walks `d = a - 1, ..., 0`, pruning dead
   branches and hashing down to `branchCap (H ⊔ H') * 8 r²`.
5. **Deterministic leaf grafting** (`graftCircuit`): depth-`≤ 1`, zero-error circuit grafting
   `sub₂` onto every non-null leaf of `sub₁` at depth `a`, producing `T(H ⊔ H', A ++ B ++ C)`.
6. **Lemma 6.15 (`lemma_6_15`)**: combining `lemma_6_14` reorderings with Steps 3–5 yields a
   circuit of constant depth, wire count `Õ(n^{max(Δ(H), Δ(H'), Δ(H ⊔ H')) + 2})`, and failure
   probability `Õ(n^{max(Δ(H), Δ(H'), Δ(H ⊔ H')) + 2}) · (1/2)^{rLog n}` on every good `X`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Part 1: Generalized Leaf-Width Trees (`genTreeBits`) and Deterministic Grafting -/

section GenTreeAndGraft

/-- Tree bit-width with `(w + 1)`-bit internal node words and `leafBits`-bit leaves. -/
@[expose] def genTreeBits (w leafBits : ℕ) : List ℕ → ℕ
  | [] => leafBits
  | b :: bs => (w + 1) + b * genTreeBits w leafBits bs

@[simp] lemma genTreeBits_nil (w leafBits : ℕ) : genTreeBits w leafBits [] = leafBits := rfl

@[simp] lemma genTreeBits_cons (w leafBits b : ℕ) (bs : List ℕ) :
    genTreeBits w leafBits (b :: bs) = (w + 1) + b * genTreeBits w leafBits bs := rfl

lemma genTreeBits_pos (w leafBits : ℕ) (hl : 0 < leafBits) (bs : List ℕ) :
    0 < genTreeBits w leafBits bs := by
  cases bs <;> simp [hl]

lemma genTreeBits_treeBits (w : ℕ) (bs tail : List ℕ) :
    genTreeBits w (treeBits w tail) bs = treeBits w (bs ++ tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Extract the root word of a non-empty `genTreeBits w leafBits (b :: bs)` bitvector. -/
@[expose] def genRootWord {w leafBits b : ℕ} {bs : List ℕ}
    (t : Fin (genTreeBits w leafBits (b :: bs)) → Bool) : Word w :=
  fun c => t (Fin.castAdd (b * genTreeBits w leafBits bs) c)

lemma genRootWord_apply {w leafBits b : ℕ} {bs : List ℕ}
    (t : Fin (genTreeBits w leafBits (b :: bs)) → Bool) (c : Fin (w + 1)) :
    genRootWord t c = t (Fin.castAdd (b * genTreeBits w leafBits bs) c) := rfl

/-- Extract child `i : Fin b` of a `genTreeBits w leafBits (b :: bs)` bitvector. -/
@[expose] def genChild {w leafBits b : ℕ} {bs : List ℕ}
    (t : Fin (genTreeBits w leafBits (b :: bs)) → Bool) (i : Fin b) :
    Fin (genTreeBits w leafBits bs) → Bool :=
  fun k => t (Fin.natAdd (w + 1) (finProdFinEquiv (i, k)))

lemma genChild_apply {w leafBits b : ℕ} {bs : List ℕ}
    (t : Fin (genTreeBits w leafBits (b :: bs)) → Bool) (i : Fin b)
    (k : Fin (genTreeBits w leafBits bs)) :
    genChild t i k = t (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))) := rfl

/-- Well-formedness of a `genTreeBits` bitvector: bit `0 = false` implies all bits are `false`,
and internal node root words are `WordOK`. -/
@[expose] def GenTreeOK (w leafBits : ℕ) (hl : 0 < leafBits) :
    (bs : List ℕ) → (Fin (genTreeBits w leafBits bs) → Bool) → Prop
  | [], t => t ⟨0, hl⟩ = false → ∀ idx, t idx = false
  | _ :: _, t =>
      WordOK (genRootWord t) ∧
      (∀ i, GenTreeOK w leafBits hl _ (genChild t i)) ∧
      (genRootWord t 0 = false → ∀ idx, t idx = false)

lemma genTreeOK_bit0_false {w leafBits : ℕ} {hl : 0 < leafBits} {bs : List ℕ}
    {t : Fin (genTreeBits w leafBits bs) → Bool} (hok : GenTreeOK w leafBits hl bs t)
    (h0 : t ⟨0, genTreeBits_pos w leafBits hl bs⟩ = false) : ∀ idx, t idx = false := by
  cases bs with
  | nil => exact hok h0
  | cons _ _ => exact hok.2.2 h0

lemma allFalse_genTreeOK (w leafBits : ℕ) (hl : 0 < leafBits) (bs : List ℕ)
    (t : Fin (genTreeBits w leafBits bs) → Bool) (hf : ∀ idx, t idx = false) :
    GenTreeOK w leafBits hl bs t := by
  induction bs with
  | nil => intro _ idx; exact hf idx
  | cons b bs ih => exact ⟨fun _ c => hf _, fun i => ih _ fun k => hf _, fun _ idx => hf idx⟩

/-- Apply circuit `C` in parallel to every depth-`d` subtree of a `genTreeBits` tree, changing the
leaf width from `lIn` to `lOut` and the suffix shape from `bs.drop d` to `bsOut`. -/
@[expose] def mapGenAtDepth (w lIn lOut : ℕ) : (d : ℕ) → (bs bsOut : List ℕ) →
    AC0Circuit (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut) →
    AC0Circuit (genTreeBits w lIn bs) (genTreeBits w lOut (bs.take d ++ bsOut))
  | 0, _, _, C => C
  | _ + 1, [], _, C => C
  | d + 1, b :: bs, bsOut, C =>
      let rootW : AC0Circuit (genTreeBits w lIn (b :: bs)) (w + 1) :=
        Circuit.wiring Unbounded.signature fun c => Fin.castAdd (b * genTreeBits w lIn bs) c
      let childC (i : Fin b) :
          AC0Circuit (genTreeBits w lIn (b :: bs)) (genTreeBits w lOut (bs.take d ++ bsOut)) :=
        (mapGenAtDepth w lIn lOut d bs bsOut C).comp
          (Circuit.wiring Unbounded.signature fun k =>
            Fin.natAdd (w + 1) (finProdFinEquiv (i, k)))
      rootW.append (stackCircuits childC)

private def mapGenAtDepthRootW (w lIn b : ℕ) (bs : List ℕ) :
    AC0Circuit (w + 1 + b * genTreeBits w lIn bs) (w + 1) :=
  Circuit.wiring Unbounded.signature fun c => Fin.castAdd (b * genTreeBits w lIn bs) c

private def mapGenAtDepthChildC (w lIn lOut d b : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut)) (i : Fin b) :
    AC0Circuit (w + 1 + b * genTreeBits w lIn bs) (genTreeBits w lOut (bs.take d ++ bsOut)) :=
  (mapGenAtDepth w lIn lOut d bs bsOut C).comp
    (Circuit.wiring Unbounded.signature fun k => Fin.natAdd (w + 1) (finProdFinEquiv (i, k)))

lemma depth_mapGenAtDepth_le (w lIn lOut d : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut)) :
    (mapGenAtDepth w lIn lOut d bs bsOut C).depth ≤ C.depth := by
  induction d generalizing bs with
  | zero => exact le_rfl
  | succ d ih =>
    cases bs with
    | nil => exact le_rfl
    | cons b bs =>
      let C' : AC0Circuit (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut) := C
      change ((mapGenAtDepthRootW w lIn b bs).append
        (stackCircuits (mapGenAtDepthChildC w lIn lOut d b bs bsOut C'))).depth ≤ C'.depth
      refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · rw [mapGenAtDepthRootW, depth_wiring_eq_zero]; exact Nat.zero_le _
      · refine depth_stackCircuits_le _ fun i => ?_
        rw [mapGenAtDepthChildC]
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [depth_wiring_eq_zero, Nat.add_zero]
        exact ih bs C'

lemma wireCount_mapGenAtDepth (w lIn lOut d : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut)) :
    wireCount (mapGenAtDepth w lIn lOut d bs bsOut C) = (bs.take d).prod * wireCount C := by
  induction d generalizing bs with
  | zero => simp [mapGenAtDepth]; rfl
  | succ d ih =>
    cases bs with
    | nil => simp [mapGenAtDepth]; rfl
    | cons b bs =>
      let C' : AC0Circuit (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut) := C
      change wireCount ((mapGenAtDepthRootW w lIn b bs).append
        (stackCircuits (mapGenAtDepthChildC w lIn lOut d b bs bsOut C'))) =
        (b * (bs.take d).prod) * wireCount C'
      rw [wireCount_append, mapGenAtDepthRootW, wireCount_wiring, Nat.zero_add,
        wireCount_stackCircuits]
      have hterm : ∀ i : Fin b,
          wireCount (mapGenAtDepthChildC w lIn lOut d b bs bsOut C' i) =
            (bs.take d).prod * wireCount C' :=
        fun i => by
          rw [mapGenAtDepthChildC, wireCount_comp, wireCount_wiring, Nat.zero_add, ih]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_assoc]

lemma eval_mapGenAtDepth_succ_root (w lIn lOut d b : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (genTreeBits w lIn ((b :: bs).drop (d + 1))) (genTreeBits w lOut bsOut))
    (t : Fin (genTreeBits w lIn (b :: bs)) → Bool) :
    genRootWord (ac0Eval (mapGenAtDepth w lIn lOut (d + 1) (b :: bs) bsOut C) t) =
      genRootWord t := by
  funext c
  let t0 : Fin (w + 1 + b * genTreeBits w lIn bs) → Bool := t
  let C' : AC0Circuit (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut) := C
  change ac0Eval ((mapGenAtDepthRootW w lIn b bs).append
      (stackCircuits (mapGenAtDepthChildC w lIn lOut d b bs bsOut C'))) t0
    (Fin.castAdd (b * genTreeBits w lOut (bs.take d ++ bsOut)) c) =
    t0 (Fin.castAdd (b * genTreeBits w lIn bs) c)
  rw [ac0Eval_eq]
  rw [Circuit.eval_append, Fin.append_left, mapGenAtDepthRootW, Circuit.eval_wiring]; rfl

lemma eval_mapGenAtDepth_succ_child (w lIn lOut d b : ℕ) (bs bsOut : List ℕ)
    (C : AC0Circuit (genTreeBits w lIn ((b :: bs).drop (d + 1))) (genTreeBits w lOut bsOut))
    (t : Fin (genTreeBits w lIn (b :: bs)) → Bool) (i : Fin b) :
    genChild (ac0Eval (mapGenAtDepth w lIn lOut (d + 1) (b :: bs) bsOut C) t) i =
      ac0Eval (mapGenAtDepth w lIn lOut d bs bsOut C) (genChild t i) := by
  funext k
  let t0 : Fin (w + 1 + b * genTreeBits w lIn bs) → Bool := t
  let C' : AC0Circuit (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut) := C
  change ac0Eval ((mapGenAtDepthRootW w lIn b bs).append
      (stackCircuits (mapGenAtDepthChildC w lIn lOut d b bs bsOut C'))) t0
    (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))) = _
  rw [ac0Eval_eq]
  rw [Circuit.eval_append, Fin.append_right]
  change ac0Eval (stackCircuits (mapGenAtDepthChildC w lIn lOut d b bs bsOut C')) t0
    (finProdFinEquiv (i, k)) = _
  rw [eval_stackCircuits, mapGenAtDepthChildC]
  rw [ac0Eval_eq]
  rw [Circuit.eval_comp, Circuit.eval_wiring]
  rfl

/-- Shared-randomness parallel application of `R` at depth `d` on a `genTreeBits` tree. -/
@[expose] noncomputable def RandAC0.mapGenAtDepth (w lIn lOut d : ℕ) (bs bsOut : List ℕ)
    (R : RandAC0 (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut)) :
    RandAC0 (genTreeBits w lIn bs) (genTreeBits w lOut (bs.take d ++ bsOut)) where
  Ω := R.Ω
  μ := R.μ
  circ := fun ω => Papers.lipics_ipec_2019_24.mapGenAtDepth w lIn lOut d bs bsOut (R.circ ω)

lemma RandAC0.mapGenAtDepth_depth_le (w lIn lOut d : ℕ) (bs bsOut : List ℕ)
    (R : RandAC0 (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut))
    {D : ℕ} (hD : ∀ ω, (R.circ ω).depth ≤ D)
    (ω : (R.mapGenAtDepth w lIn lOut d bs bsOut).Ω) :
    ((R.mapGenAtDepth w lIn lOut d bs bsOut).circ ω).depth ≤ D :=
  (depth_mapGenAtDepth_le w lIn lOut d bs bsOut (R.circ ω)).trans (hD ω)

lemma RandAC0.mapGenAtDepth_wireCount_le (w lIn lOut d : ℕ) (bs bsOut : List ℕ)
    (R : RandAC0 (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut))
    {W : ℕ} (hW : ∀ ω, wireCount (R.circ ω) ≤ W)
    (ω : (R.mapGenAtDepth w lIn lOut d bs bsOut).Ω) :
    wireCount ((R.mapGenAtDepth w lIn lOut d bs bsOut).circ ω) ≤ (bs.take d).prod * W := by
  change wireCount (Papers.lipics_ipec_2019_24.mapGenAtDepth w lIn lOut d bs bsOut (R.circ ω)) ≤ _
  rw [wireCount_mapGenAtDepth]
  exact Nat.mul_le_mul_left _ (hW ω)

lemma RandAC0.mapGenAtDepth_allFalse (w lIn lOut d : ℕ) (bs bsOut : List ℕ)
    (R : RandAC0 (genTreeBits w lIn (bs.drop d)) (genTreeBits w lOut bsOut))
    (hnull : ∀ u, (∀ k, u k = false) → ∀ ω k, ac0Eval (R.circ ω) u k = false)
    (t : Fin (genTreeBits w lIn bs) → Bool) (ht : ∀ k, t k = false)
    (ω : (R.mapGenAtDepth w lIn lOut d bs bsOut).Ω)
    (idx : Fin (genTreeBits w lOut (bs.take d ++ bsOut))) :
    ac0Eval ((R.mapGenAtDepth w lIn lOut d bs bsOut).circ ω) t idx = false := by
  induction d generalizing bs with
  | zero => exact hnull t ht ω idx
  | succ d ih =>
    cases bs with
    | nil => exact hnull t ht ω idx
    | cons b bs' =>
      refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
      · have hroot := eval_mapGenAtDepth_succ_root w lIn lOut d b bs' bsOut (R.circ ω) t
        change genRootWord (ac0Eval (Papers.lipics_ipec_2019_24.mapGenAtDepth w lIn lOut (d + 1)
          (b :: bs') bsOut (R.circ ω)) t) c = false
        rw [hroot]; exact ht _
      · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
        have hch := eval_mapGenAtDepth_succ_child w lIn lOut d b bs' bsOut (R.circ ω) t i
        change genChild (ac0Eval (Papers.lipics_ipec_2019_24.mapGenAtDepth w lIn lOut (d + 1)
          (b :: bs') bsOut (R.circ ω)) t) i k = false
        rw [hch]
        exact ih bs' R hnull (genChild t i) (fun j => ht _) ω k

/-- Equality of two `(w + 1)`-bit words AND non-nullity (bit `0 = true` on both):
depth `≤ 4`, wire count `≤ 10 * (w + 1)`. -/
def eqNonNullWordCircuit (w : ℕ) : AC0Circuit ((w + 1) + (w + 1)) 1 :=
  let eqBit (c : Fin (w + 1)) : AC0Circuit ((w + 1) + (w + 1)) 1 :=
    eqBitCircuit (Fin.castAdd (w + 1) c) (Fin.natAdd (w + 1) c)
  let b0 : AC0Circuit ((w + 1) + (w + 1)) 1 :=
    Circuit.wiring Unbounded.signature fun _ => Fin.castAdd (w + 1) 0
  let allEq : AC0Circuit ((w + 1) + (w + 1)) (1 + (w + 1)) :=
    b0.append (Circuit.pi eqBit)
  (andCircuit fun i : Fin (1 + (w + 1)) => i).comp allEq

lemma eval_eqNonNullWordCircuit (w : ℕ) (x y : Word w) :
    ac0Eval (eqNonNullWordCircuit w) (Fin.append x y) 0 = decide (x 0 = true ∧ x = y) := by
  dsimp only [eqNonNullWordCircuit]
  rw [ac0Eval_eq]
  rw [Circuit.eval_comp]
  change ac0Eval (andCircuit _) _ 0 = _
  rw [eval_andCircuit, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro hall
    refine ⟨?_, funext fun c => ?_⟩
    · have h0 := hall (Fin.castAdd (w + 1) 0)
      rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring] at h0
      simpa using h0
    · have hc := hall (Fin.natAdd 1 c)
      rw [Circuit.eval_append, Fin.append_right, Circuit.eval_pi] at hc
      change ac0Eval (eqBitCircuit _ _) (Fin.append x y) 0 = true at hc
      rw [eval_eqBitCircuit, Fin.append_left, Fin.append_right, beq_iff_eq] at hc
      exact hc
  · rintro ⟨hx0, rfl⟩ idx
    refine Fin.addCases (fun c => ?_) (fun c => ?_) idx
    · fin_cases c
      rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
      simpa using hx0
    · rw [Circuit.eval_append, Fin.append_right, Circuit.eval_pi]
      change ac0Eval (eqBitCircuit _ _) (Fin.append x x) 0 = true
      rw [eval_eqBitCircuit, Fin.append_left, Fin.append_right, beq_self_eq_true]

lemma depth_eqNonNullWordCircuit_le (w : ℕ) : (eqNonNullWordCircuit w).depth ≤ 4 := by
  dsimp only [eqNonNullWordCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [depth_andCircuit]
  have hsub : ((Circuit.wiring Unbounded.signature fun _ : Fin 1 =>
        Fin.castAdd (w + 1) (0 : Fin (w + 1))).append
      (Circuit.pi fun c : Fin (w + 1) =>
        eqBitCircuit (Fin.castAdd (w + 1) c) (Fin.natAdd (w + 1) c))).depth ≤ 3 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · rw [depth_wiring_eq_zero]; omega
    · exact Circuit.depth_pi_le _ fun c => depth_eqBitCircuit_le _ _
  omega

lemma wireCount_eqNonNullWordCircuit_le (w : ℕ) :
    wireCount (eqNonNullWordCircuit w) ≤ 10 * (w + 1) := by
  dsimp only [eqNonNullWordCircuit]
  rw [wireCount_comp, wireCount_andCircuit, wireCount_append, wireCount_wiring, Nat.zero_add,
    wireCount_pi]
  simp only [wireCount_eqBitCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

private def graftRootW0 (w c₀ : ℕ) (bsC' : List ℕ) :
    AC0Circuit (treeBits w [] + treeBits w (c₀ :: bsC')) (w + 1) :=
  Circuit.wiring Unbounded.signature fun c => Fin.castAdd (treeBits w (c₀ :: bsC')) c

private def graftKidsW0 (w c₀ : ℕ) (bsC' : List ℕ) :
    AC0Circuit (treeBits w [] + treeBits w (c₀ :: bsC')) (c₀ * treeBits w bsC') :=
  Circuit.wiring Unbounded.signature fun p =>
    Fin.natAdd (treeBits w []) (Fin.natAdd (w + 1) p)

private def graftB0W0 (w c₀ : ℕ) (bsC' : List ℕ) :
    AC0Circuit (treeBits w [] + treeBits w (c₀ :: bsC')) 1 :=
  Circuit.wiring Unbounded.signature fun _ =>
    Fin.castAdd (treeBits w (c₀ :: bsC')) ⟨0, treeBits_pos w []⟩

/-- **Deterministic Leaf Grafting Circuit (`graftCircuit w bsB bsC`)**:
Given `sub₁ : treeBits w bsB` and `sub₂ : treeBits w bsC`, grafts the children of `sub₂`
(masked by each leaf's bit `0`) onto every leaf of `sub₁`, producing `treeBits w (bsB ++ bsC)`.
Depth `≤ 1`, wire count `≤ 2 * bsB.prod * treeBits w bsC`. -/
def graftCircuit (w : ℕ) : (bsB bsC : List ℕ) →
    AC0Circuit (treeBits w bsB + treeBits w bsC) (treeBits w (bsB ++ bsC))
  | [], [] =>
      Circuit.wiring Unbounded.signature fun c => Fin.castAdd (treeBits w []) c
  | [], c₀ :: bsC' =>
      let maskedKids :=
        (maskBitsCircuit (c₀ * treeBits w bsC')).comp
          ((graftB0W0 w c₀ bsC').append (graftKidsW0 w c₀ bsC'))
      (graftRootW0 w c₀ bsC').append maskedKids
  | b₀ :: bsB', bsC =>
      let inBits := treeBits w (b₀ :: bsB') + treeBits w bsC
      let rootW : AC0Circuit inBits (w + 1) :=
        Circuit.wiring Unbounded.signature fun c =>
          Fin.castAdd (treeBits w bsC) (Fin.castAdd (b₀ * treeBits w bsB') c)
      let childC (i : Fin b₀) : AC0Circuit inBits (treeBits w (bsB' ++ bsC)) :=
        let wirePair : AC0Circuit inBits (treeBits w bsB' + treeBits w bsC) :=
          Circuit.wiring Unbounded.signature fun idx =>
            Fin.addCases
              (fun k => Fin.castAdd (treeBits w bsC)
                (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))))
              (fun m => Fin.natAdd (treeBits w (b₀ :: bsB')) m)
              idx
        (graftCircuit w bsB' bsC).comp wirePair
      rootW.append (stackCircuits childC)

lemma depth_graftCircuit_le (w : ℕ) (bsB bsC : List ℕ) :
    (graftCircuit w bsB bsC).depth ≤ 1 := by
  induction bsB with
  | nil =>
    cases bsC with
    | nil =>
      change (Circuit.wiring Unbounded.signature fun c : Fin (treeBits w []) =>
        Fin.castAdd (treeBits w []) c).depth ≤ 1
      rw [depth_wiring_eq_zero]; omega
    | cons c₀ bsC' =>
      change ((graftRootW0 w c₀ bsC').append ((maskBitsCircuit (c₀ * treeBits w bsC')).comp
        ((graftB0W0 w c₀ bsC').append (graftKidsW0 w c₀ bsC')))).depth ≤ 1
      refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · rw [graftRootW0, depth_wiring_eq_zero]; omega
      · refine (Circuit.depth_comp_le _ _).trans ?_
        refine (Nat.add_le_add (b := 1) (d := 0) (depth_maskBitsCircuit_le _) ?_).trans (by omega)
        exact (Circuit.depth_append_le _ _).trans
          (max_le (depth_wiring_eq_zero _).le (depth_wiring_eq_zero _).le)
  | cons b₀ bsB' ih =>
    let inBits := treeBits w (b₀ :: bsB') + treeBits w bsC
    let rootW : AC0Circuit inBits (w + 1) :=
      Circuit.wiring Unbounded.signature fun c =>
        Fin.castAdd (treeBits w bsC) (Fin.castAdd (b₀ * treeBits w bsB') c)
    let childC (i : Fin b₀) : AC0Circuit inBits (treeBits w (bsB' ++ bsC)) :=
      (graftCircuit w bsB' bsC).comp
        (Circuit.wiring Unbounded.signature fun idx =>
          Fin.addCases
            (fun k => Fin.castAdd (treeBits w bsC) (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))))
            (fun m => Fin.natAdd (treeBits w (b₀ :: bsB')) m) idx)
    change (rootW.append (stackCircuits childC)).depth ≤ 1
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · rw [depth_wiring_eq_zero]; omega
    · refine depth_stackCircuits_le _ fun i => ?_
      refine (Circuit.depth_comp_le _ _).trans ?_
      rw [depth_wiring_eq_zero, Nat.add_zero]
      exact ih

lemma wireCount_graftCircuit_le (w : ℕ) (bsB bsC : List ℕ) :
    wireCount (graftCircuit w bsB bsC) ≤ 2 * bsB.prod * treeBits w bsC := by
  induction bsB with
  | nil =>
    cases bsC with
    | nil =>
      change wireCount (Circuit.wiring Unbounded.signature fun c : Fin (treeBits w []) =>
        Fin.castAdd (treeBits w []) c) ≤ _
      rw [wireCount_wiring]; omega
    | cons c₀ bsC' =>
      change wireCount ((graftRootW0 w c₀ bsC').append
        ((maskBitsCircuit (c₀ * treeBits w bsC')).comp
          ((graftB0W0 w c₀ bsC').append (graftKidsW0 w c₀ bsC')))) ≤ _
      rw [wireCount_append, graftRootW0, wireCount_wiring, Nat.zero_add, wireCount_comp,
        wireCount_maskBitsCircuit, wireCount_append, graftB0W0, graftKidsW0,
        wireCount_wiring, wireCount_wiring, Nat.zero_add]
      simp only [List.prod_nil, mul_one, treeBits_cons]
      omega
  | cons b₀ bsB' ih =>
    let inBits := treeBits w (b₀ :: bsB') + treeBits w bsC
    let rootW : AC0Circuit inBits (w + 1) :=
      Circuit.wiring Unbounded.signature fun c =>
        Fin.castAdd (treeBits w bsC) (Fin.castAdd (b₀ * treeBits w bsB') c)
    let childC (i : Fin b₀) : AC0Circuit inBits (treeBits w (bsB' ++ bsC)) :=
      (graftCircuit w bsB' bsC).comp
        (Circuit.wiring Unbounded.signature fun idx =>
          Fin.addCases
            (fun k => Fin.castAdd (treeBits w bsC) (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))))
            (fun m => Fin.natAdd (treeBits w (b₀ :: bsB')) m) idx)
    change wireCount (rootW.append (stackCircuits childC)) ≤ _
    rw [wireCount_append, wireCount_wiring, Nat.zero_add, wireCount_stackCircuits]
    have hper : ∀ i : Fin b₀, wireCount (childC i) ≤ 2 * bsB'.prod * treeBits w bsC := fun i => by
      dsimp only [childC]; rw [wireCount_comp, wireCount_wiring, Nat.zero_add]; exact ih
    calc ∑ i : Fin b₀, wireCount (childC i)
        ≤ ∑ _i : Fin b₀, (2 * bsB'.prod * treeBits w bsC) := Finset.sum_le_sum fun i _ => hper i
      _ = 2 * (b₀ :: bsB').prod * treeBits w bsC := by simp [List.prod_cons]; ring

lemma eval_graftCircuit_allFalse (w : ℕ) (bsB bsC : List ℕ)
    (sub₁ : Fin (treeBits w bsB) → Bool) (sub₂ : Fin (treeBits w bsC) → Bool)
    (h1 : ∀ k, sub₁ k = false) (idx : Fin (treeBits w (bsB ++ bsC))) :
    ac0Eval (graftCircuit w bsB bsC) (Fin.append sub₁ sub₂) idx = false := by
  induction bsB with
  | nil =>
    cases bsC with
    | nil =>
      change ac0Eval (Circuit.wiring Unbounded.signature fun c : Fin (treeBits w []) =>
        Fin.castAdd (treeBits w []) c) (Fin.append sub₁ sub₂) idx = false
      rw [ac0Eval_eq]; rw [Circuit.eval_wiring]
      exact (Fin.append_left sub₁ sub₂ idx).trans (h1 idx)
    | cons c₀ bsC' =>
      change ac0Eval ((graftRootW0 w c₀ bsC').append
        ((maskBitsCircuit (c₀ * treeBits w bsC')).comp
          ((graftB0W0 w c₀ bsC').append (graftKidsW0 w c₀ bsC'))))
        (Fin.append sub₁ sub₂) idx = false
      refine Fin.addCases (fun c => ?_) (fun p => ?_) idx
      · rw [ac0Eval_eq]
        rw [Circuit.eval_append, Fin.append_left, graftRootW0, Circuit.eval_wiring]
        exact (Fin.append_left sub₁ sub₂ c).trans (h1 c)
      · rw [ac0Eval_eq]
        rw [Circuit.eval_append, Fin.append_right, Circuit.eval_comp, Circuit.eval_append]
        have hb0 : ac0Eval (graftB0W0 w c₀ bsC') (Fin.append sub₁ sub₂) =
            fun _ : Fin 1 => sub₁ ⟨0, treeBits_pos w []⟩ := by
          funext a; dsimp only [graftB0W0]; rw [ac0Eval_eq]; rw [Circuit.eval_wiring]
          exact Fin.append_left sub₁ sub₂ _
        change ac0Eval (maskBitsCircuit (c₀ * treeBits w bsC'))
          (Fin.append (ac0Eval (graftB0W0 w c₀ bsC') (Fin.append sub₁ sub₂))
            (ac0Eval (graftKidsW0 w c₀ bsC') (Fin.append sub₁ sub₂))) p = false
        rw [hb0, eval_maskBitsCircuit, h1 ⟨0, treeBits_pos w []⟩]
        rfl
  | cons b₀ bsB' ih =>
    let inBits := treeBits w (b₀ :: bsB') + treeBits w bsC
    let rootW : AC0Circuit inBits (w + 1) :=
      Circuit.wiring Unbounded.signature fun c =>
        Fin.castAdd (treeBits w bsC)
          (Fin.castAdd (b₀ * treeBits w bsB') c : Fin (treeBits w (b₀ :: bsB')))
    let childC (i : Fin b₀) : AC0Circuit inBits (treeBits w (bsB' ++ bsC)) :=
      (graftCircuit w bsB' bsC).comp
        (Circuit.wiring Unbounded.signature fun idx' =>
          Fin.addCases
            (fun k => Fin.castAdd (treeBits w bsC)
              (Fin.natAdd (w + 1) (finProdFinEquiv (i, k)) : Fin (treeBits w (b₀ :: bsB'))))
            (fun m => Fin.natAdd (treeBits w (b₀ :: bsB')) m) idx')
    change ac0Eval (rootW.append (stackCircuits childC)) (Fin.append sub₁ sub₂) idx = false
    refine Fin.addCases (m := w + 1) (n := b₀ * treeBits w (bsB' ++ bsC))
      (fun c => ?_) (fun p => ?_) idx
    · rw [ac0Eval_eq]
      rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
      exact (Fin.append_left sub₁ sub₂ _).trans (h1 _)
    · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
      rw [ac0Eval_eq]
      rw [Circuit.eval_append, Fin.append_right]
      change ac0Eval (stackCircuits childC) (Fin.append sub₁ sub₂) (finProdFinEquiv (i, k)) = false
      rw [eval_stackCircuits]
      dsimp only [childC]; rw [ac0Eval_eq]
      rw [Circuit.eval_comp, Circuit.eval_wiring]
      have hpair : (Fin.append sub₁ sub₂ ∘ fun idx' => Fin.addCases
          (fun k' => Fin.castAdd (treeBits w bsC)
            (Fin.natAdd (w + 1) (finProdFinEquiv (i, k')) : Fin (treeBits w (b₀ :: bsB'))))
          (fun m => Fin.natAdd (treeBits w (b₀ :: bsB')) m) idx') =
          Fin.append (treeChild sub₁ i) sub₂ := by
        funext idx'; dsimp only [Function.comp_apply]
        refine Fin.addCases (fun k' => ?_) (fun m => ?_) idx'
        · rw [Fin.addCases_left, Fin.append_left]
          exact Fin.append_left sub₁ sub₂ _
        · rw [Fin.addCases_right, Fin.append_right, Fin.append_right]
      rw [hpair]
      exact ih (treeChild sub₁ i) (fun j => h1 _) k

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact semantic correctness of `graftCircuit`: when `ρ` assigns every shared vertex in
`V(H) ∩ V(H')`, `B` is disjoint from `V(H')`, `C` is disjoint from `V(H)`, `sub₁` is valid for
`H` along `B`, and `sub₂` is valid for `H'` along `C` with `sub₁ 0 = true → sub₂ 0 = true`,
`graftCircuit` outputs a `ValidSubtree` for `H ⊔ H'` along `B ++ C` with root word
`treeRootWord sub₁`! -/
theorem eval_graftCircuit_valid {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w : ℕ} {ρ : PartialAssign Δ n} {B C : List V} {bsB bsC : List ℕ}
    (hshared : ∀ v : V, v ∈ H.verts → v ∈ H'.verts → ρ v ≠ none)
    (hB_disj : ∀ v ∈ B, v ∉ H'.verts) (hC_disj : ∀ v ∈ C, v ∉ H.verts)
    {sub₁ : Fin (treeBits w bsB) → Bool} {sub₂ : Fin (treeBits w bsC) → Bool}
    (hv₁ : ValidSubtree X H w ρ B bsB sub₁) (hv₂ : ValidSubtree X H' w ρ C bsC sub₂)
    (hlink : sub₁ ⟨0, treeBits_pos w bsB⟩ = true → sub₂ ⟨0, treeBits_pos w bsC⟩ = true) :
    let out := ac0Eval (graftCircuit w bsB bsC) (Fin.append sub₁ sub₂)
    treeRootWord out = treeRootWord sub₁ ∧
    ValidSubtree X (H ⊔ H') w ρ (B ++ C) (bsB ++ bsC) out := by
  -- Helper: transferring `ValidSubtree X H'` to `ValidSubtree X (H ⊔ H')` when `ExtendsTo X H ρ`
  -- holds!
  have hlift_H' : ∀ (ρ' : PartialAssign Δ n) (remC : List V) (bsC' : List ℕ)
      (u : Fin (treeBits w bsC') → Bool),
      (∀ v : V, v ∈ H.verts → v ∈ H'.verts → ρ' v ≠ none) →
      (∀ v ∈ remC, v ∉ H.verts) →
      ExtendsTo X H ρ' →
      ValidSubtree X H' w ρ' remC bsC' u →
      ValidSubtree X (H ⊔ H') w ρ' remC bsC' u := by
    intro ρ' remC
    induction remC generalizing ρ' with
    | nil =>
      intro bsC' u hsh _ hextH hvu
      cases bsC' with
      | nil =>
        refine ⟨hvu.1, hvu.2.trans ?_⟩
        rw [extendsTo_sup_iff X H H' ρ' hsh]; simp [hextH]
      | cons _ _ => exact hvu.elim
    | cons v remC' ih =>
      intro bsC' u hsh hdisj hextH hvu
      cases bsC' with
      | nil => exact hvu.elim
      | cons b bsC'' =>
        rcases hvu with ⟨hok, hroot, hch, huniq, hcomp⟩
        have hvnotH : v ∉ H.verts := hdisj v List.mem_cons_self
        have hextH_upd : ∀ x : Fin (partSize Δ n v),
            ExtendsTo X H (Function.update ρ' v (some x)) ↔ ExtendsTo X H ρ' := fun x =>
          extendsTo_congr fun z hz =>
            Function.update_of_ne (fun h : z = v => hvnotH (h ▸ hz)) _ _
        have hsh_upd : ∀ x : Fin (partSize Δ n v),
            ∀ z : V, z ∈ H.verts → z ∈ H'.verts → Function.update ρ' v (some x) z ≠ none := by
          intro x z hzH hzH'
          by_cases hzv : z = v
          · subst hzv; simp
          · rw [Function.update_of_ne hzv]; exact hsh z hzH hzH'
        refine ⟨hok, hroot.trans (by rw [extendsTo_sup_iff X H H' ρ' hsh]; simp [hextH]),
          ?_, huniq, ?_⟩
        · intro i hi
          obtain ⟨x, hrx, hvx⟩ := hch i hi
          exact ⟨x, hrx, ih (Function.update ρ' v (some x)) bsC'' (treeChild u i)
            (hsh_upd x) (fun z hz => hdisj z (List.mem_cons_of_mem v hz))
            ((hextH_upd x).mpr hextH) hvx⟩
        · intro x hx
          rw [extendsTo_sup_iff X H H' _ (hsh_upd x)] at hx
          exact hcomp x hx.2
  -- Main induction on `B, bsB`
  induction B generalizing ρ bsB with
  | nil =>
    cases bsB with
    | cons _ _ => exact hv₁.elim
    | nil =>
      simp only [List.nil_append]
      cases bsC with
      | nil =>
        cases C with
        | cons _ _ => exact hv₂.elim
        | nil =>
          have hout_eq : ac0Eval (graftCircuit w [] []) (Fin.append sub₁ sub₂) = sub₁ := by
            funext c
            change ac0Eval (Circuit.wiring Unbounded.signature fun c' : Fin (treeBits w []) =>
              Fin.castAdd (treeBits w []) c') (Fin.append sub₁ sub₂) c = sub₁ c
            rw [ac0Eval_eq]; rw [Circuit.eval_wiring]; exact Fin.append_left sub₁ sub₂ c
          rw [hout_eq]
          refine ⟨rfl, hv₁.1, ?_⟩
          rw [extendsTo_sup_iff X H H' ρ hshared]
          constructor
          · intro h1
            exact ⟨hv₁.2.mp h1, hv₂.2.mp (hlink h1)⟩
          · rintro ⟨hH, _⟩; exact hv₁.2.mpr hH
      | cons c₀ bsC' =>
        have hroot_out : treeRootWord (ac0Eval (graftCircuit w [] (c₀ :: bsC'))
            (Fin.append sub₁ sub₂)) = sub₁ := by
          funext c
          change ac0Eval ((graftRootW0 w c₀ bsC').append
            ((maskBitsCircuit (c₀ * treeBits w bsC')).comp
              ((graftB0W0 w c₀ bsC').append (graftKidsW0 w c₀ bsC'))))
            (Fin.append sub₁ sub₂) (Fin.castAdd _ c) = sub₁ c
          rw [ac0Eval_eq]
          rw [Circuit.eval_append, Fin.append_left, graftRootW0, Circuit.eval_wiring]
          exact Fin.append_left sub₁ sub₂ c
        refine ⟨hroot_out, ?_⟩
        by_cases h1 : sub₁ ⟨0, treeBits_pos w []⟩ = true
        · have h2 : sub₂ ⟨0, treeBits_pos w (c₀ :: bsC')⟩ = true := hlink h1
          have hextH : ExtendsTo X H ρ := hv₁.2.mp h1
          have hvu : ValidSubtree X (H ⊔ H') w ρ C (c₀ :: bsC') sub₂ :=
            hlift_H' ρ C (c₀ :: bsC') sub₂ hshared hC_disj hextH hv₂
          have hch_eq : ∀ i : Fin c₀,
              treeChild (ac0Eval (graftCircuit w [] (c₀ :: bsC')) (Fin.append sub₁ sub₂)) i =
                treeChild sub₂ i := by
            intro i; funext k
            change ac0Eval ((graftRootW0 w c₀ bsC').append
              ((maskBitsCircuit (c₀ * treeBits w bsC')).comp
                ((graftB0W0 w c₀ bsC').append (graftKidsW0 w c₀ bsC'))))
              (Fin.append sub₁ sub₂)
              (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))) = treeChild sub₂ i k
            rw [ac0Eval_eq]
            rw [Circuit.eval_append, Fin.append_right]
            change ac0Eval ((maskBitsCircuit (c₀ * treeBits w bsC')).comp
              ((graftB0W0 w c₀ bsC').append (graftKidsW0 w c₀ bsC')))
              (Fin.append sub₁ sub₂) (finProdFinEquiv (i, k)) = _
            rw [ac0Eval_eq]; rw [Circuit.eval_comp]
            have hinp : ((graftB0W0 w c₀ bsC').append (graftKidsW0 w c₀ bsC')).eval
                Unbounded.interpretation (Fin.append sub₁ sub₂) =
                Fin.append (fun _ : Fin 1 => sub₁ ⟨0, treeBits_pos w []⟩)
                  (fun p => sub₂ (Fin.natAdd (w + 1) p)) := by
              funext q
              refine Fin.addCases (fun a => ?_) (fun p => ?_) q
              · rw [Circuit.eval_append, Fin.append_left, Fin.append_left,
                  graftB0W0, Circuit.eval_wiring]
                exact Fin.append_left sub₁ sub₂ _
              · rw [Circuit.eval_append, Fin.append_right, Fin.append_right,
                  graftKidsW0, Circuit.eval_wiring]
                exact Fin.append_right sub₁ sub₂ _
            change ac0Eval (maskBitsCircuit (c₀ * treeBits w bsC')) _ (finProdFinEquiv (i, k)) = _
            rw [hinp, eval_maskBitsCircuit, h1, Bool.true_and]; rfl
          exact validSubtree_of_eq_children_eq_bit0 hvu (hroot_out.symm ▸ hv₁.1)
            (by rw [hroot_out, treeRootWord_bit0 sub₂]; exact h1.trans h2.symm) hch_eq
        · have h1f : sub₁ ⟨0, treeBits_pos w []⟩ = false := Bool.eq_false_iff.mpr h1
          have hall1 : ∀ c, sub₁ c = false := hv₁.1 h1f
          have hall_out : ∀ idx, ac0Eval (graftCircuit w [] (c₀ :: bsC'))
              (Fin.append sub₁ sub₂) idx = false :=
            eval_graftCircuit_allFalse w [] (c₀ :: bsC') sub₁ sub₂ hall1
          cases C with
          | nil => exact hv₂.elim
          | cons vC remC' =>
            have hnotH : ¬ ExtendsTo X H ρ := fun hext => by
              have := hv₁.2.mpr hext; rw [h1f] at this; exact Bool.noConfusion this
            have hnotU : ¬ ExtendsTo X (H ⊔ H') ρ := fun hext =>
              hnotH ((extendsTo_sup_iff X H H' ρ hshared).mp hext).1
            have hroot_allFalse : treeRootWord (ac0Eval (graftCircuit w [] (c₀ :: bsC'))
                (Fin.append sub₁ sub₂)) 0 = false := hall_out _
            refine ⟨allFalse_treeOK w (c₀ :: bsC') _ hall_out, ?_, ?_, ?_, ?_⟩
            · exact ⟨fun h => by rw [hroot_allFalse] at h; exact Bool.noConfusion h,
                fun h => (hnotU h).elim⟩
            · intro i hi
              have hf : treeChild (ac0Eval (graftCircuit w [] (c₀ :: bsC'))
                  (Fin.append sub₁ sub₂)) i ⟨0, treeBits_pos w bsC'⟩ = false := hall_out _
              rw [hf] at hi; exact Bool.noConfusion hi
            · intro i₁ _ hi₁
              have hf : treeChild (ac0Eval (graftCircuit w [] (c₀ :: bsC'))
                  (Fin.append sub₁ sub₂)) i₁ ⟨0, treeBits_pos w bsC'⟩ = false := hall_out _
              rw [hf] at hi₁; exact Bool.noConfusion hi₁
            · intro x hx
              have hnotH' : ¬ ExtendsTo X H (Function.update ρ vC (some x)) := by
                intro hext
                apply hnotH
                exact (extendsTo_congr fun z hz =>
                  Function.update_of_ne
                    (fun h : z = vC => hC_disj vC List.mem_cons_self (h ▸ hz)) _ _).mp hext
              have hsh' : ∀ z, z ∈ H.verts → z ∈ H'.verts →
                  Function.update ρ vC (some x) z ≠ none := by
                intro z hzH hzH'
                by_cases hzv : z = vC
                · subst hzv; simp
                · rw [Function.update_of_ne hzv]; exact hshared z hzH hzH'
              exact (hnotH' ((extendsTo_sup_iff X H H' _ hsh').mp hx).1).elim
  | cons vB remB' ih =>
    cases bsB with
    | nil => exact hv₁.elim
    | cons b₀ bsB' =>
      rcases hv₁ with ⟨hok₁, hroot₁, hch₁, huniq₁, hcomp₁⟩
      let inBits := treeBits w (b₀ :: bsB') + treeBits w bsC
      let rootW : AC0Circuit inBits (w + 1) :=
        Circuit.wiring Unbounded.signature fun c =>
          Fin.castAdd (treeBits w bsC)
            (Fin.castAdd (b₀ * treeBits w bsB') c : Fin (treeBits w (b₀ :: bsB')))
      let childC (i : Fin b₀) : AC0Circuit inBits (treeBits w (bsB' ++ bsC)) :=
        (graftCircuit w bsB' bsC).comp
          (Circuit.wiring Unbounded.signature fun idx =>
            Fin.addCases
              (fun k => Fin.castAdd (treeBits w bsC)
                (Fin.natAdd (w + 1) (finProdFinEquiv (i, k)) : Fin (treeBits w (b₀ :: bsB'))))
              (fun m => Fin.natAdd (treeBits w (b₀ :: bsB')) m) idx)
      have hroot_out : treeRootWord (ac0Eval (graftCircuit w (b₀ :: bsB') bsC)
          (Fin.append sub₁ sub₂)) = treeRootWord sub₁ := by
        funext c
        change ac0Eval (rootW.append (stackCircuits childC)) (Fin.append sub₁ sub₂)
          (Fin.castAdd _ c) = sub₁ (Fin.castAdd _ c)
        rw [ac0Eval_eq]
        rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
        exact Fin.append_left sub₁ sub₂ _
      have hchild_eq : ∀ i : Fin b₀,
          treeChild (ac0Eval (graftCircuit w (b₀ :: bsB') bsC) (Fin.append sub₁ sub₂)) i =
            ac0Eval (graftCircuit w bsB' bsC) (Fin.append (treeChild sub₁ i) sub₂) := by
        intro i; funext k
        change ac0Eval (rootW.append (stackCircuits childC)) (Fin.append sub₁ sub₂)
          (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))) = _
        rw [ac0Eval_eq]; rw [Circuit.eval_append, Fin.append_right]
        change ac0Eval (stackCircuits childC) (Fin.append sub₁ sub₂) (finProdFinEquiv (i, k)) = _
        rw [eval_stackCircuits]
        dsimp only [childC]; rw [ac0Eval_eq]
        rw [Circuit.eval_comp, Circuit.eval_wiring]
        have hpair : (Fin.append sub₁ sub₂ ∘ fun idx' => Fin.addCases
            (fun k' => Fin.castAdd (treeBits w bsC)
              (Fin.natAdd (w + 1) (finProdFinEquiv (i, k')) : Fin (treeBits w (b₀ :: bsB'))))
            (fun m => Fin.natAdd (treeBits w (b₀ :: bsB')) m) idx') =
            Fin.append (treeChild sub₁ i) sub₂ := by
          funext idx'; dsimp only [Function.comp_apply]
          refine Fin.addCases (fun k' => ?_) (fun m => ?_) idx'
          · rw [Fin.addCases_left, Fin.append_left]
            exact Fin.append_left sub₁ sub₂ _
          · rw [Fin.addCases_right, Fin.append_right, Fin.append_right]
        rw [hpair]
      have hvB_notH' : vB ∉ H'.verts := hB_disj vB List.mem_cons_self
      have hsh_upd : ∀ x : Fin (partSize Δ n vB),
          ∀ z, z ∈ H.verts → z ∈ H'.verts → Function.update ρ vB (some x) z ≠ none := by
        intro x z hzH hzH'
        by_cases hzv : z = vB
        · subst hzv; simp
        · rw [Function.update_of_ne hzv]; exact hshared z hzH hzH'
      have hv2_upd : ∀ x : Fin (partSize Δ n vB),
          ValidSubtree X H' w (Function.update ρ vB (some x)) C bsC sub₂ := by
        intro x
        -- `ValidSubtree X H'` only depends on `ρ` on `V(H')`, and `vB ∉ V(H')`!
        have hcongr : ∀ (rem : List V) (bs : List ℕ) (u : Fin (treeBits w bs) → Bool)
            (ρ₁ ρ₂ : PartialAssign Δ n), (∀ z ∈ H'.verts, ρ₁ z = ρ₂ z) →
            ValidSubtree X H' w ρ₁ rem bs u → ValidSubtree X H' w ρ₂ rem bs u := by
          intro rem
          induction rem with
          | nil =>
            intro bs u ρ₁ ρ₂ hEq hv
            cases bs with
            | nil => exact ⟨hv.1, hv.2.trans (extendsTo_congr hEq)⟩
            | cons _ _ => exact hv.elim
          | cons v rem' ih' =>
            intro bs u ρ₁ ρ₂ hEq hv
            cases bs with
            | nil => exact hv.elim
            | cons b bs' =>
              rcases hv with ⟨ho, hr, hc, hu, hco⟩
              refine ⟨ho, hr.trans (extendsTo_congr hEq), ?_, hu, ?_⟩
              · intro i hi; obtain ⟨y, hry, hvy⟩ := hc i hi
                refine ⟨y, hry, ih' bs' (treeChild u i) _ _ (fun z hz => ?_) hvy⟩
                by_cases hzv : z = v
                · subst hzv; simp
                · simp [Function.update_of_ne hzv, hEq z hz]
              · intro y hy
                refine hco y ((extendsTo_congr fun z hz => ?_).mpr hy)
                by_cases hzv : z = v
                · subst hzv; simp
                · simp [Function.update_of_ne hzv, hEq z hz]
        exact hcongr C bsC sub₂ ρ (Function.update ρ vB (some x))
          (fun z hz => (Function.update_of_ne (fun h : z = vB => hvB_notH' (h ▸ hz)) _ _).symm)
          hv₂
      have hch_ih : ∀ i : Fin b₀, treeChild sub₁ i ⟨0, treeBits_pos w bsB'⟩ = true →
          ∃ x : Fin (partSize Δ n vB),
            treeRootWord (treeChild (ac0Eval (graftCircuit w (b₀ :: bsB') bsC)
              (Fin.append sub₁ sub₂)) i) = encodeNatWord w x.val ∧
            ValidSubtree X (H ⊔ H') w (Function.update ρ vB (some x)) (remB' ++ C) (bsB' ++ bsC)
              (treeChild (ac0Eval (graftCircuit w (b₀ :: bsB') bsC)
                (Fin.append sub₁ sub₂)) i) := by
        intro i hi
        have hsub1_0 : sub₁ ⟨0, treeBits_pos w (b₀ :: bsB')⟩ = true := by
          by_contra hnt
          have h0f : treeRootWord sub₁ 0 = false := by
            rw [treeRootWord_bit0 sub₁]; exact Bool.eq_false_iff.mpr hnt
          have hcf : treeChild sub₁ i ⟨0, treeBits_pos w bsB'⟩ = false := hok₁.2.2 h0f _
          rw [hcf] at hi; exact Bool.noConfusion hi
        obtain ⟨x, hrx, hvx⟩ := hch₁ i hi
        obtain ⟨hro, hvo⟩ := ih (ρ := Function.update ρ vB (some x)) (bsB := bsB')
          (hsh_upd x) (fun z hz => hB_disj z (List.mem_cons_of_mem vB hz)) hvx (hv2_upd x)
          (fun _ => hlink hsub1_0)
        rw [hchild_eq i]
        exact ⟨x, hro.trans hrx, hvo⟩
      have hch_false : ∀ i : Fin b₀, treeChild sub₁ i ⟨0, treeBits_pos w bsB'⟩ = false →
          ∀ k, treeChild (ac0Eval (graftCircuit w (b₀ :: bsB') bsC) (Fin.append sub₁ sub₂)) i k =
            false := by
        intro i hif k
        rw [hchild_eq i]
        exact eval_graftCircuit_allFalse w bsB' bsC (treeChild sub₁ i) sub₂
          (treeOK_bit0_false_implies_all_false (hok₁.2.1 i) hif) k
      have hch_root : ∀ i : Fin b₀,
          treeRootWord (treeChild (ac0Eval (graftCircuit w (b₀ :: bsB') bsC)
            (Fin.append sub₁ sub₂)) i) = treeRootWord (treeChild sub₁ i) := by
        intro i
        by_cases hi : treeChild sub₁ i ⟨0, treeBits_pos w bsB'⟩ = true
        · obtain ⟨x, _, hvx⟩ := hch₁ i hi
          have hsub1_0 : sub₁ ⟨0, treeBits_pos w (b₀ :: bsB')⟩ = true := by
            by_contra hnt
            have h0f : treeRootWord sub₁ 0 = false := by
              rw [treeRootWord_bit0 sub₁]; exact Bool.eq_false_iff.mpr hnt
            have hcf : treeChild sub₁ i ⟨0, treeBits_pos w bsB'⟩ = false := hok₁.2.2 h0f _
            rw [hcf] at hi; exact Bool.noConfusion hi
          obtain ⟨hro, _⟩ := ih (ρ := Function.update ρ vB (some x)) (bsB := bsB')
            (hsh_upd x) (fun z hz => hB_disj z (List.mem_cons_of_mem vB hz))
            hvx (hv2_upd x) (fun _ => hlink hsub1_0)
          rw [hchild_eq i]; exact hro
        · have hif : treeChild sub₁ i ⟨0, treeBits_pos w bsB'⟩ = false := Bool.eq_false_iff.mpr hi
          have hf1 := treeOK_bit0_false_implies_all_false (hok₁.2.1 i) hif
          have hf2 := hch_false i hif
          funext c
          have hA : treeRootWord (treeChild (ac0Eval (graftCircuit w (b₀ :: bsB') bsC)
              (Fin.append sub₁ sub₂)) i) c = false := by
            cases bsB' with
            | nil =>
              cases bsC with
              | nil => exact hf2 _
              | cons _ _ => exact hf2 _
            | cons _ _ => exact hf2 _
          have hB : treeRootWord (treeChild sub₁ i) c = false := by
            cases bsB' with
            | nil => exact hf1 _
            | cons _ _ => exact hf1 _
          rw [hA, hB]
      have hch_b0 : ∀ i : Fin b₀,
          treeChild (ac0Eval (graftCircuit w (b₀ :: bsB') bsC) (Fin.append sub₁ sub₂)) i
            ⟨0, treeBits_pos w (bsB' ++ bsC)⟩ =
            treeChild sub₁ i ⟨0, treeBits_pos w bsB'⟩ := fun i => by
        rw [← treeRootWord_bit0 (treeChild (ac0Eval (graftCircuit w (b₀ :: bsB') bsC)
              (Fin.append sub₁ sub₂)) i),
          ← treeRootWord_bit0 (treeChild sub₁ i), hch_root i]
      have hok_out : TreeOK w (b₀ :: (bsB' ++ bsC))
          (ac0Eval (graftCircuit w (b₀ :: bsB') bsC) (Fin.append sub₁ sub₂)) := by
        refine ⟨hroot_out ▸ hok₁.1, fun i => ?_, fun h0 idx => ?_⟩
        · by_cases hi : treeChild sub₁ i ⟨0, treeBits_pos w bsB'⟩ = true
          · obtain ⟨_, _, hvx⟩ := hch_ih i hi; exact validSubtree_treeOK hvx
          · exact allFalse_treeOK w (bsB' ++ bsC) _ (hch_false i (Bool.eq_false_iff.mpr hi))
        · have h0' : treeRootWord sub₁ 0 = false := hroot_out ▸ h0
          exact eval_graftCircuit_allFalse w (b₀ :: bsB') bsC sub₁ sub₂ (hok₁.2.2 h0') idx
      refine ⟨hroot_out, hok_out, ?_, ?_, ?_, ?_⟩
      · rw [hroot_out, extendsTo_sup_iff X H H' ρ hshared]
        constructor
        · intro h1
          exact ⟨hroot₁.mp h1,
            (validSubtree_root_iff hv₂).mp (hlink (by rwa [← treeRootWord_bit0 sub₁]))⟩
        · rintro ⟨hH, _⟩; exact hroot₁.mpr hH
      · intro i hi; rw [hch_b0 i] at hi; exact hch_ih i hi
      · intro i₁ i₂ h1 h2 hEq
        rw [hch_b0 i₁] at h1; rw [hch_b0 i₂] at h2
        rw [hch_root i₁, hch_root i₂] at hEq
        exact huniq₁ i₁ i₂ h1 h2 hEq
      · intro x hx
        rw [extendsTo_sup_iff X H H' _ (hsh_upd x)] at hx
        obtain ⟨i, hi, hrx⟩ := hcomp₁ x hx.1
        exact ⟨i, by rw [hch_b0 i]; exact hi, (hch_root i).trans hrx⟩

end GenTreeAndGraft

end

end Papers.lipics_ipec_2019_24
