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

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.CompositionDepth
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 1): Unbounded Fan-In AC⁰ Circuit Primitives and Random Hashing (Lemma 6.11)

This module builds genuine unbounded fan-in Boolean circuits over
`Cslib.Circuits.Boolean.Unbounded.signature` (NOT, unbounded-fan-in AND, unbounded-fan-in OR)
measured by total wire count `wireCount C := C.program.cost Unbounded.Op.arity` and circuit depth
`C.depth`, and proves **Lemma 6.11** (Rosenthal, IPEC 2019) completely unconditionally under
standard Lean axioms:

1. **Primitive AC⁰ gadgets**: constant, negation, arbitrary fan-in AND/OR, word equality
   (`eqWordCircuit`), conditional masking (`maskWordCircuit`), bitwise OR (`orWordsCircuit`), and
   `Circuit.pi`-based block stacking (`stackCircuits`) with exact `eval`, `depth`, and `wireCount`
   bounds.
2. **Well-formed words (`Word w := Fin (w + 1) → Bool`)**: bit `0` is the presence (`non-null`)
   flag and bits `1..w` hold the `w`-bit payload; `NULL` is the all-false word `nullWord w`.
3. **Constant-depth random hashing circuit (`hashCircuit`)**: given `l` input words with at most
   `m` non-null entries, randomly partition the `l` indices into `m` blocks via `h : Fin l → Fin m`
   (truncating oversized blocks above `cap = 2 * (l / m + 1 + 3 * r)` at construction time so the
   wire count is deterministically bounded), and in each block run `r` independent hash functions
   `g : Fin r → Fin l → Fin (8 * r^2)` in parallel, selecting the first collision-free try.
   - **Depth**: at most `6` (constant, independent of `l, m, w, r`).
   - **Output slots**: `m * (8 * r^2)` (`= Õ(m)` when `r = Õ(1)`).
   - **Wire count**: `≤ m * (3 * r * cap^2 + r + r^2 + 3 * r * cap * (w + 1))`
     (`= |A| · Õ(l / m)` when `l ≥ m`).
4. **Lemma 6.11 (`lemma_6_11`)**: for every fixed well-formed input with at most `m` non-null
   entries, `hashCircuit` preserves the exact non-null word multiset (via an explicit bijection of
   non-null slots) with failure probability at most `3 * m * (1 / 2) ^ r` (`= n^{-ω(1)}` for
   `r = ⌈(log n)^2⌉ + 1`), proved unconditionally via `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`
   and the birthday union bound.
-/

open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Part 1: AC⁰ Circuit Model, Wire Count, and Primitive Gadgets -/

section AC0Primitives

/-- Unbounded fan-in Boolean circuit over `Unbounded.signature` (NOT, unbounded AND/OR). -/
abbrev AC0Circuit (n m : ℕ) : Type :=
  Circuit Unbounded.signature n m

/-- Boolean evaluation of an `AC0Circuit`. -/
abbrev ac0Eval {n m : ℕ} (C : AC0Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  C.eval Unbounded.interpretation x

lemma ac0Eval_eq {n m : ℕ} (C : AC0Circuit n m) (x : Fin n → Bool) :
    ac0Eval C x = C.eval Unbounded.interpretation x := rfl

/-- Total wire count of an `AC0Circuit`, defined as the sum of gate fan-ins (`Op.arity`). -/
@[expose] def wireCount {n m : ℕ} (C : AC0Circuit n m) : ℕ :=
  C.program.cost Unbounded.Op.arity

lemma wireCount_wiring {n m : ℕ} (f : Fin m → Fin n) :
    wireCount (Circuit.wiring Unbounded.signature f) = 0 :=
  Circuit.cost_program_wiring (σ := Unbounded.signature) f Unbounded.Op.arity

lemma wireCount_oneGate {n : ℕ} (op : Unbounded.Op) (args : Fin op.arity → Fin n) :
    wireCount (Circuit.oneGate (σ := Unbounded.signature) op args) = op.arity :=
  Circuit.cost_program_oneGate (σ := Unbounded.signature) op args Unbounded.Op.arity

lemma wireCount_comp {n k m : ℕ} (d : AC0Circuit k m) (c : AC0Circuit n k) :
    wireCount (d.comp c) = wireCount c + wireCount d :=
  Circuit.cost_program_comp d c Unbounded.Op.arity

lemma wireCount_append {n m p : ℕ} (c : AC0Circuit n m) (d : AC0Circuit n p) :
    wireCount (c.append d) = wireCount c + wireCount d :=
  Circuit.cost_program_append c d Unbounded.Op.arity

lemma wireCount_pi {n m : ℕ} (cs : Fin m → AC0Circuit n 1) :
    wireCount (Circuit.pi cs) = ∑ j : Fin m, wireCount (cs j) :=
  Circuit.cost_program_pi cs Unbounded.Op.arity

lemma depth_wiring_eq_zero {n m : ℕ} (f : Fin m → Fin n) :
    (Circuit.wiring Unbounded.signature f).depth = 0 := by
  have hle : (Circuit.wiring Unbounded.signature f).depth ≤ 0 := by
    rw [← Circuit.depthWith_one]
    exact (Circuit.depthWith_le_iff 1 _).2 fun _ => le_rfl
  exact Nat.eq_zero_of_le_zero hle

/-- Constant Boolean gate (`true` as empty AND, `false` as empty OR): depth `1`, `0` wires. -/
def constCircuit (b : Bool) (n : ℕ) : AC0Circuit n 1 :=
  if b then Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.and 0) Fin.elim0
  else Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or 0) Fin.elim0

@[simp] lemma eval_constCircuit (b : Bool) (n : ℕ) (x : Fin n → Bool) (j : Fin 1) :
    ac0Eval (constCircuit b n) x j = b := by
  cases b <;> simp [constCircuit, ac0Eval]

lemma depth_constCircuit (b : Bool) (n : ℕ) : (constCircuit b n).depth = 1 := by
  cases b <;> simp [constCircuit]

lemma wireCount_constCircuit (b : Bool) (n : ℕ) : wireCount (constCircuit b n) = 0 := by
  cases b <;> simp [constCircuit, wireCount_oneGate]

/-- Negation of a single input wire `i`: depth `1`, `1` wire. -/
def notCircuit {n : ℕ} (i : Fin n) : AC0Circuit n 1 :=
  Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not (fun _ => i)

@[simp] lemma eval_notCircuit {n : ℕ} (i : Fin n) (x : Fin n → Bool) (j : Fin 1) :
    ac0Eval (notCircuit i) x j = !x i := by unfold notCircuit; rfl

lemma depth_notCircuit {n : ℕ} (i : Fin n) : (notCircuit i).depth = 1 :=
  Circuit.depth_oneGate _ _

lemma wireCount_notCircuit {n : ℕ} (i : Fin n) : wireCount (notCircuit i) = 1 :=
  wireCount_oneGate _ _

/-- Unbounded fan-in AND of `k` selected input wires `f : Fin k → Fin n`: depth `1`, `k` wires. -/
def andCircuit {n k : ℕ} (f : Fin k → Fin n) : AC0Circuit n 1 :=
  Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.and k) f

@[simp] lemma eval_andCircuit {n k : ℕ} (f : Fin k → Fin n) (x : Fin n → Bool) (j : Fin 1) :
    ac0Eval (andCircuit f) x j = decide (∀ a : Fin k, x (f a) = true) := by unfold andCircuit; rfl

lemma depth_andCircuit {n k : ℕ} (f : Fin k → Fin n) : (andCircuit f).depth = 1 :=
  Circuit.depth_oneGate _ _

lemma wireCount_andCircuit {n k : ℕ} (f : Fin k → Fin n) : wireCount (andCircuit f) = k :=
  wireCount_oneGate _ _

/-- Unbounded fan-in OR of `k` selected input wires `f : Fin k → Fin n`: depth `1`, `k` wires. -/
def orCircuit {n k : ℕ} (f : Fin k → Fin n) : AC0Circuit n 1 :=
  Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or k) f

@[simp] lemma eval_orCircuit {n k : ℕ} (f : Fin k → Fin n) (x : Fin n → Bool) (j : Fin 1) :
    ac0Eval (orCircuit f) x j = decide (∃ a : Fin k, x (f a) = true) := by unfold orCircuit; rfl

lemma depth_orCircuit {n k : ℕ} (f : Fin k → Fin n) : (orCircuit f).depth = 1 :=
  Circuit.depth_oneGate _ _

lemma wireCount_orCircuit {n k : ℕ} (f : Fin k → Fin n) : wireCount (orCircuit f) = k :=
  wireCount_oneGate _ _

/-- Binary AND of two input wires `i, j`: depth `1`, `2` wires. -/
def and2Circuit {n : ℕ} (i j : Fin n) : AC0Circuit n 1 :=
  andCircuit (fun a : Fin 2 => if a.val = 0 then i else j)

@[simp] lemma eval_and2Circuit {n : ℕ} (i j : Fin n) (x : Fin n → Bool) (o : Fin 1) :
    ac0Eval (and2Circuit i j) x o = (x i && x j) := by
  rw [and2Circuit, eval_andCircuit, Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true,
    Fin.forall_fin_two]
  rfl

lemma depth_and2Circuit {n : ℕ} (i j : Fin n) : (and2Circuit i j).depth = 1 :=
  depth_andCircuit _

lemma wireCount_and2Circuit {n : ℕ} (i j : Fin n) : wireCount (and2Circuit i j) = 2 :=
  wireCount_andCircuit _

/-- Bit-equality circuit `(x i == x j)` via `OR(AND(x_i, x_j), AND(¬x_i, ¬x_j))`:
depth `≤ 3`, `8` wires. -/
def eqBitCircuit {n : ℕ} (i j : Fin n) : AC0Circuit n 1 :=
  let negs : AC0Circuit n 4 :=
    Circuit.pi (fun a : Fin 4 =>
      match a.val with
      | 0 => Circuit.wiring Unbounded.signature (fun _ => i)
      | 1 => Circuit.wiring Unbounded.signature (fun _ => j)
      | 2 => notCircuit i
      | _ => notCircuit j)
  let both : AC0Circuit 4 2 :=
    Circuit.pi (fun a : Fin 2 =>
      if a.val = 0 then and2Circuit (0 : Fin 4) (1 : Fin 4)
      else and2Circuit (2 : Fin 4) (3 : Fin 4))
  (orCircuit (fun a : Fin 2 => a)).comp (both.comp negs)

@[simp] lemma eval_eqBitCircuit {n : ℕ} (i j : Fin n) (x : Fin n → Bool) (o : Fin 1) :
    ac0Eval (eqBitCircuit i j) x o = (x i == x j) := by
  simp only [eqBitCircuit, ac0Eval, Circuit.eval_comp, Circuit.eval_pi, eval_orCircuit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Fin.exists_fin_two]
  change (ac0Eval (and2Circuit (0 : Fin 4) (1 : Fin 4)) _ 0 = true ∨
      ac0Eval (and2Circuit (2 : Fin 4) (3 : Fin 4)) _ 0 = true) ↔ (x i == x j) = true
  simp only [eval_and2Circuit]
  change ((x i && x j) = true ∨ ((!x i) && (!x j)) = true) ↔ (x i == x j) = true
  cases x i <;> cases x j <;> decide

lemma depth_eqBitCircuit_le {n : ℕ} (i j : Fin n) : (eqBitCircuit i j).depth ≤ 3 := by
  dsimp only [eqBitCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [depth_orCircuit]
  have h12 : ((Circuit.pi fun a : Fin 2 =>
      if a.val = 0 then and2Circuit (0 : Fin 4) (1 : Fin 4)
      else and2Circuit (2 : Fin 4) (3 : Fin 4)).comp
      (Circuit.pi fun a : Fin 4 =>
        match a.val with
        | 0 => Circuit.wiring Unbounded.signature (fun _ => i)
        | 1 => Circuit.wiring Unbounded.signature (fun _ => j)
        | 2 => notCircuit i
        | _ => notCircuit j)).depth ≤ 2 := by
    refine (Circuit.depth_comp_le _ _).trans ?_
    have ha : (Circuit.pi fun a : Fin 2 =>
        if a.val = 0 then and2Circuit (0 : Fin 4) (1 : Fin 4)
        else and2Circuit (2 : Fin 4) (3 : Fin 4)).depth ≤ 1 := by
      refine Circuit.depth_pi_le _ fun a => ?_
      fin_cases a <;> simp [depth_and2Circuit]
    have hb : (Circuit.pi fun a : Fin 4 =>
        match a.val with
        | 0 => Circuit.wiring Unbounded.signature (fun _ => i)
        | 1 => Circuit.wiring Unbounded.signature (fun _ => j)
        | 2 => notCircuit i
        | _ => notCircuit j).depth ≤ 1 := by
      refine Circuit.depth_pi_le _ fun a => ?_
      fin_cases a
      · exact (depth_wiring_eq_zero _).le.trans (by omega)
      · exact (depth_wiring_eq_zero _).le.trans (by omega)
      · exact (depth_notCircuit _).le
      · exact (depth_notCircuit _).le
    omega
  omega

lemma wireCount_eqBitCircuit {n : ℕ} (i j : Fin n) : wireCount (eqBitCircuit i j) = 8 := by
  dsimp only [eqBitCircuit]
  rw [wireCount_comp, wireCount_comp, wireCount_pi, wireCount_pi, wireCount_orCircuit]
  simp [Fin.sum_univ_four, Fin.sum_univ_two, wireCount_wiring, wireCount_notCircuit,
    wireCount_and2Circuit]

/-- Multi-output parallel stack of `m` circuits `cs : Fin m → AC0Circuit n p` on shared inputs `n`,
producing `m * p` outputs indexed by `finProdFinEquiv (j, c)`. -/
def stackCircuits {n m p : ℕ} (cs : Fin m → AC0Circuit n p) : AC0Circuit n (m * p) :=
  let rec go : {k : ℕ} → (Fin k → AC0Circuit n p) → AC0Circuit n (k * p)
    | 0, _ => Circuit.wiring Unbounded.signature (Fin.elim0 ∘ Fin.cast (Nat.zero_mul p))
    | k + 1, ds =>
      (Circuit.wiring Unbounded.signature (Fin.cast (Nat.succ_mul k p))).comp
        ((go (fun j => ds j.castSucc)).append (ds (Fin.last k)))
  go cs

lemma eval_stackCircuits {n m p : ℕ} (cs : Fin m → AC0Circuit n p) (x : Fin n → Bool)
    (j : Fin m) (c : Fin p) :
    ac0Eval (stackCircuits cs) x (finProdFinEquiv (j, c)) = ac0Eval (cs j) x c := by
  induction m with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [stackCircuits, stackCircuits.go, ac0Eval, Circuit.eval_comp, Circuit.eval_wiring,
      Circuit.eval_append, Function.comp_apply]
    by_cases hj : j.val < k
    · let j' : Fin k := ⟨j.val, hj⟩
      have hcast : Fin.cast (Nat.succ_mul k p) (finProdFinEquiv (j, c)) =
          Fin.castAdd p (finProdFinEquiv (j', c)) := by
        apply Fin.ext; simp [finProdFinEquiv, j']
      rw [hcast, Fin.append_left]
      exact ih (fun i => cs i.castSucc) j'
    · have hj' : j = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hj'
      have hcast : Fin.cast (Nat.succ_mul k p) (finProdFinEquiv (Fin.last k, c)) =
          Fin.natAdd (k * p) c := by
        apply Fin.ext; simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
      rw [hcast, Fin.append_right]

lemma wireCount_stackCircuits {n m p : ℕ} (cs : Fin m → AC0Circuit n p) :
    wireCount (stackCircuits cs) = ∑ j : Fin m, wireCount (cs j) := by
  induction m with
  | zero => simp [stackCircuits, stackCircuits.go, wireCount_wiring]
  | succ k ih =>
    simp only [stackCircuits, stackCircuits.go]
    rw [wireCount_comp, wireCount_append, wireCount_wiring, Nat.add_zero, Fin.sum_univ_castSucc]
    exact congrArg (· + wireCount (cs (Fin.last k))) (ih (fun j => cs j.castSucc))

lemma depth_stackCircuits_le {n m p D : ℕ} (cs : Fin m → AC0Circuit n p)
    (hD : ∀ j, (cs j).depth ≤ D) : (stackCircuits cs).depth ≤ D := by
  induction m with
  | zero =>
    simp only [stackCircuits, stackCircuits.go, depth_wiring_eq_zero]
    exact Nat.zero_le D
  | succ k ih =>
    simp only [stackCircuits, stackCircuits.go]
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [depth_wiring_eq_zero, Nat.zero_add]
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ (hD (Fin.last k)))
    exact ih (fun j => cs j.castSucc) (fun j => hD j.castSucc)

/-- Word equality circuit on `n` input wires comparing two `k`-bit words selected by `f₁, f₂`:
depth `≤ 4`, `9 * k` wires. -/
def eqWordCircuit {n : ℕ} (k : ℕ) (f₁ f₂ : Fin k → Fin n) : AC0Circuit n 1 :=
  (andCircuit (fun c : Fin k => c)).comp (Circuit.pi fun c : Fin k => eqBitCircuit (f₁ c) (f₂ c))

@[simp] lemma eval_eqWordCircuit {n : ℕ} (k : ℕ) (f₁ f₂ : Fin k → Fin n) (x : Fin n → Bool)
    (o : Fin 1) :
    ac0Eval (eqWordCircuit k f₁ f₂) x o = decide (∀ c : Fin k, x (f₁ c) = x (f₂ c)) := by
  simp only [eqWordCircuit, ac0Eval, Circuit.eval_comp, eval_andCircuit, Circuit.eval_pi,
    eval_eqBitCircuit, beq_iff_eq]

lemma depth_eqWordCircuit_le {n : ℕ} (k : ℕ) (f₁ f₂ : Fin k → Fin n) :
    (eqWordCircuit k f₁ f₂).depth ≤ 4 := by
  dsimp only [eqWordCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [depth_andCircuit]
  have h3 : (Circuit.pi fun c : Fin k => eqBitCircuit (f₁ c) (f₂ c)).depth ≤ 3 :=
    Circuit.depth_pi_le _ fun c => depth_eqBitCircuit_le _ _
  omega

lemma wireCount_eqWordCircuit {n : ℕ} (k : ℕ) (f₁ f₂ : Fin k → Fin n) :
    wireCount (eqWordCircuit k f₁ f₂) = 9 * k := by
  dsimp only [eqWordCircuit]
  rw [wireCount_comp, wireCount_pi, wireCount_andCircuit]
  simp only [wireCount_eqBitCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

end AC0Primitives

/-! ### Part 2: Well-Formed Words and Packing -/

section Words

/-- A `(w + 1)`-bit word: bit `0` is the presence (`non-null`) flag and bits `1..w` are payload. -/
abbrev Word (w : ℕ) : Type := Fin (w + 1) → Bool

/-- The all-false `NULL` word. -/
@[expose] def nullWord (w : ℕ) : Word w := fun c => decide (c.val < 0)

/-- A word is well-formed (`WordOK`) if `x 0 = false` implies all bits are `false` (`NULL`). -/
@[expose] def WordOK {w : ℕ} (x : Word w) : Prop :=
  x 0 = false → ∀ c : Fin (w + 1), x c = false

lemma wordOK_null (w : ℕ) : WordOK (nullWord w) := fun _ c => by
  simp [nullWord]

lemma wordOK_eq_null_iff {w : ℕ} {x : Word w} (hx : WordOK x) :
    x = nullWord w ↔ x 0 = false := by
  constructor
  · intro h; rw [h]; simp [nullWord]
  · intro h; funext c; simp [nullWord, hx h c]

/-- Encode a natural number `a` as a non-null well-formed `Word w` (injective on `a < 2 ^ w`). -/
@[expose] def encodeNatWord (w : ℕ) (a : ℕ) : Word w :=
  fun c => if c.val = 0 then true else a.testBit (c.val - 1)

lemma encodeNatWord_zero (w a : ℕ) : encodeNatWord w a 0 = true := rfl

lemma encodeNatWord_ok (w a : ℕ) : WordOK (encodeNatWord w a) := by
  intro h; simp [encodeNatWord] at h

lemma encodeNatWord_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (heq : encodeNatWord w a = encodeNatWord w b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < w
  · have h := congrFun heq ⟨i + 1, by omega⟩
    simpa [encodeNatWord] using h
  · have h1 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]

/-- Pack `k` words of type `Word w` into a flat bitstring of length `k * (w + 1)`. -/
@[expose] def packWords {k w : ℕ} (xs : Fin k → Word w) : Fin (k * (w + 1)) → Bool :=
  fun idx => let p := finProdFinEquiv.symm idx; xs p.1 p.2

/-- Unpack a flat bitstring of length `k * (w + 1)` into `k` words of type `Word w`. -/
@[expose] def unpackWords {k w : ℕ} (bits : Fin (k * (w + 1)) → Bool) : Fin k → Word w :=
  fun i c => bits (finProdFinEquiv (i, c))

@[simp] lemma unpackWords_packWords {k w : ℕ} (xs : Fin k → Word w) :
    unpackWords (packWords xs) = xs := by
  funext i c; simp [unpackWords, packWords]

@[simp] lemma packWords_unpackWords {k w : ℕ} (bits : Fin (k * (w + 1)) → Bool) :
    packWords (unpackWords bits) = bits := by
  funext idx
  simp only [packWords, unpackWords, Prod.mk.eta, Equiv.apply_symm_apply]

lemma packWords_apply {k w : ℕ} (xs : Fin k → Word w) (idx : Fin (k * (w + 1))) :
    packWords xs idx = xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

lemma unpackWords_apply {k w : ℕ} (bits : Fin (k * (w + 1)) → Bool) (i : Fin k) (c : Fin (w + 1)) :
    unpackWords bits i c = bits (finProdFinEquiv (i, c)) := rfl

end Words

/-! ### Part 3: Constant-Depth Block Hashing Circuit and Full Hashing Circuit -/

section HashCircuitConstruction

/-- Collision-detection stage for a single block of `k` words under `r` hash functions
`g : Fin r → Fin k → Fin B`: output `j` is `true` iff two distinct non-null inputs collide under
`g j`. Depth `≤ 2`, wire count `≤ 3 * r * k ^ 2`. -/
noncomputable def blockCollCircuit (k r B w : ℕ) (g : Fin r → Fin k → Fin B) :
    AC0Circuit (k * (w + 1)) r :=
  Circuit.pi fun j : Fin r =>
    let pairs := ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).filter
      fun p => p.1 < p.2 ∧ g j p.1 = g j p.2
    let pairList := pairs.toList
    let pairChecks : AC0Circuit (k * (w + 1)) pairList.length :=
      Circuit.pi fun idx : Fin pairList.length =>
        let p := pairList[idx]
        and2Circuit (finProdFinEquiv (p.1, (0 : Fin (w + 1))))
          (finProdFinEquiv (p.2, (0 : Fin (w + 1))))
    (orCircuit (fun idx : Fin pairList.length => idx)).comp pairChecks

lemma eval_blockCollCircuit (k r B w : ℕ) (g : Fin r → Fin k → Fin B)
    (xs : Fin k → Word w) (j : Fin r) :
    ac0Eval (blockCollCircuit k r B w g) (packWords xs) j =
      decide (∃ a₁ a₂ : Fin k, a₁ < a₂ ∧ g j a₁ = g j a₂ ∧
        xs a₁ 0 = true ∧ xs a₂ 0 = true) := by
  simp only [blockCollCircuit, ac0Eval, Circuit.eval_pi, Circuit.eval_comp, eval_orCircuit,
    eval_and2Circuit, packWords, Equiv.symm_apply_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨idx, hidx⟩
    rw [Bool.and_eq_true] at hidx
    have hmem := Finset.mem_toList.mp (List.getElem_mem idx.isLt)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem
    exact ⟨_, _, hmem.1, hmem.2, hidx.1, hidx.2⟩
  · rintro ⟨a₁, a₂, hlt, hgeq, h1, h2⟩
    have hmem : (a₁, a₂) ∈ (((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter
        fun p => p.1 < p.2 ∧ g j p.1 = g j p.2).toList := by
      rw [Finset.mem_toList]
      simp [hlt, hgeq]
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    simp only [Fin.getElem_fin, hidx_eq, h1, h2, Bool.and_self]

lemma depth_blockCollCircuit_le (k r B w : ℕ) (g : Fin r → Fin k → Fin B) :
    (blockCollCircuit k r B w g).depth ≤ 2 := by
  refine Circuit.depth_pi_le _ fun j => ?_
  dsimp only
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [depth_orCircuit]
  exact Nat.add_le_add_left (Circuit.depth_pi_le _ fun _ => (depth_and2Circuit _ _).le) 1

lemma wireCount_blockCollCircuit_le (k r B w : ℕ) (g : Fin r → Fin k → Fin B) :
    wireCount (blockCollCircuit k r B w g) ≤ 3 * r * k ^ 2 := by
  rw [blockCollCircuit, wireCount_pi]
  calc ∑ j : Fin r, wireCount _
      ≤ ∑ _j : Fin r, (3 * k ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only
        rw [wireCount_comp, wireCount_pi, wireCount_orCircuit]
        simp only [wireCount_and2Circuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.length_toList]
        have hcard : (((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter
            fun p => p.1 < p.2 ∧ g j p.1 = g j p.2).card ≤ k ^ 2 :=
          (Finset.card_filter_le _ _).trans (by simp [sq])
        omega
    _ = 3 * r * k ^ 2 := by simp; ring

/-- First-collision-free-try selector: given `hasColl : Fin r → Bool`, output `j` is `true` iff
`hasColl j = false` and `∀ i < j, hasColl i = true`. Depth `≤ 2`, wire count `≤ r + r ^ 2`. -/
def pickTryCircuit (r : ℕ) : AC0Circuit r r :=
  let prep : AC0Circuit r (r + r) :=
    (Circuit.wiring Unbounded.signature id).append (Circuit.pi fun j : Fin r => notCircuit j)
  let sel : AC0Circuit (r + r) r :=
    Circuit.pi fun j : Fin r =>
      andCircuit (fun a : Fin (j.val + 1) =>
        if h : a.val < j.val then Fin.castAdd r ⟨a.val, lt_trans h j.isLt⟩
        else Fin.natAdd r j)
  sel.comp prep

lemma eval_pickTryCircuit (r : ℕ) (hasColl : Fin r → Bool) (j : Fin r) :
    ac0Eval (pickTryCircuit r) hasColl j =
      decide (hasColl j = false ∧ ∀ i : Fin r, i < j → hasColl i = true) := by
  simp only [pickTryCircuit, ac0Eval, Circuit.eval_comp, Circuit.eval_pi, eval_andCircuit,
    Circuit.eval_append, Circuit.eval_wiring, eval_notCircuit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro hall
    refine ⟨?_, fun i hi => ?_⟩
    · have hlast := hall ⟨j.val, Nat.lt_succ_self j.val⟩
      simp only [lt_irrefl, ↓reduceDIte, Fin.append_right, Bool.not_eq_true'] at hlast
      exact hlast
    · have hi' := hall ⟨i.val, Nat.lt_succ_of_lt hi⟩
      have hlt : i.val < j.val := hi
      simp only [hlt, ↓reduceDIte, Fin.append_left] at hi'
      exact hi'
  · rintro ⟨hj, hprev⟩ a
    split_ifs with ha
    · rw [Fin.append_left]; exact hprev ⟨a.val, lt_trans ha j.isLt⟩ ha
    · rw [Fin.append_right, hj]; rfl

lemma depth_pickTryCircuit_le (r : ℕ) : (pickTryCircuit r).depth ≤ 2 := by
  dsimp only [pickTryCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  have h1 : (Circuit.pi fun j : Fin r => andCircuit (n := r + r)
      (fun a : Fin (j.val + 1) => if h : a.val < j.val then
        Fin.castAdd r ⟨a.val, lt_trans h j.isLt⟩ else Fin.natAdd r j)).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ => (depth_andCircuit _).le
  have h2 : ((Circuit.wiring Unbounded.signature (id : Fin r → Fin r)).append
      (Circuit.pi fun j : Fin r => notCircuit j)).depth ≤ 1 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · exact (depth_wiring_eq_zero _).le.trans (by omega)
    · exact Circuit.depth_pi_le _ fun _ => (depth_notCircuit _).le
  omega

lemma wireCount_pickTryCircuit_le (r : ℕ) : wireCount (pickTryCircuit r) ≤ r + r ^ 2 := by
  dsimp only [pickTryCircuit]
  rw [wireCount_comp, wireCount_append, wireCount_wiring, wireCount_pi, wireCount_pi, Nat.zero_add]
  simp only [wireCount_notCircuit, wireCount_andCircuit, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  have hsum : ∑ j : Fin r, (j.val + 1) ≤ r ^ 2 := by
    calc ∑ j : Fin r, (j.val + 1)
        ≤ ∑ _j : Fin r, r := Finset.sum_le_sum fun j _ => Nat.succ_le_of_lt j.isLt
      _ = r ^ 2 := by simp [sq]
  omega

/-- Routing stage for a single block: given `pickTry : Fin r → Bool` appended with `k` packed words,
routes each word `a` into bucket `g j a` when `pickTry j = true`, OR-ing across `(j, a)`.
Depth `≤ 2`, wire count `= 3 * r * k * (w + 1)`. -/
noncomputable def routeBlockCircuit (k r B w : ℕ) (g : Fin r → Fin k → Fin B) :
    AC0Circuit (r + k * (w + 1)) (B * (w + 1)) :=
  let selIdx : (Fin r × Fin k) ≃ Fin (r * k) := finProdFinEquiv
  let sel : AC0Circuit (r + k * (w + 1)) ((r * k) * (w + 1)) :=
    Circuit.pi fun idx : Fin ((r * k) * (w + 1)) =>
      let p := finProdFinEquiv.symm idx
      let ja := selIdx.symm p.1
      and2Circuit (Fin.castAdd (k * (w + 1)) ja.1)
        (Fin.natAdd r (finProdFinEquiv (ja.2, p.2)))
  let bucketOf (u : Fin B) : List (Fin r × Fin k) :=
    (((Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin k))).filter
      fun ja => g ja.1 ja.2 = u).toList
  let combine : AC0Circuit ((r * k) * (w + 1)) (B * (w + 1)) :=
    Circuit.pi fun idx : Fin (B * (w + 1)) =>
      let uc := finProdFinEquiv.symm idx
      let L := bucketOf uc.1
      orCircuit fun t : Fin L.length => finProdFinEquiv (selIdx L[t], uc.2)
  combine.comp sel

lemma eval_routeBlockCircuit (k r B w : ℕ) (g : Fin r → Fin k → Fin B)
    (pickTry : Fin r → Bool) (xs : Fin k → Word w) (u : Fin B) (c : Fin (w + 1)) :
    unpackWords (ac0Eval (routeBlockCircuit k r B w g) (Fin.append pickTry (packWords xs))) u c =
      decide (∃ j : Fin r, ∃ a : Fin k, g j a = u ∧ pickTry j = true ∧ xs a c = true) := by
  simp only [unpackWords, routeBlockCircuit, ac0Eval, Circuit.eval_comp, Circuit.eval_pi,
    eval_orCircuit, eval_and2Circuit, Equiv.symm_apply_apply, Fin.append_left, Fin.append_right,
    packWords]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht⟩
    rw [Bool.and_eq_true] at ht
    have hmem := Finset.mem_toList.mp (List.getElem_mem t.isLt)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply] at hmem
    exact ⟨_, _, hmem, ht.1, ht.2⟩
  · rintro ⟨j, a, hgu, hpick, hxs⟩
    have hmem : (j, a) ∈ (((Finset.univ : Finset (Fin r)) ×ˢ Finset.univ).filter
        fun ja => g ja.1 ja.2 = u).toList := by
      rw [Finset.mem_toList]; simp [hgu]
    obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨t, by simpa only [Equiv.symm_apply_apply] using ht_lt⟩, ?_⟩
    simp only [Fin.getElem_fin, ht_eq, hpick, hxs, Bool.and_self]

lemma depth_routeBlockCircuit_le (k r B w : ℕ) (g : Fin r → Fin k → Fin B) :
    (routeBlockCircuit k r B w g).depth ≤ 2 := by
  dsimp only [routeBlockCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  exact Nat.add_le_add
    (Circuit.depth_pi_le _ fun _ => (depth_orCircuit _).le)
    (Circuit.depth_pi_le _ fun _ => (depth_and2Circuit _ _).le)

lemma wireCount_routeBlockCircuit (k r B w : ℕ) (g : Fin r → Fin k → Fin B) :
    wireCount (routeBlockCircuit k r B w g) = 3 * r * k * (w + 1) := by
  dsimp only [routeBlockCircuit]
  rw [wireCount_comp, wireCount_pi, wireCount_pi]
  simp only [wireCount_and2Circuit, wireCount_orCircuit, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.length_toList]
  have hsum_combine :
      ∑ idx : Fin (B * (w + 1)),
        (((Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin k))).filter
          fun ja => g ja.1 ja.2 = (finProdFinEquiv.symm idx).1).card =
      r * k * (w + 1) := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type_right]
    have hfiber : ∑ u : Fin B,
        (((Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin k))).filter
          fun ja => g ja.1 ja.2 = u).card = r * k := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (f := fun ja : Fin r × Fin k => g ja.1 ja.2)
        (s := (Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin k)))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      simp
    simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hsum_combine]
  ring

/-- Complete single-block hashing circuit: `k` words → `B` words in depth `≤ 6` and
`≤ 3 * r * k ^ 2 + r + r ^ 2 + 3 * r * k * (w + 1)` wires. -/
noncomputable def hashBlockCircuit (k r B w : ℕ) (g : Fin r → Fin k → Fin B) :
    AC0Circuit (k * (w + 1)) (B * (w + 1)) :=
  (routeBlockCircuit k r B w g).comp
    (((pickTryCircuit r).comp (blockCollCircuit k r B w g)).append
      (Circuit.wiring Unbounded.signature id))

lemma depth_hashBlockCircuit_le (k r B w : ℕ) (g : Fin r → Fin k → Fin B) :
    (hashBlockCircuit k r B w g).depth ≤ 6 := by
  dsimp only [hashBlockCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  have h1 := depth_routeBlockCircuit_le k r B w g
  have h2 : (((pickTryCircuit r).comp (blockCollCircuit k r B w g)).append
      (Circuit.wiring Unbounded.signature
        (id : Fin (k * (w + 1)) → Fin (k * (w + 1))))).depth ≤ 4 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · refine (Circuit.depth_comp_le _ _).trans ?_
      have := depth_pickTryCircuit_le r
      have := depth_blockCollCircuit_le k r B w g
      omega
    · rw [depth_wiring_eq_zero]; omega
  omega

lemma wireCount_hashBlockCircuit_le (k r B w : ℕ) (g : Fin r → Fin k → Fin B) :
    wireCount (hashBlockCircuit k r B w g) ≤
      3 * r * k ^ 2 + r + r ^ 2 + 3 * r * k * (w + 1) := by
  dsimp only [hashBlockCircuit]
  rw [wireCount_comp, wireCount_append, wireCount_comp, wireCount_wiring, Nat.add_zero,
    wireCount_routeBlockCircuit]
  have h1 := wireCount_blockCollCircuit_le k r B w g
  have h2 := wireCount_pickTryCircuit_le r
  omega

/-- Exact single-block correctness: if every input word is `WordOK` and there exists a try `j`
injective on the non-null indices `{a | xs a 0 = true}`, then `hashBlockCircuit` outputs `WordOK`
words and maps non-null inputs bijectively (preserving values!) onto the non-null outputs. -/
theorem eval_hashBlockCircuit_exact {k r B w : ℕ} (g : Fin r → Fin k → Fin B)
    (xs : Fin k → Word w) (hok : ∀ a, WordOK (xs a))
    (hinj : ∃ j : Fin r, Set.InjOn (g j) {a : Fin k | xs a 0 = true}) :
    let out := unpackWords (ac0Eval (hashBlockCircuit k r B w g) (packWords xs))
    (∀ u, WordOK (out u)) ∧
    ∃ jstar : Fin r,
      Set.InjOn (g jstar) {a : Fin k | xs a 0 = true} ∧
      (∀ a : Fin k, xs a 0 = true → out (g jstar a) = xs a) ∧
      (∀ u : Fin B, out u 0 = true → ∃ a : Fin k, xs a 0 = true ∧ g jstar a = u) := by
  classical
  let hasColl : Fin r → Bool := fun j =>
    ac0Eval (blockCollCircuit k r B w g) (packWords xs) j
  let pickTry : Fin r → Bool := fun j => ac0Eval (pickTryCircuit r) hasColl j
  have hhasColl_false : ∀ j : Fin r,
      hasColl j = false ↔ Set.InjOn (g j) {a : Fin k | xs a 0 = true} := by
    intro j
    dsimp only [hasColl]
    rw [eval_blockCollCircuit, decide_eq_false_iff_not]
    constructor
    · intro hno a₁ ha₁ a₂ ha₂ hgeq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno ⟨a₁, a₂, hlt, hgeq, ha₁, ha₂⟩
      · exact hno ⟨a₂, a₁, hgt, hgeq.symm, ha₂, ha₁⟩
    · rintro hinj_j ⟨a₁, a₂, hlt, hgeq, h1, h2⟩
      exact (ne_of_lt hlt) (hinj_j h1 h2 hgeq)
  have hex_false : ∃ j : Fin r, hasColl j = false := by
    obtain ⟨j, hj⟩ := hinj; exact ⟨j, (hhasColl_false j).mpr hj⟩
  have hne_finset : (Finset.univ.filter fun j : Fin r => hasColl j = false).Nonempty := by
    obtain ⟨j, hj⟩ := hex_false
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let jstar : Fin r := (Finset.univ.filter fun j : Fin r => hasColl j = false).min' hne_finset
  have hjstar_false : hasColl jstar = false :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hne_finset)).2
  have hjstar_min : ∀ i : Fin r, i < jstar → hasColl i = true := by
    intro i hi
    by_contra hnt
    have hfalse : hasColl i = false := Bool.eq_false_iff.mpr hnt
    have hle : jstar ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfalse⟩)
    exact not_lt_of_ge hle hi
  have hpick_iff : ∀ j : Fin r, pickTry j = true ↔ j = jstar := by
    intro j
    dsimp only [pickTry]
    rw [eval_pickTryCircuit, decide_eq_true_iff]
    constructor
    · rintro ⟨hjf, hjmin⟩
      rcases lt_trichotomy j jstar with hlt | rfl | hgt
      · have := hjstar_min j hlt; simp [hjf] at this
      · rfl
      · have := hjmin jstar hgt; simp [hjstar_false] at this
    · rintro rfl; exact ⟨hjstar_false, hjstar_min⟩
  have hout_eq : ∀ u c,
      unpackWords (ac0Eval (hashBlockCircuit k r B w g) (packWords xs)) u c =
        decide (∃ a : Fin k, g jstar a = u ∧ xs a c = true) := by
    intro u c
    have hev : ac0Eval (hashBlockCircuit k r B w g) (packWords xs) =
        ac0Eval (routeBlockCircuit k r B w g) (Fin.append pickTry (packWords xs)) := by
      simp only [hashBlockCircuit, ac0Eval, Circuit.eval_comp, Circuit.eval_append,
        Circuit.eval_wiring, pickTry, hasColl]
      rfl
    rw [hev, eval_routeBlockCircuit, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨j, a, hgu, hpick, hxs⟩
      rw [hpick_iff] at hpick; subst hpick; exact ⟨a, hgu, hxs⟩
    · rintro ⟨a, hgu, hxs⟩
      exact ⟨jstar, a, hgu, (hpick_iff jstar).mpr rfl, hxs⟩
  have hinj_jstar : Set.InjOn (g jstar) {a : Fin k | xs a 0 = true} :=
    (hhasColl_false jstar).mp hjstar_false
  refine ⟨?_, jstar, hinj_jstar, ?_, ?_⟩
  · intro u hu0 c
    rw [hout_eq u 0, decide_eq_false_iff_not] at hu0
    rw [hout_eq u c, decide_eq_false_iff_not]
    rintro ⟨a, hgu, hxac⟩
    have ha0 : xs a 0 = true := by
      by_contra hnt
      have := hok a (Bool.eq_false_iff.mpr hnt) c
      simp [hxac] at this
    exact hu0 ⟨a, hgu, ha0⟩
  · intro a ha0
    funext c
    rw [hout_eq (g jstar a) c, Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨a', hga', ha'c⟩
      have ha'0 : xs a' 0 = true := by
        by_contra hnt
        have := hok a' (Bool.eq_false_iff.mpr hnt) c
        simp [ha'c] at this
      have heq : a' = a := hinj_jstar ha'0 ha0 hga'
      rwa [← heq]
    · intro hac; exact ⟨a, rfl, hac⟩
  · intro u hu0
    rw [hout_eq u 0, decide_eq_true_iff] at hu0
    obtain ⟨a, hgu, ha0⟩ := hu0
    exact ⟨a, ha0, hgu⟩

/-- Per-block capacity cutoff `hashCap l m r := 2 * (l / m + 1 + 3 * r)`. -/
@[expose] def hashCap (l m r : ℕ) : ℕ := 2 * (l / m + 1 + 3 * r)

lemma hashCap_eq (l m r : ℕ) : hashCap l m r = 2 * (l / m + 1 + 3 * r) := rfl

/-- Per-block bucket count `hashBuckets r := 8 * r ^ 2`. -/
@[expose] def hashBuckets (r : ℕ) : ℕ := 8 * r ^ 2

lemma hashBuckets_eq (r : ℕ) : hashBuckets r = 8 * r ^ 2 := rfl

/-- Single-block helper circuit for block `b` inside `hashCircuit`: hashes block `b` if its size
is `≤ hashCap l m r`, otherwise outputs constant `NULL` (`0` wires). -/
private noncomputable def hashBlockOrZero (l m w r : ℕ) (h : Fin l → Fin m)
    (g : Fin r → Fin l → Fin (hashBuckets r)) (b : Fin m) :
    AC0Circuit (l * (w + 1)) (hashBuckets r * (w + 1)) :=
  let L : List (Fin l) := (Finset.univ.filter fun i : Fin l => h i = b).toList
  if L.length ≤ hashCap l m r then
    let wireBlock : AC0Circuit (l * (w + 1)) (L.length * (w + 1)) :=
      Circuit.wiring Unbounded.signature fun idx =>
        let ac := finProdFinEquiv.symm idx
        finProdFinEquiv (L[ac.1], ac.2)
    (hashBlockCircuit L.length r (hashBuckets r) w fun j a => g j L[a]).comp wireBlock
  else
    Circuit.pi fun _ : Fin (hashBuckets r * (w + 1)) => constCircuit false (l * (w + 1))

/-- Full random hashing circuit (`Lemma 6.11`): partitions `Fin l` into `m` blocks via `h`,
truncates blocks larger than `hashCap l m r` to `NULL` (so worst-case wire count is
deterministically bounded), and runs `hashBlockCircuit` in parallel across all `m` blocks. -/
noncomputable def hashCircuit (l m w r : ℕ) (h : Fin l → Fin m)
    (g : Fin r → Fin l → Fin (hashBuckets r)) :
    AC0Circuit (l * (w + 1)) ((m * hashBuckets r) * (w + 1)) :=
  (Circuit.wiring Unbounded.signature (fun idx =>
    let buc := finProdFinEquiv.symm idx
    let bu := finProdFinEquiv.symm buc.1
    finProdFinEquiv (bu.1, finProdFinEquiv (bu.2, buc.2)))).comp
    (stackCircuits (hashBlockOrZero l m w r h g))

lemma depth_hashCircuit_le (l m w r : ℕ) (h : Fin l → Fin m)
    (g : Fin r → Fin l → Fin (hashBuckets r)) :
    (hashCircuit l m w r h g).depth ≤ 6 := by
  dsimp only [hashCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [depth_wiring_eq_zero, Nat.zero_add]
  refine depth_stackCircuits_le _ fun b => ?_
  dsimp only [hashBlockOrZero]
  split_ifs
  · refine (Circuit.depth_comp_le _ _).trans ?_
    rw [depth_wiring_eq_zero, Nat.add_zero]
    exact depth_hashBlockCircuit_le _ _ _ _ _
  · exact (Circuit.depth_pi_le _ fun _ => (depth_constCircuit false _).le).trans (by omega)

lemma wireCount_hashCircuit_le (l m w r : ℕ) (h : Fin l → Fin m)
    (g : Fin r → Fin l → Fin (hashBuckets r)) :
    wireCount (hashCircuit l m w r h g) ≤
      m * (3 * r * (hashCap l m r) ^ 2 + r + r ^ 2 + 3 * r * hashCap l m r * (w + 1)) := by
  dsimp only [hashCircuit]
  rw [wireCount_comp, wireCount_wiring, Nat.add_zero, wireCount_stackCircuits]
  calc ∑ b : Fin m, wireCount (hashBlockOrZero l m w r h g b)
      ≤ ∑ _b : Fin m,
          (3 * r * (hashCap l m r) ^ 2 + r + r ^ 2 + 3 * r * hashCap l m r * (w + 1)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        dsimp only [hashBlockOrZero]
        split_ifs with hlen
        · rw [wireCount_comp, wireCount_wiring, Nat.zero_add]
          have hb := wireCount_hashBlockCircuit_le _ r (hashBuckets r) w
            (fun j a => g j ((Finset.univ.filter fun i : Fin l => h i = b).toList)[a])
          have hsq : ((Finset.univ.filter fun i : Fin l => h i = b).toList).length ^ 2 ≤
              (hashCap l m r) ^ 2 := Nat.pow_le_pow_left hlen 2
          have h1 : 3 * r * ((Finset.univ.filter fun i : Fin l => h i = b).toList).length ^ 2 ≤
              3 * r * (hashCap l m r) ^ 2 := Nat.mul_le_mul_left _ hsq
          have h2 : 3 * r * ((Finset.univ.filter fun i : Fin l => h i = b).toList).length *
              (w + 1) ≤ 3 * r * hashCap l m r * (w + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen)
          omega
        · rw [wireCount_pi]; simp [wireCount_constCircuit]
    _ = _ := by simp

/-- On the all-false input vector, `hashCircuit` outputs all `false` for every `(h, g)`. -/
lemma eval_hashCircuit_allFalse (l m w r : ℕ) (h : Fin l → Fin m)
    (g : Fin r → Fin l → Fin (hashBuckets r)) (x : Fin (l * (w + 1)) → Bool)
    (hx : ∀ k, x k = false) (idx : Fin ((m * hashBuckets r) * (w + 1))) :
    ac0Eval (hashCircuit l m w r h g) x idx = false := by
  dsimp only [hashCircuit]
  simp only [ac0Eval, Circuit.eval_comp, Circuit.eval_wiring]
  set buc := finProdFinEquiv.symm idx
  set bu := finProdFinEquiv.symm buc.1
  change ac0Eval (stackCircuits (hashBlockOrZero l m w r h g)) x
    (finProdFinEquiv (bu.1, finProdFinEquiv (bu.2, buc.2))) = false
  rw [eval_stackCircuits]; dsimp only [hashBlockOrZero]
  split_ifs
  · simp only [ac0Eval, Circuit.eval_comp, Circuit.eval_wiring, hashBlockCircuit,
      Circuit.eval_append]
    let L := (Finset.univ.filter fun i : Fin l => h i = bu.1).toList
    change unpackWords (ac0Eval (routeBlockCircuit L.length r (hashBuckets r) w fun j a => g j L[a])
      (Fin.append _ (packWords fun a c => x (finProdFinEquiv (L[a], c))))) bu.2 buc.2 = false
    rw [eval_routeBlockCircuit, decide_eq_false_iff_not]
    rintro ⟨_, _, _, _, htrue⟩; rw [hx] at htrue; exact Bool.noConfusion htrue
  · simp [ac0Eval, Circuit.eval_pi, eval_constCircuit]

/-- Exact global success predicate of a circuit mapping `l` words to `outN` words on input `xs`:
every output word is `WordOK`, and there is an injection `loc : Fin l → Fin outN` on the non-null
inputs whose image is exactly the set of non-null output slots and which preserves word values. -/
@[expose] def PreservesNonNullWords {l outN w : ℕ} (xs : Fin l → Word w)
    (ys : Fin outN → Word w) : Prop :=
  (∀ o, WordOK (ys o)) ∧
  ∃ loc : Fin l → Fin outN,
    Set.InjOn loc {i : Fin l | xs i 0 = true} ∧
    (∀ i : Fin l, xs i 0 = true → ys (loc i) = xs i) ∧
    (∀ o : Fin outN, ys o 0 = true → ∃ i : Fin l, xs i 0 = true ∧ loc i = o)

/-- Sufficient deterministic condition on `(h, g)` for `hashCircuit` to preserve the exact non-null
words of `xs`: every block has total size `≤ hashCap l m r` and has a collision-free try on its
active inputs. -/
theorem hashCircuit_preserves_of_good {l m w r : ℕ} (h : Fin l → Fin m)
    (g : Fin r → Fin l → Fin (hashBuckets r)) (xs : Fin l → Word w) (hok : ∀ i, WordOK (xs i))
    (hcap : ∀ b : Fin m, (Finset.univ.filter fun i : Fin l => h i = b).card ≤ hashCap l m r)
    (hinj : ∀ b : Fin m, ∃ j : Fin r,
      Set.InjOn (g j) {i : Fin l | h i = b ∧ xs i 0 = true}) :
    PreservesNonNullWords xs
      (unpackWords (ac0Eval (hashCircuit l m w r h g) (packWords xs))) := by
  classical
  let out := unpackWords (ac0Eval (hashCircuit l m w r h g) (packWords xs))
  let L (b : Fin m) : List (Fin l) := (Finset.univ.filter fun i : Fin l => h i = b).toList
  have hL_len : ∀ b, (L b).length ≤ hashCap l m r := fun b => by
    simpa [L, Finset.length_toList] using hcap b
  have hL_nodup : ∀ b, (L b).Nodup := fun b => Finset.nodup_toList _
  have hL_mem : ∀ b i, i ∈ L b ↔ h i = b := fun b i => by
    simp [L, Finset.mem_toList]
  have hout_block : ∀ (b : Fin m) (u : Fin (hashBuckets r)) (c : Fin (w + 1)),
      out (finProdFinEquiv (b, u)) c =
        unpackWords (ac0Eval (hashBlockCircuit (L b).length r (hashBuckets r) w
          (fun j a => g j (L b)[a])) (packWords fun a => xs (L b)[a])) u c := by
    intro b u c
    dsimp only [out, unpackWords, hashCircuit]
    simp only [ac0Eval, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Equiv.symm_apply_apply]
    change ac0Eval (stackCircuits (hashBlockOrZero l m w r h g)) (packWords xs)
      (finProdFinEquiv (b, finProdFinEquiv (u, c))) = _
    rw [eval_stackCircuits]
    dsimp only [hashBlockOrZero]
    have hle := hL_len b
    dsimp only [L] at hle ⊢
    simp only [hle, ↓reduceIte, ac0Eval, Circuit.eval_comp, Circuit.eval_wiring]
    congr 2
    funext idx
    simp [packWords]
  have hblock_exact : ∀ b : Fin m,
      (∀ u, WordOK (out (finProdFinEquiv (b, u)))) ∧
      ∃ jstar : Fin r,
        Set.InjOn (fun a : Fin (L b).length => g jstar (L b)[a])
          {a : Fin (L b).length | xs (L b)[a] 0 = true} ∧
        (∀ a : Fin (L b).length, xs (L b)[a] 0 = true →
          out (finProdFinEquiv (b, g jstar (L b)[a])) = xs (L b)[a]) ∧
        (∀ u : Fin (hashBuckets r), out (finProdFinEquiv (b, u)) 0 = true →
          ∃ a : Fin (L b).length, xs (L b)[a] 0 = true ∧ g jstar (L b)[a] = u) := by
    intro b
    have hinj_b : ∃ j : Fin r,
        Set.InjOn (fun a : Fin (L b).length => g j (L b)[a])
          {a : Fin (L b).length | xs (L b)[a] 0 = true} := by
      obtain ⟨j, hj⟩ := hinj b
      refine ⟨j, fun a₁ ha₁ a₂ ha₂ hgeq => ?_⟩
      have h1 : (L b)[a₁] ∈ {i : Fin l | h i = b ∧ xs i 0 = true} :=
        ⟨(hL_mem b _).mp (List.getElem_mem a₁.isLt), ha₁⟩
      have h2 : (L b)[a₂] ∈ {i : Fin l | h i = b ∧ xs i 0 = true} :=
        ⟨(hL_mem b _).mp (List.getElem_mem a₂.isLt), ha₂⟩
      have heq_i : (L b)[a₁] = (L b)[a₂] := hj h1 h2 hgeq
      exact Fin.ext ((List.Nodup.getElem_inj_iff (hL_nodup b)).mp heq_i)
    have hex := eval_hashBlockCircuit_exact (fun j (a : Fin (L b).length) => g j (L b)[a])
      (fun a => xs (L b)[a]) (fun a => hok (L b)[a]) hinj_b
    rcases hex with ⟨hok_b, jstar, hj_inj, hj_val, hj_surj⟩
    have hfun_eq : ∀ u, out (finProdFinEquiv (b, u)) =
        unpackWords (ac0Eval (hashBlockCircuit (L b).length r (hashBuckets r) w
          (fun j a => g j (L b)[a])) (packWords fun a => xs (L b)[a])) u :=
      fun u => funext fun c => hout_block b u c
    refine ⟨fun u => hfun_eq u ▸ hok_b u, jstar, hj_inj,
      fun a ha => (hfun_eq _).trans (hj_val a ha),
      fun u hu => hj_surj u (hfun_eq u ▸ hu)⟩
  let jstar (b : Fin m) : Fin r := (hblock_exact b).2.choose
  let loc (i : Fin l) : Fin (m * hashBuckets r) :=
    finProdFinEquiv (h i, g (jstar (h i)) i)
  refine ⟨?_, loc, ?_, ?_, ?_⟩
  · intro o
    obtain ⟨⟨b, u⟩, rfl⟩ := finProdFinEquiv.surjective o
    exact (hblock_exact b).1 u
  · intro i₁ hi₁ i₂ hi₂ hloc
    have hp := finProdFinEquiv.injective hloc
    have hb : h i₁ = h i₂ := (Prod.mk.inj hp).1
    have hg : g (jstar (h i₁)) i₁ = g (jstar (h i₁)) i₂ := by
      have h2 := (Prod.mk.inj hp).2
      rwa [← hb] at h2
    obtain ⟨a₁, ha₁_lt, ha₁_eq⟩ := List.mem_iff_getElem.mp ((hL_mem (h i₁) i₁).mpr rfl)
    obtain ⟨a₂, ha₂_lt, ha₂_eq⟩ := List.mem_iff_getElem.mp ((hL_mem (h i₁) i₂).mpr hb.symm)
    have hspec := (hblock_exact (h i₁)).2.choose_spec.1
    have ha_eq : (⟨a₁, ha₁_lt⟩ : Fin (L (h i₁)).length) = ⟨a₂, ha₂_lt⟩ :=
      hspec (by simpa [ha₁_eq] using hi₁) (by simpa [ha₂_eq] using hi₂)
        (by simpa [ha₁_eq, ha₂_eq] using hg)
    have hval := congrArg Fin.val ha_eq
    rw [← ha₁_eq, ← ha₂_eq]
    congr 1
  · intro i hi
    obtain ⟨a, ha_lt, ha_eq⟩ := List.mem_iff_getElem.mp ((hL_mem (h i) i).mpr rfl)
    have hval := (hblock_exact (h i)).2.choose_spec.2.1 ⟨a, ha_lt⟩ (by simpa [ha_eq] using hi)
    simpa [loc, ha_eq] using hval
  · intro o ho
    obtain ⟨⟨b, u⟩, rfl⟩ := finProdFinEquiv.surjective o
    obtain ⟨a, ha0, hgu⟩ := (hblock_exact b).2.choose_spec.2.2 u ho
    have hhb : h (L b)[a] = b := (hL_mem b _).mp (List.getElem_mem a.isLt)
    refine ⟨(L b)[a], ha0, ?_⟩
    dsimp only [loc]
    rw [hhb, hgu]

end HashCircuitConstruction

/-! ### Part 4: Probabilistic Analysis — Lemma 6.11 -/

section Lemma611Prob

/-- Uniform probability mass function on `Fin k` for `0 < k`. -/
noncomputable def uniformFinPMF (k : ℕ) (hk : 0 < k) : PMF (Fin k) :=
  PMF.ofFintype (fun _ : Fin k => (k : ENNReal)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k))

@[simp] lemma uniformFinPMF_apply (k : ℕ) (hk : 0 < k) (a : Fin k) :
    uniformFinPMF k hk a = (k : ENNReal)⁻¹ := by
  unfold uniformFinPMF; simp [PMF.ofFintype_apply]

/-- Uniform distribution over independent block assignments `h : Fin l → Fin m`. -/
noncomputable def blockAssignPMF (l m : ℕ) (hm : 0 < m) : PMF (Fin l → Fin m) :=
  Cslib.Probability.PMF.pi fun _ : Fin l => uniformFinPMF m hm

/-- Uniform distribution over `r` independent hash functions `g : Fin r → Fin l → Fin B`. -/
noncomputable def hashFuncsPMF (r l B : ℕ) (hB : 0 < B) : PMF (Fin r → Fin l → Fin B) :=
  Cslib.Probability.PMF.pi fun _ : Fin r =>
    Cslib.Probability.PMF.pi fun _ : Fin l => uniformFinPMF B hB

/-- Joint product distribution over `(h, g)` for Lemma 6.11. -/
noncomputable def hashDist (l m r : ℕ) (hm : 0 < m) (hr : 1 ≤ r) :
    PMF ((Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r))) :=
  have hB : 0 < hashBuckets r := by unfold hashBuckets; positivity
  (blockAssignPMF l m hm).bind fun h => (hashFuncsPMF r l (hashBuckets r) hB).map fun g => (h, g)

private lemma exp_neg_le_half_pow (r : ℕ) : Real.exp (-(r : ℝ)) ≤ (1 / 2 : ℝ) ^ r := by
  have h1 : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc Real.exp (-(r : ℝ)) = Real.exp ((r : ℕ) * (-1 : ℝ)) := by congr 1; ring
    _ = (Real.exp (-1 : ℝ)) ^ r := Real.exp_nat_mul (-1) r
    _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (Real.exp_pos _).le h1 r

private lemma toOuterMeasure_eq_sum_filter {α : Type*} [Fintype α]
    (p : PMF α) (P : α → Prop) [DecidablePred P] :
    (p.toOuterMeasure {a | P a}).toReal = ∑ a ∈ Finset.univ.filter P, (p a).toReal := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : ∑ a : α, Set.indicator {a | P a} p a = ∑ a ∈ Finset.univ.filter P, p a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : P a <;> simp [Set.indicator, ha]
  rw [hsum, ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]

private lemma sum_biUnion_le_hash {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' hnot ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hnot]
    have hun : ∑ b ∈ t a ∪ s'.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s'.biUnion t, f b := by
      have hdisj : Disjoint (t a) (s'.biUnion t \ t a) := Finset.disjoint_sdiff
      have hEq : t a ∪ s'.biUnion t = t a ∪ (s'.biUnion t \ t a) := by
        ext x; simp [or_iff_not_imp_left]
      rw [hEq, Finset.sum_union hdisj]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun b _ _ => hf b)
    linarith

private lemma sum_exists_le_hash {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a, DecidablePred (P a)] [DecidablePred (fun b => ∃ a : α, P a b)]
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) (bound : ℝ)
    (hsingle : ∀ a : α, ∑ b ∈ Finset.univ.filter (P a), f b ≤ bound) :
    ∑ b ∈ Finset.univ.filter (fun b => ∃ a : α, P a b), f b ≤
      (Fintype.card α : ℝ) * bound := by
  let _ : DecidableEq β := Classical.decEq β
  have hsub : Finset.univ.filter (fun b => ∃ a : α, P a b) ⊆
      Finset.univ.biUnion fun a : α => Finset.univ.filter (P a) := by
    intro b hb
    rw [Finset.mem_filter] at hb; obtain ⟨a, ha⟩ := hb.2
    exact Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ha⟩⟩
  calc ∑ b ∈ Finset.univ.filter (fun b => ∃ a : α, P a b), f b
      ≤ ∑ b ∈ Finset.univ.biUnion fun a : α => Finset.univ.filter (P a), f b :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf _
    _ ≤ ∑ a : α, ∑ b ∈ Finset.univ.filter (P a), f b := sum_biUnion_le_hash _ _ _ hf
    _ ≤ ∑ _a : α, bound := Finset.sum_le_sum fun a _ => hsingle a
    _ = (Fintype.card α : ℝ) * bound := by simp

private lemma prob_block_overflow_le (l m r : ℕ) (hm : 0 < m) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin l → Fin m =>
        ∃ b : Fin m, hashCap l m r < (Finset.univ.filter fun i : Fin l => h i = b).card),
      (blockAssignPMF l m hm h).toReal ≤ (m : ℝ) * (1 / 2 : ℝ) ^ r := by
  classical
  let p : Fin l → PMF (Fin m) := fun _ => uniformFinPMF m hm
  have hsingle : ∀ b : Fin m,
      ∑ h ∈ Finset.univ.filter (fun h : Fin l → Fin m =>
          hashCap l m r < (Finset.univ.filter fun i : Fin l => h i = b).card),
        (blockAssignPMF l m hm h).toReal ≤ (1 / 2 : ℝ) ^ r := by
    intro b
    let score : Fin l → Fin m → ℝ := fun _ a => if a = b then 1 else 0
    have hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := fun _ a _ => by
      dsimp only [score]; split_ifs <;> norm_num
    let μ : ℝ := ((l / m + 1 + 3 * r : ℕ) : ℝ)
    have hmean : ∑ i : Fin l, ∑ a : Fin m, (p i a).toReal * score i a ≤ μ := by
      have hterm : ∀ i : Fin l, ∑ a : Fin m, (p i a).toReal * score i a = (m : ℝ)⁻¹ := by
        intro i
        have : ∑ a : Fin m, (p i a).toReal * score i a = (p i b).toReal * 1 := by
          rw [Finset.sum_eq_single b]
          · simp [score]
          · intro a _ hab; simp [score, hab]
          · intro hnot; exact (hnot (Finset.mem_univ b)).elim
        rw [this, mul_one]; simp [p]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hdiv : (l : ℝ) * (m : ℝ)⁻¹ ≤ ((l / m + 1 : ℕ) : ℝ) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hm_pos]
        have hnat : l ≤ (l / m + 1) * m := by
          have h1 := Nat.div_add_mod l m; have h2 := Nat.mod_lt l hm
          have h3 : (l / m + 1) * m = m * (l / m) + m := by ring
          omega
        exact_mod_cast hnat
      have h3r : (0 : ℝ) ≤ 3 * (r : ℝ) := by positivity
      dsimp only [μ]; push_cast at hdiv ⊢; linarith
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one p score hscore hmean
      (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    have hsub : Finset.univ.filter (fun h : Fin l → Fin m =>
          hashCap l m r < (Finset.univ.filter fun i : Fin l => h i = b).card) ⊆
        Finset.univ.filter (fun h : Fin l → Fin m =>
          (1 + (1 : ℝ)) * μ ≤ ∑ i : Fin l, score i (h i)) := by
      intro h hh
      rw [Finset.mem_filter] at hh ⊢
      refine ⟨Finset.mem_univ h, ?_⟩
      have hsum_eq : ∑ i : Fin l, score i (h i) =
          ((Finset.univ.filter fun i : Fin l => h i = b).card : ℝ) := by
        simp [score, Finset.sum_boole]
      rw [hsum_eq]
      have hcapR : ((hashCap l m r : ℕ) : ℝ) <
          ((Finset.univ.filter fun i : Fin l => h i = b).card : ℝ) := by exact_mod_cast hh.2
      have h2mu : (1 + (1 : ℝ)) * μ = ((hashCap l m r : ℕ) : ℝ) := by
        dsimp only [μ, hashCap]; push_cast; ring
      linarith
    have hle_exp : Real.exp (-((1 : ℝ) ^ 2 * μ / 3)) ≤ (1 / 2 : ℝ) ^ r := by
      refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_le_half_pow r)
      have h0 : (0 : ℝ) ≤ ((l / m : ℕ) : ℝ) := Nat.cast_nonneg _
      dsimp only [μ]; push_cast; linarith
    calc ∑ h ∈ Finset.univ.filter _, (blockAssignPMF l m hm h).toReal
        ≤ ∑ h ∈ Finset.univ.filter _, (blockAssignPMF l m hm h).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
      _ = ((Cslib.Probability.PMF.pi p).toOuterMeasure
            {h | (1 + (1 : ℝ)) * μ ≤ ∑ i : Fin l, score i (h i)}).toReal :=
          (toOuterMeasure_eq_sum_filter (Cslib.Probability.PMF.pi p) _).symm
      _ ≤ Real.exp (-((1 : ℝ) ^ 2 * μ / 3)) := hch
      _ ≤ (1 / 2 : ℝ) ^ r := hle_exp
  simpa only [Fintype.card_fin] using sum_exists_le_hash
    (fun b h => hashCap l m r < (Finset.univ.filter fun i : Fin l => h i = b).card)
    (fun h => (blockAssignPMF l m hm h).toReal) (fun _ => ENNReal.toReal_nonneg)
    ((1 / 2 : ℝ) ^ r) hsingle

private lemma prob_active_overflow_le (l m r : ℕ) (hm : 0 < m) (hr : 1 ≤ r)
    (S : Finset (Fin l)) (hSm : S.card ≤ m) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin l → Fin m =>
        ∃ b : Fin m, 2 * r < (S.filter fun i : Fin l => h i = b).card),
      (blockAssignPMF l m hm h).toReal ≤ (m : ℝ) * (1 / 2 : ℝ) ^ r := by
  classical
  let p : Fin l → PMF (Fin m) := fun _ => uniformFinPMF m hm
  have hsingle : ∀ b : Fin m,
      ∑ h ∈ Finset.univ.filter (fun h : Fin l → Fin m =>
          2 * r < (S.filter fun i : Fin l => h i = b).card),
        (blockAssignPMF l m hm h).toReal ≤ (1 / 2 : ℝ) ^ r := by
    intro b
    let score : Fin l → Fin m → ℝ := fun i a => if i ∈ S ∧ a = b then 1 else 0
    have hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := fun _ a _ => by
      dsimp only [score]; split_ifs <;> norm_num
    have hmean : ∑ i : Fin l, ∑ a : Fin m, (p i a).toReal * score i a ≤ (1 : ℝ) := by
      have hterm : ∀ i : Fin l,
          ∑ a : Fin m, (p i a).toReal * score i a = if i ∈ S then (m : ℝ)⁻¹ else 0 := by
        intro i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          have : ∑ a : Fin m, (p i a).toReal * score i a = (p i b).toReal * 1 := by
            rw [Finset.sum_eq_single b]
            · simp [score, hi]
            · intro a _ hab; simp [score, hab]
            · intro hnot; exact (hnot (Finset.mem_univ b)).elim
          rw [this, mul_one]; simp [p]
        · simp [hi, score]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (Nat.cast_pos.mpr hm)]
      exact_mod_cast hSm
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul p score hscore hmean
      (by positivity : (0 : ℝ) ≤ (2 * (r : ℝ)))
    have hsub : Finset.univ.filter (fun h : Fin l → Fin m =>
          2 * r < (S.filter fun i : Fin l => h i = b).card) ⊆
        Finset.univ.filter (fun h : Fin l → Fin m =>
          (1 + 2 * (r : ℝ)) * 1 ≤ ∑ i : Fin l, score i (h i)) := by
      intro h hh
      rw [Finset.mem_filter] at hh ⊢; refine ⟨Finset.mem_univ h, ?_⟩
      have hsum_eq : ∑ i : Fin l, score i (h i) =
          ((S.filter fun i : Fin l => h i = b).card : ℝ) := by
        have h1 : ∀ i : Fin l, score i (h i) =
            if i ∈ S.filter (fun i => h i = b) then (1 : ℝ) else 0 := fun i => by
          simp [score, Finset.mem_filter]
        simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsum_eq]
      have hgeR : ((2 * r + 1 : ℕ) : ℝ) ≤ ((S.filter fun i : Fin l => h i = b).card : ℝ) := by
        exact_mod_cast (hh.2 : 2 * r + 1 ≤ _)
      push_cast at hgeR; linarith
    have hle_exp : Real.exp (-((2 * (r : ℝ)) ^ 2 * 1 / (2 + 2 * (r : ℝ)))) ≤ (1 / 2 : ℝ) ^ r := by
      refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_le_half_pow r)
      rw [neg_le_neg_iff, le_div_iff₀ (by positivity : (0 : ℝ) < 2 + 2 * (r : ℝ))]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    calc ∑ h ∈ Finset.univ.filter _, (blockAssignPMF l m hm h).toReal
        ≤ ∑ h ∈ Finset.univ.filter _, (blockAssignPMF l m hm h).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
      _ = ((Cslib.Probability.PMF.pi p).toOuterMeasure
            {h | (1 + 2 * (r : ℝ)) * 1 ≤ ∑ i : Fin l, score i (h i)}).toReal :=
          (toOuterMeasure_eq_sum_filter (Cslib.Probability.PMF.pi p) _).symm
      _ ≤ Real.exp (-((2 * (r : ℝ)) ^ 2 * 1 / (2 + 2 * (r : ℝ)))) := hch
      _ ≤ (1 / 2 : ℝ) ^ r := hle_exp
  simpa only [Fintype.card_fin] using sum_exists_le_hash
    (fun b h => 2 * r < (S.filter fun i : Fin l => h i = b).card)
    (fun h => (blockAssignPMF l m hm h).toReal) (fun _ => ENNReal.toReal_nonneg)
    ((1 / 2 : ℝ) ^ r) hsingle

private lemma prob_single_try_coll_le (l r : ℕ) (hr : 1 ≤ r) (T : Finset (Fin l))
    (hT : T.card ≤ 2 * r) :
    have hB : 0 < hashBuckets r := by unfold hashBuckets; positivity
    let q : PMF (Fin l → Fin (hashBuckets r)) :=
      Cslib.Probability.PMF.pi fun _ : Fin l => uniformFinPMF (hashBuckets r) hB
    ∑ f ∈ Finset.univ.filter (fun f : Fin l → Fin (hashBuckets r) => ¬ Set.InjOn f (T : Set _)),
      (q f).toReal ≤ (1 / 2 : ℝ) := by
  classical
  have hB : 0 < hashBuckets r := by unfold hashBuckets; positivity
  let q : PMF (Fin l → Fin (hashBuckets r)) :=
    Cslib.Probability.PMF.pi fun _ : Fin l => uniformFinPMF (hashBuckets r) hB
  have hq_const : ∀ f : Fin l → Fin (hashBuckets r),
      (q f).toReal = ((hashBuckets r : ℝ) ^ l)⁻¹ := by
    intro f; dsimp only [q]; rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    simp only [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, inv_pow]
  have hpair : ∀ i₁ i₂ : Fin l, i₁ ≠ i₂ →
      ∑ f ∈ Finset.univ.filter (fun f : Fin l → Fin (hashBuckets r) => f i₁ = f i₂),
        (q f).toReal = (hashBuckets r : ℝ)⁻¹ := by
    intro i₁ i₂ hne
    simp_rw [hq_const, Finset.sum_const, nsmul_eq_mul]
    let S_sub : Finset (Fin l) := Finset.univ.erase i₂
    have hcard_eq : (Finset.univ.filter (fun f : Fin l → Fin (hashBuckets r) => f i₁ = f i₂)).card =
        (hashBuckets r) ^ (l - 1) := by
      have hcard_S : S_sub.card = l - 1 := by simp [S_sub, Finset.card_erase_of_mem]
      rw [← hcard_S]
      have hbij :
          (Finset.univ.filter (fun f : Fin l → Fin (hashBuckets r) => f i₁ = f i₂)).card =
            Fintype.card (S_sub → Fin (hashBuckets r)) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun f x => f.1 x.1
            invFun := fun g =>
              ⟨fun x => if hx : x = i₂ then g ⟨i₁, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
                else g ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hne]⟩⟩
            left_inv := fun ⟨f, hf⟩ => by
              apply Subtype.ext; funext x; dsimp only
              have heq := (Finset.mem_filter.mp hf).2
              split_ifs with hx
              · subst hx; exact heq
              · rfl
            right_inv := fun g => by
              funext ⟨x, hx⟩; dsimp only
              have hne2 : x ≠ i₂ := (Finset.mem_erase.mp hx).1
              simp [hne2] }
      rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [hcard_eq]
    have hl1 : 1 ≤ l := Nat.pos_of_ne_zero fun hl0 => (hl0 ▸ i₁).elim0
    have hpow : (hashBuckets r : ℝ) ^ l = (hashBuckets r : ℝ) ^ (l - 1) * (hashBuckets r : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hl1]
    have hBne : (hashBuckets r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    have hpowne : (hashBuckets r : ℝ) ^ (l - 1) ≠ 0 := pow_ne_zero _ hBne
    push_cast; rw [hpow, mul_inv]; field_simp [hBne, hpowne]
  let pairs := (T ×ˢ T).filter fun p : Fin l × Fin l => p.1 ≠ p.2
  have hsub :
      Finset.univ.filter (fun f : Fin l → Fin (hashBuckets r) => ¬ Set.InjOn f (T : Set _)) ⊆
      pairs.biUnion fun p => Finset.univ.filter fun f => f p.1 = f p.2 := by
    intro f hf; have hnot := (Finset.mem_filter.mp hf).2
    unfold Set.InjOn at hnot; push Not at hnot
    obtain ⟨i₁, h1, i₂, h2, heq, hne⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨(i₁, i₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ f, heq⟩⟩
  calc ∑ f ∈ Finset.univ.filter _, (q f).toReal
      ≤ ∑ f ∈ pairs.biUnion _, (q f).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
    _ ≤ ∑ p ∈ pairs, ∑ f ∈ Finset.univ.filter (fun f => f p.1 = f p.2), (q f).toReal :=
        sum_biUnion_le_hash _ _ _ fun _ => ENNReal.toReal_nonneg
    _ = ∑ _p ∈ pairs, (hashBuckets r : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun p hp => hpair p.1 p.2 (Finset.mem_filter.mp hp).2
    _ = (pairs.card : ℝ) * (hashBuckets r : ℝ)⁻¹ := by simp
    _ ≤ (4 * (r : ℝ) ^ 2) * (8 * (r : ℝ) ^ 2)⁻¹ := by
        have hpcard : pairs.card ≤ 4 * r ^ 2 := by
          calc pairs.card ≤ (T ×ˢ T).card := Finset.card_filter_le _ _
            _ = T.card * T.card := Finset.card_product T T
            _ ≤ (2 * r) * (2 * r) := Nat.mul_le_mul hT hT
            _ = 4 * r ^ 2 := by ring
        have hpR : (pairs.card : ℝ) ≤ 4 * (r : ℝ) ^ 2 := by exact_mod_cast hpcard
        have hBeq : (hashBuckets r : ℝ) = 8 * (r : ℝ) ^ 2 := by unfold hashBuckets; push_cast; ring
        rw [hBeq]; exact mul_le_mul_of_nonneg_right hpR (by positivity)
    _ = 1 / 2 := by
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hr_ne]; ring

private lemma prob_all_tries_collide_le (l m r : ℕ) (hr : 1 ≤ r) (S : Finset (Fin l))
    (h : Fin l → Fin m) (hS_le : ∀ b : Fin m, (S.filter fun i => h i = b).card ≤ 2 * r) :
    have hB : 0 < hashBuckets r := by unfold hashBuckets; positivity
    ∑ g ∈ Finset.univ.filter (fun g : Fin r → Fin l → Fin (hashBuckets r) =>
        ∃ b : Fin m, ∀ j : Fin r,
          ¬ Set.InjOn (g j) ((S.filter fun i => h i = b : Finset _) : Set _)),
      (hashFuncsPMF r l (hashBuckets r) hB g).toReal ≤ (m : ℝ) * (1 / 2 : ℝ) ^ r := by
  classical
  have hB : 0 < hashBuckets r := by unfold hashBuckets; positivity
  let q : PMF (Fin l → Fin (hashBuckets r)) :=
    Cslib.Probability.PMF.pi fun _ : Fin l => uniformFinPMF (hashBuckets r) hB
  have hsingle : ∀ b : Fin m,
      ∑ g ∈ Finset.univ.filter (fun g : Fin r → Fin l → Fin (hashBuckets r) =>
          ∀ j : Fin r, ¬ Set.InjOn (g j) ((S.filter fun i => h i = b : Finset _) : Set _)),
        (hashFuncsPMF r l (hashBuckets r) hB g).toReal ≤ (1 / 2 : ℝ) ^ r := by
    intro b
    let T := S.filter fun i => h i = b
    let BadF : Finset (Fin l → Fin (hashBuckets r)) :=
      Finset.univ.filter fun f => ¬ Set.InjOn f (T : Set _)
    have hfilt_eq :
        Finset.univ.filter (fun g : Fin r → Fin l → Fin (hashBuckets r) =>
          ∀ j : Fin r, ¬ Set.InjOn (g j) (T : Set _)) =
        Fintype.piFinset (fun _ : Fin r => BadF) := by ext g; simp [Fintype.mem_piFinset, BadF]
    rw [hfilt_eq]
    have hprod_sum :
        ∑ g ∈ Fintype.piFinset (fun _ : Fin r => BadF),
          (hashFuncsPMF r l (hashBuckets r) hB g).toReal =
        ∏ _j : Fin r, ∑ f ∈ BadF, (q f).toReal := by
      have hterm : ∀ g : Fin r → Fin l → Fin (hashBuckets r),
          (hashFuncsPMF r l (hashBuckets r) hB g).toReal = ∏ j : Fin r, (q (g j)).toReal := by
        intro g; dsimp only [hashFuncsPMF, q]
        rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      simp_rw [hterm]
      have hRHS : (∏ _j : Fin r, ∑ f ∈ BadF, (q f).toReal) =
          ∑ g : Fin r → Fin l → Fin (hashBuckets r),
            ∏ j : Fin r, if g j ∈ BadF then (q (g j)).toReal else 0 := by
        calc ∏ _j : Fin r, ∑ f ∈ BadF, (q f).toReal
            = ∏ _j : Fin r, ∑ f : Fin l → Fin (hashBuckets r),
                if f ∈ BadF then (q f).toReal else 0 :=
              Finset.prod_congr rfl fun _ _ => by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ g : Fin r → Fin l → Fin (hashBuckets r),
                ∏ j : Fin r, if g j ∈ BadF then (q (g j)).toReal else 0 :=
              Fintype.prod_sum _
      rw [hRHS, ← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset fun _ : Fin r => BadF))]
      · refine Finset.sum_congr rfl fun g hg => Finset.prod_congr rfl fun j _ => ?_
        simp [Fintype.mem_piFinset.mp hg j]
      · intro g _ hnot
        rw [Fintype.mem_piFinset] at hnot; push Not at hnot; obtain ⟨j, hj⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hprod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (prob_single_try_coll_le l r hr T (hS_le b)) r
  simpa only [Fintype.card_fin] using sum_exists_le_hash
    (fun b g => ∀ j : Fin r, ¬ Set.InjOn (g j) ((S.filter fun i => h i = b : Finset _) : Set _))
    (fun g => (hashFuncsPMF r l (hashBuckets r) hB g).toReal) (fun _ => ENNReal.toReal_nonneg)
    ((1 / 2 : ℝ) ^ r) hsingle

/-- **Lemma 6.11 (Random Hashing in Constant Depth)**:
for every `l, m, w, r` with `m ≥ 1` and `r ≥ 1`, and every fixed input `xs : Fin l → Word w` of
well-formed words having at most `m` non-null entries, sampling `(h, g) ~ hashDist l m r`:
1. `hashCircuit l m w r h g` has depth `≤ 6` (constant!),
2. output size `m * (8 * r^2)` words (`= Õ(m)`),
3. wire count `≤ m * (3 * r * (hashCap l m r)^2 + r + r^2 + 3 * r * hashCap l m r * (w + 1))`
   (`= |A| · Õ(l / m)` when `l ≥ m`), and
4. fails to preserve the exact non-null word multiset of `xs` with probability at most
   `3 * m * (1 / 2) ^ r` (`= n^{-ω(1)}` for `r = rLog n`). -/
theorem lemma_6_11 {l m w r : ℕ} (hm : 0 < m) (hr : 1 ≤ r)
    (xs : Fin l → Word w) (hok : ∀ i, WordOK (xs i))
    (hcard : (Finset.univ.filter fun i : Fin l => xs i 0 = true).card ≤ m) :
    ∑ hg ∈ @Finset.filter ((Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r)))
        (fun hg =>
          ¬ PreservesNonNullWords xs
              (unpackWords (ac0Eval (hashCircuit l m w r hg.1 hg.2) (packWords xs))))
        (Classical.decPred _) Finset.univ,
      (hashDist l m r hm hr hg).toReal ≤ 3 * (m : ℝ) * (1 / 2 : ℝ) ^ r := by
  classical
  have hB : 0 < hashBuckets r := by unfold hashBuckets; positivity
  let S : Finset (Fin l) := Finset.univ.filter fun i : Fin l => xs i 0 = true
  have hdist_apply : ∀ (h : Fin l → Fin m) (g : Fin r → Fin l → Fin (hashBuckets r)),
      (hashDist l m r hm hr (h, g)).toReal =
        (blockAssignPMF l m hm h).toReal * (hashFuncsPMF r l (hashBuckets r) hB g).toReal := by
    intro h g
    dsimp only [hashDist]
    rw [PMF.bind_apply, tsum_fintype]
    have hsingle : ∀ h' : Fin l → Fin m,
        blockAssignPMF l m hm h' *
          ((hashFuncsPMF r l (hashBuckets r) hB).map (fun g' => (h', g'))) (h, g) =
        if h' = h then
          blockAssignPMF l m hm h * hashFuncsPMF r l (hashBuckets r) hB g
        else 0 := by
      intro h'
      rw [PMF.map_apply, tsum_fintype]
      by_cases hh' : h' = h
      · subst hh'
        simp only [↓reduceIte, Prod.mk.injEq, true_and]
        rw [Finset.sum_eq_single g]
        · simp
        · intro g' _ hne; simp [hne.symm]
        · intro hnot; exact (hnot (Finset.mem_univ g)).elim
      · simp only [hh', ↓reduceIte, Prod.mk.injEq, Ne.symm hh', false_and,
          Finset.sum_const_zero, mul_zero]
    simp_rw [hsingle]
    rw [Finset.sum_ite_eq']
    simp [ENNReal.toReal_mul]
  let Bad1 (h : Fin l → Fin m) : Prop :=
    ∃ b : Fin m, hashCap l m r < (Finset.univ.filter fun i : Fin l => h i = b).card
  let Bad2 (h : Fin l → Fin m) : Prop :=
    ∃ b : Fin m, 2 * r < (S.filter fun i : Fin l => h i = b).card
  let Bad3 (h : Fin l → Fin m) (g : Fin r → Fin l → Fin (hashBuckets r)) : Prop :=
    ∃ b : Fin m, ∀ j : Fin r,
      ¬ Set.InjOn (g j) ((S.filter fun i => h i = b : Finset _) : Set _)
  have hsub_bad : ∀ h g,
      ¬ PreservesNonNullWords xs (unpackWords (ac0Eval (hashCircuit l m w r h g) (packWords xs))) →
      Bad1 h ∨ Bad2 h ∨ (¬ Bad2 h ∧ Bad3 h g) := by
    intro h g hfail
    by_cases h1 : Bad1 h
    · exact Or.inl h1
    · by_cases h2 : Bad2 h
      · exact Or.inr (Or.inl h2)
      · right; right; refine ⟨h2, ?_⟩
        by_contra h3
        refine hfail (hashCircuit_preserves_of_good h g xs hok ?_ ?_)
        · intro b
          dsimp only [Bad1] at h1; push Not at h1; exact h1 b
        · intro b
          dsimp only [Bad3] at h3; push Not at h3
          obtain ⟨j, hj⟩ := h3 b
          refine ⟨j, fun i₁ hi₁ i₂ hi₂ hgeq => ?_⟩
          have h1' : i₁ ∈ (S.filter fun i => h i = b : Finset _) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁.2⟩, hi₁.1⟩
          have h2' : i₂ ∈ (S.filter fun i => h i = b : Finset _) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂.2⟩, hi₂.1⟩
          exact hj h1' h2' hgeq
  have hsum_g_one : ∑ g : Fin r → Fin l → Fin (hashBuckets r),
      (hashFuncsPMF r l (hashBuckets r) hB g).toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal _
  have hsum_h_one : ∑ h : Fin l → Fin m, (blockAssignPMF l m hm h).toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal _
  -- Rewrite LHS as sum over `(h, g)` and bound by `1_{Bad1} + 1_{Bad2} + 1_{¬Bad2 ∧ Bad3}`.
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hpt : ∀ h g,
      (@ite ℝ (¬ PreservesNonNullWords xs
          (unpackWords (ac0Eval (hashCircuit l m w r h g) (packWords xs))))
        (Classical.decPred (fun hg : (Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r)) =>
          ¬ PreservesNonNullWords xs
              (unpackWords (ac0Eval (hashCircuit l m w r hg.1 hg.2) (packWords xs)))) (h, g))
        (hashDist l m r hm hr (h, g)).toReal 0) ≤
      (if Bad1 h then (blockAssignPMF l m hm h).toReal *
          (hashFuncsPMF r l (hashBuckets r) hB g).toReal else 0) +
      (if Bad2 h then (blockAssignPMF l m hm h).toReal *
          (hashFuncsPMF r l (hashBuckets r) hB g).toReal else 0) +
      (if ¬ Bad2 h ∧ Bad3 h g then (blockAssignPMF l m hm h).toReal *
          (hashFuncsPMF r l (hashBuckets r) hB g).toReal else 0) := by
    intro h g; rw [hdist_apply h g]
    have hnn : 0 ≤ (blockAssignPMF l m hm h).toReal *
        (hashFuncsPMF r l (hashBuckets r) hB g).toReal := by positivity
    by_cases hfail : ¬ PreservesNonNullWords xs
        (unpackWords (ac0Eval (hashCircuit l m w r h g) (packWords xs)))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfail)]
      rcases hsub_bad h g hfail with h1 | h2 | h3 <;> split_ifs <;> linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfail)]; positivity
  calc ∑ h, ∑ g, (@ite ℝ (¬ PreservesNonNullWords xs
          (unpackWords (ac0Eval (hashCircuit l m w r h g) (packWords xs))))
        (Classical.decPred (fun hg : (Fin l → Fin m) × (Fin r → Fin l → Fin (hashBuckets r)) =>
          ¬ PreservesNonNullWords xs
              (unpackWords (ac0Eval (hashCircuit l m w r hg.1 hg.2) (packWords xs)))) (h, g))
        (hashDist l m r hm hr (h, g)).toReal 0)
      ≤ ∑ h, ∑ g,
          ((if Bad1 h then (blockAssignPMF l m hm h).toReal *
              (hashFuncsPMF r l (hashBuckets r) hB g).toReal else 0) +
           (if Bad2 h then (blockAssignPMF l m hm h).toReal *
              (hashFuncsPMF r l (hashBuckets r) hB g).toReal else 0) +
           (if ¬ Bad2 h ∧ Bad3 h g then (blockAssignPMF l m hm h).toReal *
              (hashFuncsPMF r l (hashBuckets r) hB g).toReal else 0)) :=
        Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun g _ => hpt h g
    _ = (∑ h ∈ Finset.univ.filter Bad1, (blockAssignPMF l m hm h).toReal) +
        (∑ h ∈ Finset.univ.filter Bad2, (blockAssignPMF l m hm h).toReal) +
        (∑ h ∈ Finset.univ.filter (fun h => ¬ Bad2 h),
          (blockAssignPMF l m hm h).toReal *
            ∑ g ∈ Finset.univ.filter (Bad3 h),
              (hashFuncsPMF r l (hashBuckets r) hB g).toReal) := by
        simp_rw [Finset.sum_add_distrib]; congr 1
        · congr 1 <;> rw [Finset.sum_filter] <;> refine Finset.sum_congr rfl fun h _ => ?_ <;>
            split_ifs <;> simp [← Finset.mul_sum, hsum_g_one]
        · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun h _ => ?_
          split_ifs with h2
          · refine Finset.sum_eq_zero fun g _ => by simp [h2]
          · rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            simp [h2, Bad3]
    _ ≤ (m : ℝ) * (1 / 2 : ℝ) ^ r + (m : ℝ) * (1 / 2 : ℝ) ^ r + (m : ℝ) * (1 / 2 : ℝ) ^ r := by
        have hb1 := prob_block_overflow_le l m r hm
        have hb2 := prob_active_overflow_le l m r hm hr S hcard
        have hb3 : ∑ h ∈ Finset.univ.filter (fun h => ¬ Bad2 h),
              (blockAssignPMF l m hm h).toReal *
                ∑ g ∈ Finset.univ.filter (Bad3 h),
                  (hashFuncsPMF r l (hashBuckets r) hB g).toReal ≤ (m : ℝ) * (1 / 2 : ℝ) ^ r := by
          calc ∑ h ∈ Finset.univ.filter (fun h => ¬ Bad2 h),
                (blockAssignPMF l m hm h).toReal *
                  ∑ g ∈ Finset.univ.filter (Bad3 h),
                    (hashFuncsPMF r l (hashBuckets r) hB g).toReal
              ≤ ∑ h ∈ Finset.univ.filter (fun h => ¬ Bad2 h),
                  (blockAssignPMF l m hm h).toReal * ((m : ℝ) * (1 / 2 : ℝ) ^ r) := by
                refine Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left ?_
                  ENNReal.toReal_nonneg
                have hnb2 := (Finset.mem_filter.mp hh).2
                dsimp only [Bad2] at hnb2; push Not at hnb2
                exact prob_all_tries_collide_le l m r hr S h hnb2
            _ = (∑ h ∈ Finset.univ.filter (fun h => ¬ Bad2 h), (blockAssignPMF l m hm h).toReal) *
                  ((m : ℝ) * (1 / 2 : ℝ) ^ r) := (Finset.sum_mul _ _ _).symm
            _ ≤ 1 * ((m : ℝ) * (1 / 2 : ℝ) ^ r) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [← hsum_h_one]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => ENNReal.toReal_nonneg
            _ = (m : ℝ) * (1 / 2 : ℝ) ^ r := one_mul _
        linarith
    _ = 3 * (m : ℝ) * (1 / 2 : ℝ) ^ r := by ring
end Lemma611Prob
end
end Papers.lipics_ipec_2019_24
