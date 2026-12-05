module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, Austin G. Fowler, "Flexible
   layout of surface code computations using AutoCCZ states", arXiv:1905.08916,
   https://arxiv.org/abs/1905.08916. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_08916.Defs
public import Papers.arxiv_1905_08916.CCZFactory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reaction-Limited Cuccaro Ripple-Carry Adder (`MAJ`, `UMA`, and `2m - 3` Toffoli Count)

Formalizes Section 5 (`sec:adder`, `fig:add`, `fig:maj`, `main.tex:396-518`) of Craig Gidney and
Austin G. Fowler, *"Flexible layout of surface code computations using AutoCCZ states"*
(`arXiv:1905.08916`), built directly on `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.cnot`, and
`Cslib.Quantum.Gate.toffoli`.

We construct the 3-qubit `MAJ` and `UMA` subcircuits (`majCircuit`, `umaCircuit`, `fig:maj`,
`main.tex:405-447`) and assemble the complete `2m`-qubit Cuccaro ripple-carry adder circuit
`cuccaroAdderCircuit m hm` (`fig:add`, `main.tex:412-433`) for every register width `m ≥ 2`
(wires `c_in`, interleaved `t_0, i_0, …, t_{m-2}, i_{m-2}`, and top target bit `t_{m-1}`).

## Main definitions

* `Papers.arxiv_1905_08916.boolMajority`: 3-bit majority (carry-out) function.
* `Papers.arxiv_1905_08916.majOn`, `umaOn`, `majCircuit`, `umaCircuit`: the `MAJ` and `UMA`
  quantum subcircuits (`fig:maj`).
* `Papers.arxiv_1905_08916.cuccaroAdderCircuit`: the full `2m`-qubit Cuccaro ripple-carry adder
  circuit for any `m ≥ 2` (`fig:add`, `main.tex:414-425`).
* `Papers.arxiv_1905_08916.toffoliCount`: exact count of 3-qubit Toffoli gates in a circuit.
* `Papers.arxiv_1905_08916.bitsToNat`, `adderBasisState`: integer encoding of the adder
  registers `(c_in, t, i)`.

## Main results

* `Papers.arxiv_1905_08916.eval_majCircuit_ket`, `eval_umaCircuit_ket`: exact computational-basis
  semantics of `MAJ` and `UMA`.
* `Papers.arxiv_1905_08916.cuccaroAdder_eval_ket`: for every `m ≥ 2`, `c_in : Bool`,
  `t : Fin m → Bool`, and `i : Fin (m - 1) → Bool`, `cuccaroAdderCircuit m hm` preserves `c_in`
  and `i` while mapping `t` to `(t + i + c_in) mod 2^m`.
* `Papers.arxiv_1905_08916.cuccaroAdder_toffoliCount`: the Toffoli count of the `m`-bit adder
  is exactly `2 * m - 3` (`fig:add`, `main.tex:431`).
* `Papers.arxiv_1905_08916.cuccaroAdder_serial_chain`: every pair of adjacent Toffoli gates in
  the `2m - 3` sequence shares a propagating carry wire (establishing causal measurement depth
  `2 * m - 3`, `main.tex:431`).
* `Papers.arxiv_1905_08916.cuccaroAdder_1000_time`: adding two 1000-qubit registers at the
  100 kHz reaction-limited rate takes `19.97 ms ≈ 20 ms` (`main.tex:488-489`).
-/

public section

namespace Papers.arxiv_1905_08916

open Cslib.Quantum Finset

/-! ### Computational-Basis Action of Placed CNOT and Toffoli Gates -/

/-- A placed CNOT gate `c → t` permutes computational basis states by XORing bit `c` into `t`. -/
theorem eval_placedCNOT_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    (placedGate2 Gate.cnot c t hct).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  ext y
  rw [eval_placedCNOT_apply, ket_apply, ket_apply]
  have hiff : Function.update y t (y t ^^ y c) = x ↔ y = Function.update x t (x t ^^ x c) := by
    constructor
    · intro h
      funext j
      by_cases hj : j = t
      · rcases hj with rfl
        have hjt := congrFun h j
        have hjc := congrFun h c
        simp only [Function.update_self, Function.update_of_ne hct] at hjt hjc
        rw [← hjt, ← hjc]
        simp
      · have hjj := congrFun h j
        simp only [Function.update_of_ne hj] at hjj ⊢
        exact hjj
    · intro h
      subst h
      funext j
      by_cases hj : j = t
      · rcases hj with rfl
        simp [hct]
      · simp [hj]
  rw [if_congr hiff rfl rfl]

/-- A placed Toffoli gate `(c₁, c₂) → t` permutes computational basis states by XORing `c₁ ∧ c₂`
into bit `t`. -/
theorem eval_placedToffoli_ket {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin n → Bool) :
    (placedGate3 Gate.toffoli c₁ c₂ t h12 h1t h2t).eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  ext y
  rw [eval_placedToffoli_apply, ket_apply, ket_apply]
  have hiff :
      Function.update y t (y t ^^ (y c₁ && y c₂)) = x ↔
        y = Function.update x t (x t ^^ (x c₁ && x c₂)) := by
    constructor
    · intro h
      funext j
      by_cases hj : j = t
      · rcases hj with rfl
        have hjt := congrFun h j
        have hj1 := congrFun h c₁
        have hj2 := congrFun h c₂
        simp only [Function.update_self, Function.update_of_ne h1t,
          Function.update_of_ne h2t] at hjt hj1 hj2
        rw [← hjt, ← hj1, ← hj2]
        simp
      · have hjj := congrFun h j
        simp only [Function.update_of_ne hj] at hjj ⊢
        exact hjj
    · intro h
      subst h
      funext j
      by_cases hj : j = t
      · rcases hj with rfl
        simp [h1t, h2t]
      · simp [hj]
  rw [if_congr hiff rfl rfl]

/-! ### `MAJ` and `UMA` Subcircuits (`fig:maj`, `fig:add`, `main.tex:405-447`) -/

/-- Three-bit majority (carry-out) function `MAJ(a, b, c) = (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)`. -/
def boolMajority (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- Arithmetic identity: `a + b + c = (a ⊕ b ⊕ c) + 2 * MAJ(a, b, c)` in `ℕ`. -/
theorem bool_fullAdder_nat (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = (a ^^ b ^^ c).toNat + 2 * (boolMajority a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Placed 3-wire `MAJ(a, b, c)` subcircuit inside an `n`-qubit register (`fig:maj`, `fig:add`):
`CNOT(c → b)`, `CNOT(c → a)`, `Toffoli(a, b → c)`. -/
noncomputable def majOn {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit n :=
  [placedGate2 Gate.cnot c b hbc.symm,
   placedGate2 Gate.cnot c a hac.symm,
   placedGate3 Gate.toffoli a b c hab hac hbc]

/-- Placed 3-wire `UMA(a, b, c)` subcircuit inside an `n`-qubit register (`fig:add`):
`Toffoli(a, b → c)`, `CNOT(c → a)`, `CNOT(a → b)`. -/
noncomputable def umaOn {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit n :=
  [placedGate3 Gate.toffoli a b c hab hac hbc,
   placedGate2 Gate.cnot c a hac.symm,
   placedGate2 Gate.cnot a b hab]

/-- Standalone 3-qubit `MAJ` circuit (`fig:maj`, `main.tex:435-447`). -/
noncomputable def majCircuit : Circuit 3 :=
  majOn 0 1 2 (by decide) (by decide) (by decide)

/-- Standalone 3-qubit `UMA` circuit (`fig:add`, `main.tex:405, 414-425`). -/
noncomputable def umaCircuit : Circuit 3 :=
  umaOn 0 1 2 (by decide) (by decide) (by decide)

/-- Exact basis-state action of `majOn a b c`: maps `(x a, x b, x c)` to
`(x a ⊕ x c, x b ⊕ x c, MAJ(x a, x b, x c))` while leaving all other wires unchanged. -/
theorem eval_majOn_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n → Bool) :
    Circuit.eval (majOn a b c hab hac hbc) (ket x) =
      ket (Function.update
        (Function.update
          (Function.update x a (x a ^^ x c))
          b (x b ^^ x c))
        c (boolMajority (x a) (x b) (x c))) := by
  rw [majOn, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_placedCNOT_ket, eval_placedCNOT_ket, eval_placedToffoli_ket]
  set x1 := Function.update x b (x b ^^ x c)
  set x2 := Function.update x1 a (x1 a ^^ x1 c)
  have hx1a : x1 a = x a := Function.update_of_ne hab _ _
  have hx1b : x1 b = (x b ^^ x c) := Function.update_self b _ x
  have hx1c : x1 c = x c := Function.update_of_ne hbc.symm _ _
  have hx2a : x2 a = (x a ^^ x c) := by dsimp only [x2]; rw [Function.update_self, hx1a, hx1c]
  have hx2b : x2 b = (x b ^^ x c) := by dsimp only [x2]; rw [Function.update_of_ne hab.symm, hx1b]
  have hx2c : x2 c = x c := by dsimp only [x2]; rw [Function.update_of_ne hac.symm, hx1c]
  congr 1
  funext j
  by_cases hjc : j = c
  · rcases hjc with rfl
    rw [Function.update_self, Function.update_self, hx2a, hx2b, hx2c]
    cases x a <;> cases x b <;> cases x j <;> rfl
  · by_cases hjb : j = b
    · rcases hjb with rfl
      rw [Function.update_of_ne hbc, Function.update_of_ne hbc, Function.update_self, hx2b]
    · by_cases hja : j = a
      · rcases hja with rfl
        rw [Function.update_of_ne hac, Function.update_of_ne hac, Function.update_of_ne hab,
          Function.update_self, hx2a]
      · rw [Function.update_of_ne hjc, Function.update_of_ne hjc, Function.update_of_ne hjb,
          Function.update_of_ne hja]
        simp only [x2, x1, Function.update_of_ne hja, Function.update_of_ne hjb]

/-- Exact basis-state action of `umaOn a b c` on the output of `MAJ`: given wire values
`(a₀ ⊕ c₀, b₀ ⊕ c₀, MAJ(a₀, b₀, c₀))`, `umaOn` restores `(a₀, a₀ ⊕ b₀ ⊕ c₀, c₀)` while leaving all
other wires unchanged. -/
theorem eval_umaOn_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n → Bool) (a₀ b₀ c₀ : Bool)
    (ha : x a = (a₀ ^^ c₀)) (hb : x b = (b₀ ^^ c₀)) (hc : x c = boolMajority a₀ b₀ c₀) :
    Circuit.eval (umaOn a b c hab hac hbc) (ket x) =
      ket (Function.update (Function.update (Function.update x a a₀) b (a₀ ^^ b₀ ^^ c₀)) c c₀) := by
  rw [umaOn, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_placedToffoli_ket, eval_placedCNOT_ket, eval_placedCNOT_ket]
  set x1 := Function.update x c (x c ^^ (x a && x b))
  set x2 := Function.update x1 a (x1 a ^^ x1 c)
  have hx1a : x1 a = (a₀ ^^ c₀) := by dsimp only [x1]; rw [Function.update_of_ne hac, ha]
  have hx1b : x1 b = (b₀ ^^ c₀) := by dsimp only [x1]; rw [Function.update_of_ne hbc, hb]
  have hx1c : x1 c = c₀ := by
    dsimp only [x1]
    rw [Function.update_self, ha, hb, hc]
    cases a₀ <;> cases b₀ <;> cases c₀ <;> rfl
  have hx2a : x2 a = a₀ := by
    dsimp only [x2]
    rw [Function.update_self, hx1a, hx1c]
    cases a₀ <;> cases c₀ <;> rfl
  have hx2b : x2 b = (b₀ ^^ c₀) := by dsimp only [x2]; rw [Function.update_of_ne hab.symm, hx1b]
  have hx2c : x2 c = c₀ := by dsimp only [x2]; rw [Function.update_of_ne hac.symm, hx1c]
  congr 1
  funext j
  by_cases hjc : j = c
  · rcases hjc with rfl
    rw [Function.update_of_ne hbc.symm, Function.update_self, hx2c]
  · by_cases hjb : j = b
    · rcases hjb with rfl
      rw [Function.update_self, Function.update_of_ne hbc, Function.update_self, hx2b, hx2a]
      cases a₀ <;> cases b₀ <;> cases c₀ <;> rfl
    · by_cases hja : j = a
      · rcases hja with rfl
        rw [Function.update_of_ne hab, Function.update_of_ne hac, Function.update_of_ne hab,
          Function.update_self, hx2a]
      · rw [Function.update_of_ne hjb, Function.update_of_ne hjc, Function.update_of_ne hjb,
          Function.update_of_ne hja]
        simp only [x2, x1, Function.update_of_ne hja, Function.update_of_ne hjc]

/-- Standalone 3-qubit `MAJ` correctness (`fig:maj`, `main.tex:435-447`). -/
theorem eval_majCircuit_ket (a b c : Bool) :
    Circuit.eval majCircuit (ket ![a, b, c]) = ket ![a ^^ c, b ^^ c, boolMajority a b c] := by
  rw [majCircuit, eval_majOn_ket]
  congr 1
  funext j
  fin_cases j <;> simp

/-- Standalone 3-qubit `UMA` correctness (`fig:add`, `main.tex:405`). -/
theorem eval_umaCircuit_ket (a b c : Bool) :
    Circuit.eval umaCircuit (ket ![a ^^ c, b ^^ c, boolMajority a b c]) =
      ket ![a, a ^^ b ^^ c, c] := by
  rw [umaCircuit, eval_umaOn_ket (a₀ := a) (b₀ := b) (c₀ := c) _ _ _ _ _ _ _ rfl rfl rfl]
  congr 1
  funext j
  fin_cases j <;> simp

/-! ### Full `2m`-Qubit Cuccaro Ripple-Carry Adder (`fig:add`, `main.tex:412-433`) -/

/-- Little-endian natural number represented by a bit string `x : Fin m → Bool`. -/
def bitsToNat : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, x => (x 0).toNat + 2 * bitsToNat (fun j ↦ x j.succ)

/-- Peak block of the V-shaped Cuccaro adder at bit index `k = m - 2` (`fig:add`, cols 9–13,
`main.tex:421-424`): 4 CNOTs and 1 Toffoli on wires `(2k, 2k+1, 2k+2, 2k+3)`. -/
noncomputable def cuccaroPeak (m k : ℕ) (hk : 2 * k + 3 < 2 * m) : Circuit (2 * m) :=
  let wPrev : Fin (2 * m) := ⟨2 * k, by omega⟩
  let wT : Fin (2 * m) := ⟨2 * k + 1, by omega⟩
  let wI : Fin (2 * m) := ⟨2 * k + 2, by omega⟩
  let wTop : Fin (2 * m) := ⟨2 * k + 3, hk⟩
  [placedGate2 Gate.cnot wI wT (by simp [Fin.ext_iff, wI, wT]),
   placedGate2 Gate.cnot wI wPrev (by simp [Fin.ext_iff, wI, wPrev]),
   placedGate3 Gate.toffoli wPrev wT wTop
     (by simp [Fin.ext_iff, wPrev, wT])
     (by simp [Fin.ext_iff, wPrev, wTop])
     (by simp [Fin.ext_iff, wT, wTop]),
   placedGate2 Gate.cnot wI wTop (by simp [Fin.ext_iff, wI, wTop]),
   placedGate2 Gate.cnot wI wPrev (by simp [Fin.ext_iff, wI, wPrev]),
   placedGate2 Gate.cnot wPrev wT (by simp [Fin.ext_iff, wPrev, wT])]

/-- Recursive V-shaped core of Cuccaro's ripple-carry adder on `2 * m` qubits, starting at carry
wire `2 * k` with `r` MAJ/UMA shells around the central peak (`k + r + 2 = m`). -/
noncomputable def cuccaroCore (m : ℕ) : (k r : ℕ) → k + r + 2 = m → Circuit (2 * m)
  | k, 0, h => cuccaroPeak m k (by omega)
  | k, r + 1, h =>
    let wPrev : Fin (2 * m) := ⟨2 * k, by omega⟩
    let wT : Fin (2 * m) := ⟨2 * k + 1, by omega⟩
    let wI : Fin (2 * m) := ⟨2 * k + 2, by omega⟩
    majOn wPrev wT wI
      (by simp [Fin.ext_iff, wPrev, wT])
      (by simp [Fin.ext_iff, wPrev, wI])
      (by simp [Fin.ext_iff, wT, wI]) ++
    cuccaroCore m (k + 1) r (by omega) ++
    umaOn wPrev wT wI
      (by simp [Fin.ext_iff, wPrev, wT])
      (by simp [Fin.ext_iff, wPrev, wI])
      (by simp [Fin.ext_iff, wT, wI])

/-- The complete `2 * m`-qubit Cuccaro ripple-carry adder circuit (`fig:add`, `main.tex:412-433`)
for any target register length `m ≥ 2`. -/
noncomputable def cuccaroAdderCircuit (m : ℕ) (hm : 2 ≤ m) : Circuit (2 * m) :=
  cuccaroCore m 0 (m - 2) (by omega)

/-- Encode `(c_in, t, i)` into the `2 * m`-qubit wire layout of `fig:add`:
wire `0` is `c_in`, wire `2j + 1` is `t_j` (`0 ≤ j < m`), and wire `2j + 2` is `i_j`
(`0 ≤ j < m - 1`). -/
def adderBasisState {m : ℕ} (c_in : Bool) (t : Fin m → Bool) (i : Fin (m - 1) → Bool) :
    Fin (2 * m) → Bool :=
  fun w ↦
    if hw0 : w.val = 0 then c_in
    else if hodd : w.val % 2 = 1 then t ⟨w.val / 2, by omega⟩
    else i ⟨w.val / 2 - 1, by omega⟩

/-- Extract the `m`-bit target register `t` from a `2 * m`-qubit computational basis string. -/
def readTarget {m : ℕ} (x : Fin (2 * m) → Bool) : Fin m → Bool :=
  fun j ↦ x ⟨2 * j.val + 1, by omega⟩

/-- Extract the `(m - 1)`-bit offset register `i` from a `2 * m`-qubit basis string. -/
def readOffset {m : ℕ} (x : Fin (2 * m) → Bool) : Fin (m - 1) → Bool :=
  fun j ↦ x ⟨2 * j.val + 2, by omega⟩

/-- Extract the upper suffix of `t` starting at bit index `k`, of width `r + 2`. -/
def readTargetSuffix (m k r : ℕ) (h : k + r + 2 = m) (x : Fin (2 * m) → Bool) :
    Fin (r + 2) → Bool :=
  fun j ↦ x ⟨2 * (k + j.val) + 1, by omega⟩

/-- Extract the upper suffix of `i` starting at bit index `k`, of width `r + 1`. -/
def readOffsetSuffix (m k r : ℕ) (h : k + r + 2 = m) (x : Fin (2 * m) → Bool) :
    Fin (r + 1) → Bool :=
  fun j ↦ x ⟨2 * (k + j.val) + 2, by omega⟩

/-- Basis-state evaluation of the central peak block `cuccaroPeak m k`: preserves carry-in and
offset bit `wI`, adds `wPrev + wT + wI` into `(wT, wTop)` modulo 4, and leaves all other wires
unchanged. -/
private theorem eval_cuccaroPeak_ket (m k : ℕ) (hk : 2 * k + 3 < 2 * m) (x : Fin (2 * m) → Bool) :
    let wPrev : Fin (2 * m) := ⟨2 * k, by omega⟩
    let wT : Fin (2 * m) := ⟨2 * k + 1, by omega⟩
    let wI : Fin (2 * m) := ⟨2 * k + 2, by omega⟩
    let wTop : Fin (2 * m) := ⟨2 * k + 3, hk⟩
    Circuit.eval (cuccaroPeak m k hk) (ket x) =
      ket (Function.update
        (Function.update x wT (x wPrev ^^ x wT ^^ x wI))
        wTop (x wTop ^^ boolMajority (x wPrev) (x wT) (x wI))) := by
  intro wPrev wT wI wTop
  rw [cuccaroPeak, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons,
    Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_placedCNOT_ket, eval_placedCNOT_ket, eval_placedToffoli_ket,
    eval_placedCNOT_ket, eval_placedCNOT_ket, eval_placedCNOT_ket]
  have h01 : wPrev ≠ wT := by simp [Fin.ext_iff, wPrev, wT]
  have h02 : wPrev ≠ wI := by simp [Fin.ext_iff, wPrev, wI]
  have h03 : wPrev ≠ wTop := by simp [Fin.ext_iff, wPrev, wTop]
  have h12 : wT ≠ wI := by simp [Fin.ext_iff, wT, wI]
  have h13 : wT ≠ wTop := by simp [Fin.ext_iff, wT, wTop]
  have h23 : wI ≠ wTop := by simp [Fin.ext_iff, wI, wTop]
  set x1 := Function.update x wT (x wT ^^ x wI)
  set x2 := Function.update x1 wPrev (x1 wPrev ^^ x1 wI)
  set x3 := Function.update x2 wTop (x2 wTop ^^ (x2 wPrev && x2 wT))
  set x4 := Function.update x3 wTop (x3 wTop ^^ x3 wI)
  set x5 := Function.update x4 wPrev (x4 wPrev ^^ x4 wI)
  have hx1_0 : x1 wPrev = x wPrev := Function.update_of_ne h01 _ _
  have hx1_1 : x1 wT = (x wT ^^ x wI) := Function.update_self wT _ x
  have hx1_2 : x1 wI = x wI := Function.update_of_ne h12.symm _ _
  have hx1_3 : x1 wTop = x wTop := Function.update_of_ne h13.symm _ _
  have hx2_0 : x2 wPrev = (x wPrev ^^ x wI) := by
    dsimp only [x2]; rw [Function.update_self, hx1_0, hx1_2]
  have hx2_1 : x2 wT = (x wT ^^ x wI) := by
    dsimp only [x2]; rw [Function.update_of_ne h01.symm, hx1_1]
  have hx2_2 : x2 wI = x wI := by
    dsimp only [x2]; rw [Function.update_of_ne h02.symm, hx1_2]
  have hx2_3 : x2 wTop = x wTop := by
    dsimp only [x2]; rw [Function.update_of_ne h03.symm, hx1_3]
  have hx3_0 : x3 wPrev = (x wPrev ^^ x wI) := by
    dsimp only [x3]; rw [Function.update_of_ne h03, hx2_0]
  have hx3_1 : x3 wT = (x wT ^^ x wI) := by
    dsimp only [x3]; rw [Function.update_of_ne h13, hx2_1]
  have hx3_2 : x3 wI = x wI := by
    dsimp only [x3]; rw [Function.update_of_ne h23, hx2_2]
  have hx3_3 : x3 wTop = (x wTop ^^ ((x wPrev ^^ x wI) && (x wT ^^ x wI))) := by
    dsimp only [x3]; rw [Function.update_self, hx2_3, hx2_0, hx2_1]
  have hx4_0 : x4 wPrev = (x wPrev ^^ x wI) := by
    dsimp only [x4]; rw [Function.update_of_ne h03, hx3_0]
  have hx4_1 : x4 wT = (x wT ^^ x wI) := by
    dsimp only [x4]; rw [Function.update_of_ne h13, hx3_1]
  have hx4_2 : x4 wI = x wI := by
    dsimp only [x4]; rw [Function.update_of_ne h23, hx3_2]
  have hx4_3 : x4 wTop = (x wTop ^^ boolMajority (x wPrev) (x wT) (x wI)) := by
    dsimp only [x4]; rw [Function.update_self, hx3_3, hx3_2]
    cases x wPrev <;> cases x wT <;> cases x wI <;> cases x wTop <;> rfl
  have hx5_0 : x5 wPrev = x wPrev := by
    dsimp only [x5]; rw [Function.update_self, hx4_0, hx4_2]
    cases x wPrev <;> cases x wI <;> rfl
  have hx5_1 : x5 wT = (x wT ^^ x wI) := by
    dsimp only [x5]; rw [Function.update_of_ne h01.symm, hx4_1]
  have hx5_2 : x5 wI = x wI := by
    dsimp only [x5]; rw [Function.update_of_ne h02.symm, hx4_2]
  have hx5_3 : x5 wTop = (x wTop ^^ boolMajority (x wPrev) (x wT) (x wI)) := by
    dsimp only [x5]; rw [Function.update_of_ne h03.symm, hx4_3]
  congr 1
  funext j
  by_cases hj3 : j = wTop
  · rw [hj3, Function.update_of_ne h13.symm, Function.update_self, hx5_3]
  · by_cases hj1 : j = wT
    · rw [hj1, Function.update_self, Function.update_of_ne h13, Function.update_self, hx5_1, hx5_0]
      cases x wPrev <;> cases x wT <;> cases x wI <;> rfl
    · by_cases hj0 : j = wPrev
      · rw [hj0, Function.update_of_ne h01, Function.update_of_ne h03, Function.update_of_ne h01,
          hx5_0]
      · by_cases hj2 : j = wI
        · rw [hj2, Function.update_of_ne h12.symm, Function.update_of_ne h23,
            Function.update_of_ne h12.symm, hx5_2]
        · rw [Function.update_of_ne hj1, Function.update_of_ne hj3, Function.update_of_ne hj1]
          simp only [x5, x4, x3, x2, x1, Function.update_of_ne hj0, Function.update_of_ne hj1,
            Function.update_of_ne hj3]

/-- Inductive correctness invariant of `cuccaroCore m k r h`:
for any initial basis string `x`, `cuccaroCore m k r h` sends `ket x` to `ket y` where:
1. All wires `< 2 * k` are unchanged,
2. Carry wire `2 * k` and every offset wire `2 * (k + j) + 2` (`j < r + 1`) are unchanged, and
3. The `(r + 2)`-bit target suffix `readTargetSuffix m k r h y` satisfies
   `bitsToNat (readTargetSuffix m k r h y) = (bitsToNat (readTargetSuffix m k r h x) +
     bitsToNat (readOffsetSuffix m k r h x) + (x ⟨2 * k, _⟩).toNat) % 2 ^ (r + 2)`. -/
private theorem eval_cuccaroCore_ket (m : ℕ) :
    ∀ (r k : ℕ) (h : k + r + 2 = m) (x : Fin (2 * m) → Bool),
      ∃ y : Fin (2 * m) → Bool,
        Circuit.eval (cuccaroCore m k r h) (ket x) = ket y ∧
        (∀ w : Fin (2 * m), w.val ≤ 2 * k → y w = x w) ∧
        (∀ j : Fin (r + 1), y ⟨2 * (k + j.val) + 2, by omega⟩ =
          x ⟨2 * (k + j.val) + 2, by omega⟩) ∧
        bitsToNat (readTargetSuffix m k r h y) =
          (bitsToNat (readTargetSuffix m k r h x) +
            bitsToNat (readOffsetSuffix m k r h x) +
            (x ⟨2 * k, by omega⟩).toNat) % 2 ^ (r + 2)
  | 0, k, h, x => by
    let wPrev : Fin (2 * m) := ⟨2 * k, by omega⟩
    let wT : Fin (2 * m) := ⟨2 * k + 1, by omega⟩
    let wI : Fin (2 * m) := ⟨2 * k + 2, by omega⟩
    let wTop : Fin (2 * m) := ⟨2 * k + 3, by omega⟩
    let y : Fin (2 * m) → Bool :=
      Function.update
        (Function.update x wT (x wPrev ^^ x wT ^^ x wI))
        wTop (x wTop ^^ boolMajority (x wPrev) (x wT) (x wI))
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · exact eval_cuccaroPeak_ket m k (by omega) x
    · intro w hw
      have hne1 : w ≠ wT := by intro heq; subst heq; dsimp [wT] at hw; omega
      have hne3 : w ≠ wTop := by intro heq; subst heq; dsimp [wTop] at hw; omega
      simp [y, hne1, hne3]
    · intro j
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      have hne1 : (⟨2 * (k + 0) + 2, by omega⟩ : Fin (2 * m)) ≠ wT := by
        simp [Fin.ext_iff, wT]
      have hne3 : (⟨2 * (k + 0) + 2, by omega⟩ : Fin (2 * m)) ≠ wTop := by
        simp [Fin.ext_iff, wTop]
      change y ⟨2 * (k + 0) + 2, by omega⟩ = x ⟨2 * (k + 0) + 2, by omega⟩
      simp only [y, Function.update_of_ne hne3, Function.update_of_ne hne1]
    · have hy0 : readTargetSuffix m k 0 h y 0 = (x wPrev ^^ x wT ^^ x wI) := by
        have hne : wT ≠ wTop := by simp [Fin.ext_iff, wT, wTop]
        simp [readTargetSuffix, y, wT, hne]
      have htop_eq : (⟨2 * (k + 1) + 1, by omega⟩ : Fin (2 * m)) = wTop :=
        Fin.ext (by dsimp [wTop]; omega)
      have hy1 : readTargetSuffix m k 0 h y 1 =
          (x wTop ^^ boolMajority (x wPrev) (x wT) (x wI)) := by
        change y ⟨2 * (k + 1) + 1, by omega⟩ = _
        rw [htop_eq]
        simp [y]
      have hx0 : readTargetSuffix m k 0 h x 0 = x wT := by simp [readTargetSuffix, wT]
      have hx1 : readTargetSuffix m k 0 h x 1 = x wTop := by
        change x ⟨2 * (k + 1) + 1, by omega⟩ = x wTop
        rw [htop_eq]
      have hi0 : readOffsetSuffix m k 0 h x 0 = x wI := by simp [readOffsetSuffix, wI]
      change (readTargetSuffix m k 0 h y 0).toNat +
          2 * ((readTargetSuffix m k 0 h y 1).toNat + 2 * 0) =
        ((readTargetSuffix m k 0 h x 0).toNat +
            2 * ((readTargetSuffix m k 0 h x 1).toNat + 2 * 0) +
          ((readOffsetSuffix m k 0 h x 0).toNat + 2 * 0) +
          (x wPrev).toNat) % 4
      rw [hy0, hy1, hx0, hx1, hi0]
      cases x wPrev <;> cases x wT <;> cases x wI <;> cases x wTop <;> decide
  | r + 1, k, h, x => by
    let wPrev : Fin (2 * m) := ⟨2 * k, by omega⟩
    let wT : Fin (2 * m) := ⟨2 * k + 1, by omega⟩
    let wI : Fin (2 * m) := ⟨2 * k + 2, by omega⟩
    have hab : wPrev ≠ wT := by simp [Fin.ext_iff, wPrev, wT]
    have hac : wPrev ≠ wI := by simp [Fin.ext_iff, wPrev, wI]
    have hbc : wT ≠ wI := by simp [Fin.ext_iff, wT, wI]
    let x₁ : Fin (2 * m) → Bool :=
      Function.update
        (Function.update
          (Function.update x wPrev (x wPrev ^^ x wI))
          wT (x wT ^^ x wI))
        wI (boolMajority (x wPrev) (x wT) (x wI))
    have hmaj : Circuit.eval (majOn wPrev wT wI hab hac hbc) (ket x) = ket x₁ :=
      eval_majOn_ket wPrev wT wI hab hac hbc x
    obtain ⟨x₂, hrec_eval, hrec_lo, hrec_off, hrec_sum⟩ :=
      eval_cuccaroCore_ket m r (k + 1) (by omega) x₁
    have hx₂_prev : x₂ wPrev = (x wPrev ^^ x wI) := by
      rw [hrec_lo wPrev (by simp [wPrev])]
      simp [x₁, hac, hab]
    have hx₂_t : x₂ wT = (x wT ^^ x wI) := by
      rw [hrec_lo wT (by simp [wT])]
      simp [x₁, hbc]
    have hx₂_i : x₂ wI = boolMajority (x wPrev) (x wT) (x wI) := by
      rw [hrec_lo wI (by dsimp [wI]; omega)]
      simp [x₁]
    let y : Fin (2 * m) → Bool :=
      Function.update
        (Function.update
          (Function.update x₂ wPrev (x wPrev))
          wT (x wPrev ^^ x wT ^^ x wI))
        wI (x wI)
    have huma : Circuit.eval (umaOn wPrev wT wI hab hac hbc) (ket x₂) = ket y :=
      eval_umaOn_ket wPrev wT wI hab hac hbc x₂ (x wPrev) (x wT) (x wI) hx₂_prev hx₂_t hx₂_i
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · rw [cuccaroCore, Circuit.eval_append, Circuit.eval_append, hmaj, hrec_eval, huma]
    · intro w hw
      by_cases hwp : w = wPrev
      · rcases hwp with rfl
        simp only [y, Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]
      · have hwt : w ≠ wT := by intro heq; subst heq; dsimp [wT] at hw; omega
        have hwi : w ≠ wI := by intro heq; subst heq; dsimp [wI] at hw; omega
        have hlo : x₂ w = x₁ w := hrec_lo w (by omega)
        simp only [y, Function.update_of_ne hwi, Function.update_of_ne hwt,
          Function.update_of_ne hwp, hlo, x₁]
    · intro j
      refine Fin.cases ?_ ?_ j
      · change y wI = x wI
        simp only [y, Function.update_self]
      · intro j'
        have hne_prev : (⟨2 * (k + (j'.val + 1)) + 2, by omega⟩ : Fin (2 * m)) ≠ wPrev := by
          intro heq; have := congrArg Fin.val heq; dsimp [wPrev] at this; omega
        have hne_t : (⟨2 * (k + (j'.val + 1)) + 2, by omega⟩ : Fin (2 * m)) ≠ wT := by
          intro heq; have := congrArg Fin.val heq; dsimp [wT] at this; omega
        have hne_i : (⟨2 * (k + (j'.val + 1)) + 2, by omega⟩ : Fin (2 * m)) ≠ wI := by
          intro heq; have := congrArg Fin.val heq; dsimp [wI] at this; omega
        have hval : (⟨2 * (k + (j'.val + 1)) + 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * ((k + 1) + j'.val) + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hoff' := hrec_off j'
        have hx₁_hi : x₁ ⟨2 * ((k + 1) + j'.val) + 2, by omega⟩ =
            x ⟨2 * ((k + 1) + j'.val) + 2, by omega⟩ := by
          rw [← hval]
          simp only [x₁, Function.update_of_ne hne_i, Function.update_of_ne hne_t,
            Function.update_of_ne hne_prev]
        calc
          y ⟨2 * (k + (j'.val + 1)) + 2, by omega⟩ =
              x₂ ⟨2 * (k + (j'.val + 1)) + 2, by omega⟩ := by
            simp only [y, Function.update_of_ne hne_i, Function.update_of_ne hne_t,
              Function.update_of_ne hne_prev]
          _ = x₂ ⟨2 * ((k + 1) + j'.val) + 2, by omega⟩ := by rw [hval]
          _ = x₁ ⟨2 * ((k + 1) + j'.val) + 2, by omega⟩ := hoff'
          _ = x ⟨2 * ((k + 1) + j'.val) + 2, by omega⟩ := hx₁_hi
          _ = x ⟨2 * (k + (j'.val + 1)) + 2, by omega⟩ := by rw [← hval]
    · have hy_head : readTargetSuffix m k (r + 1) h y 0 = (x wPrev ^^ x wT ^^ x wI) := by
        change y wT = _
        simp only [y, Function.update_of_ne hbc, Function.update_self]
      have hy_tail : (fun j : Fin (r + 2) ↦ readTargetSuffix m k (r + 1) h y j.succ) =
          readTargetSuffix m (k + 1) r (by omega) x₂ := by
        funext j
        have hne_prev : (⟨2 * (k + (j.val + 1)) + 1, by omega⟩ : Fin (2 * m)) ≠ wPrev := by
          intro heq; have := congrArg Fin.val heq; dsimp [wPrev] at this; omega
        have hne_t : (⟨2 * (k + (j.val + 1)) + 1, by omega⟩ : Fin (2 * m)) ≠ wT := by
          intro heq; have := congrArg Fin.val heq; dsimp [wT] at this; omega
        have hne_i : (⟨2 * (k + (j.val + 1)) + 1, by omega⟩ : Fin (2 * m)) ≠ wI := by
          intro heq; have := congrArg Fin.val heq; dsimp [wI] at this; omega
        have hval : (⟨2 * (k + (j.val + 1)) + 1, by omega⟩ : Fin (2 * m)) =
            ⟨2 * ((k + 1) + j.val) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [readTargetSuffix, Fin.val_succ, y, Function.update_of_ne hne_i,
          Function.update_of_ne hne_t, Function.update_of_ne hne_prev]
        rw [hval]
      have hx₁_tsuf : readTargetSuffix m (k + 1) r (by omega) x₁ =
          (fun j : Fin (r + 2) ↦ readTargetSuffix m k (r + 1) h x j.succ) := by
        funext j
        have hne_prev : (⟨2 * ((k + 1) + j.val) + 1, by omega⟩ : Fin (2 * m)) ≠ wPrev := by
          intro heq; have := congrArg Fin.val heq; dsimp [wPrev] at this; omega
        have hne_t : (⟨2 * ((k + 1) + j.val) + 1, by omega⟩ : Fin (2 * m)) ≠ wT := by
          intro heq; have := congrArg Fin.val heq; dsimp [wT] at this; omega
        have hne_i : (⟨2 * ((k + 1) + j.val) + 1, by omega⟩ : Fin (2 * m)) ≠ wI := by
          intro heq; have := congrArg Fin.val heq; dsimp [wI] at this; omega
        have hval : (⟨2 * ((k + 1) + j.val) + 1, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (k + (j.val + 1)) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [readTargetSuffix, Fin.val_succ, x₁, Function.update_of_ne hne_i,
          Function.update_of_ne hne_t, Function.update_of_ne hne_prev]
        rw [hval]
      have hx₁_osuf : readOffsetSuffix m (k + 1) r (by omega) x₁ =
          (fun j : Fin (r + 1) ↦ readOffsetSuffix m k (r + 1) h x j.succ) := by
        funext j
        have hne_prev : (⟨2 * ((k + 1) + j.val) + 2, by omega⟩ : Fin (2 * m)) ≠ wPrev := by
          intro heq; have := congrArg Fin.val heq; dsimp [wPrev] at this; omega
        have hne_t : (⟨2 * ((k + 1) + j.val) + 2, by omega⟩ : Fin (2 * m)) ≠ wT := by
          intro heq; have := congrArg Fin.val heq; dsimp [wT] at this; omega
        have hne_i : (⟨2 * ((k + 1) + j.val) + 2, by omega⟩ : Fin (2 * m)) ≠ wI := by
          intro heq; have := congrArg Fin.val heq; dsimp [wI] at this; omega
        have hval : (⟨2 * ((k + 1) + j.val) + 2, by omega⟩ : Fin (2 * m)) =
            ⟨2 * (k + (j.val + 1)) + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [readOffsetSuffix, Fin.val_succ, x₁, Function.update_of_ne hne_i,
          Function.update_of_ne hne_t, Function.update_of_ne hne_prev]
        rw [hval]
      have hx₁_carry : x₁ ⟨2 * (k + 1), by omega⟩ = boolMajority (x wPrev) (x wT) (x wI) := by
        have hval : (⟨2 * (k + 1), by omega⟩ : Fin (2 * m)) = wI := Fin.ext (by dsimp [wI]; omega)
        rw [hval]
        simp only [x₁, Function.update_self]
      have hfull := bool_fullAdder_nat (x wPrev) (x wT) (x wI)
      have hx_t0 : readTargetSuffix m k (r + 1) h x 0 = x wT := by simp [readTargetSuffix, wT]
      have hx_i0 : readOffsetSuffix m k (r + 1) h x 0 = x wI := by simp [readOffsetSuffix, wI]
      have hbt_t : bitsToNat (readTargetSuffix m k (r + 1) h x) =
          (x wT).toNat + 2 * bitsToNat (fun j ↦ readTargetSuffix m k (r + 1) h x j.succ) := by
        rw [bitsToNat, hx_t0]
      have hbt_i : bitsToNat (readOffsetSuffix m k (r + 1) h x) =
          (x wI).toNat + 2 * bitsToNat (fun j ↦ readOffsetSuffix m k (r + 1) h x j.succ) := by
        rw [bitsToNat, hx_i0]
      rw [bitsToNat, hy_head, hy_tail, hrec_sum, hx₁_tsuf, hx₁_osuf, hx₁_carry, hbt_t, hbt_i]
      set T_hi := bitsToNat (fun j : Fin (r + 2) ↦ readTargetSuffix m k (r + 1) h x j.succ)
      set I_hi := bitsToNat (fun j : Fin (r + 1) ↦ readOffsetSuffix m k (r + 1) h x j.succ)
      set sum0 := (x wPrev ^^ x wT ^^ x wI).toNat
      set cry0 := (boolMajority (x wPrev) (x wT) (x wI)).toNat
      have hsum0_lt : sum0 < 2 := by
        dsimp [sum0]; cases (x wPrev ^^ x wT ^^ x wI) <;> decide
      have hcomb :
          (x wT).toNat + 2 * T_hi + ((x wI).toNat + 2 * I_hi) + (x wPrev).toNat =
            sum0 + 2 * (T_hi + I_hi + cry0) := by
        omega
      rw [hcomb, show 2 ^ (r + 1 + 2) = 2 * 2 ^ (r + 2) by ring]
      have hmod (b Q M : ℕ) (hb : b < 2) (hM : 0 < M) :
          b + 2 * (Q % M) = (b + 2 * Q) % (2 * M) := by
        have hq : Q = M * (Q / M) + Q % M := (Nat.div_add_mod Q M).symm
        have hlt : b + 2 * (Q % M) < 2 * M := by
          have := Nat.mod_lt Q hM
          omega
        calc
          b + 2 * (Q % M) = (b + 2 * (Q % M)) % (2 * M) := (Nat.mod_eq_of_lt hlt).symm
          _ = (b + 2 * (Q % M) + 2 * M * (Q / M)) % (2 * M) := by
              rw [Nat.add_mul_mod_self_left]
          _ = (b + 2 * (M * (Q / M) + Q % M)) % (2 * M) := by congr 1; ring
          _ = (b + 2 * Q) % (2 * M) := by rw [← hq]
      exact hmod sum0 (T_hi + I_hi + cry0) (2 ^ (r + 2)) hsum0_lt (by positivity)

/-- **Main Cuccaro ripple-carry adder correctness theorem (`fig:add`, `main.tex:399-433`)**:
for every target register length `m ≥ 2`, carry-in bit `c_in`, target register `t : Fin m → Bool`,
and offset register `i : Fin (m - 1) → Bool`, evaluating `cuccaroAdderCircuit m hm` on
`|c_in, t, i⟩` produces a basis state `|y⟩` preserving `c_in` and `i` while mapping `t` to
`(t + i + c_in) mod 2^m`. -/
theorem cuccaroAdder_eval_ket (m : ℕ) (hm : 2 ≤ m) (c_in : Bool) (t : Fin m → Bool)
    (i : Fin (m - 1) → Bool) :
    ∃ t_out : Fin m → Bool,
      Circuit.eval (cuccaroAdderCircuit m hm) (ket (adderBasisState c_in t i)) =
        ket (adderBasisState c_in t_out i) ∧
      bitsToNat t_out = (bitsToNat t + bitsToNat i + c_in.toNat) % 2 ^ m := by
  have hm_eq : 0 + (m - 2) + 2 = m := by omega
  obtain ⟨y, heval, hlo, hoff, hsum⟩ :=
    eval_cuccaroCore_ket m (m - 2) 0 hm_eq (adderBasisState c_in t i)
  refine ⟨readTarget y, ?_, ?_⟩
  · have hy_eq : y = adderBasisState c_in (readTarget y) i := by
      funext w
      unfold adderBasisState
      split_ifs with hw0 hodd
      · have hwz : w = ⟨0, by omega⟩ := Fin.ext hw0
        rw [hwz, hlo ⟨0, by omega⟩ (by simp)]
        simp [adderBasisState]
      · simp only [readTarget]
        exact congrArg y (Fin.ext (by dsimp; omega))
      · have hw_pos : 0 < w.val := Nat.pos_of_ne_zero hw0
        have hw_even : w.val % 2 = 0 := by omega
        let j : Fin (m - 2 + 1) := ⟨w.val / 2 - 1, by omega⟩
        have hw_eq : w = ⟨2 * (0 + j.val) + 2, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hoff_w : y w = adderBasisState c_in t i w := by
          have hj_eq := hoff j
          rwa [← hw_eq] at hj_eq
        rw [hoff_w]
        unfold adderBasisState
        simp only [hw0, hodd, ↓reduceDIte]
    rw [cuccaroAdderCircuit, heval]
    exact congrArg ket hy_eq
  · have hbits_congr : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → Bool) (g : Fin b → Bool),
        (∀ (j : ℕ) (hj : j < a), f ⟨j, hj⟩ = g ⟨j, hab ▸ hj⟩) →
        bitsToNat f = bitsToNat g := by
      intro a b hab
      subst hab
      intro f g hfg
      congr 1
      funext j
      exact hfg j.val j.isLt
    have h1 : bitsToNat (readTarget y) = bitsToNat (readTargetSuffix m 0 (m - 2) hm_eq y) :=
      hbits_congr (by omega) _ _ (fun j hj ↦ by simp [readTarget, readTargetSuffix])
    have h2 : bitsToNat (readTargetSuffix m 0 (m - 2) hm_eq (adderBasisState c_in t i)) =
        bitsToNat t :=
      hbits_congr (by omega) _ _ (fun j hj ↦ by
        simp only [readTargetSuffix, adderBasisState]
        have hne0 : (2 * (0 + j) + 1) ≠ 0 := by omega
        have hodd : (2 * (0 + j) + 1) % 2 = 1 := by omega
        simp only [hne0, hodd, ↓reduceDIte]
        exact congrArg t (Fin.ext (by dsimp; omega)))
    have h3 : bitsToNat (readOffsetSuffix m 0 (m - 2) hm_eq (adderBasisState c_in t i)) =
        bitsToNat i :=
      hbits_congr (by omega) _ _ (fun j hj ↦ by
        simp only [readOffsetSuffix, adderBasisState]
        have hne0 : (2 * (0 + j) + 2) ≠ 0 := by omega
        have hnotodd : ¬ (2 * (0 + j) + 2) % 2 = 1 := by omega
        simp only [hne0, hnotodd, ↓reduceDIte]
        exact congrArg i (Fin.ext (by dsimp; omega)))
    have h4 : adderBasisState c_in t i ⟨2 * 0, by omega⟩ = c_in := by
      simp [adderBasisState]
    rw [h1, hsum, h2, h3, h4, show m - 2 + 2 = m by omega]

/-! ### Exact Toffoli Count `2m - 3`, Serial Depth, and 1000-Qubit Runtime (`main.tex:431, 489`) -/

/-- Number of 3-qubit Toffoli gates (arity-3 gates) in a quantum circuit. -/
def toffoliCount {n : ℕ} (C : Circuit n) : ℕ :=
  (C.filter fun g ↦ decide (g.arity = 3)).length

/-- `toffoliCount` is additive under circuit concatenation. -/
theorem toffoliCount_append {n : ℕ} (C D : Circuit n) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  simp [toffoliCount]

/-- Each `MAJ` subcircuit uses exactly 1 Toffoli gate (`main.tex:407`). -/
theorem toffoliCount_majOn {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    toffoliCount (majOn a b c hab hac hbc) = 1 := by
  simp [toffoliCount, majOn]

/-- Each `UMA` subcircuit uses exactly 1 Toffoli gate. -/
theorem toffoliCount_umaOn {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    toffoliCount (umaOn a b c hab hac hbc) = 1 := by
  simp [toffoliCount, umaOn]

/-- The central peak block uses exactly 1 Toffoli gate. -/
theorem toffoliCount_cuccaroPeak (m k : ℕ) (hk : 2 * k + 3 < 2 * m) :
    toffoliCount (cuccaroPeak m k hk) = 1 := by
  simp [toffoliCount, cuccaroPeak]

/-- Inductive Toffoli count of `cuccaroCore m k r h`: `2 * r + 1`. -/
private theorem toffoliCount_cuccaroCore (m : ℕ) :
    ∀ (r k : ℕ) (h : k + r + 2 = m), toffoliCount (cuccaroCore m k r h) = 2 * r + 1
  | 0, k, h => toffoliCount_cuccaroPeak m k (by omega)
  | r + 1, k, h => by
    rw [cuccaroCore, toffoliCount_append, toffoliCount_append, toffoliCount_majOn,
      toffoliCount_umaOn, toffoliCount_cuccaroCore m r (k + 1) (by omega)]
    omega

/-- **Exact Toffoli count of Cuccaro's ripple-carry adder (`fig:add`, `main.tex:431`)**:
for every target register length `m ≥ 2`, `cuccaroAdderCircuit m hm` contains exactly `2 * m - 3`
Toffoli gates. -/
theorem cuccaroAdder_toffoliCount (m : ℕ) (hm : 2 ≤ m) :
    toffoliCount (cuccaroAdderCircuit m hm) = 2 * m - 3 := by
  rw [cuccaroAdderCircuit, toffoliCount_cuccaroCore]
  omega

/-- At `m = 5` (explicitly drawn in `fig:add`, `main.tex:414-425`), the adder uses `7` Toffolis. -/
theorem cuccaroAdder_fig5_toffoliCount :
    toffoliCount (cuccaroAdderCircuit 5 (by decide)) = 7 := by
  rw [cuccaroAdder_toffoliCount]

/-- Ordered list of `(control₁, control₂, target)` wire triples of the Toffoli gates executed by
`cuccaroCore m k r h`. -/
def cuccaroToffoliTriples (m : ℕ) : (k r : ℕ) → k + r + 2 = m → List (ℕ × ℕ × ℕ)
  | k, 0, _ => [(2 * k, 2 * k + 1, 2 * k + 3)]
  | k, r + 1, h =>
    (2 * k, 2 * k + 1, 2 * k + 2) ::
      cuccaroToffoliTriples m (k + 1) r (by omega) ++
      [(2 * k, 2 * k + 1, 2 * k + 2)]

/-- Two consecutive Toffoli triples in `cuccaroCore` share a propagating carry wire (either the
target of the first equals the first control of the second, or the first control of the first
equals the target of the second). -/
def SharesCarryWire (t₁ t₂ : ℕ × ℕ × ℕ) : Prop :=
  t₁.2.2 = t₂.1 ∨ t₁.1 = t₂.2.2

/-- Every adjacent pair of Toffolis in `cuccaroCore` shares a carry wire, so the causal Toffoli
measurement depth equals the full Toffoli count `2 * m - 3` (`fig:add`, `main.tex:431`). -/
theorem cuccaroAdder_serial_carry_chain (m : ℕ) (hm : 2 ≤ m) :
    let triples := cuccaroToffoliTriples m 0 (m - 2) (by omega)
    triples.length = 2 * m - 3 ∧ triples.IsChain SharesCarryWire := by
  have hcore : ∀ (r k : ℕ) (h : k + r + 2 = m),
      let ts := cuccaroToffoliTriples m k r h
      ts.length = 2 * r + 1 ∧
      ts.IsChain SharesCarryWire ∧
      ts.head? = some (2 * k, 2 * k + 1, if r = 0 then 2 * k + 3 else 2 * k + 2) ∧
      ts.getLast? = some (2 * k, 2 * k + 1, if r = 0 then 2 * k + 3 else 2 * k + 2) := by
    intro r
    induction r with
    | zero =>
      intro k h
      refine ⟨by simp [cuccaroToffoliTriples], ?_, by simp [cuccaroToffoliTriples],
        by simp [cuccaroToffoliTriples]⟩
      simp [cuccaroToffoliTriples]
    | succ r ih =>
      intro k h
      obtain ⟨hlen, hch, hhead, hlast⟩ := ih (k + 1) (by omega)
      set mid := cuccaroToffoliTriples m (k + 1) r (by omega)
      have hne : mid ≠ [] := by
        intro hnil
        simp [hnil] at hlen
      cases hmid_eq : mid with
      | nil => exact absurd hmid_eq hne
      | cons a rest =>
        rw [hmid_eq] at hhead hlast hch hlen
        simp only [List.head?_cons, Option.some.injEq] at hhead
        have ha1 : a.1 = 2 * k + 2 := by rw [hhead]; dsimp; omega
        have hstep1 : SharesCarryWire (2 * k, 2 * k + 1, 2 * k + 2) a := Or.inl ha1.symm
        have hlast_eq : (a :: rest).getLast (List.cons_ne_nil a rest) =
            (2 * (k + 1), 2 * (k + 1) + 1, if r = 0 then 2 * (k + 1) + 3 else 2 * (k + 1) + 2) := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a rest), Option.some.injEq] at hlast
          exact hlast
        have hstep2 : SharesCarryWire ((a :: rest).getLast (List.cons_ne_nil a rest))
            (2 * k, 2 * k + 1, 2 * k + 2) := by
          rw [hlast_eq]
          exact Or.inr (by dsimp; omega)
        have hchain_append : ((a :: rest) ++ [(2 * k, 2 * k + 1, 2 * k + 2)]).IsChain
            SharesCarryWire := by
          rw [List.isChain_append]
          refine ⟨hch, List.isChain_singleton _, ?_⟩
          intro x hx y hy
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a rest), Option.mem_def,
            Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, ← hy]
          exact hstep2
        refine ⟨?_, ?_, ?_, ?_⟩
        · change ((2 * k, 2 * k + 1, 2 * k + 2) ::
            (mid ++ [(2 * k, 2 * k + 1, 2 * k + 2)])).length = 2 * (r + 1) + 1
          rw [hmid_eq, List.length_cons, List.length_append, List.length_singleton, hlen]
          omega
        · change ((2 * k, 2 * k + 1, 2 * k + 2) ::
            (mid ++ [(2 * k, 2 * k + 1, 2 * k + 2)])).IsChain SharesCarryWire
          rw [hmid_eq, List.cons_append, List.isChain_cons_cons]
          exact ⟨hstep1, by simpa [List.cons_append] using hchain_append⟩
        · simp [cuccaroToffoliTriples]
        · change ((2 * k, 2 * k + 1, 2 * k + 2) ::
            (mid ++ [(2 * k, 2 * k + 1, 2 * k + 2)])).getLast? =
              some (2 * k, 2 * k + 1, 2 * k + 2)
          rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
  obtain ⟨hlen, hch, _, _⟩ := hcore (m - 2) 0 (by omega)
  exact ⟨by omega, hch⟩

/-- Reaction-limited execution time of an `m`-bit Cuccaro ripple-carry addition:
`(2m - 3) * tReact` (`main.tex:431, 488-489`). -/
def reactionLimitedAdditionTime (m : ℕ) (tReact : ℝ) : ℝ :=
  (2 * m - 3 : ℕ) * tReact

/-- At `tReact = 10 μs` (100 kHz carry propagation), adding two 1000-qubit registers takes
`19.97 ms` (`≈ 20 ms`, `main.tex:488-489`). -/
theorem cuccaroAdder_1000_time :
    reactionLimitedAdditionTime 1000 paperReactionTime = 1997 / 100000 ∧
      (199 / 10000 : ℝ) < reactionLimitedAdditionTime 1000 paperReactionTime ∧
      reactionLimitedAdditionTime 1000 paperReactionTime < 2 / 100 := by
  rw [reactionLimitedAdditionTime, paperReactionTime_eq]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_1905_08916
