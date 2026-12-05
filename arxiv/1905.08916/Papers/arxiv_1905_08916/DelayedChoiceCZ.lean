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
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Register
public import Cslib.Probability.PMF
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compact Delayed-Choice CZ Gate

Formalizes Section 2 (`sec:delayed-cz`, `fig:delayed-choice-cz`, `main.tex:170-215`) and the
4× routing-qubit reduction claim in the Abstract (`main.tex:68`) of Craig Gidney and
Austin G. Fowler, *"Flexible layout of surface code computations using AutoCCZ states"*
(`arXiv:1905.08916`).

Two routing qubits are prepared in `|CZ⟩ = CZ |+⟩^{⊗ 2}` and entangled with two data qubits via
`CNOT(0 → 2)` and `CNOT(1 → 3)`. Later, a classical choice `applyCZ : Bool` selects the
measurement basis on the two routing qubits: measuring in the `Z` basis (`applyCZ = true`, no
Hadamards) activates `CZ` on the data qubits, while measuring in the `X` basis (`applyCZ = false`,
Hadamard on both routing qubits) skips `CZ` and acts as the identity. In both branches every
measurement outcome `m : Fin 2 → Bool` occurs uniformly with probability `1/4`, and a purely
classical Pauli-`Z` frame update (`Z_0^{m 1} Z_1^{m 0}` when `applyCZ = true`,
`Z_0^{m 0} Z_1^{m 1}` when `applyCZ = false`) restores the exact target state up to the global
sign `(-1)^{m 0 ∧ m 1}` (and identically on pure density matrices).

## Main definitions

* `Papers.arxiv_1905_08916.delayedChoiceCZCircuit`: the 4-qubit delayed-choice `CZ` circuit
  (`fig:delayed-choice-cz`, `main.tex:213`).
* `Papers.arxiv_1905_08916.delayedChoiceCZState`: the pre-measurement bipartite state of the
  routing and data registers.
* `Papers.arxiv_1905_08916.delayedChoiceCZFixup`: the classical Pauli-`Z` frame correction.
* `Papers.arxiv_1905_08916.delayedChoiceCZEntangledState`: the protocol acting on data qubits
  entangled with an arbitrary finite reference register `ι`.
* `Papers.arxiv_1905_08916.fowlerDelayedCZRoutingQubits`, `delayedChoiceCZRoutingQubits`:
  routing-qubit counts comparing Fowler (2012) and this construction.

## Main results

* `Papers.arxiv_1905_08916.delayedChoiceCZ_measure_uniform`: the routing-qubit measurement
  distribution is uniform on `Fin 2 → Bool`, independently of the input state `ψ`.
* `Papers.arxiv_1905_08916.delayedChoiceCZ_postMeasure`,
  `Papers.arxiv_1905_08916.delayedChoiceCZ_pureState`: exact pure-state and density-matrix
  correctness of both `applyCZ = true` (`CZ`) and `applyCZ = false` (`I`).
* `Papers.arxiv_1905_08916.delayedChoiceCZ_entangled`: full channel correctness when the two
  data qubits are entangled with an arbitrary finite reference register `ι`.
* `Papers.arxiv_1905_08916.fowler_vs_delayedChoiceCZ_factor_four`: exact 4× routing-qubit
  reduction (`8 = 4 * 2`, `main.tex:68, 183-184`).
-/

public section

namespace Papers.arxiv_1905_08916

open Cslib.Quantum Matrix Finset

/-! ### Register Split and Circuit Construction (`fig:delayed-choice-cz`, `main.tex:213`) -/

/-- Equivalence splitting 4 qubits into `(routing qubits (2, 3), data qubits (0, 1))`. -/
def splitRoutingData2 : (Fin 4 → Bool) ≃ (Fin 2 → Bool) × (Fin 2 → Bool) where
  toFun x := (![x 2, x 3], ![x 0, x 1])
  invFun p := ![p.2 0, p.2 1, p.1 0, p.1 1]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    ext i <;> fin_cases i <;> rfl

/-- Initial 4-qubit state: arbitrary data state `ψ` on wires `(0, 1)` tensored with `|CZ⟩` on
routing wires `(2, 3)` (`fig:delayed-choice-cz`, Quirk col 0). -/
noncomputable def delayedChoiceCZInput (ψ : Qubits 2) : Qubits 4 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ splitRoutingData2.symm (prodState czState ψ)

/-- Amplitude of `delayedChoiceCZInput ψ` at any 4-bit string `y`. -/
theorem delayedChoiceCZInput_apply (ψ : Qubits 2) (y : Fin 4 → Bool) :
    (delayedChoiceCZInput ψ).ofLp y =
      (1 / 2 : ℂ) * phaseSign (y 2 && y 3) * ψ.ofLp ![y 0, y 1] := by
  change (prodState czState ψ).ofLp (splitRoutingData2 y) = _
  rw [prodState_apply, splitRoutingData2]
  simp only [Equiv.coe_fn_mk, czState_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- `delayedChoiceCZInput` preserves norms. -/
theorem norm_delayedChoiceCZInput (ψ : Qubits 2) : ‖delayedChoiceCZInput ψ‖ = ‖ψ‖ := by
  rw [delayedChoiceCZInput, LinearIsometryEquiv.norm_map, norm_prodState, norm_czState, one_mul]

/-- Entangling CNOT layer `CNOT(0 → 2)`, `CNOT(1 → 3)` (`fig:delayed-choice-cz`, Quirk cols 3–4). -/
noncomputable def delayedChoiceCZEntangle : Circuit 4 :=
  [placedGate2 Gate.cnot 0 2 (by decide),
   placedGate2 Gate.cnot 1 3 (by decide)]

/-- Adaptive measurement-basis layer: `H ⊗ H` on routing wires `(2, 3)` when `applyCZ = false`
(X-basis skips `CZ`), and identity when `applyCZ = true` (Z-basis activates `CZ`,
`fig:delayed-choice-cz`, Quirk col 6). -/
noncomputable def delayedChoiceCZBasis (applyCZ : Bool) : Circuit 4 :=
  if applyCZ then [] else [placedGate1 Gate.hadamard 2, placedGate1 Gate.hadamard 3]

/-- Full 4-qubit delayed-choice `CZ` circuit prior to measuring routing wires `(2, 3)`
(`fig:delayed-choice-cz`, `main.tex:213`). -/
noncomputable def delayedChoiceCZCircuit (applyCZ : Bool) : Circuit 4 :=
  delayedChoiceCZEntangle ++ delayedChoiceCZBasis applyCZ

/-- Pre-measurement bipartite state of the delayed-choice `CZ` protocol, indexed by
`(routing outcome m : Fin 2 → Bool, data bits x : Fin 2 → Bool)`. -/
noncomputable def delayedChoiceCZState (applyCZ : Bool) (ψ : Qubits 2) :
    EuclideanSpace ℂ ((Fin 2 → Bool) × (Fin 2 → Bool)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ splitRoutingData2
    (Circuit.eval (delayedChoiceCZCircuit applyCZ) (delayedChoiceCZInput ψ))

/-- `delayedChoiceCZState` preserves norms. -/
theorem norm_delayedChoiceCZState (applyCZ : Bool) (ψ : Qubits 2) :
    ‖delayedChoiceCZState applyCZ ψ‖ = ‖ψ‖ := by
  rw [delayedChoiceCZState, LinearIsometryEquiv.norm_map, Circuit.norm_eval,
    norm_delayedChoiceCZInput]

/-- Amplitude of the entangling stage `CNOT(0 → 2), CNOT(1 → 3)` on `delayedChoiceCZInput ψ`. -/
private theorem eval_delayedChoiceCZEntangle_apply (ψ : Qubits 2) (y : Fin 4 → Bool) :
    (Circuit.eval delayedChoiceCZEntangle (delayedChoiceCZInput ψ)).ofLp y =
      (1 / 2 : ℂ) * phaseSign ((y 2 ^^ y 0) && (y 3 ^^ y 1)) * ψ.ofLp ![y 0, y 1] := by
  rw [delayedChoiceCZEntangle, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_placedCNOT_apply, eval_placedCNOT_apply, delayedChoiceCZInput_apply]
  have h0 : Function.update (Function.update y 3 (y 3 ^^ y 1)) 2
      (Function.update y 3 (y 3 ^^ y 1) 2 ^^ Function.update y 3 (y 3 ^^ y 1) 0) 0 = y 0 := by
    simp
  have h1 : Function.update (Function.update y 3 (y 3 ^^ y 1)) 2
      (Function.update y 3 (y 3 ^^ y 1) 2 ^^ Function.update y 3 (y 3 ^^ y 1) 0) 1 = y 1 := by
    simp
  have h2 : Function.update (Function.update y 3 (y 3 ^^ y 1)) 2
      (Function.update y 3 (y 3 ^^ y 1) 2 ^^ Function.update y 3 (y 3 ^^ y 1) 0) 2 =
      (y 2 ^^ y 0) := by
    simp
  have h3 : Function.update (Function.update y 3 (y 3 ^^ y 1)) 2
      (Function.update y 3 (y 3 ^^ y 1) 2 ^^ Function.update y 3 (y 3 ^^ y 1) 0) 3 =
      (y 3 ^^ y 1) := by
    simp
  rw [h0, h1, h2, h3]

/-- Core 2-bit Hadamard sum identity underlying the delayed-choice `CZ` X-basis branch:
`∑_{q₀, q₁} (-1)^{(q₀ ⊕ x₀)(q₁ ⊕ x₁) ⊕ q₀ m₀ ⊕ q₁ m₁} = 2 (-1)^{m₀ m₁ ⊕ x₀ m₀ ⊕ x₁ m₁}`. -/
private theorem delayedChoiceCZ_hadamard_sum (x₀ x₁ m₀ m₁ : Bool) :
    ((1 / 2 : ℂ) *
      (phaseSign ((false ^^ x₀) && (false ^^ x₁)) +
       phaseSign m₁ * phaseSign ((false ^^ x₀) && (true ^^ x₁)) +
       phaseSign m₀ *
         (phaseSign ((true ^^ x₀) && (false ^^ x₁)) +
          phaseSign m₁ * phaseSign ((true ^^ x₀) && (true ^^ x₁))))) =
      phaseSign ((m₀ && m₁) ^^ (m₀ && x₀) ^^ (m₁ && x₁)) := by
  cases x₀ <;> cases x₁ <;> cases m₀ <;> cases m₁ <;> simp <;> norm_num

/-- Closed-form pre-measurement amplitudes of `delayedChoiceCZState applyCZ ψ`. -/
theorem delayedChoiceCZState_apply (applyCZ : Bool) (ψ : Qubits 2) (m x : Fin 2 → Bool) :
    (delayedChoiceCZState applyCZ ψ).ofLp (m, x) =
      (1 / 2 : ℂ) *
        (if applyCZ then phaseSign ((m 0 ^^ x 0) && (m 1 ^^ x 1))
         else phaseSign ((m 0 && m 1) ^^ (m 0 && x 0) ^^ (m 1 && x 1))) *
        ψ.ofLp x := by
  have hxvec : ![x 0, x 1] = x := by
    funext i; fin_cases i <;> rfl
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  change (Circuit.eval (delayedChoiceCZCircuit applyCZ) (delayedChoiceCZInput ψ)).ofLp
    (splitRoutingData2.symm (m, x)) = _
  rw [delayedChoiceCZCircuit, Circuit.eval_append]
  cases applyCZ
  · simp only [Bool.false_eq_true, ↓reduceIte, delayedChoiceCZBasis, Circuit.eval_cons,
      Circuit.eval_nil]
    rw [eval_placedHadamard_apply, eval_placedHadamard_apply, eval_placedHadamard_apply,
      eval_delayedChoiceCZEntangle_apply, eval_delayedChoiceCZEntangle_apply,
      eval_delayedChoiceCZEntangle_apply, eval_delayedChoiceCZEntangle_apply]
    have hinv : splitRoutingData2.symm (m, x) = ![x 0, x 1, m 0, m 1] := rfl
    rw [hinv]
    simp only [Function.update_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ↓reduceIte, Fin.reduceEq, hxvec]
    have hfactor :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((1 / 2 : ℂ) * phaseSign ((false ^^ x 0) && (false ^^ x 1)) * ψ.ofLp x +
                phaseSign (m 0) *
                  ((1 / 2 : ℂ) * phaseSign ((true ^^ x 0) && (false ^^ x 1)) * ψ.ofLp x)) +
            phaseSign (m 1) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((1 / 2 : ℂ) * phaseSign ((false ^^ x 0) && (true ^^ x 1)) * ψ.ofLp x +
                  phaseSign (m 0) *
                    ((1 / 2 : ℂ) * phaseSign ((true ^^ x 0) && (true ^^ x 1)) * ψ.ofLp x)))) =
        (1 / 2 : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (phaseSign ((false ^^ x 0) && (false ^^ x 1)) +
              phaseSign (m 1) * phaseSign ((false ^^ x 0) && (true ^^ x 1)) +
              phaseSign (m 0) *
                (phaseSign ((true ^^ x 0) && (false ^^ x 1)) +
                  phaseSign (m 1) * phaseSign ((true ^^ x 0) && (true ^^ x 1))))) *
          ψ.ofLp x := by
      ring
    rw [hfactor, hs2, delayedChoiceCZ_hadamard_sum]
  · simp only [↓reduceIte, delayedChoiceCZBasis, Circuit.eval_nil]
    rw [eval_delayedChoiceCZEntangle_apply]
    have hinv : splitRoutingData2.symm (m, x) = ![x 0, x 1, m 0, m 1] := rfl
    rw [hinv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hxvec]

/-! ### Classical Pauli-Z Frame Fixup and Exact Protocol Correctness -/

/-- Classical Pauli-`Z` frame update for the delayed-choice `CZ` (`fig:delayed-choice-cz`, Quirk
cols 8–10): `Z_0^{m 1} Z_1^{m 0}` when `applyCZ = true` (swapped via `<<2`), and
`Z_0^{m 0} Z_1^{m 1}` when `applyCZ = false`. -/
noncomputable def delayedChoiceCZFixup (applyCZ : Bool) (m : Fin 2 → Bool) : Gate 2 :=
  if applyCZ then pauliZFrame ![m 1, m 0] else pauliZFrame ![m 0, m 1]

/-- Applying the classical Pauli-`Z` frame update to the unnormalized post-measurement state yields
`½ (-1)^{m 0 ∧ m 1} (CZ ψ)` when `applyCZ = true` and `½ (-1)^{m 0 ∧ m 1} ψ` when
`applyCZ = false`. -/
theorem delayedChoiceCZ_condState (applyCZ : Bool) (ψ : Qubits 2) (m : Fin 2 → Bool) :
    unitaryEquiv (delayedChoiceCZFixup applyCZ m)
        (condState m (delayedChoiceCZState applyCZ ψ)) =
      ((1 / 2 : ℂ) * phaseSign (m 0 && m 1)) •
        (if applyCZ then unitaryEquiv czGate ψ else ψ) := by
  ext x
  cases applyCZ
  · simp only [delayedChoiceCZFixup, Bool.false_eq_true, ↓reduceIte,
      unitaryEquiv_pauliZFrame_apply, condState_apply, delayedChoiceCZState_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, boolDot_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    cases m 0 <;> cases m 1 <;> cases x 0 <;> cases x 1 <;> simp
  · simp only [delayedChoiceCZFixup, ↓reduceIte, unitaryEquiv_pauliZFrame_apply,
      condState_apply, delayedChoiceCZState_apply, unitaryEquiv_czGate_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, boolDot_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    cases m 0 <;> cases m 1 <;> cases x 0 <;> cases x 1 <;> simp

/-- Every routing-qubit measurement outcome has conditional norm `‖ψ‖ / 2`. -/
theorem norm_condState_delayedChoiceCZState (applyCZ : Bool) (ψ : Qubits 2) (m : Fin 2 → Bool) :
    ‖condState m (delayedChoiceCZState applyCZ ψ)‖ = ‖ψ‖ / 2 := by
  have h := congrArg norm (delayedChoiceCZ_condState applyCZ ψ m)
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, norm_phaseSign, mul_one,
    norm_div, norm_one, RCLike.norm_ofNat] at h
  cases applyCZ
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    linarith
  · simp only [↓reduceIte, LinearIsometryEquiv.norm_map] at h
    linarith

/-- Measuring the two routing qubits of a unit input state yields the uniform distribution on
`Fin 2 → Bool` (each outcome has probability `1/4`), leaking no information about `ψ`. -/
theorem delayedChoiceCZ_measure_uniform (applyCZ : Bool) (ψ : Qubits 2) (hψ : ‖ψ‖ = 1) :
    (measure (delayedChoiceCZState applyCZ ψ)
        ((norm_delayedChoiceCZState applyCZ ψ).trans hψ)).map Prod.fst =
      Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool) := by
  ext m
  rw [measure_map_fst_apply _ ((norm_delayedChoiceCZState applyCZ ψ).trans hψ),
    norm_condState_delayedChoiceCZState, hψ,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [show ((1 : ℝ) / 2) ^ 2 = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **Delayed-choice CZ post-measurement correctness (`fig:delayed-choice-cz`, `main.tex:184`)**:
for every unit 2-qubit state `ψ`, classical choice `applyCZ`, and routing measurement outcome `m`,
applying the Pauli-`Z` frame update `delayedChoiceCZFixup applyCZ m` produces `CZ ψ` (if
`applyCZ = true`) or `ψ` (if `applyCZ = false`) up to the global sign `(-1)^{m 0 ∧ m 1}`. -/
theorem delayedChoiceCZ_postMeasure (applyCZ : Bool) (ψ : Qubits 2) (hψ : ‖ψ‖ = 1)
    (m : Fin 2 → Bool) :
    unitaryEquiv (delayedChoiceCZFixup applyCZ m)
        (postMeasure m (delayedChoiceCZState applyCZ ψ)) =
      phaseSign (m 0 && m 1) • (if applyCZ then unitaryEquiv czGate ψ else ψ) := by
  rw [postMeasure_def, LinearIsometryEquiv.map_smul, delayedChoiceCZ_condState,
    norm_condState_delayedChoiceCZState, hψ, smul_smul]
  congr 1
  push_cast
  ring

/-- **Exact density-matrix correctness of delayed-choice CZ**: the global `±1` phase cancels in
`Cslib.Quantum.pureState`, so the corrected post-measurement state equals `|CZ ψ⟩⟨CZ ψ|` (when
`applyCZ = true`) or `|ψ⟩⟨ψ|` (when `applyCZ = false`) on every outcome `m`. -/
theorem delayedChoiceCZ_pureState (applyCZ : Bool) (ψ : Qubits 2) (hψ : ‖ψ‖ = 1)
    (m : Fin 2 → Bool) :
    pureState (unitaryEquiv (delayedChoiceCZFixup applyCZ m)
        (postMeasure m (delayedChoiceCZState applyCZ ψ))) =
      pureState (if applyCZ then unitaryEquiv czGate ψ else ψ) := by
  rw [delayedChoiceCZ_postMeasure applyCZ ψ hψ m, pureState_smul_phaseSign]

/-! ### Entangled Reference-Register Correctness -/

section Entangled

variable {ι : Type*}

/-- Bipartite pre-measurement state of delayed-choice `CZ` when the two data qubits are entangled
with an arbitrary finite reference register `ι`. -/
noncomputable def delayedChoiceCZEntangledState (applyCZ : Bool)
    (Ψ : EuclideanSpace ℂ (ι × (Fin 2 → Bool))) :
    EuclideanSpace ℂ ((Fin 2 → Bool) × (ι × (Fin 2 → Bool))) :=
  WithLp.toLp 2 fun p ↦
    (delayedChoiceCZState applyCZ (WithLp.toLp 2 fun x ↦ Ψ.ofLp (p.2.1, x))).ofLp (p.1, p.2.2)

/-- Closed-form amplitude of `delayedChoiceCZEntangledState`. -/
theorem delayedChoiceCZEntangledState_apply (applyCZ : Bool)
    (Ψ : EuclideanSpace ℂ (ι × (Fin 2 → Bool))) (m : Fin 2 → Bool) (r : ι) (x : Fin 2 → Bool) :
    (delayedChoiceCZEntangledState applyCZ Ψ).ofLp (m, (r, x)) =
      (1 / 2 : ℂ) *
        (if applyCZ then phaseSign ((m 0 ^^ x 0) && (m 1 ^^ x 1))
         else phaseSign ((m 0 && m 1) ^^ (m 0 && x 0) ^^ (m 1 && x 1))) *
        Ψ.ofLp (r, x) :=
  delayedChoiceCZState_apply applyCZ (WithLp.toLp 2 fun y ↦ Ψ.ofLp (r, y)) m x

/-- Acting as `I_ι ⊗ delayedChoiceCZFixup applyCZ m` on the conditional state recovers
`½ (-1)^{m 0 ∧ m 1} (I_ι ⊗ CZ) Ψ` (if `applyCZ`) or `½ (-1)^{m 0 ∧ m 1} Ψ` (otherwise). -/
theorem delayedChoiceCZEntangled_condState [Fintype ι] [DecidableEq ι] (applyCZ : Bool)
    (Ψ : EuclideanSpace ℂ (ι × (Fin 2 → Bool))) (m : Fin 2 → Bool) :
    unitaryEquiv (onSecond (delayedChoiceCZFixup applyCZ m))
        (condState m (delayedChoiceCZEntangledState applyCZ Ψ)) =
      ((1 / 2 : ℂ) * phaseSign (m 0 && m 1)) •
        (if applyCZ then unitaryEquiv (onSecond czGate) Ψ else Ψ) := by
  ext ⟨r, x⟩
  rw [unitaryEquiv_apply, coe_onSecond, one_kronecker_mulVec_apply]
  dsimp only
  have hcond_eq :
      (WithLp.toLp 2 fun k ↦
          ((condState m) (delayedChoiceCZEntangledState applyCZ Ψ)).ofLp (r, k)) =
        condState m (delayedChoiceCZState applyCZ (WithLp.toLp 2 fun y ↦ Ψ.ofLp (r, y))) := by
    ext k
    simp only [condState_apply]
    rfl
  have hfix : ∀ v : (Fin 2 → Bool) → ℂ,
      ((delayedChoiceCZFixup applyCZ m : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *ᵥ v) x =
        (unitaryEquiv (delayedChoiceCZFixup applyCZ m) (WithLp.toLp 2 v)).ofLp x :=
    fun _ ↦ rfl
  have hcz : ∀ v : (Fin 2 → Bool) → ℂ,
      ((czGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *ᵥ v) x =
        (unitaryEquiv czGate (WithLp.toLp 2 v)).ofLp x :=
    fun _ ↦ rfl
  have hslice := congrArg (fun u : Qubits 2 ↦ u.ofLp x)
    (delayedChoiceCZ_condState applyCZ (WithLp.toLp 2 fun y ↦ Ψ.ofLp (r, y)) m)
  rw [hfix, hcond_eq]
  cases applyCZ
  · simp only [Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      at hslice ⊢
    exact hslice
  · simp only [↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      unitaryEquiv_apply, coe_onSecond, one_kronecker_mulVec_apply] at hslice ⊢
    rw [hcz]
    exact hslice

/-- Every outcome `m` of entangled delayed-choice `CZ` has conditional norm `‖Ψ‖ / 2`. -/
theorem norm_condState_delayedChoiceCZEntangledState [Fintype ι] (applyCZ : Bool)
    (Ψ : EuclideanSpace ℂ (ι × (Fin 2 → Bool))) (m : Fin 2 → Bool) :
    ‖condState m (delayedChoiceCZEntangledState applyCZ Ψ)‖ = ‖Ψ‖ / 2 := by
  classical
  have h := congrArg norm (delayedChoiceCZEntangled_condState applyCZ Ψ m)
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, norm_phaseSign, mul_one,
    norm_div, norm_one, RCLike.norm_ofNat] at h
  cases applyCZ
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    linarith
  · simp only [↓reduceIte, LinearIsometryEquiv.norm_map] at h
    linarith

/-- `delayedChoiceCZEntangledState` preserves norms. -/
theorem norm_delayedChoiceCZEntangledState [Fintype ι] (applyCZ : Bool)
    (Ψ : EuclideanSpace ℂ (ι × (Fin 2 → Bool))) :
    ‖delayedChoiceCZEntangledState applyCZ Ψ‖ = ‖Ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  have hterm (m : Fin 2 → Bool) :
      ∑ k : ι × (Fin 2 → Bool), ‖(delayedChoiceCZEntangledState applyCZ Ψ).ofLp (m, k)‖ ^ 2 =
        ‖Ψ‖ ^ 2 / 4 := by
    have hnorm := norm_condState_delayedChoiceCZEntangledState applyCZ Ψ m
    have hsq : ‖condState m (delayedChoiceCZEntangledState applyCZ Ψ)‖ ^ 2 = ‖Ψ‖ ^ 2 / 4 := by
      rw [hnorm]; ring
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [condState_apply] using hsq
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Entangled-register delayed-choice CZ theorem (`sec:delayed-cz`, `fig:delayed-choice-cz`)**:
for any unit bipartite state `Ψ ∈ ℂ^{ι × {0,1}²}` and classical choice `applyCZ`, the routing-qubit
measurement is uniformly distributed on `Fin 2 → Bool` and the Pauli-`Z`-corrected post-measurement
state equals `(I_ι ⊗ CZ) Ψ` (if `applyCZ`) or `Ψ` (otherwise) up to the global sign
`(-1)^{m 0 ∧ m 1}` (and identically on pure density matrices). -/
theorem delayedChoiceCZ_entangled [Fintype ι] [DecidableEq ι] (applyCZ : Bool)
    (Ψ : EuclideanSpace ℂ (ι × (Fin 2 → Bool))) (hΨ : ‖Ψ‖ = 1) :
    (measure (delayedChoiceCZEntangledState applyCZ Ψ)
        ((norm_delayedChoiceCZEntangledState applyCZ Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool) ∧
      ∀ m : Fin 2 → Bool,
        pureState (unitaryEquiv (onSecond (delayedChoiceCZFixup applyCZ m))
            (postMeasure m (delayedChoiceCZEntangledState applyCZ Ψ))) =
          pureState (if applyCZ then unitaryEquiv (onSecond czGate) Ψ else Ψ) := by
  constructor
  · ext m
    rw [measure_map_fst_apply _ ((norm_delayedChoiceCZEntangledState applyCZ Ψ).trans hΨ),
      norm_condState_delayedChoiceCZEntangledState, hΨ,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    rw [show ((1 : ℝ) / 2) ^ 2 = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · intro m
    have hpost :
        unitaryEquiv (onSecond (delayedChoiceCZFixup applyCZ m))
            (postMeasure m (delayedChoiceCZEntangledState applyCZ Ψ)) =
          phaseSign (m 0 && m 1) •
            (if applyCZ then unitaryEquiv (onSecond czGate) Ψ else Ψ) := by
      rw [postMeasure_def, LinearIsometryEquiv.map_smul, delayedChoiceCZEntangled_condState,
        norm_condState_delayedChoiceCZEntangledState, hΨ, smul_smul]
      congr 1
      push_cast
      ring
    rw [hpost, pureState_smul_phaseSign]

end Entangled

/-! ### Routing-Qubit Reduction vs. Fowler (2012) (`main.tex:68, 174, 183-184`) -/

/-- Routing qubits produced by each (de)multiplexer in Fowler's selective routing construction
(`main.tex:174`). -/
def fowlerMuxRoutingQubits : ℕ :=
  2

/-- Routing qubits required per delayed-choice `CZ` using Fowler's multiplexer/demultiplexer pair
on both qubits of the `CZ`: `2` data qubits × `2` switches (mux + demux) × `2` routing qubits
(`main.tex:183`). -/
def fowlerDelayedCZRoutingQubits : ℕ :=
  2 * 2 * fowlerMuxRoutingQubits

/-- Routing qubits required per delayed-choice `CZ` in the compact construction of
`fig:delayed-choice-cz` (`main.tex:184`). -/
def delayedChoiceCZRoutingQubits : ℕ :=
  2

/-- The compact delayed-choice `CZ` reduces the routing-qubit spacetime volume by a factor of `4`
compared to Fowler's selective-routing multiplexer construction (`main.tex:68, 183-184`). -/
theorem fowler_vs_delayedChoiceCZ_factor_four :
    fowlerDelayedCZRoutingQubits = 4 * delayedChoiceCZRoutingQubits := by
  decide

end Papers.arxiv_1905_08916
