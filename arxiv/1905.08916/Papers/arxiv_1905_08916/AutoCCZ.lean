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
# The AutoCCZ Magic State, Self-Correcting CCZ Teleportation, and Toffoli Realization

Formalizes Section 3 (`sec:auto-ccz`, `fig:auto-ccz-circuit`, `fig:auto-ccz-fixup-lattice`,
`fig:toffoli-from-ccz`, `main.tex:218-285`) and the `|CCZ⟩` teleportation statements in Section 4
(`main.tex:291-293`) of Craig Gidney and Austin G. Fowler, *"Flexible layout of surface code
computations using AutoCCZ states"* (`arXiv:1905.08916`).

We first verify standard `|CCZ⟩` gate teleportation (`standardCCZTeleport_correct`), proving that
measuring the three ancilla qubits uniformly yields `1/8` per outcome `m : Fin 3 → Bool` and
requires up to three adaptive `CZ` fixup gates `CZ_{1,2}^{m 0} CZ_{0,2}^{m 1} CZ_{0,1}^{m 2}` plus
Pauli-`Z` corrections (`main.tex:182, 221`).

We then construct the 9-qubit **AutoCCZ state** (`autoCCZPrepCircuit`, `autoCCZState`) from the
explicit Quirk circuit in `fig:auto-ccz-circuit` (`main.tex:248`): a `CCZ` gate on the three CCZ
wires `(0, 3, 6)` combined with a 9-cycle of `CZ` gates `(0–1–2–3–4–5–6–7–8–0)` embedding three
delayed-choice `CZ` pairs (6 routing qubits total, `main.tex:236, 260`). Consuming `autoCCZState`
via three parity `CNOT`s, adaptive `X`/`Z` routing-qubit measurements determined by the cyclic
permutation `(m 2, m 0, m 1)`, and a purely classical Pauli-`Z` frame update (`autoCCZPauliFrame`)
implements `CCZ` with **zero quantum `CZ` fixups** on every one of the 512 measurement outcomes
(both on arbitrary unit 3-qubit states and on states entangled with an arbitrary finite reference
register `ι`). Conjugating the target qubit by Hadamard implements `Cslib.Quantum.Gate.toffoli`
(`toffoli_from_autoCCZ`, `fig:toffoli-from-ccz`, `main.tex:265-273, 293`).

## Main definitions

* `Papers.arxiv_1905_08916.standardCCZState`, `standardCCZFixup`: standard 6-qubit `|CCZ⟩` gate
  teleportation requiring up to three adaptive `CZ` fixups.
* `Papers.arxiv_1905_08916.autoCCZPrepCircuit`, `autoCCZState`: the 9-qubit AutoCCZ state
  prepared by `CCZ(0,3,6)` and a 9-cycle of `CZ` gates (`fig:auto-ccz-circuit`, `main.tex:248`).
* `Papers.arxiv_1905_08916.autoCCZEntangle`, `autoCCZRoutingBasis`, `autoCCZFullState`: the
  two-stage adaptive measurement protocol consuming an AutoCCZ state.
* `Papers.arxiv_1905_08916.autoCCZPauliFrame`: the purely classical Pauli-`Z` frame update
  (Quirk cols 16–27).

## Main results

* `Papers.arxiv_1905_08916.standardCCZTeleport_correct`: exact standard `CCZ` teleportation with
  explicit 3-`CZ` + Pauli-`Z` fixup.
* `Papers.arxiv_1905_08916.autoCCZ_measure_uniform`: all 512 measurement outcomes `(m, r)` occur
  uniformly with probability `1/512`, independently of the input state `ψ`.
* `Papers.arxiv_1905_08916.autoCCZ_postMeasure`, `autoCCZ_pureState`: exact pure-state and
  density-matrix correctness of AutoCCZ gate teleportation using only classical Pauli-`Z` frame
  updates.
* `Papers.arxiv_1905_08916.autoCCZ_entangled`: full channel correctness of AutoCCZ teleportation
  on any state entangled with a finite reference register `ι`.
* `Papers.arxiv_1905_08916.toffoli_from_autoCCZ`: realizing `Cslib.Quantum.Gate.toffoli` by
  consuming one AutoCCZ state (`fig:toffoli-from-ccz`, `main.tex:232, 293`).
-/

public section

namespace Papers.arxiv_1905_08916

open Cslib.Quantum Matrix Finset

/-! ### Standard `|CCZ⟩` Gate Teleportation and Its Three `CZ` Fixups (`main.tex:182, 221`) -/

/-- Equivalence splitting 6 qubits into `(3 CCZ ancillas (3, 4, 5), 3 data qubits (0, 1, 2))`. -/
def split3x3 : (Fin 6 → Bool) ≃ (Fin 3 → Bool) × (Fin 3 → Bool) where
  toFun x := (![x 3, x 4, x 5], ![x 0, x 1, x 2])
  invFun p := ![p.2 0, p.2 1, p.2 2, p.1 0, p.1 1, p.1 2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by ext i <;> fin_cases i <;> rfl

/-- Initial 6-qubit state `|CCZ⟩ ⊗ ψ` for standard `CCZ` gate teleportation. -/
noncomputable def standardCCZInput (ψ : Qubits 3) : Qubits 6 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split3x3.symm (prodState cczState ψ)

/-- `standardCCZInput` preserves norms. -/
theorem norm_standardCCZInput (ψ : Qubits 3) : ‖standardCCZInput ψ‖ = ‖ψ‖ := by
  rw [standardCCZInput, LinearIsometryEquiv.norm_map, norm_prodState, norm_cczState, one_mul]

/-- Entangling CNOT layer `CNOT(0 → 3), CNOT(1 → 4), CNOT(2 → 5)` for standard `CCZ`
teleportation. -/
noncomputable def standardCCZEntangle : Circuit 6 :=
  [placedGate2 Gate.cnot 0 3 (by decide),
   placedGate2 Gate.cnot 1 4 (by decide),
   placedGate2 Gate.cnot 2 5 (by decide)]

/-- Pre-measurement bipartite state of standard `CCZ` teleportation. -/
noncomputable def standardCCZState (ψ : Qubits 3) :
    EuclideanSpace ℂ ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split3x3
    (Circuit.eval standardCCZEntangle (standardCCZInput ψ))

/-- `standardCCZState` preserves norms. -/
theorem norm_standardCCZState (ψ : Qubits 3) : ‖standardCCZState ψ‖ = ‖ψ‖ := by
  rw [standardCCZState, LinearIsometryEquiv.norm_map, Circuit.norm_eval, norm_standardCCZInput]

/-- Amplitude of `standardCCZState ψ` at `(m, x)`. -/
theorem standardCCZState_apply (ψ : Qubits 3) (m x : Fin 3 → Bool) :
    (standardCCZState ψ).ofLp (m, x) =
      ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) *
        phaseSign ((m 0 ^^ x 0) && (m 1 ^^ x 1) && (m 2 ^^ x 2)) * ψ.ofLp x := by
  have hxvec : ![x 0, x 1, x 2] = x := by funext i; fin_cases i <;> rfl
  change (Circuit.eval standardCCZEntangle (standardCCZInput ψ)).ofLp
    (split3x3.symm (m, x)) = _
  rw [standardCCZEntangle, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons,
    Circuit.eval_nil, eval_placedCNOT_apply, eval_placedCNOT_apply, eval_placedCNOT_apply]
  change (prodState cczState ψ).ofLp (split3x3 _) = _
  rw [prodState_apply, cczState_apply]
  have h1 : (split3x3 (Function.update
        (Function.update
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2)) 4
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 4 ^^
          Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 1)) 3
        (Function.update
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2)) 4
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 4 ^^
          Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 1) 3 ^^
        Function.update
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2)) 4
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 4 ^^
          Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 1) 0))).1 =
      ![m 0 ^^ x 0, m 1 ^^ x 1, m 2 ^^ x 2] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (split3x3 (Function.update
        (Function.update
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2)) 4
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 4 ^^
          Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 1)) 3
        (Function.update
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2)) 4
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 4 ^^
          Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 1) 3 ^^
        Function.update
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2)) 4
          (Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 4 ^^
          Function.update (split3x3.symm (m, x)) 5
            (split3x3.symm (m, x) 5 ^^ split3x3.symm (m, x) 2) 1) 0))).2 = x := by
    rw [← hxvec]
    funext i
    fin_cases i <;> rfl
  rw [h1, h2]
  rfl

/-- Adaptive Clifford fixup required by standard `CCZ` teleportation: up to three conditional `CZ`
gates `CZ_{1,2}^{m 0} CZ_{0,2}^{m 1} CZ_{0,1}^{m 2}` followed by Pauli-`Z` corrections
(`main.tex:182, 221`). -/
noncomputable def standardCCZFixup (m : Fin 3 → Bool) : Gate 3 :=
  pauliZFrame ![m 1 && m 2, m 0 && m 2, m 0 && m 1] *
    (if m 2 then place (wire2 0 1 (by decide)) czGate else 1) *
    (if m 1 then place (wire2 0 2 (by decide)) czGate else 1) *
    (if m 0 then place (wire2 1 2 (by decide)) czGate else 1)

/-- Explicit diagonal action of `standardCCZFixup m` on any 3-qubit state. -/
theorem unitaryEquiv_standardCCZFixup_apply (m : Fin 3 → Bool) (ψ : Qubits 3) (x : Fin 3 → Bool) :
    (unitaryEquiv (standardCCZFixup m) ψ).ofLp x =
      phaseSign (((m 1 && m 2 && x 0) ^^ (m 0 && m 2 && x 1) ^^ (m 0 && m 1 && x 2)) ^^
        (m 2 && x 0 && x 1) ^^ (m 1 && x 0 && x 2) ^^ (m 0 && x 1 && x 2)) * ψ.ofLp x := by
  have hcz : ∀ (i j : Fin 3) (hij : i ≠ j) (b : Bool) (φ : Qubits 3),
      (unitaryEquiv (if b then place (wire2 i j hij) czGate else 1) φ).ofLp x =
        phaseSign (b && x i && x j) * φ.ofLp x := by
    intro i j hij b φ
    cases b
    · simp
    · simp only [↓reduceIte]
      rw [czGate_eq_diagPhaseGate, place_diagPhaseGate, unitaryEquiv_diagPhaseGate_apply]
      simp
  rw [standardCCZFixup, unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul,
    unitaryEquiv_pauliZFrame_apply, hcz, hcz, hcz]
  simp only [boolDot_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  cases m 0 <;> cases m 1 <;> cases m 2 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- **Standard `CCZ` teleportation theorem (`main.tex:182, 221, 292-293`)**: measuring the 3
ancillas of `standardCCZState ψ` gives a uniform distribution on `Fin 3 → Bool` (`1/8` each), and
applying the three conditional `CZ` fixups + Pauli-`Z` frame (`standardCCZFixup m`) yields `CCZ ψ`
up to the global sign `(-1)^{m 0 ∧ m 1 ∧ m 2}`. -/
theorem standardCCZTeleport_correct (ψ : Qubits 3) (hψ : ‖ψ‖ = 1) :
    (measure (standardCCZState ψ) ((norm_standardCCZState ψ).trans hψ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (Fin 3 → Bool) ∧
      ∀ m : Fin 3 → Bool,
        unitaryEquiv (standardCCZFixup m) (postMeasure m (standardCCZState ψ)) =
          phaseSign (m 0 && m 1 && m 2) • unitaryEquiv cczGate ψ := by
  have hcond (m : Fin 3 → Bool) :
      unitaryEquiv (standardCCZFixup m) (condState m (standardCCZState ψ)) =
        (((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) * phaseSign (m 0 && m 1 && m 2)) •
          unitaryEquiv cczGate ψ := by
    ext x
    rw [unitaryEquiv_standardCCZFixup_apply, condState_apply, standardCCZState_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_cczGate_apply]
    cases m 0 <;> cases m 1 <;> cases m 2 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> simp
  have hnorm (m : Fin 3 → Bool) :
      ‖condState m (standardCCZState ψ)‖ = ((Real.sqrt 2)⁻¹ : ℝ) ^ 3 := by
    have h := congrArg norm (hcond m)
    rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, norm_phaseSign, mul_one,
      LinearIsometryEquiv.norm_map, hψ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h
    exact h
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) ^ 3) ^ 2 = (8 : ℝ)⁻¹ := by
    rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · ext m
    rw [measure_map_fst_apply _ ((norm_standardCCZState ψ).trans hψ), hnorm, hsq,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · intro m
    rw [postMeasure_def, LinearIsometryEquiv.map_smul, hcond, hnorm, smul_smul]
    have hne : ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 3 (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    congr 1
    calc
      (((((Real.sqrt 2)⁻¹ : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
          (((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) * phaseSign (m 0 && m 1 && m 2))
          = ((((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ)⁻¹) *
              ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ)) * phaseSign (m 0 && m 1 && m 2) := by
            push_cast; ring
      _ = phaseSign (m 0 && m 1 && m 2) := by rw [inv_mul_cancel₀ hne, one_mul]

/-! ### The 9-Qubit AutoCCZ State (`fig:auto-ccz-circuit`, `fig:auto-ccz-fixup-lattice`) -/

/-- Number of routing qubits embedded in the AutoCCZ state (`3` delayed-choice `CZ` pairs × `2`
routing qubits per pair = `6`, `main.tex:236`). -/
def autoCCZRoutingQubits : ℕ :=
  6

/-- The 9-qubit preparation circuit for the AutoCCZ state (`fig:auto-ccz-circuit`, Quirk cols 0–3,
`main.tex:248`): `CCZ(0, 3, 6)` followed by the 9-cycle of `CZ` gates `(0–1–2–3–4–5–6–7–8–0)`
(`fig:auto-ccz-fixup-lattice`, `main.tex:260`). -/
noncomputable def autoCCZPrepCircuit : Circuit 9 :=
  [placedGate3 cczGate 0 3 6 (by decide) (by decide) (by decide),
   placedGate2 czGate 1 2 (by decide),
   placedGate2 czGate 3 4 (by decide),
   placedGate2 czGate 5 6 (by decide),
   placedGate2 czGate 7 8 (by decide),
   placedGate2 czGate 0 1 (by decide),
   placedGate2 czGate 2 3 (by decide),
   placedGate2 czGate 4 5 (by decide),
   placedGate2 czGate 6 7 (by decide),
   placedGate2 czGate 0 8 (by decide)]

/-- Boolean phase predicate of the 9-qubit AutoCCZ state: `a_0 a_3 a_6 ⊕ ∑_{k=0}^8 a_k a_{k+1}`
(indices modulo 9). -/
def autoCCZPhase (a : Fin 9 → Bool) : Bool :=
  (a 0 && a 3 && a 6) ^^
    (a 0 && a 1) ^^ (a 1 && a 2) ^^ (a 2 && a 3) ^^
    (a 3 && a 4) ^^ (a 4 && a 5) ^^ (a 5 && a 6) ^^
    (a 6 && a 7) ^^ (a 7 && a 8) ^^ (a 8 && a 0)

/-- The 9-qubit **AutoCCZ state** (`fig:auto-ccz-circuit`, `main.tex:221-250`): prepared by
applying `autoCCZPrepCircuit` to `|+⟩^{⊗ 9}`. -/
noncomputable def autoCCZState : Qubits 9 :=
  Circuit.eval autoCCZPrepCircuit (plusState 9)

/-- `autoCCZState` is a unit vector in `Qubits 9`. -/
theorem norm_autoCCZState : ‖autoCCZState‖ = 1 := by
  rw [autoCCZState, Circuit.norm_eval, norm_plusState]

/-- Closed-form amplitudes of the 9-qubit AutoCCZ state. -/
theorem autoCCZState_apply (a : Fin 9 → Bool) :
    autoCCZState.ofLp a =
      ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) * phaseSign (autoCCZPhase a) := by
  rw [autoCCZState, autoCCZPrepCircuit]
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placedCZ_apply, eval_placedCZ_apply, eval_placedCZ_apply, eval_placedCZ_apply,
    eval_placedCZ_apply, eval_placedCZ_apply, eval_placedCZ_apply, eval_placedCZ_apply,
    eval_placedCZ_apply, eval_placedCCZ_apply, plusState_apply]
  unfold autoCCZPhase
  simp only [phaseSign_xor, Bool.and_comm (a 8) (a 0)]
  ring

/-! ### Two-Stage Adaptive AutoCCZ Consumption (`fig:auto-ccz-circuit`, Quirk cols 6–27) -/

/-- Equivalence splitting 12 qubits into `((3 CCZ wires, 6 routing wires), 3 data wires)` matching
Quirk wire numbering `0,1,2` (data), `3,6,9` (CCZ), and `4,5,7,8,10,11` (routing). -/
def splitAutoCCZ12 : (Fin 12 → Bool) ≃ ((Fin 3 → Bool) × (Fin 6 → Bool)) × (Fin 3 → Bool) where
  toFun y := ((![y 3, y 6, y 9], ![y 4, y 5, y 7, y 8, y 10, y 11]), ![y 0, y 1, y 2])
  invFun p := ![p.2 0, p.2 1, p.2 2, p.1.1 0, p.1.2 0, p.1.2 1, p.1.1 1, p.1.2 2, p.1.2 3,
    p.1.1 2, p.1.2 4, p.1.2 5]
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨m, r⟩, x⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> (funext i; fin_cases i <;> rfl)

/-- Equivalence packing `(3 CCZ wires, 6 routing wires)` into the 9 AutoCCZ wires
`(a₀, r₀, r₁, a₁, r₂, r₃, a₂, r₄, r₅)`. -/
def packAutoCCZ9 : ((Fin 3 → Bool) × (Fin 6 → Bool)) ≃ (Fin 9 → Bool) where
  toFun p := ![p.1 0, p.2 0, p.2 1, p.1 1, p.2 2, p.2 3, p.1 2, p.2 4, p.2 5]
  invFun a := (![a 0, a 3, a 6], ![a 1, a 2, a 4, a 5, a 7, a 8])
  left_inv p := by
    rcases p with ⟨m, r⟩
    refine Prod.ext ?_ ?_ <;> (funext i; fin_cases i <;> rfl)
  right_inv a := by funext i; fin_cases i <;> rfl

/-- Initial 12-qubit state: arbitrary 3-qubit data state `ψ` on wires `(0,1,2)` tensored with the
9-qubit `autoCCZState` on wires `(3..11)` (`fig:auto-ccz-circuit`). -/
noncomputable def autoCCZInput (ψ : Qubits 3) : Qubits 12 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ splitAutoCCZ12.symm
    (prodState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ packAutoCCZ9.symm autoCCZState) ψ)

/-- `autoCCZInput` preserves norms. -/
theorem norm_autoCCZInput (ψ : Qubits 3) : ‖autoCCZInput ψ‖ = ‖ψ‖ := by
  rw [autoCCZInput, LinearIsometryEquiv.norm_map, norm_prodState, LinearIsometryEquiv.norm_map,
    norm_autoCCZState, one_mul]

/-- Stage-1 parity entangling circuit `CNOT(0 → 3), CNOT(1 → 6), CNOT(2 → 9)`
(`fig:auto-ccz-circuit`, Quirk cols 6–8). -/
noncomputable def autoCCZEntangle : Circuit 12 :=
  [placedGate2 Gate.cnot 0 3 (by decide),
   placedGate2 Gate.cnot 1 6 (by decide),
   placedGate2 Gate.cnot 2 9 (by decide)]

/-- Stage-1 pre-measurement state, indexed by `((m, r), x)`. -/
noncomputable def autoCCZStage1State (ψ : Qubits 3) :
    EuclideanSpace ℂ (((Fin 3 → Bool) × (Fin 6 → Bool)) × (Fin 3 → Bool)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ splitAutoCCZ12
    (Circuit.eval autoCCZEntangle (autoCCZInput ψ))

/-- Closed-form amplitude of `autoCCZStage1State ψ` after the 3 parity CNOTs. -/
theorem autoCCZStage1State_apply (ψ : Qubits 3) (m : Fin 3 → Bool) (r : Fin 6 → Bool)
    (x : Fin 3 → Bool) :
    (autoCCZStage1State ψ).ofLp ((m, r), x) =
      ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) *
        phaseSign (autoCCZPhase ![m 0 ^^ x 0, r 0, r 1, m 1 ^^ x 1, r 2, r 3,
          m 2 ^^ x 2, r 4, r 5]) * ψ.ofLp x := by
  have hxvec : ![x 0, x 1, x 2] = x := by funext i; fin_cases i <;> rfl
  change (Circuit.eval autoCCZEntangle (autoCCZInput ψ)).ofLp (splitAutoCCZ12.symm ((m, r), x)) = _
  rw [autoCCZEntangle, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_placedCNOT_apply, eval_placedCNOT_apply, eval_placedCNOT_apply]
  change (prodState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ packAutoCCZ9.symm autoCCZState) ψ).ofLp
    (splitAutoCCZ12 _) = _
  rw [prodState_apply]
  change autoCCZState.ofLp (packAutoCCZ9 (splitAutoCCZ12 _).1) * ψ.ofLp (splitAutoCCZ12 _).2 = _
  rw [autoCCZState_apply]
  have h1 : packAutoCCZ9
      (splitAutoCCZ12 (Function.update
        (Function.update
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2)) 6
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 6 ^^
          Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 1)) 3
        (Function.update
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2)) 6
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 6 ^^
          Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 1) 3 ^^
        Function.update
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2)) 6
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 6 ^^
          Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 1) 0))).1 =
      ![m 0 ^^ x 0, r 0, r 1, m 1 ^^ x 1, r 2, r 3, m 2 ^^ x 2, r 4, r 5] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (splitAutoCCZ12 (Function.update
        (Function.update
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2)) 6
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 6 ^^
          Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 1)) 3
        (Function.update
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2)) 6
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 6 ^^
          Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 1) 3 ^^
        Function.update
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2)) 6
          (Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 6 ^^
          Function.update (splitAutoCCZ12.symm ((m, r), x)) 9
            (splitAutoCCZ12.symm ((m, r), x) 9 ^^ splitAutoCCZ12.symm ((m, r), x) 2) 1) 0))).2 =
      x := by
    rw [← hxvec]
    funext i
    fin_cases i <;> rfl
  rw [h1, h2]

/-- Adaptive Stage-2 measurement-basis circuit on the 6 routing qubits `(r₀..r₅)` determined by
Stage-1 measurement outcomes `m : Fin 3 → Bool` (`fig:auto-ccz-circuit`, Quirk cols 10–14):
cyclic swap `(m 2, m 0, m 1)` controls `H ⊗ H` on routing pairs `(0, 1)`, `(2, 3)`, and `(4, 5)`. -/
noncomputable def autoCCZRoutingBasis (m : Fin 3 → Bool) : Circuit 6 :=
  (if m 2 then [placedGate1 Gate.hadamard 0, placedGate1 Gate.hadamard 1] else []) ++
  (if m 0 then [placedGate1 Gate.hadamard 2, placedGate1 Gate.hadamard 3] else []) ++
  (if m 1 then [placedGate1 Gate.hadamard 4, placedGate1 Gate.hadamard 5] else [])

/-- Full pre-measurement state of the 2-stage AutoCCZ consumption protocol: for each Stage-1
outcome `m`, the 6 routing qubits undergo the adaptive Hadamard layer `autoCCZRoutingBasis m`
while the 3 data qubits remain untouched (`fig:auto-ccz-circuit`, Quirk cols 6–15). -/
noncomputable def autoCCZFullState (ψ : Qubits 3) :
    EuclideanSpace ℂ (((Fin 3 → Bool) × (Fin 6 → Bool)) × (Fin 3 → Bool)) :=
  WithLp.toLp 2 fun p ↦
    (Circuit.eval (autoCCZRoutingBasis p.1.1)
      (WithLp.toLp 2 fun r : Fin 6 → Bool ↦
        (autoCCZStage1State ψ).ofLp ((p.1.1, r), p.2))).ofLp p.1.2

/-- Exact 2-qubit delayed-choice pair Hadamard-sum identity on a 3-edge CZ chain
`u — a_u — a_v — v`: measuring `(a_u, a_v)` in the X basis (`ctrl = true`) injects the exact
`CZ(u, v)` phase `(-1)^{u ∧ v}` with swapped local Z phases, while Z-basis measurement
(`ctrl = false`) injects only unswapped local Z phases. -/
private theorem routingPair_hadamard_identity (u v ctrl r₀ r₁ : Bool) :
    (if ctrl then
      (1 / 2 : ℂ) *
        (phaseSign ((u && false) ^^ (false && false) ^^ (false && v)) +
         phaseSign r₁ * phaseSign ((u && false) ^^ (false && true) ^^ (true && v)) +
         phaseSign r₀ *
           (phaseSign ((u && true) ^^ (true && false) ^^ (false && v)) +
            phaseSign r₁ * phaseSign ((u && true) ^^ (true && true) ^^ (true && v))))
    else
      phaseSign ((u && r₀) ^^ (r₀ && r₁) ^^ (r₁ && v))) =
      phaseSign ((r₀ && r₁) ^^
        ((if ctrl then r₁ else r₀) && u) ^^
        ((if ctrl then r₀ else r₁) && v) ^^
        (ctrl && u && v)) := by
  cases u <;> cases v <;> cases ctrl <;> cases r₀ <;> cases r₁ <;> simp <;> norm_num

/-- Action of a single conditional `H ⊗ H` layer on a pair `(i, j)` of routing qubits applied to a
separable product amplitude `C * f_pair(r i, r j) * g(r_rest)`. -/
private theorem eval_pairBasis_apply {i j : Fin 6} (hij : i ≠ j) (ctrl : Bool)
    (u v : Bool) (φ : Qubits 6) (hφ : ∀ r : Fin 6 → Bool,
      ∃ g : ℂ,
        (∀ b₀ b₁ : Bool,
          φ.ofLp (Function.update (Function.update r j b₁) i b₀) =
            phaseSign ((u && b₀) ^^ (b₀ && b₁) ^^ (b₁ && v)) * g))
    (r : Fin 6 → Bool) :
    (Circuit.eval (if ctrl then [placedGate1 Gate.hadamard i, placedGate1 Gate.hadamard j] else [])
        φ).ofLp r =
      phaseSign ((r i && r j) ^^
        ((if ctrl then r j else r i) && u) ^^
        ((if ctrl then r i else r j) && v) ^^
        (ctrl && u && v)) *
        (phaseSign ((u && r i) ^^ (r i && r j) ^^ (r j && v)) * φ.ofLp r) := by
  obtain ⟨g, hg⟩ := hφ r
  have hself : Function.update (Function.update r j (r j)) i (r i) = r := by
    rw [Function.update_eq_self, Function.update_eq_self]
  have hbase : φ.ofLp r = phaseSign ((u && r i) ^^ (r i && r j) ^^ (r j && v)) * g := by
    have h0 := hg (r i) (r j)
    rwa [hself] at h0
  have hg_eq : phaseSign ((u && r i) ^^ (r i && r j) ^^ (r j && v)) * φ.ofLp r = g := by
    rw [hbase, ← mul_assoc, phaseSign_mul_self, one_mul]
  rw [hg_eq]
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases ctrl
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_nil]
    rw [hbase]
    have hpair := routingPair_hadamard_identity u v false (r i) (r j)
    simp only [Bool.false_eq_true, ↓reduceIte] at hpair
    rw [hpair]
  · simp only [↓reduceIte, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_placedHadamard_apply, eval_placedHadamard_apply, eval_placedHadamard_apply]
    have hri_f : Function.update r j false i = r i := Function.update_of_ne hij _ _
    have hri_t : Function.update r j true i = r i := Function.update_of_ne hij _ _
    rw [hri_f, hri_t, hg false false, hg true false, hg false true, hg true true]
    have hpair := routingPair_hadamard_identity u v true (r i) (r j)
    simp only [↓reduceIte] at hpair
    rw [← hpair]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (phaseSign ((u && false) ^^ (false && false) ^^ (false && v)) * g +
                phaseSign (r i) *
                  (phaseSign ((u && true) ^^ (true && false) ^^ (false && v)) * g)) +
            phaseSign (r j) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (phaseSign ((u && false) ^^ (false && true) ^^ (true && v)) * g +
                  phaseSign (r i) *
                    (phaseSign ((u && true) ^^ (true && true) ^^ (true && v)) * g))))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (phaseSign ((u && false) ^^ (false && false) ^^ (false && v)) +
                phaseSign (r j) * phaseSign ((u && false) ^^ (false && true) ^^ (true && v)) +
                phaseSign (r i) *
                  (phaseSign ((u && true) ^^ (true && false) ^^ (false && v)) +
                    phaseSign (r j) *
                      phaseSign ((u && true) ^^ (true && true) ^^ (true && v))))) * g := by
            ring
      _ = _ := by rw [hs2]

/-- Swapped routing bit pairs after Quirk cols 16–18 (`<<2` controlled by `(m 2, m 0, m 1)`). -/
def autoCCZSwappedRouting (m : Fin 3 → Bool) (r : Fin 6 → Bool) : Fin 6 → Bool :=
  ![if m 2 then r 1 else r 0, if m 2 then r 0 else r 1,
    if m 0 then r 3 else r 2, if m 0 then r 2 else r 3,
    if m 1 then r 5 else r 4, if m 1 then r 4 else r 5]

/-- Purely classical Pauli-`Z` frame update for AutoCCZ gate teleportation
(`fig:auto-ccz-circuit`, Quirk cols 16–27, `main.tex:247-248`): zero quantum `CZ` fixups. -/
noncomputable def autoCCZPauliFrame (m : Fin 3 → Bool) (r : Fin 6 → Bool) : Gate 3 :=
  let p := autoCCZSwappedRouting m r
  pauliZFrame ![p 0 ^^ p 5 ^^ (m 2 && m 1),
                p 1 ^^ p 2 ^^ (m 2 && m 0),
                p 3 ^^ p 4 ^^ (m 0 && m 1)]

/-- Global `±1` phase sign produced by outcome `(m, r)` of AutoCCZ teleportation (cancels
identically in `Cslib.Quantum.pureState`). -/
def autoCCZGlobalPhase (m : Fin 3 → Bool) (r : Fin 6 → Bool) : Bool :=
  let p := autoCCZSwappedRouting m r
  (r 0 && r 1) ^^ (r 2 && r 3) ^^ (r 4 && r 5) ^^
    (p 0 && m 0) ^^ (p 1 && m 1) ^^ (p 2 && m 1) ^^
    (p 3 && m 2) ^^ (p 4 && m 2) ^^ (p 5 && m 0)

/-- Closed-form pre-measurement amplitude of `autoCCZFullState ψ` after all 3 adaptive routing
Hadamard pairs. -/
theorem autoCCZFullState_apply (ψ : Qubits 3) (m : Fin 3 → Bool) (r : Fin 6 → Bool)
    (x : Fin 3 → Bool) :
    (autoCCZFullState ψ).ofLp ((m, r), x) =
      ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) *
        phaseSign ((m 0 ^^ x 0) && (m 1 ^^ x 1) && (m 2 ^^ x 2)) *
        phaseSign ((r 0 && r 1) ^^
          ((if m 2 then r 1 else r 0) && (m 0 ^^ x 0)) ^^
          ((if m 2 then r 0 else r 1) && (m 1 ^^ x 1)) ^^
          (m 2 && (m 0 ^^ x 0) && (m 1 ^^ x 1))) *
        phaseSign ((r 2 && r 3) ^^
          ((if m 0 then r 3 else r 2) && (m 1 ^^ x 1)) ^^
          ((if m 0 then r 2 else r 3) && (m 2 ^^ x 2)) ^^
          (m 0 && (m 1 ^^ x 1) && (m 2 ^^ x 2))) *
        phaseSign ((r 4 && r 5) ^^
          ((if m 1 then r 5 else r 4) && (m 2 ^^ x 2)) ^^
          ((if m 1 then r 4 else r 5) && (m 0 ^^ x 0)) ^^
          (m 1 && (m 2 ^^ x 2) && (m 0 ^^ x 0))) *
        ψ.ofLp x := by
  let a₀ := m 0 ^^ x 0
  let a₁ := m 1 ^^ x 1
  let a₂ := m 2 ^^ x 2
  let c : ℂ := ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) * phaseSign (a₀ && a₁ && a₂) * ψ.ofLp x
  let f₀ (b₀ b₁ : Bool) : ℂ := phaseSign ((a₀ && b₀) ^^ (b₀ && b₁) ^^ (b₁ && a₁))
  let f₁ (b₂ b₃ : Bool) : ℂ := phaseSign ((a₁ && b₂) ^^ (b₂ && b₃) ^^ (b₃ && a₂))
  let f₂ (b₄ b₅ : Bool) : ℂ := phaseSign ((a₂ && b₄) ^^ (b₄ && b₅) ^^ (b₅ && a₀))
  let g₀ (b₀ b₁ : Bool) : ℂ :=
    phaseSign ((b₀ && b₁) ^^ ((if m 2 then b₁ else b₀) && a₀) ^^
      ((if m 2 then b₀ else b₁) && a₁) ^^ (m 2 && a₀ && a₁))
  let g₁ (b₂ b₃ : Bool) : ℂ :=
    phaseSign ((b₂ && b₃) ^^ ((if m 0 then b₃ else b₂) && a₁) ^^
      ((if m 0 then b₂ else b₃) && a₂) ^^ (m 0 && a₁ && a₂))
  let g₂ (b₄ b₅ : Bool) : ℂ :=
    phaseSign ((b₄ && b₅) ^^ ((if m 1 then b₅ else b₄) && a₂) ^^
      ((if m 1 then b₄ else b₅) && a₀) ^^ (m 1 && a₂ && a₀))
  let φ₀ : Qubits 6 := WithLp.toLp 2 fun q : Fin 6 → Bool ↦
    (autoCCZStage1State ψ).ofLp ((m, q), x)
  have hφ₀ (q : Fin 6 → Bool) :
      φ₀.ofLp q = f₀ (q 0) (q 1) * f₁ (q 2) (q 3) * f₂ (q 4) (q 5) * c := by
    change (autoCCZStage1State ψ).ofLp ((m, q), x) = _
    rw [autoCCZStage1State_apply]
    simp only [autoCCZPhase, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      phaseSign_xor, f₀, f₁, f₂, c, a₀, a₁, a₂]
    ring
  let C₀ : Circuit 6 :=
    if m 2 then [placedGate1 Gate.hadamard 0, placedGate1 Gate.hadamard 1] else []
  let C₁ : Circuit 6 :=
    if m 0 then [placedGate1 Gate.hadamard 2, placedGate1 Gate.hadamard 3] else []
  let C₂ : Circuit 6 :=
    if m 1 then [placedGate1 Gate.hadamard 4, placedGate1 Gate.hadamard 5] else []
  have hφ₁ (q : Fin 6 → Bool) :
      (Circuit.eval C₀ φ₀).ofLp q = g₀ (q 0) (q 1) * f₁ (q 2) (q 3) * f₂ (q 4) (q 5) * c := by
    have hsep : ∀ s : Fin 6 → Bool, ∃ rest : ℂ,
        ∀ b₀ b₁ : Bool,
          φ₀.ofLp (Function.update (Function.update s 1 b₁) 0 b₀) =
            phaseSign ((a₀ && b₀) ^^ (b₀ && b₁) ^^ (b₁ && a₁)) * rest := by
      intro s
      refine ⟨f₁ (s 2) (s 3) * f₂ (s 4) (s 5) * c, fun b₀ b₁ ↦ ?_⟩
      rw [hφ₀]
      have h0 : Function.update (Function.update s 1 b₁) 0 b₀ 0 = b₀ := by simp
      have h1 : Function.update (Function.update s 1 b₁) 0 b₀ 1 = b₁ := by simp
      have h2 : Function.update (Function.update s 1 b₁) 0 b₀ 2 = s 2 := by simp
      have h3 : Function.update (Function.update s 1 b₁) 0 b₀ 3 = s 3 := by simp
      have h4 : Function.update (Function.update s 1 b₁) 0 b₀ 4 = s 4 := by simp
      have h5 : Function.update (Function.update s 1 b₁) 0 b₀ 5 = s 5 := by simp
      rw [h0, h1, h2, h3, h4, h5]
      dsimp only [f₀]
      ring
    have hev := eval_pairBasis_apply (i := (0 : Fin 6)) (j := (1 : Fin 6)) (by decide)
      (m 2) a₀ a₁ φ₀ hsep q
    rw [hev, hφ₀]
    dsimp only [g₀, f₀]
    have hmul :
        phaseSign ((a₀ && q 0) ^^ (q 0 && q 1) ^^ (q 1 && a₁)) *
          (phaseSign ((a₀ && q 0) ^^ (q 0 && q 1) ^^ (q 1 && a₁)) *
            f₁ (q 2) (q 3) * f₂ (q 4) (q 5) * c) =
          f₁ (q 2) (q 3) * f₂ (q 4) (q 5) * c := by
      calc
        _ = (phaseSign ((a₀ && q 0) ^^ (q 0 && q 1) ^^ (q 1 && a₁)) *
              phaseSign ((a₀ && q 0) ^^ (q 0 && q 1) ^^ (q 1 && a₁))) *
              (f₁ (q 2) (q 3) * f₂ (q 4) (q 5) * c) := by ring
        _ = _ := by rw [phaseSign_mul_self, one_mul]
    rw [hmul]
    ring
  have hφ₂ (q : Fin 6 → Bool) :
      (Circuit.eval C₁ (Circuit.eval C₀ φ₀)).ofLp q =
        g₀ (q 0) (q 1) * g₁ (q 2) (q 3) * f₂ (q 4) (q 5) * c := by
    have hsep : ∀ s : Fin 6 → Bool, ∃ rest : ℂ,
        ∀ b₂ b₃ : Bool,
          (Circuit.eval C₀ φ₀).ofLp (Function.update (Function.update s 3 b₃) 2 b₂) =
            phaseSign ((a₁ && b₂) ^^ (b₂ && b₃) ^^ (b₃ && a₂)) * rest := by
      intro s
      refine ⟨g₀ (s 0) (s 1) * f₂ (s 4) (s 5) * c, fun b₂ b₃ ↦ ?_⟩
      rw [hφ₁]
      have h0 : Function.update (Function.update s 3 b₃) 2 b₂ 0 = s 0 := by simp
      have h1 : Function.update (Function.update s 3 b₃) 2 b₂ 1 = s 1 := by simp
      have h2 : Function.update (Function.update s 3 b₃) 2 b₂ 2 = b₂ := by simp
      have h3 : Function.update (Function.update s 3 b₃) 2 b₂ 3 = b₃ := by simp
      have h4 : Function.update (Function.update s 3 b₃) 2 b₂ 4 = s 4 := by simp
      have h5 : Function.update (Function.update s 3 b₃) 2 b₂ 5 = s 5 := by simp
      rw [h0, h1, h2, h3, h4, h5]
      dsimp only [f₁]
      ring
    have hev := eval_pairBasis_apply (i := (2 : Fin 6)) (j := (3 : Fin 6)) (by decide)
      (m 0) a₁ a₂ (Circuit.eval C₀ φ₀) hsep q
    rw [hev, hφ₁]
    dsimp only [g₁, f₁]
    have hmul :
        phaseSign ((a₁ && q 2) ^^ (q 2 && q 3) ^^ (q 3 && a₂)) *
          (g₀ (q 0) (q 1) * phaseSign ((a₁ && q 2) ^^ (q 2 && q 3) ^^ (q 3 && a₂)) *
            f₂ (q 4) (q 5) * c) =
          g₀ (q 0) (q 1) * f₂ (q 4) (q 5) * c := by
      calc
        _ = (phaseSign ((a₁ && q 2) ^^ (q 2 && q 3) ^^ (q 3 && a₂)) *
              phaseSign ((a₁ && q 2) ^^ (q 2 && q 3) ^^ (q 3 && a₂))) *
              (g₀ (q 0) (q 1) * f₂ (q 4) (q 5) * c) := by ring
        _ = _ := by rw [phaseSign_mul_self, one_mul]
    rw [hmul]
    ring
  have hφ₃ :
      (Circuit.eval C₂ (Circuit.eval C₁ (Circuit.eval C₀ φ₀))).ofLp r =
        g₀ (r 0) (r 1) * g₁ (r 2) (r 3) * g₂ (r 4) (r 5) * c := by
    have hsep : ∀ s : Fin 6 → Bool, ∃ rest : ℂ,
        ∀ b₄ b₅ : Bool,
          (Circuit.eval C₁ (Circuit.eval C₀ φ₀)).ofLp
              (Function.update (Function.update s 5 b₅) 4 b₄) =
            phaseSign ((a₂ && b₄) ^^ (b₄ && b₅) ^^ (b₅ && a₀)) * rest := by
      intro s
      refine ⟨g₀ (s 0) (s 1) * g₁ (s 2) (s 3) * c, fun b₄ b₅ ↦ ?_⟩
      rw [hφ₂]
      have h0 : Function.update (Function.update s 5 b₅) 4 b₄ 0 = s 0 := by simp
      have h1 : Function.update (Function.update s 5 b₅) 4 b₄ 1 = s 1 := by simp
      have h2 : Function.update (Function.update s 5 b₅) 4 b₄ 2 = s 2 := by simp
      have h3 : Function.update (Function.update s 5 b₅) 4 b₄ 3 = s 3 := by simp
      have h4 : Function.update (Function.update s 5 b₅) 4 b₄ 4 = b₄ := by simp
      have h5 : Function.update (Function.update s 5 b₅) 4 b₄ 5 = b₅ := by simp
      rw [h0, h1, h2, h3, h4, h5]
      dsimp only [f₂]
      ring
    have hev := eval_pairBasis_apply (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide)
      (m 1) a₂ a₀ (Circuit.eval C₁ (Circuit.eval C₀ φ₀)) hsep r
    rw [hev, hφ₂]
    dsimp only [g₂, f₂]
    have hmul :
        phaseSign ((a₂ && r 4) ^^ (r 4 && r 5) ^^ (r 5 && a₀)) *
          (g₀ (r 0) (r 1) * g₁ (r 2) (r 3) *
            phaseSign ((a₂ && r 4) ^^ (r 4 && r 5) ^^ (r 5 && a₀)) * c) =
          g₀ (r 0) (r 1) * g₁ (r 2) (r 3) * c := by
      calc
        _ = (phaseSign ((a₂ && r 4) ^^ (r 4 && r 5) ^^ (r 5 && a₀)) *
              phaseSign ((a₂ && r 4) ^^ (r 4 && r 5) ^^ (r 5 && a₀))) *
              (g₀ (r 0) (r 1) * g₁ (r 2) (r 3) * c) := by ring
        _ = _ := by rw [phaseSign_mul_self, one_mul]
    rw [hmul]
    ring
  change (Circuit.eval (autoCCZRoutingBasis m) φ₀).ofLp r = _
  rw [autoCCZRoutingBasis, Circuit.eval_append, Circuit.eval_append]
  change (Circuit.eval C₂ (Circuit.eval C₁ (Circuit.eval C₀ φ₀))).ofLp r = _
  rw [hφ₃]
  dsimp only [g₀, g₁, g₂, c, a₀, a₁, a₂]
  ring

/-- Core cubic + three-quadratic cancellation identity over `𝔽₂` proving that embedding the three
delayed-choice `CZ` pairs cancels all quadratic `x_i x_j` cross-terms in
`(x_0 ⊕ m_0)(x_1 ⊕ m_1)(x_2 ⊕ m_2)`, leaving only `x_0 x_1 x_2` plus linear `Z`-frame terms. -/
private theorem autoCCZ_cubic_cancellation (m₀ m₁ m₂ x₀ x₁ x₂ : Bool) :
    (((m₀ ^^ x₀) && (m₁ ^^ x₁) && (m₂ ^^ x₂)) ^^
      (m₂ && (m₀ ^^ x₀) && (m₁ ^^ x₁)) ^^
      (m₀ && (m₁ ^^ x₁) && (m₂ ^^ x₂)) ^^
      (m₁ && (m₂ ^^ x₂) && (m₀ ^^ x₀)) ^^
      ((m₂ && m₁) && x₀) ^^ ((m₂ && m₀) && x₁) ^^ ((m₀ && m₁) && x₂)) =
      (x₀ && x₁ && x₂) := by
  cases m₀ <;> cases m₁ <;> cases m₂ <;> cases x₀ <;> cases x₁ <;> cases x₂ <;> rfl

/-- Applying the purely classical Pauli-`Z` frame update `autoCCZPauliFrame m r` to the
unnormalized conditional state of `autoCCZFullState ψ` yields
`2^{-9/2} (-1)^{autoCCZGlobalPhase m r} (CCZ ψ)` for every one of the 512 outcomes `(m, r)`. -/
theorem autoCCZ_condState (ψ : Qubits 3) (m : Fin 3 → Bool) (r : Fin 6 → Bool) :
    unitaryEquiv (autoCCZPauliFrame m r) (condState (m, r) (autoCCZFullState ψ)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) * phaseSign (autoCCZGlobalPhase m r)) •
        unitaryEquiv cczGate ψ := by
  ext x
  rw [autoCCZPauliFrame, unitaryEquiv_pauliZFrame_apply, condState_apply, autoCCZFullState_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_cczGate_apply, boolDot_three]
  let p := autoCCZSwappedRouting m r
  have hp0 : p 0 = if m 2 then r 1 else r 0 := rfl
  have hp1 : p 1 = if m 2 then r 0 else r 1 := rfl
  have hp2 : p 2 = if m 0 then r 3 else r 2 := rfl
  have hp3 : p 3 = if m 0 then r 2 else r 3 := rfl
  have hp4 : p 4 = if m 1 then r 5 else r 4 := rfl
  have hp5 : p 5 = if m 1 then r 4 else r 5 := rfl
  have hlin (q a b : Bool) : (q && (a ^^ b)) = ((q && a) ^^ (q && b)) := by
    cases q <;> cases a <;> cases b <;> rfl
  have hlin3 (a b c d : Bool) : ((a ^^ b ^^ c) && d) = ((a && d) ^^ (b && d) ^^ (c && d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have hlin2 (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
    cases a <;> cases b <;> cases c <;> rfl
  have hcub := autoCCZ_cubic_cancellation (m 0) (m 1) (m 2) (x 0) (x 1) (x 2)
  have hphase :
      phaseSign ((((p 0 ^^ p 5 ^^ (m 2 && m 1)) && x 0) ^^
        ((p 1 ^^ p 2 ^^ (m 2 && m 0)) && x 1) ^^
        ((p 3 ^^ p 4 ^^ (m 0 && m 1)) && x 2))) *
        phaseSign ((m 0 ^^ x 0) && (m 1 ^^ x 1) && (m 2 ^^ x 2)) *
        phaseSign ((r 0 && r 1) ^^ (p 0 && (m 0 ^^ x 0)) ^^ (p 1 && (m 1 ^^ x 1)) ^^
          (m 2 && (m 0 ^^ x 0) && (m 1 ^^ x 1))) *
        phaseSign ((r 2 && r 3) ^^ (p 2 && (m 1 ^^ x 1)) ^^ (p 3 && (m 2 ^^ x 2)) ^^
          (m 0 && (m 1 ^^ x 1) && (m 2 ^^ x 2))) *
        phaseSign ((r 4 && r 5) ^^ (p 4 && (m 2 ^^ x 2)) ^^ (p 5 && (m 0 ^^ x 0)) ^^
          (m 1 && (m 2 ^^ x 2) && (m 0 ^^ x 0))) =
      phaseSign (autoCCZGlobalPhase m r) * phaseSign (x 0 && x 1 && x 2) := by
    rw [← hcub]
    unfold autoCCZGlobalPhase
    rw [hlin3 (p 0) (p 5) (m 2 && m 1) (x 0), hlin3 (p 1) (p 2) (m 2 && m 0) (x 1),
      hlin3 (p 3) (p 4) (m 0 && m 1) (x 2), hlin (p 0) (m 0) (x 0), hlin (p 1) (m 1) (x 1),
      hlin (p 2) (m 1) (x 1), hlin (p 3) (m 2) (x 2), hlin (p 4) (m 2) (x 2),
      hlin (p 5) (m 0) (x 0)]
    simp only [phaseSign_xor]
    set R : ℂ :=
      phaseSign (r 0 && r 1) * phaseSign (r 2 && r 3) * phaseSign (r 4 && r 5) *
      phaseSign (p 0 && m 0) * phaseSign (p 1 && m 1) * phaseSign (p 2 && m 1) *
      phaseSign (p 3 && m 2) * phaseSign (p 4 && m 2) * phaseSign (p 5 && m 0) *
      phaseSign ((m 0 ^^ x 0) && (m 1 ^^ x 1) && (m 2 ^^ x 2)) *
      phaseSign (m 2 && (m 0 ^^ x 0) && (m 1 ^^ x 1)) *
      phaseSign (m 0 && (m 1 ^^ x 1) && (m 2 ^^ x 2)) *
      phaseSign (m 1 && (m 2 ^^ x 2) && (m 0 ^^ x 0)) *
      phaseSign (m 2 && m 1 && x 0) * phaseSign (m 2 && m 0 && x 1) *
      phaseSign (m 0 && m 1 && x 2)
    have hprod :
        (phaseSign (p 0 && x 0) * phaseSign (p 0 && x 0)) *
        (phaseSign (p 1 && x 1) * phaseSign (p 1 && x 1)) *
        (phaseSign (p 2 && x 1) * phaseSign (p 2 && x 1)) *
        (phaseSign (p 3 && x 2) * phaseSign (p 3 && x 2)) *
        (phaseSign (p 4 && x 2) * phaseSign (p 4 && x 2)) *
        (phaseSign (p 5 && x 0) * phaseSign (p 5 && x 0)) = 1 := by
      simp only [phaseSign_mul_self, mul_one]
    have hEqL :
        phaseSign (p 0 && x 0) * phaseSign (p 5 && x 0) * phaseSign (m 2 && m 1 && x 0) *
        (phaseSign (p 1 && x 1) * phaseSign (p 2 && x 1) * phaseSign (m 2 && m 0 && x 1)) *
        (phaseSign (p 3 && x 2) * phaseSign (p 4 && x 2) * phaseSign (m 0 && m 1 && x 2)) *
        phaseSign ((m 0 ^^ x 0) && (m 1 ^^ x 1) && (m 2 ^^ x 2)) *
        (phaseSign (r 0 && r 1) * (phaseSign (p 0 && m 0) * phaseSign (p 0 && x 0)) *
          (phaseSign (p 1 && m 1) * phaseSign (p 1 && x 1)) *
          phaseSign (m 2 && (m 0 ^^ x 0) && (m 1 ^^ x 1))) *
        (phaseSign (r 2 && r 3) * (phaseSign (p 2 && m 1) * phaseSign (p 2 && x 1)) *
          (phaseSign (p 3 && m 2) * phaseSign (p 3 && x 2)) *
          phaseSign (m 0 && (m 1 ^^ x 1) && (m 2 ^^ x 2))) *
        (phaseSign (r 4 && r 5) * (phaseSign (p 4 && m 2) * phaseSign (p 4 && x 2)) *
          (phaseSign (p 5 && m 0) * phaseSign (p 5 && x 0)) *
          phaseSign (m 1 && (m 2 ^^ x 2) && (m 0 ^^ x 0))) =
        R *
          ((phaseSign (p 0 && x 0) * phaseSign (p 0 && x 0)) *
           (phaseSign (p 1 && x 1) * phaseSign (p 1 && x 1)) *
           (phaseSign (p 2 && x 1) * phaseSign (p 2 && x 1)) *
           (phaseSign (p 3 && x 2) * phaseSign (p 3 && x 2)) *
           (phaseSign (p 4 && x 2) * phaseSign (p 4 && x 2)) *
           (phaseSign (p 5 && x 0) * phaseSign (p 5 && x 0))) := by
      dsimp only [R]; ring
    rw [hEqL, hprod, mul_one]
    dsimp only [R, p]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hp0, ← hp1, ← hp2,
    ← hp3, ← hp4, ← hp5]
  calc
    phaseSign ((((p 0 ^^ p 5 ^^ (m 2 && m 1)) && x 0) ^^
        ((p 1 ^^ p 2 ^^ (m 2 && m 0)) && x 1) ^^
        ((p 3 ^^ p 4 ^^ (m 0 && m 1)) && x 2))) *
      ((((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) *
        phaseSign ((m 0 ^^ x 0) && (m 1 ^^ x 1) && (m 2 ^^ x 2)) *
        phaseSign ((r 0 && r 1) ^^ (p 0 && (m 0 ^^ x 0)) ^^ (p 1 && (m 1 ^^ x 1)) ^^
          (m 2 && (m 0 ^^ x 0) && (m 1 ^^ x 1))) *
        phaseSign ((r 2 && r 3) ^^ (p 2 && (m 1 ^^ x 1)) ^^ (p 3 && (m 2 ^^ x 2)) ^^
          (m 0 && (m 1 ^^ x 1) && (m 2 ^^ x 2))) *
        phaseSign ((r 4 && r 5) ^^ (p 4 && (m 2 ^^ x 2)) ^^ (p 5 && (m 0 ^^ x 0)) ^^
          (m 1 && (m 2 ^^ x 2) && (m 0 ^^ x 0))) *
        ψ.ofLp x))
        = ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) *
            (phaseSign ((((p 0 ^^ p 5 ^^ (m 2 && m 1)) && x 0) ^^
              ((p 1 ^^ p 2 ^^ (m 2 && m 0)) && x 1) ^^
              ((p 3 ^^ p 4 ^^ (m 0 && m 1)) && x 2))) *
            phaseSign ((m 0 ^^ x 0) && (m 1 ^^ x 1) && (m 2 ^^ x 2)) *
            phaseSign ((r 0 && r 1) ^^ (p 0 && (m 0 ^^ x 0)) ^^ (p 1 && (m 1 ^^ x 1)) ^^
              (m 2 && (m 0 ^^ x 0) && (m 1 ^^ x 1))) *
            phaseSign ((r 2 && r 3) ^^ (p 2 && (m 1 ^^ x 1)) ^^ (p 3 && (m 2 ^^ x 2)) ^^
              (m 0 && (m 1 ^^ x 1) && (m 2 ^^ x 2))) *
            phaseSign ((r 4 && r 5) ^^ (p 4 && (m 2 ^^ x 2)) ^^ (p 5 && (m 0 ^^ x 0)) ^^
              (m 1 && (m 2 ^^ x 2) && (m 0 ^^ x 0)))) * ψ.ofLp x := by ring
    _ = ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) *
          (phaseSign (autoCCZGlobalPhase m r) * phaseSign (x 0 && x 1 && x 2)) * ψ.ofLp x := by
        rw [hphase]
    _ = _ := by ring

/-- Every measurement outcome `(m, r)` of `autoCCZFullState ψ` has conditional norm
`2^{-9/2} ‖ψ‖`. -/
theorem norm_condState_autoCCZFullState (ψ : Qubits 3) (m : Fin 3 → Bool) (r : Fin 6 → Bool) :
    ‖condState (m, r) (autoCCZFullState ψ)‖ = ((Real.sqrt 2)⁻¹ : ℝ) ^ 9 * ‖ψ‖ := by
  have h := congrArg norm (autoCCZ_condState ψ m r)
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, norm_phaseSign, mul_one,
    LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at h
  exact h

/-- `autoCCZFullState` preserves norms. -/
theorem norm_autoCCZFullState (ψ : Qubits 3) : ‖autoCCZFullState ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  have hsq9 : (((Real.sqrt 2)⁻¹ : ℝ) ^ 9) ^ 2 = (512 : ℝ)⁻¹ := by
    rw [← pow_mul, show 9 * 2 = 2 * 9 by norm_num, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hterm (p : (Fin 3 → Bool) × (Fin 6 → Bool)) :
      ∑ x : Fin 3 → Bool, ‖(autoCCZFullState ψ).ofLp (p, x)‖ ^ 2 = (512 : ℝ)⁻¹ * ‖ψ‖ ^ 2 := by
    have hnorm := norm_condState_autoCCZFullState ψ p.1 p.2
    have hsq : ‖condState p (autoCCZFullState ψ)‖ ^ 2 = (512 : ℝ)⁻¹ * ‖ψ‖ ^ 2 := by
      rw [hnorm, mul_pow, hsq9]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [condState_apply] using hsq
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- **Uniform measurement distribution of AutoCCZ teleportation**: measuring the 3 CCZ ancillas and
6 routing qubits yields the uniform distribution on `(Fin 3 → Bool) × (Fin 6 → Bool)` (`1/512` per
outcome), leaking zero information about the input state `ψ`. -/
theorem autoCCZ_measure_uniform (ψ : Qubits 3) (hψ : ‖ψ‖ = 1) :
    (measure (autoCCZFullState ψ) ((norm_autoCCZFullState ψ).trans hψ)).map Prod.fst =
      Cslib.Probability.PMF.uniformOfFintype ((Fin 3 → Bool) × (Fin 6 → Bool)) := by
  have hsq9 : (((Real.sqrt 2)⁻¹ : ℝ) ^ 9) ^ 2 = (512 : ℝ)⁻¹ := by
    rw [← pow_mul, show 9 * 2 = 2 * 9 by norm_num, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  ext ⟨m, r⟩
  rw [measure_map_fst_apply _ ((norm_autoCCZFullState ψ).trans hψ),
    norm_condState_autoCCZFullState, hψ, mul_one, hsq9,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **Main AutoCCZ gate-teleportation theorem (`sec:auto-ccz`, `fig:auto-ccz-circuit`,
`main.tex:221-250`)**: for every unit 3-qubit state `ψ` and every measurement outcome `(m, r)` of
the 9 AutoCCZ qubits, applying **only** the classical Pauli-`Z` frame update `autoCCZPauliFrame m r`
(with zero quantum `CZ` fixups) recovers `CCZ ψ` up to the global sign `±1`. -/
theorem autoCCZ_postMeasure (ψ : Qubits 3) (hψ : ‖ψ‖ = 1) (m : Fin 3 → Bool) (r : Fin 6 → Bool) :
    unitaryEquiv (autoCCZPauliFrame m r) (postMeasure (m, r) (autoCCZFullState ψ)) =
      phaseSign (autoCCZGlobalPhase m r) • unitaryEquiv cczGate ψ := by
  rw [postMeasure_def, LinearIsometryEquiv.map_smul, autoCCZ_condState,
    norm_condState_autoCCZFullState, hψ, mul_one, smul_smul]
  have hne : ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 9 (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  congr 1
  calc
    (((((Real.sqrt 2)⁻¹ : ℝ) ^ 9)⁻¹ : ℝ) : ℂ) *
        (((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) * phaseSign (autoCCZGlobalPhase m r))
        = ((((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ)⁻¹) *
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ)) * phaseSign (autoCCZGlobalPhase m r) := by
          push_cast; ring
    _ = phaseSign (autoCCZGlobalPhase m r) := by rw [inv_mul_cancel₀ hne, one_mul]

/-- **Exact density-matrix correctness of AutoCCZ gate teleportation**: for every unit 3-qubit
state `ψ` and all 512 measurement outcomes `(m, r)`, the Pauli-`Z`-corrected post-measurement pure
state equals `|CCZ ψ⟩⟨CCZ ψ|` with no global-phase discrepancy. -/
theorem autoCCZ_pureState (ψ : Qubits 3) (hψ : ‖ψ‖ = 1) (m : Fin 3 → Bool) (r : Fin 6 → Bool) :
    pureState (unitaryEquiv (autoCCZPauliFrame m r) (postMeasure (m, r) (autoCCZFullState ψ))) =
      pureState (unitaryEquiv cczGate ψ) := by
  rw [autoCCZ_postMeasure ψ hψ m r, pureState_smul_phaseSign]

/-! ### Entangled Reference-Register AutoCCZ Correctness -/

section Entangled

variable {ι : Type*}

/-- Pre-measurement AutoCCZ state when the 3 data qubits are entangled with an arbitrary finite
reference register `ι`. -/
noncomputable def autoCCZEntangledState (Ψ : EuclideanSpace ℂ (ι × (Fin 3 → Bool))) :
    EuclideanSpace ℂ (((Fin 3 → Bool) × (Fin 6 → Bool)) × (ι × (Fin 3 → Bool))) :=
  WithLp.toLp 2 fun p ↦
    (autoCCZFullState (WithLp.toLp 2 fun x ↦ Ψ.ofLp (p.2.1, x))).ofLp (p.1, p.2.2)

/-- Acting as `I_ι ⊗ autoCCZPauliFrame m r` on the conditional state recovers
`2^{-9/2} (-1)^{autoCCZGlobalPhase m r} (I_ι ⊗ CCZ) Ψ`. -/
theorem autoCCZEntangled_condState [Fintype ι] [DecidableEq ι]
    (Ψ : EuclideanSpace ℂ (ι × (Fin 3 → Bool))) (m : Fin 3 → Bool) (r : Fin 6 → Bool) :
    unitaryEquiv (onSecond (autoCCZPauliFrame m r))
        (condState (m, r) (autoCCZEntangledState Ψ)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) * phaseSign (autoCCZGlobalPhase m r)) •
        unitaryEquiv (onSecond cczGate) Ψ := by
  ext ⟨k, x⟩
  rw [unitaryEquiv_apply, coe_onSecond, one_kronecker_mulVec_apply]
  dsimp only
  have hcond_eq :
      (WithLp.toLp 2 fun y ↦ ((condState (m, r)) (autoCCZEntangledState Ψ)).ofLp (k, y)) =
        condState (m, r) (autoCCZFullState (WithLp.toLp 2 fun y ↦ Ψ.ofLp (k, y))) := by
    ext y
    simp only [condState_apply]
    rfl
  have hfix : ∀ v : (Fin 3 → Bool) → ℂ,
      ((autoCCZPauliFrame m r : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *ᵥ v) x =
        (unitaryEquiv (autoCCZPauliFrame m r) (WithLp.toLp 2 v)).ofLp x :=
    fun _ ↦ rfl
  have hccz : ∀ v : (Fin 3 → Bool) → ℂ,
      ((cczGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *ᵥ v) x =
        (unitaryEquiv cczGate (WithLp.toLp 2 v)).ofLp x :=
    fun _ ↦ rfl
  have hslice := congrArg (fun u : Qubits 3 ↦ u.ofLp x)
    (autoCCZ_condState (WithLp.toLp 2 fun y ↦ Ψ.ofLp (k, y)) m r)
  rw [hfix, hcond_eq]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_apply, coe_onSecond,
    one_kronecker_mulVec_apply] at hslice ⊢
  rw [hccz]
  exact hslice

/-- Conditional norm of `autoCCZEntangledState Ψ` for every outcome `(m, r)`. -/
theorem norm_condState_autoCCZEntangledState [Fintype ι]
    (Ψ : EuclideanSpace ℂ (ι × (Fin 3 → Bool))) (m : Fin 3 → Bool) (r : Fin 6 → Bool) :
    ‖condState (m, r) (autoCCZEntangledState Ψ)‖ = ((Real.sqrt 2)⁻¹ : ℝ) ^ 9 * ‖Ψ‖ := by
  classical
  have h := congrArg norm (autoCCZEntangled_condState Ψ m r)
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, norm_phaseSign, mul_one,
    LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at h
  exact h

/-- `autoCCZEntangledState` preserves norms. -/
theorem norm_autoCCZEntangledState [Fintype ι] (Ψ : EuclideanSpace ℂ (ι × (Fin 3 → Bool))) :
    ‖autoCCZEntangledState Ψ‖ = ‖Ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  have hsq9 : (((Real.sqrt 2)⁻¹ : ℝ) ^ 9) ^ 2 = (512 : ℝ)⁻¹ := by
    rw [← pow_mul, show 9 * 2 = 2 * 9 by norm_num, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hterm (p : (Fin 3 → Bool) × (Fin 6 → Bool)) :
      ∑ k : ι × (Fin 3 → Bool), ‖(autoCCZEntangledState Ψ).ofLp (p, k)‖ ^ 2 =
        (512 : ℝ)⁻¹ * ‖Ψ‖ ^ 2 := by
    have hnorm := norm_condState_autoCCZEntangledState Ψ p.1 p.2
    have hsq : ‖condState p (autoCCZEntangledState Ψ)‖ ^ 2 = (512 : ℝ)⁻¹ * ‖Ψ‖ ^ 2 := by
      rw [hnorm, mul_pow, hsq9]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [condState_apply] using hsq
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- **Entangled-register AutoCCZ theorem (`sec:auto-ccz`, `fig:auto-ccz-circuit`)**: for any unit
joint state `Ψ ∈ ℂ^{ι × {0,1}³}`, all 512 outcomes occur uniformly with probability `1/512`, and
applying `I_ι ⊗ autoCCZPauliFrame m r` yields the exact pure density matrix of `(I_ι ⊗ CCZ) Ψ`. -/
theorem autoCCZ_entangled [Fintype ι] [DecidableEq ι]
    (Ψ : EuclideanSpace ℂ (ι × (Fin 3 → Bool))) (hΨ : ‖Ψ‖ = 1) :
    (measure (autoCCZEntangledState Ψ) ((norm_autoCCZEntangledState Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype ((Fin 3 → Bool) × (Fin 6 → Bool)) ∧
      ∀ (m : Fin 3 → Bool) (r : Fin 6 → Bool),
        pureState (unitaryEquiv (onSecond (autoCCZPauliFrame m r))
            (postMeasure (m, r) (autoCCZEntangledState Ψ))) =
          pureState (unitaryEquiv (onSecond cczGate) Ψ) := by
  have hsq9 : (((Real.sqrt 2)⁻¹ : ℝ) ^ 9) ^ 2 = (512 : ℝ)⁻¹ := by
    rw [← pow_mul, show 9 * 2 = 2 * 9 by norm_num, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · ext ⟨m, r⟩
    rw [measure_map_fst_apply _ ((norm_autoCCZEntangledState Ψ).trans hΨ),
      norm_condState_autoCCZEntangledState, hΨ, mul_one, hsq9,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · intro m r
    have hne : ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 9 (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hpost :
        unitaryEquiv (onSecond (autoCCZPauliFrame m r))
            (postMeasure (m, r) (autoCCZEntangledState Ψ)) =
          phaseSign (autoCCZGlobalPhase m r) • unitaryEquiv (onSecond cczGate) Ψ := by
      rw [postMeasure_def, LinearIsometryEquiv.map_smul, autoCCZEntangled_condState,
        norm_condState_autoCCZEntangledState, hΨ, mul_one, smul_smul]
      congr 1
      calc
        (((((Real.sqrt 2)⁻¹ : ℝ) ^ 9)⁻¹ : ℝ) : ℂ) *
            (((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ) * phaseSign (autoCCZGlobalPhase m r))
            = ((((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ)⁻¹) *
                ((((Real.sqrt 2)⁻¹ : ℝ) ^ 9 : ℝ) : ℂ)) * phaseSign (autoCCZGlobalPhase m r) := by
              push_cast; ring
        _ = phaseSign (autoCCZGlobalPhase m r) := by rw [inv_mul_cancel₀ hne, one_mul]
    rw [hpost, pureState_smul_phaseSign]

end Entangled

/-! ### Performing a Toffoli Gate via One AutoCCZ State (`fig:toffoli-from-ccz`, `main.tex:232`) -/

/-- **Toffoli gate from one AutoCCZ state (`fig:toffoli-from-ccz`, `main.tex:232, 265-273, 293`)**:
conjugating the target qubit (wire `2`) by Hadamard before and after AutoCCZ teleportation
realizes `Cslib.Quantum.Gate.toffoli` on every unit 3-qubit state `ψ` for all 512 measurement
outcomes `(m, r)`, with uniform `1/512` outcome probability and purely classical Pauli frame
updates. -/
theorem toffoli_from_autoCCZ (ψ : Qubits 3) (hψ : ‖ψ‖ = 1) :
    let h2 := (placedGate1 Gate.hadamard (2 : Fin 3)).eval
    let ψH := h2 ψ
    (measure (autoCCZFullState ψH)
        ((norm_autoCCZFullState ψH).trans (by rw [LinearIsometryEquiv.norm_map, hψ]))).map
        Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype ((Fin 3 → Bool) × (Fin 6 → Bool)) ∧
      ∀ (m : Fin 3 → Bool) (r : Fin 6 → Bool),
        pureState (h2 (unitaryEquiv (autoCCZPauliFrame m r)
            (postMeasure (m, r) (autoCCZFullState ψH)))) =
          pureState (unitaryEquiv Gate.toffoli ψ) := by
  intro h2 ψH
  have hψH : ‖ψH‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hψ]
  constructor
  · exact autoCCZ_measure_uniform ψH hψH
  · intro m r
    rw [autoCCZ_postMeasure ψH hψH m r, LinearIsometryEquiv.map_smul, pureState_smul_phaseSign]
    congr 1
    exact hadamard_ccz_hadamard_eq_toffoli ψ

end Papers.arxiv_1905_08916
