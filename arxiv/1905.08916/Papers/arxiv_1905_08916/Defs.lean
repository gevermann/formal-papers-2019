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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Computability.Circuit.Quantum.Code
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Quantum Gates, Magic States, and Pauli-Z Frame Operators

Shared definitions and algebraic lemmas for the Lean 4 formalization of Craig Gidney and
Austin G. Fowler, *"Flexible layout of surface code computations using AutoCCZ states"*
(`arXiv:1905.08916`), built directly on the canonical quantum-circuit and state-space carriers
of `CslibFrontier` (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`,
`Cslib.Quantum.Circuit`, `Cslib.Quantum.pureState`, and `Cslib.Quantum.Gate.toffoli`).

## Main definitions

* `Papers.arxiv_1905_08916.phaseSign`: the `±1` complex phase factor `(-1)^b` of a Boolean `b`.
* `Papers.arxiv_1905_08916.diagPhaseGate`: diagonal unitary gate with `±1` phases on `n` qubits.
* `Papers.arxiv_1905_08916.czGate`: the 2-qubit `CZ` gate (`Cslib.Quantum.Gate.controlled
  Cslib.Quantum.Gate.pauliZ`).
* `Papers.arxiv_1905_08916.cczGate`: the 3-qubit `CCZ` gate `|a, b, c⟩ ↦ (-1)^{abc} |a, b, c⟩`.
* `Papers.arxiv_1905_08916.pauliZFrame`: the `n`-qubit Pauli-`Z` frame operator `⨂ i, Z^{z i}`.
* `Papers.arxiv_1905_08916.plusState`: the uniform `n`-qubit `|+⟩^{⊗ n}` state.
* `Papers.arxiv_1905_08916.czState`, `Papers.arxiv_1905_08916.cczState`: the normalized
  resource states `CZ |+⟩^{⊗ 2}` and `|CCZ⟩ = CCZ |+⟩^{⊗ 3}` (`main.tex:292`).
* `Papers.arxiv_1905_08916.placedGate1`, `placedGate2`, `placedGate3`: wire-placement helpers
  for 1-, 2-, and 3-qubit gates in `Cslib.Quantum.Circuit n`.

## Main results

* `Papers.arxiv_1905_08916.eval_toffoliFromCCZCircuit`: conjugating `cczGate` by Hadamard on
  the target wire equals `Cslib.Quantum.Gate.toffoli` (`fig:toffoli-from-ccz`,
  `main.tex:265-273, 293`).
* `Papers.arxiv_1905_08916.pureState_smul_phaseSign`: global `±1` phases cancel in density
  matrices (`Cslib.Quantum.pureState`).
* `Papers.arxiv_1905_08916.norm_plusState`, `norm_czState`, `norm_cczState`: unit-norm
  verification of `|+⟩^{⊗ n}`, `|CZ⟩`, and `|CCZ⟩`.
-/

public section

namespace Papers.arxiv_1905_08916

open Cslib.Quantum Matrix Finset

/-! ### Boolean phase signs and diagonal `±1` phase gates -/

/-- The complex sign factor `(-1)^b` associated with a Boolean `b`. -/
def phaseSign (b : Bool) : ℂ :=
  if b then -1 else 1

@[simp]
theorem phaseSign_false : phaseSign false = 1 := by
  rfl

@[simp]
theorem phaseSign_true : phaseSign true = -1 := by
  rfl

/-- Phase signs convert Boolean XOR into multiplication in `ℂ`. -/
theorem phaseSign_xor (a b : Bool) : phaseSign (a ^^ b) = phaseSign a * phaseSign b := by
  cases a <;> cases b <;> simp [phaseSign]

/-- Squaring a Boolean phase sign gives `1`. -/
@[simp]
theorem phaseSign_mul_self (a : Bool) : phaseSign a * phaseSign a = 1 := by
  cases a <;> simp [phaseSign]

/-- Complex conjugation leaves a Boolean phase sign invariant. -/
@[simp]
theorem star_phaseSign (a : Bool) : star (phaseSign a) = phaseSign a := by
  cases a <;> simp [phaseSign]

/-- Every Boolean phase sign has unit norm. -/
@[simp]
theorem norm_phaseSign (a : Bool) : ‖phaseSign a‖ = 1 := by
  cases a <;> simp [phaseSign]

/-- Multiplying a pure state by a `±1` global phase leaves its density matrix unchanged. -/
theorem pureState_smul_phaseSign {ι : Type*} (b : Bool) (ψ : EuclideanSpace ℂ ι) :
    pureState (phaseSign b • ψ) = pureState ψ := by
  ext i j
  cases b <;> simp [pureState_apply, phaseSign]

/-- Multiplying a pure state by a unit-modulus complex scalar leaves its density matrix
unchanged. -/
theorem pureState_smul_of_norm_eq_one {ι : Type*} {c : ℂ} (hc : ‖c‖ = 1)
    (ψ : EuclideanSpace ℂ ι) : pureState (c • ψ) = pureState ψ := by
  have hmul : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  ext i j
  simp only [pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  calc
    c * ψ.ofLp i * (star c * star (ψ.ofLp j)) = (c * star c) * (ψ.ofLp i * star (ψ.ofLp j)) := by
      ring
    _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hmul, one_mul]

/-- The diagonal `n`-qubit unitary gate assigning phase `(-1)^{f x}` to each computational basis
state `|x⟩`. -/
noncomputable def diagPhaseGate {n : ℕ} (f : (Fin n → Bool) → Bool) : Gate n :=
  ⟨Matrix.diagonal (fun x ↦ phaseSign (f x)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases h : y = x
    · subst h
      rw [Finset.sum_eq_single y (fun z _ hz ↦ by simp [Ne.symm hz]) (by simp)]
      simp
    · rw [ite_eq_right (fun hc ↦ absurd hc h)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hyz : y = z
      · subst hyz
        simp [Ne.symm h]
      · simp [hyz]⟩

/-- Matrix entries of `diagPhaseGate f`. -/
theorem diagPhaseGate_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (y x : Fin n → Bool) :
    (diagPhaseGate f : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then phaseSign (f x) else 0 := by
  by_cases h : y = x
  · subst h
    simp [diagPhaseGate]
  · simp [diagPhaseGate, h]

/-- Action of `diagPhaseGate f` on any `n`-qubit state `ψ`. -/
theorem unitaryEquiv_diagPhaseGate_apply {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ψ : Qubits n) (x : Fin n → Bool) :
    (unitaryEquiv (diagPhaseGate f) ψ).ofLp x = phaseSign (f x) * ψ.ofLp x := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [diagPhaseGate_apply, Ne.symm hy]) (by simp)]
  simp [diagPhaseGate_apply]

/-- Multiplying two diagonal `±1` phase gates XORs their phase predicates. -/
theorem diagPhaseGate_mul {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    diagPhaseGate f * diagPhaseGate g = diagPhaseGate (fun x ↦ f x ^^ g x) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, diagPhaseGate_apply]
  by_cases h : y = x
  · subst h
    rw [Finset.sum_eq_single y (fun z _ hz ↦ by simp [Ne.symm hz]) (by simp)]
    simp [phaseSign_xor]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hyz : y = z
    · subst hyz
      simp [h]
    · simp [hyz]

/-- Every diagonal `±1` phase gate is its own inverse. -/
@[simp]
theorem diagPhaseGate_mul_self {n : ℕ} (f : (Fin n → Bool) → Bool) :
    diagPhaseGate f * diagPhaseGate f = 1 := by
  rw [diagPhaseGate_mul]
  apply Subtype.ext
  ext y x
  simp [diagPhaseGate_apply, Matrix.one_apply]

/-- Placement of a diagonal `±1` phase gate on wires `A` is again a diagonal `±1` phase gate. -/
theorem place_diagPhaseGate {k n : ℕ} (A : Fin k ↪ Fin n) (f : (Fin k → Bool) → Bool) :
    place A (diagPhaseGate f) = diagPhaseGate (fun x ↦ f (x ∘ A)) := by
  apply Subtype.ext
  ext y x
  rw [place_apply, diagPhaseGate_apply, diagPhaseGate_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    split_ifs with hoff hcomp
    · exfalso
      apply h
      funext j
      by_cases hj : ∃ i, A i = j
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun hcomp i
      · exact hoff j hj
    · rfl
    · rfl

/-! ### Canonical CZ, CCZ, and Pauli-Z Frame Gates -/

/-- The 2-qubit controlled-`Z` gate `CZ = diag(1, 1, 1, -1)`, constructed directly from
`Cslib.Quantum.Gate.controlled` and `Cslib.Quantum.Gate.pauliZ`. -/
noncomputable def czGate : Gate 2 :=
  Gate.controlled Gate.pauliZ

/-- `czGate` agrees with the diagonal `±1` phase gate `|a, b⟩ ↦ (-1)^{a ∧ b} |a, b⟩`. -/
theorem czGate_eq_diagPhaseGate : czGate = diagPhaseGate (fun x ↦ x 0 && x 1) := by
  apply Subtype.ext
  ext y x
  rw [czGate, Gate.controlled_apply, Gate.pauliZ_apply, diagPhaseGate_apply]
  have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  rw [if_congr hyx rfl rfl]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hy1 : y 1 <;> cases hx1 : x 1 <;> simp [phaseSign]

/-- Action of `czGate` on any 2-qubit state `ψ`. -/
theorem unitaryEquiv_czGate_apply (ψ : Qubits 2) (x : Fin 2 → Bool) :
    (unitaryEquiv czGate ψ).ofLp x = phaseSign (x 0 && x 1) * ψ.ofLp x := by
  rw [czGate_eq_diagPhaseGate, unitaryEquiv_diagPhaseGate_apply]

/-- The 3-qubit controlled-controlled-`Z` gate `CCZ`: `|a, b, c⟩ ↦ (-1)^{a ∧ b ∧ c} |a, b, c⟩`
(`main.tex:292`). -/
noncomputable def cczGate : Gate 3 :=
  diagPhaseGate (fun x ↦ x 0 && x 1 && x 2)

/-- Action of `cczGate` on any 3-qubit state `ψ`. -/
theorem unitaryEquiv_cczGate_apply (ψ : Qubits 3) (x : Fin 3 → Bool) :
    (unitaryEquiv cczGate ψ).ofLp x = phaseSign (x 0 && x 1 && x 2) * ψ.ofLp x :=
  unitaryEquiv_diagPhaseGate_apply _ ψ x

/-- `cczGate` is its own inverse. -/
@[simp]
theorem cczGate_mul_self : cczGate * cczGate = 1 :=
  diagPhaseGate_mul_self _

/-- Boolean dot product `⨁ i, z i ∧ x i` over `Fin n`. -/
def boolDot {n : ℕ} (z x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i ↦ acc ^^ (z i && x i)) false

/-- Helper fold lemma for `boolDot` with an arbitrary initial accumulator. -/
private theorem foldl_xor_init {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc a ↦ acc ^^ f a) init = (init ^^ l.foldl (fun acc a ↦ acc ^^ f a) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f a), ih (f a), Bool.xor_assoc]

/-- `boolDot` is additive (XOR) in its first argument. -/
theorem boolDot_xor_left {n : ℕ} (z₁ z₂ x : Fin n → Bool) :
    boolDot (fun i ↦ z₁ i ^^ z₂ i) x = (boolDot z₁ x ^^ boolDot z₂ x) := by
  unfold boolDot
  suffices ∀ (l : List (Fin n)),
      l.foldl (fun acc i ↦ acc ^^ ((z₁ i ^^ z₂ i) && x i)) false =
        (l.foldl (fun acc i ↦ acc ^^ (z₁ i && x i)) false ^^
         l.foldl (fun acc i ↦ acc ^^ (z₂ i && x i)) false) from this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init, foldl_xor_init (f := fun j ↦ z₁ j && x j),
      foldl_xor_init (f := fun j ↦ z₂ j && x j), ih]
    cases z₁ i <;> cases z₂ i <;> cases x i <;>
      cases l.foldl (fun acc j ↦ acc ^^ (z₁ j && x j)) false <;>
      cases l.foldl (fun acc j ↦ acc ^^ (z₂ j && x j)) false <;> rfl

/-- Explicit formula for `boolDot` on 2 qubits. -/
theorem boolDot_two (z x : Fin 2 → Bool) :
    boolDot z x = ((z 0 && x 0) ^^ (z 1 && x 1)) := by
  unfold boolDot
  simp [List.finRange]

/-- Explicit formula for `boolDot` on 3 qubits. -/
theorem boolDot_three (z x : Fin 3 → Bool) :
    boolDot z x = ((z 0 && x 0) ^^ (z 1 && x 1) ^^ (z 2 && x 2)) := by
  unfold boolDot
  simp [List.finRange]

/-- The `n`-qubit Pauli-`Z` frame operator `⨂ i, Z^{z i}` tracked in classical control software
(`main.tex:102, 247`). -/
noncomputable def pauliZFrame {n : ℕ} (z : Fin n → Bool) : Gate n :=
  diagPhaseGate (fun x ↦ boolDot z x)

/-- Action of `pauliZFrame z` on any `n`-qubit state `ψ`. -/
theorem unitaryEquiv_pauliZFrame_apply {n : ℕ} (z : Fin n → Bool) (ψ : Qubits n)
    (x : Fin n → Bool) :
    (unitaryEquiv (pauliZFrame z) ψ).ofLp x = phaseSign (boolDot z x) * ψ.ofLp x :=
  unitaryEquiv_diagPhaseGate_apply _ ψ x

/-- Multiplying two Pauli-`Z` frames XORs their bit masks. -/
theorem pauliZFrame_mul {n : ℕ} (z₁ z₂ : Fin n → Bool) :
    pauliZFrame z₁ * pauliZFrame z₂ = pauliZFrame (fun i ↦ z₁ i ^^ z₂ i) := by
  rw [pauliZFrame, pauliZFrame, pauliZFrame, diagPhaseGate_mul]
  congr 1
  funext x
  exact (boolDot_xor_left z₁ z₂ x).symm

/-- The zero Pauli-`Z` frame is the identity gate. -/
theorem pauliZFrame_zero {n : ℕ} : pauliZFrame (fun _ : Fin n ↦ false) = 1 := by
  apply Subtype.ext
  ext y x
  have hdot : boolDot (fun _ : Fin n ↦ false) x = false := by
    unfold boolDot
    suffices ∀ l : List (Fin n), l.foldl (fun acc i ↦ acc ^^ (false && x i)) false = false from
      this (List.finRange n)
    intro l
    induction l with
    | nil => rfl
    | cons _ l ih => exact ih
  simp [pauliZFrame, diagPhaseGate_apply, hdot, Matrix.one_apply]

/-! ### Wire-placement helpers for `Cslib.Quantum.Circuit` -/

/-- Embedding a single wire `i : Fin n` as `Fin 1 ↪ Fin n`. -/
def wire1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨![i], fun a b _ ↦ Subsingleton.elim a b⟩

/-- Embedding two distinct wires `i ≠ j` as `Fin 2 ↪ Fin n`. -/
def wire2 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab.symm hij
    · rfl⟩

/-- Embedding three pairwise distinct wires as `Fin 3 ↪ Fin n`. -/
def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab hik
    · exact absurd hab.symm hij
    · rfl
    · exact absurd hab hjk
    · exact absurd hab.symm hik
    · exact absurd hab.symm hjk
    · rfl⟩

@[simp]
theorem wire1_apply_zero {n : ℕ} (i : Fin n) : wire1 i 0 = i := by
  rfl

@[simp]
theorem wire2_apply_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := by
  rfl

@[simp]
theorem wire2_apply_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := by
  rfl

@[simp]
theorem wire3_apply_zero {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 0 = i := by
  rfl

@[simp]
theorem wire3_apply_one {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 1 = j := by
  rfl

@[simp]
theorem wire3_apply_two {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 2 = k := by
  rfl

/-- Construct a placed 1-qubit gate on wire `i`. -/
def placedGate1 {n : ℕ} (g : Gate 1) (i : Fin n) : PlacedGate n :=
  ⟨1, g, wire1 i⟩

/-- Construct a placed 2-qubit gate on distinct wires `i, j`. -/
def placedGate2 {n : ℕ} (g : Gate 2) (i j : Fin n) (hij : i ≠ j) : PlacedGate n :=
  ⟨2, g, wire2 i j hij⟩

/-- Construct a placed 3-qubit gate on pairwise distinct wires `i, j, k`. -/
def placedGate3 {n : ℕ} (g : Gate 3) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : PlacedGate n :=
  ⟨3, g, wire3 i j k hij hik hjk⟩

@[simp]
theorem placedGate1_arity {n : ℕ} (g : Gate 1) (i : Fin n) : (placedGate1 g i).arity = 1 := by
  rfl

@[simp]
theorem placedGate2_arity {n : ℕ} (g : Gate 2) (i j : Fin n) (hij : i ≠ j) :
    (placedGate2 g i j hij).arity = 2 := by
  rfl

@[simp]
theorem placedGate3_arity {n : ℕ} (g : Gate 3) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (placedGate3 g i j k hij hik hjk).arity = 3 := by
  rfl

/-- Action of a placed Hadamard gate on wire `i` on any `n`-qubit state `ψ`. -/
theorem eval_placedHadamard_apply {n : ℕ} (i : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedGate1 Gate.hadamard i).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y i false) +
          phaseSign (y i) * ψ.ofLp (Function.update y i true)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hrow (x : Fin n → Bool) :
      ((placedGate1 Gate.hadamard i).matrix : Matrix _ _ ℂ) y x =
        if (∀ j, j ≠ i → y j = x j) then
          (if y i && x i then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    rw [PlacedGate.matrix, placedGate1, place_apply, Gate.hadamard_apply]
    simp only [Function.comp_apply, wire1_apply_zero]
    have hcond : (∀ j, (¬∃ a : Fin 1, wire1 i a = j) → y j = x j) ↔
        ∀ j, j ≠ i → y j = x j := by
      constructor
      · intro h j hj
        apply h j
        rintro ⟨a, ha⟩
        rw [Fin.eq_zero a, wire1_apply_zero] at ha
        exact hj ha.symm
      · intro h j hj
        apply h j
        intro hji
        exact hj ⟨0, by rw [wire1_apply_zero, hji]⟩
    rw [if_congr hcond rfl rfl]
  simp_rw [hrow]
  let xf : Fin n → Bool := Function.update y i false
  let xt : Fin n → Bool := Function.update y i true
  have hne : xf ≠ xt := by
    intro h
    have := congrFun h i
    simp [xf, xt] at this
  have hzero (x : Fin n → Bool) (hxf : x ≠ xf) (hxt : x ≠ xt) :
      (if (∀ j, j ≠ i → y j = x j) then
        (if y i && x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0) * ψ.ofLp x = 0 := by
    by_cases hoff : ∀ j, j ≠ i → y j = x j
    · exfalso
      cases hxi : x i
      · apply hxf
        funext j
        by_cases hji : j = i
        · subst hji; simp [xf, hxi]
        · simp [xf, hji, (hoff j hji).symm]
      · apply hxt
        funext j
        by_cases hji : j = i
        · subst hji; simp [xt, hxi]
        · simp [xt, hji, (hoff j hji).symm]
    · simp [hoff]
  rw [Finset.sum_eq_add xf xt hne (fun x _ hne' ↦ hzero x hne'.1 hne'.2) (by simp) (by simp)]
  have hoff_f : ∀ j, j ≠ i → y j = xf j := fun j hj ↦ by simp [xf, hj]
  have hoff_t : ∀ j, j ≠ i → y j = xt j := fun j hj ↦ by simp [xt, hj]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hoff_f h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hoff_t h)]
  have hxf_i : xf i = false := by simp [xf]
  have hxt_i : xt i = true := by simp [xt]
  rw [hxf_i, hxt_i]
  cases y i <;> simp [phaseSign, xf, xt] <;> ring

/-- Action of a placed CNOT gate `c → t` on any `n`-qubit state `ψ`. -/
theorem eval_placedCNOT_apply {n : ℕ} (c t : Fin n) (hct : c ≠ t) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((placedGate2 Gate.cnot c t hct).eval ψ).ofLp y =
      ψ.ofLp (Function.update y t (y t ^^ y c)) := by
  let f : (Fin n → Bool) → Fin n → Bool := fun x ↦ Function.update x t (x t ^^ x c)
  have hf : Function.Involutive f := by
    intro x
    funext j
    by_cases hj : j = t
    · subst hj
      simp [f, hct]
    · simp [f, hj]
  have hket : ∀ x : Fin n → Bool, (placedGate2 Gate.cnot c t hct).eval (ket x) = ket (f x) := by
    intro x
    have h := PlacedGate.eval_ofPerm_ket_of_update
      (Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0))
        fun z ↦ by funext a; fin_cases a <;> simp [Function.update])
      (wire2 c t hct) 1 (fun z ↦ z 1 ^^ z 0) (fun _ ↦ rfl) x
    simpa [placedGate2, Gate.cnot, Gate.ofInvolutive, f] using h
  exact PlacedGate.eval_apply_of_involutive _ hf hket ψ y

/-- Action of a placed Toffoli gate `(c₁, c₂) → t` on any `n`-qubit state `ψ`. -/
theorem eval_placedToffoli_apply {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedGate3 Gate.toffoli c₁ c₂ t h12 h1t h2t).eval ψ).ofLp y =
      ψ.ofLp (Function.update y t (y t ^^ (y c₁ && y c₂))) := by
  let f : (Fin n → Bool) → Fin n → Bool := fun x ↦ Function.update x t (x t ^^ (x c₁ && x c₂))
  have hf : Function.Involutive f := by
    intro x
    funext j
    by_cases hj : j = t
    · subst hj
      simp [f, h1t, h2t]
    · simp [f, hj]
  have hket : ∀ x : Fin n → Bool,
      (placedGate3 Gate.toffoli c₁ c₂ t h12 h1t h2t).eval (ket x) = ket (f x) := by
    intro x
    have h := PlacedGate.eval_ofPerm_ket_of_update
      (Function.Involutive.toPerm
        (fun z : Fin 3 → Bool ↦ Function.update z 2 (z 2 ^^ (z 0 && z 1)))
        fun z ↦ by funext a; fin_cases a <;> simp [Function.update])
      (wire3 c₁ c₂ t h12 h1t h2t) 2 (fun z ↦ z 2 ^^ (z 0 && z 1)) (fun _ ↦ rfl) x
    simpa [placedGate3, Gate.toffoli, Gate.ofInvolutive, f] using h
  exact PlacedGate.eval_apply_of_involutive _ hf hket ψ y

/-- Action of a placed `CZ` gate on distinct wires `i, j` on any `n`-qubit state `ψ`. -/
theorem eval_placedCZ_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((placedGate2 czGate i j hij).eval ψ).ofLp y = phaseSign (y i && y j) * ψ.ofLp y := by
  rw [PlacedGate.eval, PlacedGate.matrix, placedGate2, czGate_eq_diagPhaseGate, place_diagPhaseGate,
    unitaryEquiv_diagPhaseGate_apply]
  simp

/-- Action of a placed `CCZ` gate on pairwise distinct wires `i, j, k` on any `n`-qubit state
`ψ`. -/
theorem eval_placedCCZ_apply {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedGate3 cczGate i j k hij hik hjk).eval ψ).ofLp y =
      phaseSign (y i && y j && y k) * ψ.ofLp y := by
  rw [PlacedGate.eval, PlacedGate.matrix, placedGate3, cczGate, place_diagPhaseGate,
    unitaryEquiv_diagPhaseGate_apply]
  simp

/-- Action of a placed Pauli-`Z` gate on wire `i` on any `n`-qubit state `ψ`. -/
theorem eval_placedPauliZ_apply {n : ℕ} (i : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedGate1 Gate.pauliZ i).eval ψ).ofLp y = phaseSign (y i) * ψ.ofLp y := by
  have hpz : Gate.pauliZ = diagPhaseGate (fun x : Fin 1 → Bool ↦ x 0) := by
    apply Subtype.ext
    ext a b
    rw [Gate.pauliZ_apply, diagPhaseGate_apply]
    have hab : (a = b) ↔ a 0 = b 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun idx ↦ by rw [Fin.eq_zero idx, h]⟩
    rw [if_congr hab rfl rfl]
    by_cases h0 : a 0 = b 0
    · simp [h0, phaseSign]
    · simp [h0]
  rw [PlacedGate.eval, PlacedGate.matrix, placedGate1, hpz, place_diagPhaseGate,
    unitaryEquiv_diagPhaseGate_apply]
  simp

/-! ### Toffoli from CCZ (`fig:toffoli-from-ccz`, `main.tex:265-273, 293`) -/

/-- The 3-qubit circuit realizing a Toffoli gate from a `CCZ` gate by conjugating the target qubit
with Hadamard gates (`fig:toffoli-from-ccz`, `main.tex:265-273, 293`). -/
noncomputable def toffoliFromCCZCircuit : Circuit 3 :=
  [placedGate1 Gate.hadamard 2,
   placedGate3 cczGate 0 1 2 (by decide) (by decide) (by decide),
   placedGate1 Gate.hadamard 2]

/-- Conjugating `cczGate` by Hadamard on qubit 2 equals `Cslib.Quantum.Gate.toffoli` on every
3-qubit state (`fig:toffoli-from-ccz`, `main.tex:265-273, 293`). -/
theorem eval_toffoliFromCCZCircuit (ψ : Qubits 3) :
    Circuit.eval toffoliFromCCZCircuit ψ = unitaryEquiv Gate.toffoli ψ := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have htof : unitaryEquiv Gate.toffoli ψ =
      (placedGate3 Gate.toffoli 0 1 2 (by decide) (by decide) (by decide)).eval ψ := by
    have hid : (placedGate3 Gate.toffoli 0 1 2 (by decide) (by decide) (by decide)).matrix =
        Gate.toffoli := by
      apply Subtype.ext
      ext y x
      rw [PlacedGate.matrix, placedGate3, place_apply]
      have hcomp (z : Fin 3 → Bool) :
          z ∘ wire3 0 1 2 (by decide) (by decide) (by decide) = z := by
        funext i; fin_cases i <;> simp
      have hsurj (j : Fin 3) :
          ∃ i : Fin 3, wire3 0 1 2 (by decide) (by decide) (by decide) i = j := by
        fin_cases j
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨2, by simp⟩
      simp [hcomp, hsurj]
    rw [PlacedGate.eval, hid]
  rw [htof]
  ext y
  rw [toffoliFromCCZCircuit, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons,
    Circuit.eval_nil]
  rw [eval_placedHadamard_apply, eval_placedCCZ_apply, eval_placedCCZ_apply,
    eval_placedHadamard_apply, eval_placedHadamard_apply, eval_placedToffoli_apply]
  have h0f : Function.update y 2 false 0 = y 0 := by simp
  have h1f : Function.update y 2 false 1 = y 1 := by simp
  have h2f : Function.update y 2 false 2 = false := by simp
  have h0t : Function.update y 2 true 0 = y 0 := by simp
  have h1t : Function.update y 2 true 1 = y 1 := by simp
  have h2t : Function.update y 2 true 2 = true := by simp
  have hff : Function.update (Function.update y 2 false) 2 false = Function.update y 2 false := by
    funext i; fin_cases i <;> simp
  have hft : Function.update (Function.update y 2 false) 2 true = Function.update y 2 true := by
    funext i; fin_cases i <;> simp
  have htf : Function.update (Function.update y 2 true) 2 false = Function.update y 2 false := by
    funext i; fin_cases i <;> simp
  have htt : Function.update (Function.update y 2 true) 2 true = Function.update y 2 true := by
    funext i; fin_cases i <;> simp
  have hself : Function.update y 2 (y 2) = y := Function.update_eq_self 2 y
  rw [h0f, h1f, h2f, h0t, h1t, h2t, hff, hft, htf, htt]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;>
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, phaseSign_false, phaseSign_true, one_mul, neg_one_mul]
  all_goals
    rw [hy2] at hself
    rw [hself]
    ring_nf
    rw [hs2]
    ring

/-- Direct step-by-step form of `eval_toffoliFromCCZCircuit`: applying `H` on qubit `2`, then
`CCZ`, then `H` on qubit `2` equals `Cslib.Quantum.Gate.toffoli`. -/
theorem hadamard_ccz_hadamard_eq_toffoli (ψ : Qubits 3) :
    (placedGate1 Gate.hadamard (2 : Fin 3)).eval
        (unitaryEquiv cczGate ((placedGate1 Gate.hadamard (2 : Fin 3)).eval ψ)) =
      unitaryEquiv Gate.toffoli ψ := by
  have hccz : ∀ φ : Qubits 3,
      unitaryEquiv cczGate φ =
        (placedGate3 cczGate 0 1 2 (by decide) (by decide) (by decide)).eval φ := by
    intro φ
    ext y
    rw [unitaryEquiv_cczGate_apply, eval_placedCCZ_apply]
  rw [hccz]
  simpa [toffoliFromCCZCircuit] using eval_toffoliFromCCZCircuit ψ

/-- Matrix-level equality: `Circuit.matrix toffoliFromCCZCircuit = Cslib.Quantum.Gate.toffoli`. -/
theorem matrix_toffoliFromCCZCircuit : Circuit.matrix toffoliFromCCZCircuit = Gate.toffoli := by
  apply Subtype.ext
  ext y x
  have h := congrArg (fun v : Qubits 3 ↦ v.ofLp y) (eval_toffoliFromCCZCircuit (ket x))
  simpa [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h

/-! ### Uniform `|+⟩^{⊗ n}` State and Normalized `|CZ⟩`, `|CCZ⟩` Magic States -/

/-- The `n`-qubit uniform superposition state `|+⟩^{⊗ n} = 2^{-n/2} ∑_x |x⟩`. -/
noncomputable def plusState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool ↦ ((((Real.sqrt 2)⁻¹ : ℝ) ^ n : ℝ) : ℂ))

/-- Amplitude of `plusState n` at any basis string `x`. -/
theorem plusState_apply (n : ℕ) (x : Fin n → Bool) :
    (plusState n).ofLp x = ((((Real.sqrt 2)⁻¹ : ℝ) ^ n : ℝ) : ℂ) := by
  rfl

/-- `|+⟩^{⊗ n}` is a unit vector. -/
theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : Fin n → Bool, ‖(plusState n).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    intro x
    rw [plusState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm n 2,
      pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))

/-- The 2-qubit `CZ` magic/graph state `|CZ⟩ = CZ |+⟩^{⊗ 2} = ½ ∑_{a,b} (-1)^{ab} |a, b⟩`. -/
noncomputable def czState : Qubits 2 :=
  unitaryEquiv czGate (plusState 2)

/-- Amplitude of `czState` at any 2-bit string `x`. -/
theorem czState_apply (x : Fin 2 → Bool) :
    czState.ofLp x = (1 / 2 : ℂ) * phaseSign (x 0 && x 1) := by
  rw [czState, unitaryEquiv_czGate_apply, plusState_apply]
  have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h2, mul_comm]

/-- `czState` is a unit vector. -/
theorem norm_czState : ‖czState‖ = 1 := by
  rw [czState, LinearIsometryEquiv.norm_map, norm_plusState]

/-- The 3-qubit `CCZ` magic state `|CCZ⟩ = CCZ |+⟩^{⊗ 3} = 2^{-3/2} ∑_{a,b,c} (-1)^{abc} |abc⟩`
(`main.tex:292`). -/
noncomputable def cczState : Qubits 3 :=
  unitaryEquiv cczGate (plusState 3)

/-- Amplitude of `cczState` at any 3-bit string `x`. -/
theorem cczState_apply (x : Fin 3 → Bool) :
    cczState.ofLp x = ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) * phaseSign (x 0 && x 1 && x 2) := by
  rw [cczState, unitaryEquiv_cczGate_apply, plusState_apply, mul_comm]

/-- `cczState` is a unit vector. -/
theorem norm_cczState : ‖cczState‖ = 1 := by
  rw [cczState, LinearIsometryEquiv.norm_map, norm_plusState]

end Papers.arxiv_1905_08916
